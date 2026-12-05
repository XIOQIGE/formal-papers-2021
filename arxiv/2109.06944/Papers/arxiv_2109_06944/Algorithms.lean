module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler King, Michael Soltys, "Minimum Path
   Star Topology Algorithms for Weighted Regions and Obstacles", arXiv:2109.06944,
   https://arxiv.org/abs/2109.06944. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06944.Defs
public import Papers.arxiv_2109_06944.ConvexHullBounds
public import Papers.arxiv_2109_06944.WeiszfeldSquare
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Star Topology Weighted Regions & Obstacles Algorithms, Iteration Bounds, and Complexity

This module formalizes Sections 5, 6, 7 and Appendices B.2 and C of
Tyler King and Michael Soltys, *Minimum Path Star Topology Algorithms for Weighted Regions and
Obstacles* (`arXiv:2109.06944`):

## Main definitions

* `GridNode`, `IsEightNeighbor`, `Grid8Path`, `grid8PathCost`, `grid8WeightedDist`: 8-neighbor
  discrete grid shortest weighted path `w_a(n_1, n_N)` (Definition 5.1).
* `IsMonotoneHeuristic`, `GraphPath`, `graphPathCost`: monotone (consistent) A* heuristic model
  (Section 5.1, `main.tex:273-274`).
* `nearestInt`, `weightedGridCount`, `weightedSubdivFactor`, `obstaclesSubdivFactor`: grid
  subdivision parameters `⌈l/n₁⌉ · ⌈m/n₁⌉`, `[√(⌈l/n₁⌉·⌈m/n₁⌉)]`, and `[√r]`.
* `zoomSideLength`, `zoomDiameter`, `iterationCount`, `iterationCountNat`: shrinking-square side
  length `2^i n₁ / s_c^(i-1)`, diagonal inaccuracy `2^i n₁ √2 / s_c^(i-1)`, and exact iteration
  count formula `⌈(3 log 2 - 2 log ε_c) / (2 log s_c - 2 log 2)⌉ + 1`.
* `obstacleWavefront`: Continuous Dijkstra wavefront `W(d, t) = {x ∈ C | d(h, x) = t}`.
* `starTopologyWeightedRegionsRun`, `starTopologyObstaclesRun`: explicit iterative square-zoom
  procedures modeling Algorithm 1 and Algorithm 2 (Section 7).
* `obstaclesTotalQueries`, `obstaclesTotalRuntime`: query count and total runtime model for
  Algorithm 2 relative to the per-source Continuous Dijkstra subroutine cost.

## Main results

* `monotone_heuristic_admissible`: every monotone/consistent heuristic with `h(G) = 0` is
  admissible (never overestimates path cost to the goal, `main.tex:273-274`).
* `zoomDiameter_tendsto_zero` and `zoomDiameter_ge_initial_of_le_two`: convergence for `s_c ≥ 3`
  and non-convergence sharpness for `s_c ≤ 2` (Figure 8, `main.tex:347`).
* `zoomDiameter_le_iff_iterationCount_le`, `weightedRegions_iterationCount_exact` (Lemma 5.4 /
  Lemma B.2), and `obstacles_iterationCount_exact` (Lemma 6.1 / Lemma C.1): exact minimal
  iteration count characterization achieving target accuracy `ε ∈ (0, 2 n₁ √2]`.
* `obstacles_iterationCount_four` and `r_bounds_of_obstaclesSubdivFactor_eq_four` (Remark 6.2):
  simplification for `[√r] = 4` and exact integer range `13 ≤ r ≤ 20`.
* `iterationCount_isBigO`, `obstaclesTotalQueries_isBigO`, and `obstacles_runtime_isBigO`
  (Lemma 6.3 / Lemma C.2): asymptotic `O(n log n log(1 / ε_c))` runtime bound.
* `starTopology_intendedDomain_witness`: non-degenerate joint intended-domain witness inhabiting
  the geometric, polygon, Weiszfeld (Figure 7 weights), and grid-zoom hypotheses simultaneously.
-/

public section

namespace Papers.arxiv_2109_06944

open scoped NNReal ENNReal Topology
open Asymptotics Filter Set

/-! ### Definition 5.1: Discrete 8-Neighbor Grid Weighted Path Distance -/

/-- Integer lattice coordinate `(i, j) ∈ ℤ × ℤ` of a square center on a 2D grid. -/
public abbrev GridNode : Type := ℤ × ℤ

/-- Euclidean position in `Plane` of a grid node with origin `origin` and grid spacing `spacing`. -/
public noncomputable def gridNodePos (origin : Plane) (spacing : ℝ) (u : GridNode) : Plane :=
  origin + planePt ((u.1 : ℝ) * spacing) ((u.2 : ℝ) * spacing)

/-- 8-neighbor adjacency on `GridNode`: `v` is one of the 8 surrounding successor nodes of `u`
(`max |u.x - v.x| |u.y - v.y| = 1`, Definition 5.1). -/
public def IsEightNeighbor (u v : GridNode) : Prop :=
  max |u.1 - v.1| |u.2 - v.2| = 1

/-- A finite path traversing 8-neighbor successor nodes from `u` to `v` (Definition 5.1). -/
public inductive Grid8Path : GridNode → GridNode → Type where
  /-- Zero-step path staying at node `u`. -/
  | nil (u : GridNode) : Grid8Path u u
  /-- Step from `u` to an 8-neighbor `v`, followed by a path from `v` to `w`. -/
  | cons {u v w : GridNode} (hadj : IsEightNeighbor u v) (rest : Grid8Path v w) : Grid8Path u w

/-- Concatenate two 8-neighbor grid paths. -/
public def Grid8Path.append {u v w : GridNode} :
    Grid8Path u v → Grid8Path v w → Grid8Path u w
  | .nil _, q => q
  | .cons h rest, q => .cons h (rest.append q)

/-- Weighted cost `∑ d(n_i, n_{i+1}) · w(i+1)` of a `Grid8Path` (Definition 5.1,
`main.tex:254`). -/
public noncomputable def grid8PathCost (origin : Plane) (spacing : ℝ) (w : GridNode → ℝ≥0) :
    ∀ {u v : GridNode}, Grid8Path u v → ℝ≥0∞
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ rest =>
      edist (gridNodePos origin spacing u) (gridNodePos origin spacing v) * (w v : ℝ≥0∞) +
        grid8PathCost origin spacing w rest

public theorem grid8PathCost_append (origin : Plane) (spacing : ℝ) (w : GridNode → ℝ≥0)
    {u v z : GridNode} (p : Grid8Path u v) (q : Grid8Path v z) :
    grid8PathCost origin spacing w (p.append q) =
      grid8PathCost origin spacing w p + grid8PathCost origin spacing w q := by
  induction p with
  | nil _ => simp [Grid8Path.append, grid8PathCost]
  | cons h rest ih =>
    simp [Grid8Path.append, grid8PathCost, ih, add_assoc]

/-- Definition 5.1 (`main.tex:252-256`): infimal 8-neighbor grid weighted path distance
`w_a(u, v)`. -/
public noncomputable def grid8WeightedDist (origin : Plane) (spacing : ℝ) (w : GridNode → ℝ≥0)
    (u v : GridNode) : ℝ≥0∞ :=
  ⨅ p : Grid8Path u v, grid8PathCost origin spacing w p

public theorem grid8WeightedDist_self (origin : Plane) (spacing : ℝ) (w : GridNode → ℝ≥0)
    (u : GridNode) : grid8WeightedDist origin spacing w u u = 0 := by
  apply le_antisymm _ bot_le
  exact (iInf_le (fun p : Grid8Path u u ↦ grid8PathCost origin spacing w p) (.nil u)).trans_eq rfl

public theorem grid8WeightedDist_triangle (origin : Plane) (spacing : ℝ) (w : GridNode → ℝ≥0)
    (u v z : GridNode) :
    grid8WeightedDist origin spacing w u z ≤
      grid8WeightedDist origin spacing w u v + grid8WeightedDist origin spacing w v z := by
  rw [grid8WeightedDist, grid8WeightedDist, ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [grid8WeightedDist, ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  calc
    grid8WeightedDist origin spacing w u z ≤ grid8PathCost origin spacing w (p.append q) :=
      iInf_le _ (p.append q)
    _ = grid8PathCost origin spacing w p + grid8PathCost origin spacing w q :=
      grid8PathCost_append origin spacing w p q

/-! ### Section 5.1: Monotone (Consistent) A* Heuristic Admissibility -/

/-- A directed graph path along relation `adj` from `u` to `v`. -/
public inductive GraphPath {V : Type*} (adj : V → V → Prop) : V → V → Type _ where
  /-- Empty path at `u`. -/
  | nil (u : V) : GraphPath adj u u
  /-- Single directed edge `adj u v` followed by a path from `v` to `w`. -/
  | cons {u v w : V} (h : adj u v) (rest : GraphPath adj v w) : GraphPath adj u w

/-- Total edge cost of a `GraphPath`. -/
public def graphPathCost {V : Type*} {adj : V → V → Prop} (cost : V → V → ℝ) :
    ∀ {u v : V}, GraphPath adj u v → ℝ
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ rest => cost u v + graphPathCost cost rest

/-- Monotone (consistent) A* heuristic predicate (`main.tex:273-274`):
`h(G) = 0` and `h(n) ≤ c(n, n_p) + h(n_p)` for every successor `n_p` of `n`. -/
public def IsMonotoneHeuristic {V : Type*} (adj : V → V → Prop) (cost : V → V → ℝ)
    (h : V → ℝ) (goal : V) : Prop :=
  h goal = 0 ∧ ∀ u v, adj u v → h u ≤ cost u v + h v

/-- Section 5.1 (`main.tex:273-274`): every monotone (consistent) heuristic is admissible, i.e.
it never overestimates the cost of any path to the goal `G`. -/
public theorem monotone_heuristic_admissible {V : Type*} {adj : V → V → Prop}
    {cost : V → V → ℝ} {h : V → ℝ} {goal : V}
    (hmono : IsMonotoneHeuristic adj cost h goal) {u : V} (p : GraphPath adj u goal) :
    h u ≤ graphPathCost cost p := by
  induction p with
  | nil _ =>
    rw [graphPathCost, hmono.1]
  | cons hadj rest ih =>
    rw [graphPathCost]
    linarith [hmono.2 _ _ hadj, ih hmono]

/-! ### Grid Subdivision Factors, Shrinking Squares, and Recurrence -/

/-- Nearest nonnegative integer `[x]` via Mathlib's `round : ℝ → ℤ`. -/
public noncomputable def nearestInt (x : ℝ) : ℕ :=
  Int.toNat (round x)

/-- Initial rectangle grid square count `⌈l / n₁⌉ · ⌈m / n₁⌉` (Section 5, `main.tex:258`). -/
public noncomputable def weightedGridCount (l m n₁ : ℝ) : ℕ :=
  ⌈l / n₁⌉₊ * ⌈m / n₁⌉₊

/-- Weighted-regions subdivision factor `s_c = [√(⌈l/n₁⌉ · ⌈m/n₁⌉)]` (`main.tex:262`, `318`). -/
public noncomputable def weightedSubdivFactor (l m n₁ : ℝ) : ℕ :=
  nearestInt (Real.sqrt (weightedGridCount l m n₁ : ℝ))

/-- Obstacles subdivision factor `s_c = [√r]` (`main.tex:332`, `336`). -/
public noncomputable def obstaclesSubdivFactor (r : ℕ) : ℕ :=
  nearestInt (Real.sqrt (r : ℝ))

/-- Side length of square `s_i` after iteration `i ≥ 1`:
`L(i) = 2^i * n₁ / s_c^(i - 1)` (`main.tex:265`, `620`, `643`). -/
public noncomputable def zoomSideLength (n₁ : ℝ) (s_c : ℕ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * n₁ / (s_c : ℝ) ^ (i - 1)

/-- Maximum inaccuracy (diagonal length) of square `s_i` after iteration `i ≥ 1`:
`E(i) = 2^i * n₁ * √2 / s_c^(i - 1)` (`main.tex:620`, `643`). -/
public noncomputable def zoomDiameter (n₁ : ℝ) (s_c : ℕ) (i : ℕ) : ℝ :=
  zoomSideLength n₁ s_c i * Real.sqrt 2

public theorem zoomSideLength_one (n₁ : ℝ) (s_c : ℕ) :
    zoomSideLength n₁ s_c 1 = 2 * n₁ := by
  simp [zoomSideLength]

public theorem zoomDiameter_one (n₁ : ℝ) (s_c : ℕ) :
    zoomDiameter n₁ s_c 1 = 2 * n₁ * Real.sqrt 2 := by
  simp [zoomDiameter, zoomSideLength_one]

public theorem zoomSideLength_succ {n₁ : ℝ} {s_c : ℕ} (hs : 0 < s_c) {i : ℕ} (hi : 1 ≤ i) :
    zoomSideLength n₁ s_c (i + 1) = (2 / (s_c : ℝ)) * zoomSideLength n₁ s_c i := by
  have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
  have hsne : (s_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hs)
  simp only [zoomSideLength, hsub, pow_succ]
  field_simp [hsne]

public theorem zoomDiameter_succ {n₁ : ℝ} {s_c : ℕ} (hs : 0 < s_c) {i : ℕ} (hi : 1 ≤ i) :
    zoomDiameter n₁ s_c (i + 1) = (2 / (s_c : ℝ)) * zoomDiameter n₁ s_c i := by
  simp only [zoomDiameter, zoomSideLength_succ hs hi]
  ring

public theorem zoomDiameter_eq_geometric (n₁ : ℝ) (s_c : ℕ) (i : ℕ) (hi : 1 ≤ i) :
    zoomDiameter n₁ s_c i = 2 * n₁ * Real.sqrt 2 * ((2 : ℝ) / (s_c : ℝ)) ^ (i - 1) := by
  rw [zoomDiameter, zoomSideLength, div_pow]
  have hi_eq : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega]
    rw [pow_succ']
  rw [hi_eq]
  ring

/-- Convergence of the shrinking-square diameter (`main.tex:267`, Figure 8 `main.tex:347`):
whenever `s_c ≥ 3`, `zoomDiameter n₁ s_c (i + 1) → 0` as `i → ∞`. -/
public theorem zoomDiameter_tendsto_zero (n₁ : ℝ) {s_c : ℕ} (hs : 3 ≤ s_c) :
    Tendsto (fun i : ℕ ↦ zoomDiameter n₁ s_c (i + 1)) atTop (𝓝 0) := by
  have hlt1 : (2 : ℝ) / (s_c : ℝ) < 1 := by
    have hs3 : (3 : ℝ) ≤ (s_c : ℝ) := by exact_mod_cast hs
    rw [div_lt_one (by linarith)]
    linarith
  have hnonneg : 0 ≤ (2 : ℝ) / (s_c : ℝ) := by positivity
  have hpow : Tendsto (fun i : ℕ ↦ ((2 : ℝ) / (s_c : ℝ)) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1
  have hmul : Tendsto (fun i : ℕ ↦ 2 * n₁ * Real.sqrt 2 * ((2 : ℝ) / (s_c : ℝ)) ^ i)
      atTop (𝓝 0) := by
    simpa using hpow.const_mul (2 * n₁ * Real.sqrt 2)
  refine hmul.congr fun i ↦ ?_
  exact (zoomDiameter_eq_geometric n₁ s_c (i + 1) (Nat.succ_pos i)).symm

/-- Non-convergence sharpness (Figure 8, `main.tex:347`: "If `[√r] ≤ 2`, iterations of the
algorithm will not converge"): when `1 ≤ s_c ≤ 2` and `0 < n₁`, `zoomDiameter` never drops below
the initial diagonal `2 * n₁ * √2`. -/
public theorem zoomDiameter_ge_initial_of_le_two {n₁ : ℝ} (hn : 0 < n₁)
    {s_c : ℕ} (hs1 : 1 ≤ s_c) (hs2 : s_c ≤ 2) (i : ℕ) (hi : 1 ≤ i) :
    2 * n₁ * Real.sqrt 2 ≤ zoomDiameter n₁ s_c i := by
  rw [zoomDiameter_eq_geometric n₁ s_c i hi]
  have hspos : (0 : ℝ) < (s_c : ℝ) := by exact_mod_cast hs1
  have hsle : (s_c : ℝ) ≤ 2 := by exact_mod_cast hs2
  have hge1 : 1 ≤ (2 : ℝ) / (s_c : ℝ) := (one_le_div hspos).mpr hsle
  have hpow : 1 ≤ ((2 : ℝ) / (s_c : ℝ)) ^ (i - 1) := one_le_pow₀ hge1
  have hcoef : 0 ≤ 2 * n₁ * Real.sqrt 2 := by positivity
  nlinarith

/-! ### Lemmas 5.4 / B.2 and 6.1 / C.1: Exact Iteration Count Formula -/

/-- The exact iteration-count formula from Lemma 5.4 / B.2 (`main.tex:318`, `614`) and
Lemma 6.1 / C.1 (`main.tex:336`, `638`):
`⌈(3 log 2 - 2 log ε_c) / (2 log s_c - 2 log 2)⌉ + 1`. -/
public noncomputable def iterationCount (s_c : ℕ) (εc : ℝ) : ℤ :=
  ⌈(3 * Real.log 2 - 2 * Real.log εc) / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2)⌉ + 1

/-- Natural-number version of `iterationCount`. -/
public noncomputable def iterationCountNat (s_c : ℕ) (εc : ℝ) : ℕ :=
  (iterationCount s_c εc).toNat

/-- Helper: exact logarithm identity `log(2 * √2) = (3 / 2) * log 2`. -/
private theorem log_two_mul_sqrt_two : Real.log (2 * Real.sqrt 2) = (3 / 2) * Real.log 2 := by
  rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
    Real.log_sqrt (by norm_num)]
  ring

/-- Core exact characterization of the iteration count formula:
for any `n₁ > 0`, `ε > 0`, `s_c ≥ 3`, and integer iteration count `m ≥ 1`,
`zoomDiameter n₁ s_c m ≤ ε ↔ iterationCount s_c (ε / n₁) ≤ m`. -/
public theorem zoomDiameter_le_iff_iterationCount_le {n₁ ε : ℝ} (hn : 0 < n₁) (hε : 0 < ε)
    {s_c : ℕ} (hs : 3 ≤ s_c) {m : ℕ} (hm : 1 ≤ m) :
    zoomDiameter n₁ s_c m ≤ ε ↔ iterationCount s_c (ε / n₁) ≤ (m : ℤ) := by
  have hs_real : (2 : ℝ) < (s_c : ℝ) := by
    have : (3 : ℝ) ≤ (s_c : ℝ) := by exact_mod_cast hs
    linarith
  have hs_pos : (0 : ℝ) < (s_c : ℝ) := by linarith
  have hlog_den_pos : 0 < 2 * Real.log (s_c : ℝ) - 2 * Real.log 2 := by
    have hlt : Real.log 2 < Real.log (s_c : ℝ) := Real.log_lt_log (by norm_num) hs_real
    linarith
  have hεc_pos : 0 < ε / n₁ := div_pos hε hn
  rw [zoomDiameter_eq_geometric n₁ s_c m hm]
  have hdiv_iff :
      2 * n₁ * Real.sqrt 2 * ((2 : ℝ) / (s_c : ℝ)) ^ (m - 1) ≤ ε ↔
        2 * Real.sqrt 2 * ((2 : ℝ) / (s_c : ℝ)) ^ (m - 1) ≤ ε / n₁ := by
    rw [le_div_iff₀ hn]
    constructor <;> intro h <;> linarith
  rw [hdiv_iff]
  have hlhs_pos : 0 < 2 * Real.sqrt 2 * ((2 : ℝ) / (s_c : ℝ)) ^ (m - 1) := by positivity
  rw [← Real.log_le_log_iff hlhs_pos hεc_pos]
  rw [Real.log_mul (by positivity) (ne_of_gt (pow_pos (div_pos (by norm_num) hs_pos) _)),
    Real.log_pow, Real.log_div (by norm_num) (ne_of_gt hs_pos), log_two_mul_sqrt_two]
  have halg :
      (3 / 2) * Real.log 2 + ((m - 1 : ℕ) : ℝ) * (Real.log 2 - Real.log (s_c : ℝ)) ≤
        Real.log (ε / n₁) ↔
      (3 * Real.log 2 - 2 * Real.log (ε / n₁)) / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) ≤
        ((m - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlog_den_pos]
    constructor <;> intro h <;> linarith
  rw [halg]
  have hcast_sub : (((m - 1 : ℕ) : ℤ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by norm_cast
  rw [← hcast_sub, ← Int.ceil_le]
  have hm_int : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
  rw [hm_int, iterationCount]
  omega

/-- For every target accuracy `ε ∈ (0, 2 n₁ √2]` and `s_c ≥ 3`,
`iterationCount s_c (ε / n₁) ≥ 1`. -/
public theorem one_le_iterationCount {n₁ ε : ℝ} (hn : 0 < n₁) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * n₁ * Real.sqrt 2) {s_c : ℕ} (hs : 3 ≤ s_c) :
    1 ≤ iterationCount s_c (ε / n₁) := by
  have hs_real : (2 : ℝ) < (s_c : ℝ) := by
    have : (3 : ℝ) ≤ (s_c : ℝ) := by exact_mod_cast hs
    linarith
  have hlog_den_pos : 0 < 2 * Real.log (s_c : ℝ) - 2 * Real.log 2 := by
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hs_real]
  have hεc_le : ε / n₁ ≤ 2 * Real.sqrt 2 := by
    rw [div_le_iff₀ hn]; linarith
  have hlog_le : Real.log (ε / n₁) ≤ Real.log (2 * Real.sqrt 2) :=
    Real.log_le_log (div_pos hε hn) hεc_le
  rw [log_two_mul_sqrt_two] at hlog_le
  have hnum_nonneg : 0 ≤ 3 * Real.log 2 - 2 * Real.log (ε / n₁) := by linarith
  have hfrac_nonneg :
      0 ≤ (3 * Real.log 2 - 2 * Real.log (ε / n₁)) / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) :=
    div_nonneg hnum_nonneg hlog_den_pos.le
  have hceil_nonneg :
      0 ≤ ⌈(3 * Real.log 2 - 2 * Real.log (ε / n₁)) /
        (2 * Real.log (s_c : ℝ) - 2 * Real.log 2)⌉ :=
    Int.ceil_nonneg hfrac_nonneg
  dsimp only [iterationCount]
  omega

public theorem iterationCountNat_cast_eq {n₁ ε : ℝ} (hn : 0 < n₁) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * n₁ * Real.sqrt 2) {s_c : ℕ} (hs : 3 ≤ s_c) :
    (iterationCountNat s_c (ε / n₁) : ℤ) = iterationCount s_c (ε / n₁) := by
  have h1 := one_le_iterationCount hn hε hε_le hs
  exact Int.toNat_of_nonneg (by omega)

/-- Lemma 5.4 / Lemma B.2 (`main.tex:316-320`, `612-632`): for the Star Topology Weighted Regions
algorithm with rectangle dimensions `l, m`, initial grid spacing `n₁ > 0`, subdivision factor
`s_c = weightedSubdivFactor l m n₁ ≥ 3`, and target accuracy `ε ∈ (0, 2 n₁ √2]`,
`m₀ = iterationCountNat s_c (ε / n₁)` is the exact minimal number of iterations (`≥ 1`) achieving
square diagonal `zoomDiameter n₁ s_c m₀ ≤ ε`. -/
public theorem weightedRegions_iterationCount_exact {l m n₁ ε : ℝ} (hn : 0 < n₁) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * n₁ * Real.sqrt 2) (hs : 3 ≤ weightedSubdivFactor l m n₁) :
    let s_c := weightedSubdivFactor l m n₁
    let m₀ := iterationCountNat s_c (ε / n₁)
    1 ≤ m₀ ∧
    zoomDiameter n₁ s_c m₀ ≤ ε ∧
    ∀ k : ℕ, 1 ≤ k → k < m₀ → ε < zoomDiameter n₁ s_c k := by
  dsimp only
  set s_c := weightedSubdivFactor l m n₁
  set m₀ := iterationCountNat s_c (ε / n₁)
  have h1 := one_le_iterationCount hn hε hε_le hs
  have hcast : (m₀ : ℤ) = iterationCount s_c (ε / n₁) :=
    iterationCountNat_cast_eq hn hε hε_le hs
  have hm₀_pos : 1 ≤ m₀ := by omega
  refine ⟨hm₀_pos, ?_, ?_⟩
  · exact (zoomDiameter_le_iff_iterationCount_le hn hε hs hm₀_pos).mpr (by omega)
  · intro k hk hlt
    by_contra hle
    push Not at hle
    have := (zoomDiameter_le_iff_iterationCount_le hn hε hs hk).mp hle
    omega

/-- Lemma 6.1 / Lemma C.1 (`main.tex:334-338`, `636-655`): for the Star Topology Obstacles
algorithm with `r` active initial squares, initial spacing `n > 0`, subdivision factor
`s_c = obstaclesSubdivFactor r ≥ 3`, and target accuracy `ε ∈ (0, 2 n √2]`,
`m₀ = iterationCountNat s_c (ε / n)` is the exact minimal number of iterations (`≥ 1`) achieving
square diagonal `zoomDiameter n s_c m₀ ≤ ε`. -/
public theorem obstacles_iterationCount_exact {r : ℕ} {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * n * Real.sqrt 2) (hs : 3 ≤ obstaclesSubdivFactor r) :
    let s_c := obstaclesSubdivFactor r
    let m₀ := iterationCountNat s_c (ε / n)
    1 ≤ m₀ ∧
    zoomDiameter n s_c m₀ ≤ ε ∧
    ∀ k : ℕ, 1 ≤ k → k < m₀ → ε < zoomDiameter n s_c k := by
  dsimp only
  set s_c := obstaclesSubdivFactor r
  set m₀ := iterationCountNat s_c (ε / n)
  have h1 := one_le_iterationCount hn hε hε_le hs
  have hcast : (m₀ : ℤ) = iterationCount s_c (ε / n) :=
    iterationCountNat_cast_eq hn hε hε_le hs
  have hm₀_pos : 1 ≤ m₀ := by omega
  refine ⟨hm₀_pos, ?_, ?_⟩
  · exact (zoomDiameter_le_iff_iterationCount_le hn hε hs hm₀_pos).mpr (by omega)
  · intro k hk hlt
    by_contra hle
    push Not at hle
    have := (zoomDiameter_le_iff_iterationCount_le hn hε hs hk).mp hle
    omega

/-- Remark 6.2 (`main.tex:351-354`): when `s_c = 4`, `2 log 4 - 2 log 2 = 2 log 2`, so
`iterationCount 4 εc = ⌈(3 log 2 - 2 log εc) / (2 log 2)⌉ + 1`. -/
public theorem obstacles_iterationCount_four (εc : ℝ) :
    iterationCount 4 εc = ⌈(3 * Real.log 2 - 2 * Real.log εc) / (2 * Real.log 2)⌉ + 1 := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  dsimp only [iterationCount]
  norm_num only [Nat.cast_ofNat]
  rw [hlog4]
  congr 2
  ring

/-- Remark 6.2 arithmetic bound: `obstaclesSubdivFactor r = 4` (i.e. `[√r] = 4`) implies
`13 ≤ r ≤ 20`. -/
public theorem r_bounds_of_obstaclesSubdivFactor_eq_four {r : ℕ}
    (hr : obstaclesSubdivFactor r = 4) : 13 ≤ r ∧ r ≤ 20 := by
  have habs : |Real.sqrt (r : ℝ) - (round (Real.sqrt (r : ℝ)) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round (Real.sqrt (r : ℝ))
  have hnonneg_r : (0 : ℤ) ≤ round (Real.sqrt (r : ℝ)) := by
    have h1 := (abs_le.mp habs).2
    have h2 : (-1 : ℝ) < (round (Real.sqrt (r : ℝ)) : ℝ) := by
      linarith [Real.sqrt_nonneg (r : ℝ)]
    have h3 : (-1 : ℤ) < round (Real.sqrt (r : ℝ)) := by exact_mod_cast h2
    omega
  have hround : round (Real.sqrt (r : ℝ)) = 4 := by
    dsimp only [obstaclesSubdivFactor, nearestInt] at hr
    omega
  rw [hround] at habs
  have hbounds := abs_le.mp habs
  have hlo : (7 / 2 : ℝ) ≤ Real.sqrt (r : ℝ) := by norm_num at hbounds; linarith
  have hhi : Real.sqrt (r : ℝ) ≤ 9 / 2 := by norm_num at hbounds; linarith
  have hsq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
  have hge : (49 / 4 : ℝ) ≤ (r : ℝ) := by nlinarith
  have hle : (r : ℝ) ≤ 81 / 4 := by nlinarith
  constructor
  · by_contra hlt
    have hle12 : (r : ℝ) ≤ 12 := by exact_mod_cast (show r ≤ 12 by omega)
    linarith
  · by_contra hgt
    have hge21 : (21 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 21 ≤ r by omega)
    linarith

/-! ### Section 6 Wavefront and Section 7 Iterative Zoom Algorithms (Algorithms 1 & 2) -/

/-- Continuous Dijkstra wavefront at distance/time `t` from source `h` inside hull `C` avoiding
obstacles `O` (`main.tex:328`): `W(d, t) = {x ∈ C | d(h, x) = t}`. -/
public def obstacleWavefront (O C : Set Plane) (h : Plane) (t : ℝ≥0∞) : Set Plane :=
  {x ∈ C | obstacleDist O h x = t}

/-- One refinement step of the iterative shrinking-square zoom shared by Algorithm 1 and
Algorithm 2 (`main.tex:365-426`): given current square `s`, subdivision factor `s_c`, and a
selector returning the minimizing sub-square center `c'`, construct the next square of half-side
`(2 / s_c) * s.halfSide` (side length `(2 / s_c) * s.sideLength`). -/
public noncomputable def zoomSquareStep (s_c : ℕ) (hs : 0 < s_c)
    (pickCenter : AxisSquare → Plane) (s : AxisSquare) : AxisSquare where
  center := pickCenter s
  halfSide := (2 / (s_c : ℝ)) * s.halfSide
  halfSide_pos := by
    have hspos : (0 : ℝ) < (s_c : ℝ) := by exact_mod_cast hs
    exact mul_pos (div_pos (by norm_num) hspos) s.halfSide_pos

/-- Run the Star Topology Weighted Regions square-zoom loop (Algorithm 1, `main.tex:365-391`)
for `m₀ = iterationCountNat (weightedSubdivFactor l m n₁) (ε / n₁)` iterations starting from the
initial square `s₁` of side length `2 * n₁`. -/
public noncomputable def starTopologyWeightedRegionsRun (l m n₁ ε : ℝ) (hn : 0 < n₁)
    (hs : 3 ≤ weightedSubdivFactor l m n₁) (c₁ : Plane)
    (pickCenter : AxisSquare → Plane) : AxisSquare :=
  let s_c := weightedSubdivFactor l m n₁
  let s₁ : AxisSquare := ⟨c₁, n₁, hn⟩
  let steps := iterationCountNat s_c (ε / n₁) - 1
  (zoomSquareStep s_c (by omega) pickCenter)^[steps] s₁

/-- Run the Star Topology Obstacles square-zoom loop (Algorithm 2, `main.tex:404-426`)
for `m₀ = iterationCountNat (obstaclesSubdivFactor r) (ε / n)` iterations starting from the
initial square `s₁` of side length `2 * n`. -/
public noncomputable def starTopologyObstaclesRun (r : ℕ) (n ε : ℝ) (hn : 0 < n)
    (hs : 3 ≤ obstaclesSubdivFactor r) (c₁ : Plane)
    (pickCenter : AxisSquare → Plane) : AxisSquare :=
  let s_c := obstaclesSubdivFactor r
  let s₁ : AxisSquare := ⟨c₁, n, hn⟩
  let steps := iterationCountNat s_c (ε / n) - 1
  (zoomSquareStep s_c (by omega) pickCenter)^[steps] s₁

private theorem zoomSquareStep_iterate_sideLength (s_c : ℕ) (hs : 0 < s_c)
    (pickCenter : AxisSquare → Plane) (s₁ : AxisSquare) (k : ℕ) :
    ((zoomSquareStep s_c hs pickCenter)^[k] s₁).sideLength =
      zoomSideLength s₁.halfSide s_c (k + 1) := by
  induction k with
  | zero =>
    simp [AxisSquare.sideLength_eq, zoomSideLength_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', AxisSquare.sideLength_eq]
    dsimp only [zoomSquareStep]
    rw [zoomSideLength_succ hs (Nat.succ_pos k), ← ih, AxisSquare.sideLength_eq]
    ring

/-- Correctness of the termination bound for Algorithm 1 (`main.tex:365-391`): any two points in
the final square produced by `starTopologyWeightedRegionsRun` lie within distance `ε`. -/
public theorem starTopologyWeightedRegionsRun_dist_le {l m n₁ ε : ℝ} (hn : 0 < n₁) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * n₁ * Real.sqrt 2) (hs : 3 ≤ weightedSubdivFactor l m n₁)
    (c₁ : Plane) (pickCenter : AxisSquare → Plane) {p q : Plane}
    (hp : p ∈ (starTopologyWeightedRegionsRun l m n₁ ε hn hs c₁ pickCenter).closedSquare)
    (hq : q ∈ (starTopologyWeightedRegionsRun l m n₁ ε hn hs c₁ pickCenter).closedSquare) :
    dist p q ≤ ε := by
  have hex := weightedRegions_iterationCount_exact (l := l) (m := m) hn hε hε_le hs
  dsimp only at hex
  have hdiag := (starTopologyWeightedRegionsRun l m n₁ ε hn hs c₁ pickCenter).dist_le_diag hp hq
  dsimp only [starTopologyWeightedRegionsRun] at hdiag
  rw [zoomSquareStep_iterate_sideLength] at hdiag
  have hidx : iterationCountNat (weightedSubdivFactor l m n₁) (ε / n₁) - 1 + 1 =
      iterationCountNat (weightedSubdivFactor l m n₁) (ε / n₁) := by
    omega
  rw [hidx] at hdiag
  exact hdiag.trans hex.2.1

/-- Correctness of the termination bound for Algorithm 2 (`main.tex:404-426`): any two points in
the final square produced by `starTopologyObstaclesRun` lie within distance `ε`. -/
public theorem starTopologyObstaclesRun_dist_le {r : ℕ} {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hε_le : ε ≤ 2 * n * Real.sqrt 2) (hs : 3 ≤ obstaclesSubdivFactor r)
    (c₁ : Plane) (pickCenter : AxisSquare → Plane) {p q : Plane}
    (hp : p ∈ (starTopologyObstaclesRun r n ε hn hs c₁ pickCenter).closedSquare)
    (hq : q ∈ (starTopologyObstaclesRun r n ε hn hs c₁ pickCenter).closedSquare) :
    dist p q ≤ ε := by
  have hex := obstacles_iterationCount_exact (r := r) hn hε hε_le hs
  dsimp only at hex
  have hdiag := (starTopologyObstaclesRun r n ε hn hs c₁ pickCenter).dist_le_diag hp hq
  dsimp only [starTopologyObstaclesRun] at hdiag
  rw [zoomSquareStep_iterate_sideLength] at hdiag
  have hidx : iterationCountNat (obstaclesSubdivFactor r) (ε / n) - 1 + 1 =
      iterationCountNat (obstaclesSubdivFactor r) (ε / n) := by
    omega
  rw [hidx] at hdiag
  exact hdiag.trans hex.2.1

/-! ### Lemma 6.3 / Lemma C.2: Asymptotic `O(n log n log(1 / ε_c))` Complexity -/

/-- Total number of Continuous Dijkstra Paradigm source evaluations in Algorithm 2: `r` initial
grid centers plus `s_c²` centers in each of the remaining `iterationCountNat s_c εc - 1`
iterations (`main.tex:664-666`). -/
public noncomputable def obstaclesTotalQueries (r s_c : ℕ) (εc : ℝ) : ℕ :=
  r + (iterationCountNat s_c εc - 1) * s_c ^ 2

/-- Total runtime of Algorithm 2 as a function of obstacle vertex count `n` and relative accuracy
`εc = ε / n_grid`, given a per-source Continuous Dijkstra subroutine runtime `cdpCost n`
(`main.tex:356-358`, `659-667`). -/
public noncomputable def obstaclesTotalRuntime (r s_c : ℕ) (cdpCost : ℕ → ℝ) (n : ℕ)
    (εc : ℝ) : ℝ :=
  (obstaclesTotalQueries r s_c εc : ℝ) * cdpCost n

/-- Explicit non-asymptotic linear bound on `iterationCountNat s_c εc` in terms of `log(1 / εc)`
for all `0 < εc ≤ 1 / 2` and `s_c ≥ 3`. -/
public theorem iterationCountNat_le_mul_log_inv {s_c : ℕ} (hs : 3 ≤ s_c) {εc : ℝ}
    (hε0 : 0 < εc) (hεhalf : εc ≤ 1 / 2) :
    (iterationCountNat s_c εc : ℝ) ≤
      (2 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) +
        (3 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) + 2 / Real.log 2)) *
        Real.log (1 / εc) := by
  have hs_real : (2 : ℝ) < (s_c : ℝ) := by
    have : (3 : ℝ) ≤ (s_c : ℝ) := by exact_mod_cast hs
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < 2 * Real.log (s_c : ℝ) - 2 * Real.log 2 := by
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hs_real]
  have hlog_inv : Real.log (1 / εc) = -Real.log εc := by
    rw [one_div, Real.log_inv]
  have hlog_inv_ge : Real.log 2 ≤ Real.log (1 / εc) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]
    linarith
  have h1 : 1 ≤ iterationCount s_c εc := by
    have hεle : εc ≤ 2 * 1 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    simpa using one_le_iterationCount zero_lt_one hε0 hεle hs
  have hcast : ((iterationCountNat s_c εc : ℕ) : ℝ) = (iterationCount s_c εc : ℝ) := by
    have hZ : (iterationCountNat s_c εc : ℤ) = iterationCount s_c εc :=
      Int.toNat_of_nonneg (by omega)
    exact_mod_cast hZ
  rw [hcast, iterationCount]
  push_cast
  have hceil_lt :
      ((⌈(3 * Real.log 2 - 2 * Real.log εc) / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2)⌉ : ℤ) : ℝ)
        < (3 * Real.log 2 - 2 * Real.log εc) / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) + 1 :=
    Int.ceil_lt_add_one _
  have hsplit :
      (3 * Real.log 2 - 2 * Real.log εc) / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) =
        (2 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2)) * Real.log (1 / εc) +
        (3 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2)) * Real.log 2 := by
    rw [hlog_inv]
    ring
  have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / εc) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith
  have h3_le : (3 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2)) * Real.log 2 ≤
      (3 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2)) * Real.log (1 / εc) :=
    mul_le_mul_of_nonneg_left hlog_inv_ge (by positivity)
  linarith

/-- Iteration count is `O(log(1 / ε_c))` as `ε_c → 0⁺` for any subdivision factor `s_c ≥ 3`. -/
public theorem iterationCount_isBigO {s_c : ℕ} (hs : 3 ≤ s_c) :
    (fun εc : ℝ ↦ (iterationCountNat s_c εc : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun εc : ℝ ↦ Real.log (1 / εc)) := by
  let C : ℝ := 2 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) +
    (3 / (2 * Real.log (s_c : ℝ) - 2 * Real.log 2) + 2 / Real.log 2)
  refine IsBigO.of_bound C ?_
  have hmem : Set.Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hmem] with εc ⟨hε0, hεhalf⟩
  have hlog_pos : 0 < Real.log (1 / εc) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hε0]
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_pos.le]
  exact iterationCountNat_le_mul_log_inv hs hε0 hεhalf

/-- Total Continuous Dijkstra queries in Algorithm 2 are `O(log(1 / ε_c))` as `ε_c → 0⁺`. -/
public theorem obstaclesTotalQueries_isBigO (r : ℕ) {s_c : ℕ} (hs : 3 ≤ s_c) :
    (fun εc : ℝ ↦ (obstaclesTotalQueries r s_c εc : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun εc : ℝ ↦ Real.log (1 / εc)) := by
  have hI := iterationCount_isBigO hs
  obtain ⟨C, hC⟩ := hI.bound
  let C' : ℝ := (r : ℝ) / Real.log 2 + (s_c : ℝ) ^ 2 * max C 0
  refine IsBigO.of_bound C' ?_
  have hmem : Set.Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hC, hmem] with εc hCε ⟨hε0, hεhalf⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / εc) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hlog_pos : 0 < Real.log (1 / εc) := lt_of_lt_of_le hlog2_pos hlog_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_pos.le] at hCε ⊢
  have hq_le : (obstaclesTotalQueries r s_c εc : ℝ) ≤
      (r : ℝ) + (s_c : ℝ) ^ 2 * (iterationCountNat s_c εc : ℝ) := by
    dsimp only [obstaclesTotalQueries]
    have hsub : (iterationCountNat s_c εc - 1 : ℕ) ≤ iterationCountNat s_c εc := Nat.sub_le _ _
    have hsubR : ((iterationCountNat s_c εc - 1 : ℕ) : ℝ) ≤ (iterationCountNat s_c εc : ℝ) := by
      exact_mod_cast hsub
    push_cast
    nlinarith [sq_nonneg (s_c : ℝ)]
  have hr_le : (r : ℝ) ≤ ((r : ℝ) / Real.log 2) * Real.log (1 / εc) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg r)
  have hCε' : (iterationCountNat s_c εc : ℝ) ≤ max C 0 * Real.log (1 / εc) :=
    hCε.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_pos.le)
  have hmul_le : (s_c : ℝ) ^ 2 * (iterationCountNat s_c εc : ℝ) ≤
      (s_c : ℝ) ^ 2 * max C 0 * Real.log (1 / εc) := by
    have := mul_le_mul_of_nonneg_left hCε' (sq_nonneg (s_c : ℝ))
    linarith
  dsimp only [C']
  linarith

/-- Lemma 6.3 / Lemma C.2 (`main.tex:356-358`, `659-667`): for any fixed initial square count `r`,
subdivision factor `s_c ≥ 3` (including Remark 6.2's choice `s_c = 4`), and Continuous Dijkstra
subroutine cost `cdpCost = O(n log n)`, the Star Topology Obstacles algorithm runs in
`O(n log n log(1 / ε_c))` time along `(atTop ×ˢ 𝓝[>] 0)`. -/
public theorem obstacles_runtime_isBigO (r : ℕ) {s_c : ℕ} (hs : 3 ≤ s_c)
    {cdpCost : ℕ → ℝ} (hcdp : cdpCost =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))) :
    (fun p : ℕ × ℝ ↦ obstaclesTotalRuntime r s_c cdpCost p.1 p.2)
      =O[atTop ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℕ × ℝ ↦ (p.1 : ℝ) * Real.log (p.1 : ℝ) * Real.log (1 / p.2)) := by
  have h1 : (fun p : ℕ × ℝ ↦ cdpCost p.1)
      =O[atTop ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℕ × ℝ ↦ (p.1 : ℝ) * Real.log (p.1 : ℝ)) :=
    hcdp.comp_tendsto tendsto_fst
  have h2 : (fun p : ℕ × ℝ ↦ (obstaclesTotalQueries r s_c p.2 : ℝ))
      =O[atTop ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℕ × ℝ ↦ Real.log (1 / p.2)) :=
    (obstaclesTotalQueries_isBigO r hs).comp_tendsto tendsto_snd
  have hprod := h2.mul h1
  refine hprod.congr (fun _ ↦ rfl) fun p ↦ ?_
  ring

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate intended-domain joint witness inhabiting the main geometric, Weiszfeld
(using the exact Figure 7 weights `(1, 0, 1, 2, 4, 2, 1, 2)` from `main.tex:307`), and
iteration/complexity hypotheses simultaneously. -/
public theorem starTopology_intendedDomain_witness :
    ∃ (p : Fin 3 → Plane) (s : AxisSquare) (w : Fin 8 → ℝ) (q₀ : Plane) (r : ℕ),
      (∃ q ∈ convexHull ℝ (Set.range p),
        IsMinOn (fun x ↦ ∑ i : Fin 3, dist x (p i)) Set.univ q) ∧
      (∀ i, 0 ≤ w i) ∧
      NotSupportedOnSingleEdge s w ∧
      q₀ ∈ s.openInterior ∧
      (∃ q ∈ s.closedSquare,
        IsGeometricMedian s.boundaryNodes w q ∧
        Tendsto (weiszfeldSeq s.boundaryNodes w q₀) atTop (𝓝 q)) ∧
      obstaclesSubdivFactor r = 4 ∧
      iterationCount 4 (1 / 4) = 5 := by
  let p : Fin 3 → Plane := ![planePt 0 0, planePt 6 0, planePt 3 6]
  let s : AxisSquare := ⟨0, 1, zero_lt_one⟩
  let w : Fin 8 → ℝ := ![1, 0, 1, 2, 4, 2, 1, 2]
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hedge : NotSupportedOnSingleEdge s w := by
    rw [notSupportedOnSingleEdge_iff]
    refine ⟨⟨0, by norm_num [w], ?_⟩, ⟨2, by norm_num [w], ?_⟩,
      ⟨4, by norm_num [w], ?_⟩, ⟨0, by norm_num [w], ?_⟩⟩
    · rw [s.boundaryNodes_zero_coord, AxisSquare.boundaryOffsetInt_zero_eq]; simp [s]
    · rw [s.boundaryNodes_zero_coord, AxisSquare.boundaryOffsetInt_two_eq]; simp [s]
    · rw [s.boundaryNodes_one_coord, AxisSquare.boundaryOffsetInt_four_eq]; simp [s]
    · rw [s.boundaryNodes_one_coord, AxisSquare.boundaryOffsetInt_zero_eq]; simp [s]
  have hsub16 : obstaclesSubdivFactor 16 = 4 := by
    dsimp only [obstaclesSubdivFactor, nearestInt]
    have hsq : Real.sqrt (16 : ℝ) = 4 := by
      have : (16 : ℝ) = 4 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    norm_num [hsq]
  have hiter : iterationCount 4 (1 / 4) = 5 := by
    rw [obstacles_iterationCount_four]
    have hlog_inv : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      have : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]
      norm_num
    rw [hlog_inv]
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hfrac : (3 * Real.log 2 - 2 * -(2 * Real.log 2)) / (2 * Real.log 2) = 7 / 2 := by
      field_simp [hlog2_ne]; ring
    rw [hfrac]
    norm_num
  exact ⟨p, s, w, 0, 16,
    exists_euclidean_starSum_min_in_convexHull (by norm_num) p,
    hw, hedge, s.center_mem_openInterior,
    weiszfeld_square_tendsto_geometricMedian s hw hedge s.center_mem_openInterior,
    hsub16, hiter⟩

end Papers.arxiv_2109_06944

end

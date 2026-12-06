module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Pulkit Grover,
"A Minimal Intervention Definition of Reverse Engineering a Neural Circuit",
arXiv:2110.00889 (v1), https://arxiv.org/abs/2110.00889. Original paper copyright (c) 2021
Keerthana Gurushankar, Pulkit Grover, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2110_00889.Defs
public import Papers.arxiv_2110_00889.Summarization
public import Mathlib.Data.Fintype.Prod

/-!
# Line Communication Network on an $N \times N$ Grid

This file formalizes the $N \times N$ grid line-communication network and its minimal-intervention
reverse-engineering summarization machine under standard Lean axioms. In the unmodified network,
messages injected at the origin `(0, 0)` at time `t = 0` propagate step-by-step along the main
diagonal `(0, 0) → (1, 1) → ⋯ → (N - 1, N - 1)` while all off-diagonal nodes remain silent (`0`).
For each destination node `u = (i, j)`, routing the message from the diagonal node
`(min i j, min i j)` to `u` along an axis-aligned grid path uses `|i - j|` graph-local
interventions, and graph locality forces every intervention plan delivering the message to `u` to
intervene on at least one node at each positive diagonal distance `1, ..., |i - j|`.

## Main declarations

* `Papers.arxiv_2110_00889.GridNode`, `Papers.arxiv_2110_00889.gridOrigin`,
  `Papers.arxiv_2110_00889.gridDiagDist`: Grid coordinates `(i, j)` in `Fin N × Fin N`, the
  origin `(0, 0)`, and the axis-aligned distance `|i - j|` to the main diagonal.
* `Papers.arxiv_2110_00889.lineGridPathNode`, `Papers.arxiv_2110_00889.lineGridPathIndices`,
  `Papers.arxiv_2110_00889.lineGridPathSites`,
  `Papers.arxiv_2110_00889.card_lineGridPathSites`: The `|i - j|` off-diagonal `(node, time)`
  intervention sites routing from `(min i j, min i j)` to `u = (i, j)`.
* `Papers.arxiv_2110_00889.lineGridAdj`, `Papers.arxiv_2110_00889.lineGridGraph`,
  `Papers.arxiv_2110_00889.lineGridCircuit`, `Papers.arxiv_2110_00889.lineGridInput`: The
  bidirectional grid plus forward-diagonal digraph, the $N \times N$ computational circuit, and the
  external input stream injecting `m` exclusively at `(0, 0)` at `t = 0`.
* `Papers.arxiv_2110_00889.lineGridInterventionPlan`,
  `Papers.arxiv_2110_00889.lineGridCircuit_stateAtIntervened_dest`,
  `Papers.arxiv_2110_00889.lineGridCircuit_firstNonzero_at_dest`: Graph-local routing plan of
  cardinality `|i - j|` delivering every message `m` to `u` at time `max i j + 1` (with `0` at all
  earlier steps).
* `Papers.arxiv_2110_00889.lineGridIO`, `Papers.arxiv_2110_00889.lineGridTargetFamily`,
  `Papers.arxiv_2110_00889.stateAtIntervened_eq_zero_input_of_dist_ge`,
  `Papers.arxiv_2110_00889.gridDiagDist_le_card_of_mem_lineGridTargetFamily`: Genuine
  intervened state-trajectory I/O map, destination target family $\mathcal{H} = \{\mathcal{F}_u\}$,
  and the graph-locality lower bound `gridDiagDist u ≤ Z.card`.
* `Papers.arxiv_2110_00889.isMinimalInterventionFor_lineGridInterventionPlan`,
  `Papers.arxiv_2110_00889.lineGridLookupCode`, `Papers.arxiv_2110_00889.lineGridStep`,
  `Papers.arxiv_2110_00889.computable_lineGridStep`,
  `Papers.arxiv_2110_00889.lineGridEncodedPlan`,
  `Papers.arxiv_2110_00889.lineGridSummarization`,
  `Papers.arxiv_2110_00889.lineGridBitBound`,
  `Papers.arxiv_2110_00889.bitLength_lineGridSummarization_le`,
  `Papers.arxiv_2110_00889.isReverseEngineered_lineGrid`,
  `Papers.arxiv_2110_00889.lineGrid4_offDiag_minimal_check`: Minimal-intervention optimality,
  universal `Nat.Partrec.Code`-backed $O(\log N)$-bit zero-query summarization machine, and a
  concrete $4 \times 4$ off-diagonal verification at `(3, 0)`.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 5, Figure 1a (lines 481–489) and
    Example 1 (lines 492–495): `GridNode`, `gridOrigin`, `gridDiagDist`, `lineGridPathSites`,
    `lineGridGraph`, `lineGridCircuit`, `lineGridInput`, `lineGridInterventionPlan`, `lineGridIO`,
    `lineGridTargetFamily`, `gridDiagDist_le_card_of_mem_lineGridTargetFamily`,
    `isMinimalInterventionFor_lineGridInterventionPlan`, `lineGridLookupCode`, `lineGridStep`,
    `lineGridEncodedPlan`, `lineGridSummarization`, `lineGridBitBound`,
    `bitLength_lineGridSummarization_le`, `isReverseEngineered_lineGrid`.

## Formalization notes

* Section 5, Example 1 (`ITCS_Submission.tex:495`): describes returning "a set of $|i - j|$ nodes"
  while explicitly listing $\{(i, j), (i - 1, j), \dots, (j, j)\}$ ($|i - j| + 1$ nodes including
  the unmodified diagonal node $(j, j)$). `lineGridPathSites` uses the exact $|i - j|$ off-diagonal
  sites matching the stated cardinality and lower bound
  (see `Papers/arxiv_2110_00889/README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2110_00889

/-- Coordinates `(i, j)` of a node in an $N \times N$ grid communication network. -/
abbrev GridNode (N : ℕ) := Fin N × Fin N

/-- The origin node `(0, 0)` of a nonempty $N \times N$ grid, where external communication messages
enter the network. -/
def gridOrigin (N : ℕ) [NeZero N] : GridNode N :=
  (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)

theorem gridOrigin_def (N : ℕ) [NeZero N] :
    gridOrigin N =
      (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) := by rfl

@[simp, grind =]
theorem gridOrigin_fst_val (N : ℕ) [NeZero N] : (gridOrigin N).1.1 = 0 := by rfl

@[simp, grind =]
theorem gridOrigin_snd_val (N : ℕ) [NeZero N] : (gridOrigin N).2.1 = 0 := by rfl

/-- A grid node `v` equals `gridOrigin N` if and only if both coordinates have value `0`. -/
theorem eq_gridOrigin_iff {N : ℕ} [NeZero N] (v : GridNode N) :
    v = gridOrigin N ↔ v.1.1 = 0 ∧ v.2.1 = 0 := by
  rw [gridOrigin, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]

/-- Axis-aligned distance $|i - j|$ from grid node `u = (i, j)` to the main communication diagonal
`{(d, d) | 0 ≤ d < N}`. -/
def gridDiagDist {N : ℕ} (u : GridNode N) : ℕ :=
  max u.1.1 u.2.1 - min u.1.1 u.2.1

theorem gridDiagDist_def {N : ℕ} (u : GridNode N) :
    gridDiagDist u = max u.1.1 u.2.1 - min u.1.1 u.2.1 := by rfl

/-- Every node `(i, i)` on the main diagonal has diagonal distance `0`. -/
@[simp, grind =]
theorem gridDiagDist_diag {N : ℕ} (i : Fin N) : gridDiagDist (i, i) = 0 := by
  simp [gridDiagDist]

/-- The grid origin `(0, 0)` lies on the main diagonal and has diagonal distance `0`. -/
@[simp, grind =]
theorem gridDiagDist_gridOrigin (N : ℕ) [NeZero N] : gridDiagDist (gridOrigin N) = 0 := by
  simp [gridOrigin, gridDiagDist]

/-- A grid node `u` has diagonal distance `0` if and only if it lies on the main diagonal
`u.1 = u.2`. -/
@[simp, grind =]
theorem gridDiagDist_eq_zero_iff {N : ℕ} (u : GridNode N) :
    gridDiagDist u = 0 ↔ u.1 = u.2 := by
  rw [gridDiagDist, Fin.ext_iff]
  omega

/-- A grid node `u` has positive diagonal distance if and only if it lies off the main diagonal
`u.1 ≠ u.2`. -/
theorem gridDiagDist_pos_iff {N : ℕ} (u : GridNode N) :
    0 < gridDiagDist u ↔ u.1 ≠ u.2 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, gridDiagDist_eq_zero_iff]

/-- Diagonal distance is symmetric with respect to swapping row and column coordinates. -/
theorem gridDiagDist_comm {N : ℕ} (i j : Fin N) :
    gridDiagDist (i, j) = gridDiagDist (j, i) := by
  simp only [gridDiagDist, Nat.max_comm, Nat.min_comm]

/-- Grid node at coordinate step `k` along the axis-aligned path from `(min i j, min i j)` to
`u = (i, j)`: `(k, j)` when `j ≤ i`, and `(i, k)` when `i < j`. -/
def lineGridPathNode {N : ℕ} (u : GridNode N) (k : Fin N) : GridNode N :=
  if u.2.1 ≤ u.1.1 then (k, u.2) else (u.1, k)

theorem lineGridPathNode_def {N : ℕ} (u : GridNode N) (k : Fin N) :
    lineGridPathNode u k = if u.2.1 ≤ u.1.1 then (k, u.2) else (u.1, k) := by rfl

@[simp, grind =]
theorem lineGridPathNode_of_le {N : ℕ} {u : GridNode N} (h : u.2.1 ≤ u.1.1) (k : Fin N) :
    lineGridPathNode u k = (k, u.2) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

@[simp, grind =]
theorem lineGridPathNode_of_lt {N : ℕ} {u : GridNode N} (h : u.1.1 < u.2.1) (k : Fin N) :
    lineGridPathNode u k = (u.1, k) :=
  ite_eq_right_iff.mpr fun hle ↦ absurd h (Nat.not_lt_of_ge hle)

/-- Active coordinate indices `k : Fin N` satisfying `min i j < k ≤ max i j` along the routing path
from `(min i j, min i j)` to `u = (i, j)`. -/
def lineGridPathIndices {N : ℕ} (u : GridNode N) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N ↦ min u.1.1 u.2.1 < k.1 ∧ k.1 ≤ max u.1.1 u.2.1

theorem lineGridPathIndices_def {N : ℕ} (u : GridNode N) :
    lineGridPathIndices u =
      Finset.univ.filter fun k : Fin N ↦ min u.1.1 u.2.1 < k.1 ∧ k.1 ≤ max u.1.1 u.2.1 := by
  rfl

@[grind =]
theorem mem_lineGridPathIndices_iff {N : ℕ} (u : GridNode N) (k : Fin N) :
    k ∈ lineGridPathIndices u ↔ min u.1.1 u.2.1 < k.1 ∧ k.1 ≤ max u.1.1 u.2.1 := by
  simp [lineGridPathIndices]

private lemma map_val_lineGridPathIndices {N : ℕ} (u : GridNode N) :
    (lineGridPathIndices u).map Fin.valEmbedding =
      Finset.Ioc (min u.1.1 u.2.1) (max u.1.1 u.2.1) := by
  ext n
  simp only [Finset.mem_map, mem_lineGridPathIndices_iff, Fin.valEmbedding_apply, Finset.mem_Ioc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · rintro ⟨h1, h2⟩
    exact ⟨⟨n, Nat.lt_of_le_of_lt h2 (max_lt u.1.2 u.2.2)⟩, ⟨h1, h2⟩, rfl⟩

/-- The number of active coordinate indices along the routing path to `u` equals
`gridDiagDist u`. -/
@[simp, grind =]
theorem card_lineGridPathIndices {N : ℕ} (u : GridNode N) :
    (lineGridPathIndices u).card = gridDiagDist u := by
  rw [← Finset.card_map Fin.valEmbedding, map_val_lineGridPathIndices, Nat.card_Ioc, gridDiagDist]

/-- Finite set of `|i - j|` off-diagonal `(node, time)` intervention sites connecting the diagonal
node `(min i j, min i j)` to `u = (i, j)`: at time step `k` (for `min i j < k ≤ max i j`), node
`lineGridPathNode u k` is intervened upon to forward the message one step away from the diagonal. -/
def lineGridPathSites {N : ℕ} (u : GridNode N) : Finset (GridNode N × ℕ) :=
  (lineGridPathIndices u).map
    ⟨fun k : Fin N ↦ (lineGridPathNode u k, k.1), fun _ _ h ↦ Fin.ext (Prod.mk.inj h).2⟩

theorem lineGridPathSites_def {N : ℕ} (u : GridNode N) :
    lineGridPathSites u =
      (lineGridPathIndices u).map
        ⟨fun k : Fin N ↦ (lineGridPathNode u k, k.1),
          fun _ _ h ↦ Fin.ext (Prod.mk.inj h).2⟩ := by rfl

@[grind =]
theorem mem_lineGridPathSites_iff {N : ℕ} (u : GridNode N) (s : GridNode N × ℕ) :
    s ∈ lineGridPathSites u ↔
      ∃ k : Fin N, (min u.1.1 u.2.1 < k.1 ∧ k.1 ≤ max u.1.1 u.2.1) ∧
        (lineGridPathNode u k, k.1) = s := by
  simp only [lineGridPathSites, Finset.mem_map, mem_lineGridPathIndices_iff]
  rfl

/-- The number of `(node, time)` intervention sites along the routing path to `u` equals
`gridDiagDist u = |i - j|`. -/
@[simp, grind =]
theorem card_lineGridPathSites {N : ℕ} (u : GridNode N) :
    (lineGridPathSites u).card = gridDiagDist u := by
  rw [lineGridPathSites, Finset.card_map, card_lineGridPathIndices]

/-- Every site in `lineGridPathSites u` lies strictly off the main diagonal (`s.1.1 ≠ s.1.2`). -/
theorem fst_ne_snd_of_mem_lineGridPathSites {N : ℕ} {u : GridNode N} {s : GridNode N × ℕ}
    (hs : s ∈ lineGridPathSites u) : s.1.1 ≠ s.1.2 := by
  rcases (mem_lineGridPathSites_iff u s).mp hs with ⟨k, ⟨hk1, _⟩, rfl⟩
  by_cases hle : u.2.1 ≤ u.1.1
  · have h1 : u.2.1 < k.1 := (Nat.min_eq_right hle) ▸ hk1
    simp only [lineGridPathNode_of_le hle, ne_eq, Fin.ext_iff]
    omega
  · have hlt : u.1.1 < u.2.1 := Nat.lt_of_not_ge hle
    have h1 : u.1.1 < k.1 := (Nat.min_eq_left (Nat.le_of_lt hlt)) ▸ hk1
    simp only [lineGridPathNode_of_lt hlt, ne_eq, Fin.ext_iff]
    omega

/-- Projecting `lineGridPathSites u` onto the diagonal distances of its node components yields the
full interval `Finset.Ioc 0 (gridDiagDist u)`. -/
theorem image_gridDiagDist_lineGridPathSites {N : ℕ} (u : GridNode N) :
    (lineGridPathSites u).image (fun s ↦ gridDiagDist s.1) =
      Finset.Ioc 0 (gridDiagDist u) := by
  ext d
  simp only [Finset.mem_image, mem_lineGridPathSites_iff, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, rfl⟩
    by_cases hle : u.2.1 ≤ u.1.1
    · have hmin : min u.1.1 u.2.1 = u.2.1 := Nat.min_eq_right hle
      have hmax : max u.1.1 u.2.1 = u.1.1 := Nat.max_eq_left hle
      have h1 : u.2.1 < k.1 := hmin ▸ hk1
      have h2 : k.1 ≤ u.1.1 := hmax ▸ hk2
      simp only [lineGridPathNode_of_le hle, gridDiagDist]
      omega
    · have hlt : u.1.1 < u.2.1 := Nat.lt_of_not_ge hle
      have hmin : min u.1.1 u.2.1 = u.1.1 := Nat.min_eq_left (Nat.le_of_lt hlt)
      have hmax : max u.1.1 u.2.1 = u.2.1 := Nat.max_eq_right (Nat.le_of_lt hlt)
      have h1 : u.1.1 < k.1 := hmin ▸ hk1
      have h2 : k.1 ≤ u.2.1 := hmax ▸ hk2
      simp only [lineGridPathNode_of_lt hlt, gridDiagDist]
      omega
  · rintro ⟨hd1, hd2⟩
    have hmax : min u.1.1 u.2.1 + d ≤ max u.1.1 u.2.1 := by
      rw [gridDiagDist] at hd2
      omega
    have hltN : min u.1.1 u.2.1 + d < N :=
      Nat.lt_of_le_of_lt hmax (max_lt u.1.2 u.2.2)
    let k : Fin N := ⟨min u.1.1 u.2.1 + d, hltN⟩
    have hk1 : min u.1.1 u.2.1 < k.1 := by
      change min u.1.1 u.2.1 < min u.1.1 u.2.1 + d
      omega
    have hk2 : k.1 ≤ max u.1.1 u.2.1 := hmax
    refine ⟨(lineGridPathNode u k, k.1), ⟨k, ⟨hk1, hk2⟩, rfl⟩, ?_⟩
    by_cases hle : u.2.1 ≤ u.1.1
    · have hmin : min u.1.1 u.2.1 = u.2.1 := Nat.min_eq_right hle
      simp only [lineGridPathNode_of_le hle, gridDiagDist]
      change max (min u.1.1 u.2.1 + d) u.2.1 - min (min u.1.1 u.2.1 + d) u.2.1 = d
      rw [hmin]
      omega
    · have hlt : u.1.1 < u.2.1 := Nat.lt_of_not_ge hle
      have hmin : min u.1.1 u.2.1 = u.1.1 := Nat.min_eq_left (Nat.le_of_lt hlt)
      simp only [lineGridPathNode_of_lt hlt, gridDiagDist]
      change max u.1.1 (min u.1.1 u.2.1 + d) - min u.1.1 (min u.1.1 u.2.1 + d) = d
      rw [hmin]
      omega

/-- Directed adjacency relation of the $N \times N$ line-communication grid: nodes are connected by
bidirectional axis-aligned grid links (`|u.1 - v.1| + |u.2 - v.2| ≤ 1`) together with forward links
`(d, d) → (d + 1, d + 1)` along the main diagonal. -/
def lineGridAdj {N : ℕ} (u v : GridNode N) : Prop :=
  (max u.1.1 v.1.1 - min u.1.1 v.1.1) + (max u.2.1 v.2.1 - min u.2.1 v.2.1) ≤ 1 ∨
    (u.1.1 = u.2.1 ∧ v.1.1 = u.1.1 + 1 ∧ v.2.1 = u.2.1 + 1)

theorem lineGridAdj_def {N : ℕ} (u v : GridNode N) :
    lineGridAdj u v =
      ((max u.1.1 v.1.1 - min u.1.1 v.1.1) + (max u.2.1 v.2.1 - min u.2.1 v.2.1) ≤ 1 ∨
        (u.1.1 = u.2.1 ∧ v.1.1 = u.1.1 + 1 ∧ v.2.1 = u.2.1 + 1)) := by rfl

/-- Traversing any single directed edge in `lineGridAdj` increases `gridDiagDist` by at most `1`. -/
theorem gridDiagDist_le_succ_of_lineGridAdj {N : ℕ} {u v : GridNode N} (h : lineGridAdj u v) :
    gridDiagDist v ≤ gridDiagDist u + 1 := by
  rcases h with hgrid | hdiag <;> simp only [gridDiagDist] <;> omega

private lemma max_coord_le_succ_of_lineGridAdj {N : ℕ} {u v : GridNode N} (h : lineGridAdj u v) :
    max v.1.1 v.2.1 ≤ max u.1.1 u.2.1 + 1 := by
  rcases h with hgrid | hdiag <;> omega

/-- Underlying directed graph of the $N \times N$ line-communication network. -/
@[expose]
def lineGridGraph (N : ℕ) : Digraph (GridNode N) where
  Adj := lineGridAdj

theorem lineGridGraph_def (N : ℕ) :
    lineGridGraph N = ⟨lineGridAdj⟩ := by rfl

@[simp, grind =]
theorem lineGridGraph_adj (N : ℕ) (u v : GridNode N) :
    (lineGridGraph N).Adj u v ↔ lineGridAdj u v := by rfl

/-- Predecessor of a grid node `v` one step backward along the diagonal, read by unmodified
diagonal nodes `(d + 1, d + 1)`. -/
def lineGridDiagPred {N : ℕ} (v : GridNode N) : GridNode N :=
  (⟨v.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.1.2⟩,
   ⟨v.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.2.2⟩)

theorem lineGridDiagPred_def {N : ℕ} (v : GridNode N) :
    lineGridDiagPred v =
      (⟨v.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.1.2⟩,
       ⟨v.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.2.2⟩) := by rfl

private lemma lineGridAdj_lineGridDiagPred {N : ℕ} {v : GridNode N}
    (hdiag : v.1 = v.2) (hpos : 0 < v.1.1) :
    lineGridAdj (lineGridDiagPred v) v := by
  have hv : v.1.1 = v.2.1 := congrArg Fin.val hdiag
  right
  simp only [lineGridDiagPred]
  omega

/-- Neighbor of grid node `v` one unit step closer to the main diagonal along its row or column:
`(v.1 - 1, v.2)` when `v.2 ≤ v.1`, and `(v.1, v.2 - 1)` when `v.1 < v.2`. -/
def lineGridStepTowardDiag {N : ℕ} (v : GridNode N) : GridNode N :=
  if v.2.1 ≤ v.1.1 then
    (⟨v.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.1.2⟩, v.2)
  else
    (v.1, ⟨v.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.2.2⟩)

theorem lineGridStepTowardDiag_def {N : ℕ} (v : GridNode N) :
    lineGridStepTowardDiag v =
      if v.2.1 ≤ v.1.1 then
        (⟨v.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.1.2⟩, v.2)
      else
        (v.1, ⟨v.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.2.2⟩) := by rfl

/-- Stepping one axis-aligned unit toward the diagonal always traverses an edge in `lineGridAdj`. -/
theorem lineGridAdj_lineGridStepTowardDiag {N : ℕ} (v : GridNode N) :
    lineGridAdj (lineGridStepTowardDiag v) v := by
  left
  dsimp only [lineGridStepTowardDiag]
  split_ifs <;> simp only <;> omega

/-- Unmodified node transition function of the $N \times N$ line-communication grid: the origin
`(0, 0)` accepts external input `d`, each subsequent diagonal node `(k + 1, k + 1)` forwards the
stored value of `(k, k)`, and all off-diagonal nodes transmit `0`. -/
def lineGridNodeFun (N : ℕ) (v : GridNode N) (st : GridNode N → ℕ) (d : ℕ) : ℕ :=
  if v.1 = v.2 then
    if v.1.1 = 0 then d else st (lineGridDiagPred v)
  else
    0

theorem lineGridNodeFun_def (N : ℕ) (v : GridNode N) (st : GridNode N → ℕ) (d : ℕ) :
    lineGridNodeFun N v st d =
      if v.1 = v.2 then
        if v.1.1 = 0 then d else st (lineGridDiagPred v)
      else
        0 := by rfl

@[simp, grind =]
theorem lineGridNodeFun_offDiag {N : ℕ} {v : GridNode N} (h : v.1 ≠ v.2)
    (st : GridNode N → ℕ) (d : ℕ) :
    lineGridNodeFun N v st d = 0 :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- The $N \times N$ line-communication computational circuit on `lineGridGraph N` initialized to
`0` everywhere, propagating inputs along the main diagonal while off-diagonal nodes output `0`. -/
@[expose]
def lineGridCircuit (N : ℕ) : CompCircuit (GridNode N) ℕ where
  graph := lineGridGraph N
  init := fun _ ↦ 0
  nodeFun := lineGridNodeFun N
  locality := by
    intro v s₁ s₂ d h
    simp only [lineGridNodeFun]
    split_ifs with hdiag hzero
    · rfl
    · exact h (lineGridDiagPred v)
        (Or.inl (lineGridAdj_lineGridDiagPred hdiag (Nat.pos_of_ne_zero hzero)))
    · rfl
  outputNodes := Set.univ

@[simp, grind =]
theorem lineGridCircuit_graph (N : ℕ) : (lineGridCircuit N).graph = lineGridGraph N := by rfl

/-- Per-node input stream injecting communication message `m` exclusively at `gridOrigin N = (0, 0)`
at time `t = 0`, and feeding `0` at all other nodes and time steps. -/
def lineGridInput (N : ℕ) [NeZero N] (m : ℕ) (t : ℕ) (v : GridNode N) : ℕ :=
  if t = 0 ∧ v = gridOrigin N then m else 0

theorem lineGridInput_def (N : ℕ) [NeZero N] (m : ℕ) :
    lineGridInput N m = fun t v ↦ if t = 0 ∧ v = gridOrigin N then m else 0 := by rfl

@[simp, grind =]
theorem lineGridInput_zero_gridOrigin (N : ℕ) [NeZero N] (m : ℕ) :
    lineGridInput N m 0 (gridOrigin N) = m := by
  simp [lineGridInput]

@[simp, grind =]
theorem lineGridInput_succ (N : ℕ) [NeZero N] (m t : ℕ) (v : GridNode N) :
    lineGridInput N m (t + 1) v = 0 := by
  simp [lineGridInput]

/-- Every node distinct from `gridOrigin N` receives external input `0` at all time steps under
`lineGridInput N m`. -/
theorem lineGridInput_of_ne_gridOrigin {N : ℕ} [NeZero N] (m t : ℕ) {v : GridNode N}
    (hv : v ≠ gridOrigin N) :
    lineGridInput N m t v = 0 := by
  simp [lineGridInput, hv]

/-- In the unmodified $N \times N$ line-communication circuit, every off-diagonal node `v`
(`v.1 ≠ v.2`) stores `0` at every time step `t`. -/
@[simp, grind =]
theorem lineGridCircuit_stateAt_offDiag {N : ℕ} (inp : ℕ → GridNode N → ℕ) (t : ℕ)
    {v : GridNode N} (h : v.1 ≠ v.2) :
    (lineGridCircuit N).stateAt inp t v = 0 := by
  cases t with
  | zero => simp [lineGridCircuit]
  | succ t => simp [lineGridCircuit, lineGridNodeFun, h]

/-- Graph-local routing intervention plan of cardinality `gridDiagDist u = |i - j|` on
`lineGridGraph N` that forwards messages from `(min i j, min i j)` along `lineGridPathSites u` to
destination node `u = (i, j)`. -/
def lineGridInterventionPlan {N : ℕ} (u : GridNode N) :
    InterventionPlan (lineGridGraph N) ℕ where
  sites := lineGridPathSites u
  replaceFun := fun s st _ ↦ st (lineGridStepTowardDiag s.1)
  locality := fun p _ _ _ _ h ↦
    h (lineGridStepTowardDiag p.1) (Or.inl (lineGridAdj_lineGridStepTowardDiag p.1))

@[simp, grind =]
theorem sites_lineGridInterventionPlan {N : ℕ} (u : GridNode N) :
    (lineGridInterventionPlan u).sites = lineGridPathSites u := by rfl

@[simp, grind =]
theorem replaceFun_lineGridInterventionPlan {N : ℕ} (u : GridNode N) (s : GridNode N × ℕ)
    (st : GridNode N → ℕ) (d : ℕ) :
    (lineGridInterventionPlan u).replaceFun s st d = st (lineGridStepTowardDiag s.1) := by rfl

/-- The routing intervention plan `lineGridInterventionPlan u` performs `gridDiagDist u = |i - j|`
interventions. -/
@[simp, grind =]
theorem card_lineGridInterventionPlan {N : ℕ} (u : GridNode N) :
    (lineGridInterventionPlan u).card = gridDiagDist u := by
  rw [InterventionPlan.card_def, sites_lineGridInterventionPlan, card_lineGridPathSites]

private lemma init_lineGrid {N : ℕ} (Z : InterventionPlan (lineGridGraph N) ℕ)
    (inp : ℕ → GridNode N → ℕ) (v : GridNode N) :
    (lineGridCircuit N).stateAtIntervened Z inp 0 v = 0 :=
  congrFun ((lineGridCircuit N).stateAtIntervened_zero Z inp) v

private lemma step_lineGrid {N : ℕ} (Z : InterventionPlan (lineGridGraph N) ℕ)
    (inp : ℕ → GridNode N → ℕ) (t : ℕ) (v : GridNode N) :
    (lineGridCircuit N).stateAtIntervened Z inp (t + 1) v =
      (lineGridCircuit N).effectiveNodeFun Z t v
        ((lineGridCircuit N).stateAtIntervened Z inp t) (inp t v) :=
  (congrFun ((lineGridCircuit N).stateAtIntervened_succ Z inp t) v).trans
    ((lineGridCircuit N).stepIntervened_apply Z t
      ((lineGridCircuit N).stateAtIntervened Z inp t) (inp t) v)

private lemma effectiveNodeFun_lineGrid_of_mem {N : ℕ}
    (Z : InterventionPlan (lineGridGraph N) ℕ) {t : ℕ} {v : GridNode N}
    (h : (v, t) ∈ Z.sites) :
    (lineGridCircuit N).effectiveNodeFun Z t v = Z.replaceFun (v, t) :=
  (lineGridCircuit N).effectiveNodeFun_of_mem Z h

private lemma effectiveNodeFun_lineGrid_of_not_mem {N : ℕ}
    (Z : InterventionPlan (lineGridGraph N) ℕ) {t : ℕ} {v : GridNode N}
    (h : (v, t) ∉ Z.sites) :
    (lineGridCircuit N).effectiveNodeFun Z t v = lineGridNodeFun N v :=
  (lineGridCircuit N).effectiveNodeFun_of_not_mem Z h

/-- Under `lineGridInterventionPlan u`, every diagonal node `(n, n)` receives message `m` at time
`n + 1` because `lineGridInterventionPlan u` only intervenes off the diagonal. -/
theorem lineGridCircuit_stateAtIntervened_diag {N : ℕ} [NeZero N] (u : GridNode N) (m : ℕ) :
    ∀ (n : ℕ) (hn : n < N),
      (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u)
        (lineGridInput N m) (n + 1) (⟨n, hn⟩, ⟨n, hn⟩) = m
  | 0, h0 => by
    have hnotmem : ((⟨0, h0⟩, ⟨0, h0⟩), 0) ∉ (lineGridInterventionPlan u).sites := fun hmem ↦
      fst_ne_snd_of_mem_lineGridPathSites hmem rfl
    have horig : ((⟨0, h0⟩, ⟨0, h0⟩) : GridNode N) = gridOrigin N := by
      ext <;> simp [gridOrigin]
    have hdiag : (gridOrigin N).1 = (gridOrigin N).2 := rfl
    rw [step_lineGrid, effectiveNodeFun_lineGrid_of_not_mem _ hnotmem, horig]
    simp [lineGridNodeFun, hdiag]
  | n + 1, hn => by
    have hnotmem :
        ((⟨n + 1, hn⟩, ⟨n + 1, hn⟩), n + 1) ∉ (lineGridInterventionPlan u).sites := fun hmem ↦
      fst_ne_snd_of_mem_lineGridPathSites hmem rfl
    have hn' : n < N := Nat.lt_of_succ_lt hn
    have ih := lineGridCircuit_stateAtIntervened_diag u m n hn'
    rw [step_lineGrid, effectiveNodeFun_lineGrid_of_not_mem _ hnotmem]
    simp only [lineGridNodeFun, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      lineGridDiagPred, Nat.add_sub_cancel]
    exact ih

/-- In the unmodified $N \times N$ line-communication circuit, every diagonal node `(n, n)`
receives message `m` at time `n + 1` along the main diagonal `(0, 0) → ⋯ → (N - 1, N - 1)`. -/
@[simp, grind =]
theorem lineGridCircuit_stateAt_diag {N : ℕ} [NeZero N] (m n : ℕ) (hn : n < N) :
    (lineGridCircuit N).stateAt (lineGridInput N m) (n + 1) (⟨n, hn⟩, ⟨n, hn⟩) = m := by
  have hzero : (lineGridInterventionPlan (gridOrigin N)).card = 0 := by
    rw [card_lineGridInterventionPlan, gridDiagDist_gridOrigin]
  exact ((congrFun ((lineGridCircuit N).stateAtIntervened_of_card_eq_zero hzero
    (lineGridInput N m) (n + 1)) (⟨n, hn⟩, ⟨n, hn⟩)).symm).trans
    (lineGridCircuit_stateAtIntervened_diag (gridOrigin N) m n hn)

/-- Under `lineGridInterventionPlan u`, the communication message `m` advances one step away from
the diagonal at each coordinate `k = min i j + s` (`0 ≤ s ≤ gridDiagDist u`), arriving at
`lineGridPathNode u k` at time `k + 1`. -/
theorem lineGridCircuit_stateAtIntervened_path {N : ℕ} [NeZero N] (u : GridNode N) (m : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ gridDiagDist u),
      let k : Fin N :=
        ⟨min u.1.1 u.2.1 + s,
          Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hs; omega) (max_lt u.1.2 u.2.2)⟩
      (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u)
        (lineGridInput N m) (k.1 + 1) (lineGridPathNode u k) = m
  | 0, _ => by
    dsimp only
    by_cases hle : u.2.1 ≤ u.1.1
    · have hmin : min u.1.1 u.2.1 = u.2.1 := Nat.min_eq_right hle
      have hnode :
          lineGridPathNode u ⟨min u.1.1 u.2.1 + 0,
            Nat.lt_of_le_of_lt (by omega) (max_lt u.1.2 u.2.2)⟩ =
            (⟨u.2.1, u.2.2⟩, ⟨u.2.1, u.2.2⟩) := by
        rw [lineGridPathNode_of_le hle]
        ext <;> simp [hmin]
      rw [hnode]
      simpa [hmin] using lineGridCircuit_stateAtIntervened_diag u m u.2.1 u.2.2
    · have hlt : u.1.1 < u.2.1 := Nat.lt_of_not_ge hle
      have hmin : min u.1.1 u.2.1 = u.1.1 := Nat.min_eq_left (Nat.le_of_lt hlt)
      have hnode :
          lineGridPathNode u ⟨min u.1.1 u.2.1 + 0,
            Nat.lt_of_le_of_lt (by omega) (max_lt u.1.2 u.2.2)⟩ =
            (⟨u.1.1, u.1.2⟩, ⟨u.1.1, u.1.2⟩) := by
        rw [lineGridPathNode_of_lt hlt]
        ext <;> simp [hmin]
      rw [hnode]
      simpa [hmin] using lineGridCircuit_stateAtIntervened_diag u m u.1.1 u.1.2
  | s + 1, hs => by
    dsimp only
    have hs' : s ≤ gridDiagDist u := Nat.le_of_succ_le hs
    have ih := lineGridCircuit_stateAtIntervened_path u m s hs'
    dsimp only at ih
    let k : Fin N :=
      ⟨min u.1.1 u.2.1 + (s + 1),
        Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hs; omega) (max_lt u.1.2 u.2.2)⟩
    let kprev : Fin N :=
      ⟨min u.1.1 u.2.1 + s,
        Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hs'; omega) (max_lt u.1.2 u.2.2)⟩
    have hmem : (lineGridPathNode u k, k.1) ∈ (lineGridInterventionPlan u).sites := by
      rw [sites_lineGridInterventionPlan, mem_lineGridPathSites_iff]
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · dsimp [k]
        omega
      · dsimp [k]
        rw [gridDiagDist] at hs
        omega
    have hstep : lineGridStepTowardDiag (lineGridPathNode u k) = lineGridPathNode u kprev := by
      by_cases hle : u.2.1 ≤ u.1.1
      · have hkle : u.2.1 ≤ k.1 := by
          dsimp [k]
          omega
        rw [lineGridPathNode_of_le hle, lineGridPathNode_of_le hle, lineGridStepTowardDiag,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hkle hnot]
        ext <;> simp [k, kprev]
      · have hlt : u.1.1 < u.2.1 := Nat.lt_of_not_ge hle
        have hklt : ¬ k.1 ≤ u.1.1 := by
          dsimp [k]
          omega
        rw [lineGridPathNode_of_lt hlt, lineGridPathNode_of_lt hlt, lineGridStepTowardDiag,
          ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hklt]
        ext <;> simp [k, kprev]
    have hk_eq : k.1 = kprev.1 + 1 := by
      dsimp [k, kprev]
      omega
    change (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u)
      (lineGridInput N m) (k.1 + 1) (lineGridPathNode u k) = m
    rw [step_lineGrid, effectiveNodeFun_lineGrid_of_mem _ hmem,
      replaceFun_lineGridInterventionPlan, hstep, hk_eq]
    exact ih

/-- Under `lineGridInterventionPlan u`, destination node `u` outputs the injected communication
message `m` at time `max u.1.1 u.2.1 + 1`. -/
@[simp, grind =]
theorem lineGridCircuit_stateAtIntervened_dest {N : ℕ} [NeZero N] (u : GridNode N) (m : ℕ) :
    (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u)
      (lineGridInput N m) (max u.1.1 u.2.1 + 1) u = m := by
  have hpath := lineGridCircuit_stateAtIntervened_path u m (gridDiagDist u) (le_refl _)
  dsimp only at hpath
  have hmax : min u.1.1 u.2.1 + gridDiagDist u = max u.1.1 u.2.1 := by
    rw [gridDiagDist]
    omega
  have hnode :
      lineGridPathNode u ⟨min u.1.1 u.2.1 + gridDiagDist u,
        Nat.lt_of_le_of_lt (by rw [hmax]) (max_lt u.1.2 u.2.2)⟩ = u := by
    by_cases hle : u.2.1 ≤ u.1.1
    · rw [lineGridPathNode_of_le hle]
      ext
      · simp [hmax, Nat.max_eq_left hle]
      · rfl
    · have hlt : u.1.1 < u.2.1 := Nat.lt_of_not_ge hle
      rw [lineGridPathNode_of_lt hlt]
      ext
      · rfl
      · simp [hmax, Nat.max_eq_right (Nat.le_of_lt hlt)]
  rw [hnode] at hpath
  simpa [hmax] using hpath

/-- Under `lineGridInterventionPlan u`, no node `v` receives a nonzero signal prior to time
`max v.1.1 v.2.1 + 1`: for every `t ≤ max v.1.1 v.2.1`, the state at `v` is `0`. -/
theorem lineGridCircuit_stateAtIntervened_eq_zero_of_le {N : ℕ} [NeZero N] (u : GridNode N)
    (m : ℕ) :
    ∀ {t : ℕ} {v : GridNode N}, t ≤ max v.1.1 v.2.1 →
      (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u) (lineGridInput N m) t v = 0
  | 0, v, _ => init_lineGrid (lineGridInterventionPlan u) (lineGridInput N m) v
  | t + 1, v, ht => by
    have hv_ne : v ≠ gridOrigin N := by
      intro hv
      rw [hv, gridOrigin_fst_val, gridOrigin_snd_val] at ht
      omega
    rw [step_lineGrid, lineGridInput_of_ne_gridOrigin m t hv_ne]
    by_cases hmem : (v, t) ∈ (lineGridInterventionPlan u).sites
    · rw [effectiveNodeFun_lineGrid_of_mem _ hmem, replaceFun_lineGridInterventionPlan]
      dsimp only
      have hadj := lineGridAdj_lineGridStepTowardDiag v
      have hmax := max_coord_le_succ_of_lineGridAdj hadj
      exact lineGridCircuit_stateAtIntervened_eq_zero_of_le u m (by omega)
    · rw [effectiveNodeFun_lineGrid_of_not_mem _ hmem]
      simp only [lineGridNodeFun]
      split_ifs with hdiag hzero
      · rfl
      · have hpred : t ≤ max (lineGridDiagPred v).1.1 (lineGridDiagPred v).2.1 := by
          have hv_eq : v.1.1 = v.2.1 := congrArg Fin.val hdiag
          simp only [lineGridDiagPred]
          omega
        exact lineGridCircuit_stateAtIntervened_eq_zero_of_le u m hpred
      · rfl

/-- For any nonzero message `m ≠ 0`, under `lineGridInterventionPlan u`, destination node `u`
transmits `m` as its first nonzero output at time step `max u.1.1 u.2.1 + 1`. -/
theorem lineGridCircuit_firstNonzero_at_dest {N : ℕ} [NeZero N] (u : GridNode N) {m : ℕ}
    (hm : m ≠ 0) :
    (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u)
        (lineGridInput N m) (max u.1.1 u.2.1 + 1) u = m ∧
      (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u)
        (lineGridInput N m) (max u.1.1 u.2.1 + 1) u ≠ 0 ∧
      ∀ t < max u.1.1 u.2.1 + 1,
        (lineGridCircuit N).stateAtIntervened (lineGridInterventionPlan u)
          (lineGridInput N m) t u = 0 := by
  refine ⟨lineGridCircuit_stateAtIntervened_dest u m, ?_, fun t ht ↦
    lineGridCircuit_stateAtIntervened_eq_zero_of_le u m (Nat.lt_succ_iff.mp ht)⟩
  rw [lineGridCircuit_stateAtIntervened_dest]
  exact hm

/-- Genuine intervened input-output trajectory map of the $N \times N$ line-communication circuit:
maps an intervention plan `Z`, message `m : ℕ`, time step `t : ℕ`, and node `v : GridNode N`
directly to `(lineGridCircuit N).stateAtIntervened Z (lineGridInput N m) t v`. -/
def lineGridIO (N : ℕ) [NeZero N] (Z : InterventionPlan (lineGridGraph N) ℕ) :
    ℕ → ℕ → GridNode N → ℕ :=
  fun m t v ↦ (lineGridCircuit N).stateAtIntervened Z (lineGridInput N m) t v

theorem lineGridIO_def (N : ℕ) [NeZero N] (Z : InterventionPlan (lineGridGraph N) ℕ) :
    lineGridIO N Z =
      fun m t v ↦ (lineGridCircuit N).stateAtIntervened Z (lineGridInput N m) t v := by rfl

@[grind =]
theorem lineGridIO_apply (N : ℕ) [NeZero N] (Z : InterventionPlan (lineGridGraph N) ℕ)
    (m t : ℕ) (v : GridNode N) :
    lineGridIO N Z m t v = (lineGridCircuit N).stateAtIntervened Z (lineGridInput N m) t v := by rfl

/-- Target family $\mathcal{H} = \{\mathcal{F}_u\}_{u \in \mathrm{GridNode}\,N}$ of communication
destination behaviors: $\mathcal{F}_u$ consists of all input-output trajectory maps `io` for which
some readout step `t : ℕ` delivers every communication message `m : ℕ` at node `u`. -/
def lineGridTargetFamily (N : ℕ) : TargetFamily (GridNode N) (ℕ → ℕ → GridNode N → ℕ) :=
  fun u ↦ {io | ∃ t : ℕ, ∀ m : ℕ, io m t u = m}

theorem lineGridTargetFamily_def (N : ℕ) :
    lineGridTargetFamily N = fun u ↦ {io | ∃ t : ℕ, ∀ m : ℕ, io m t u = m} := by rfl

@[grind =]
theorem mem_lineGridTargetFamily_iff (N : ℕ) (u : GridNode N)
    (io : ℕ → ℕ → GridNode N → ℕ) :
    io ∈ lineGridTargetFamily N u ↔ ∃ t : ℕ, ∀ m : ℕ, io m t u = m := by rfl

/-- The routing intervention plan `lineGridInterventionPlan u` achieves the target behavior
`lineGridTargetFamily N u` at readout time `max u.1.1 u.2.1 + 1`. -/
theorem lineGridIO_lineGridInterventionPlan_mem {N : ℕ} [NeZero N] (u : GridNode N) :
    lineGridIO N (lineGridInterventionPlan u) ∈ lineGridTargetFamily N u :=
  ⟨max u.1.1 u.2.1 + 1, lineGridCircuit_stateAtIntervened_dest u⟩

/-- **Graph-locality causal barrier**: if `1 ≤ d` and an intervention plan `Z` never intervenes on
any node at diagonal distance `d`, then at every time step `t`, for every message `m` and every
node `v` with `d ≤ gridDiagDist v`, the state under `lineGridInput N m` is indistinguishable from
the state under `lineGridInput N 0`. -/
theorem stateAtIntervened_eq_zero_input_of_dist_ge {N : ℕ} [NeZero N]
    (Z : InterventionPlan (lineGridGraph N) ℕ) {d : ℕ} (hd_pos : 1 ≤ d)
    (hd_miss : d ∉ Z.sites.image (fun s ↦ gridDiagDist s.1)) :
    ∀ (t m : ℕ) {v : GridNode N}, d ≤ gridDiagDist v →
      (lineGridCircuit N).stateAtIntervened Z (lineGridInput N m) t v =
        (lineGridCircuit N).stateAtIntervened Z (lineGridInput N 0) t v
  | 0, m, v, _ => by
    rw [init_lineGrid, init_lineGrid]
  | t + 1, m, v, hv => by
    have hv_ne : v ≠ gridOrigin N := by
      intro h_orig
      rw [h_orig, gridDiagDist_gridOrigin] at hv
      omega
    rw [step_lineGrid, step_lineGrid,
      lineGridInput_of_ne_gridOrigin m t hv_ne, lineGridInput_of_ne_gridOrigin 0 t hv_ne]
    rcases Nat.eq_or_lt_of_le hv with h_eq | h_lt
    · have hnotmem : (v, t) ∉ Z.sites := by
        intro hmem
        apply hd_miss
        rw [Finset.mem_image]
        exact ⟨(v, t), hmem, h_eq.symm⟩
      have hv_off : v.1 ≠ v.2 :=
        (gridDiagDist_pos_iff v).mp (by omega)
      rw [effectiveNodeFun_lineGrid_of_not_mem _ hnotmem,
        lineGridNodeFun_offDiag hv_off, lineGridNodeFun_offDiag hv_off]
    · refine (lineGridCircuit N).effectiveNodeFun_congr_inNeighborhood Z t v 0 ?_
      intro j hj
      rw [CompCircuit.mem_inNeighborhood_iff, lineGridCircuit_graph, lineGridGraph_adj] at hj
      have hj_dist : d ≤ gridDiagDist j := by
        rcases hj with hadj | rfl
        · have hstep := gridDiagDist_le_succ_of_lineGridAdj hadj
          omega
        · omega
      exact stateAtIntervened_eq_zero_input_of_dist_ge Z hd_pos hd_miss t m hj_dist

/-- Any intervention plan `Z` achieving `lineGridTargetFamily N u` must intervene on at least one
node at every positive diagonal distance `d ∈ (0, gridDiagDist u]`. -/
theorem subset_image_gridDiagDist_of_mem_lineGridTargetFamily {N : ℕ} [NeZero N] {u : GridNode N}
    {Z : InterventionPlan (lineGridGraph N) ℕ}
    (hZ : lineGridIO N Z ∈ lineGridTargetFamily N u) :
    Finset.Ioc 0 (gridDiagDist u) ⊆ Z.sites.image (fun s ↦ gridDiagDist s.1) := by
  intro d hd
  rw [Finset.mem_Ioc] at hd
  by_contra hd_miss
  obtain ⟨t, ht⟩ := (mem_lineGridTargetFamily_iff N u (lineGridIO N Z)).mp hZ
  have heq := stateAtIntervened_eq_zero_input_of_dist_ge Z hd.1 hd_miss t 1 hd.2
  have h1 : (lineGridCircuit N).stateAtIntervened Z (lineGridInput N 1) t u = 1 := ht 1
  have h0 : (lineGridCircuit N).stateAtIntervened Z (lineGridInput N 0) t u = 0 := ht 0
  rw [h1, h0] at heq
  exact one_ne_zero heq

/-- Any intervention plan `Z` delivering communication messages to destination node `u` has
cardinality at least `gridDiagDist u = |i - j|`. -/
theorem gridDiagDist_le_card_of_mem_lineGridTargetFamily {N : ℕ} [NeZero N] {u : GridNode N}
    {Z : InterventionPlan (lineGridGraph N) ℕ}
    (hZ : lineGridIO N Z ∈ lineGridTargetFamily N u) :
    gridDiagDist u ≤ Z.card := by
  have hsub := subset_image_gridDiagDist_of_mem_lineGridTargetFamily hZ
  calc gridDiagDist u = (Finset.Ioc 0 (gridDiagDist u)).card := by simp
    _ ≤ (Z.sites.image (fun s ↦ gridDiagDist s.1)).card := Finset.card_le_card hsub
    _ ≤ Z.sites.card := Finset.card_image_le
    _ = Z.card := Z.sites_card

/-- The axis-aligned routing plan `lineGridInterventionPlan u` is a minimal-cardinality
intervention achieving destination target `lineGridTargetFamily N u`. -/
theorem isMinimalInterventionFor_lineGridInterventionPlan {N : ℕ} [NeZero N] (u : GridNode N) :
    IsMinimalInterventionFor (lineGridIO N) (lineGridTargetFamily N u)
      (lineGridInterventionPlan u) := by
  rw [isMinimalInterventionFor_iff]
  refine ⟨lineGridIO_lineGridInterventionPlan_mem u, fun Z' hZ' ↦ ?_⟩
  rw [card_lineGridInterventionPlan]
  exact gridDiagDist_le_card_of_mem_lineGridTargetFamily hZ'

/-!
### Universal `Nat.Partrec.Code` Summarization Machine ($O(\log N)$ Bits, $0$ Queries)
-/

private def lineGridLookupFun (x : ℕ × (List (ℕ × ℕ) × ℕ)) : ℕ :=
  ((x.2.1.find? (fun p ↦ p.1 == x.1)).map Prod.snd).getD 0

private lemma list_find?_eq_foldr {α : Type*} (pred : α → Bool) (l : List α) :
    l.find? pred = l.foldr (fun x acc ↦ if pred x then some x else acc) none := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : pred x <;> simp [h, ih]

private lemma primrec_lineGridLookupFun : Primrec lineGridLookupFun := by
  have hfind :
      Primrec fun x : ℕ × (List (ℕ × ℕ) × ℕ) ↦ x.2.1.find? (fun p ↦ p.1 == x.1) := by
    refine (Primrec.list_foldr
      (f := fun x : ℕ × (List (ℕ × ℕ) × ℕ) ↦ x.2.1)
      (g := fun _ ↦ (none : Option (ℕ × ℕ)))
      (h := fun x (q : (ℕ × ℕ) × Option (ℕ × ℕ)) ↦
        if q.1.1 = x.1 then some q.1 else q.2)
      (Primrec.fst.comp Primrec.snd) (Primrec.const none) ?_).of_eq fun x ↦ ?_
    · exact Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    · rw [list_find?_eq_foldr]
      refine congrArg (fun f ↦ x.2.1.foldr f none) ?_
      ext p acc
      by_cases hp : p.1 = x.1 <;> simp [hp]
  have hmap : Primrec fun x : ℕ × (List (ℕ × ℕ) × ℕ) ↦
      (x.2.1.find? (fun p ↦ p.1 == x.1)).map Prod.snd :=
    Primrec.option_map hfind (Primrec.snd.comp Primrec.snd).to₂
  exact Primrec.option_getD.comp hmap (Primrec.const 0)

private def encodeLineGridLookup (n : ℕ) : ℕ :=
  ((Encodable.decode (α := ℕ × (List (ℕ × ℕ) × ℕ)) n).map lineGridLookupFun).getD 0

private lemma nat_partrec_encodeLineGridLookup :
    Nat.Partrec fun n : ℕ ↦ Part.some (encodeLineGridLookup n) := by
  have htot : Computable encodeLineGridLookup :=
    Computable.option_getD
      (Computable.option_map Primrec.decode.to_comp
        (primrec_lineGridLookupFun.to_comp.comp Primrec.snd.to_comp))
      (Computable.const 0)
  exact Partrec.nat_iff.mp htot.partrec

/-- Universal partial-recursive neighbor-lookup code: curried with `targetNodeCode : ℕ` via
`Nat.Partrec.Code.curry`, it reads `(nbrs, _)` and outputs the state code paired with
`targetNodeCode` in `nbrs` (defaulting to `0` if absent). -/
noncomputable def lineGridLookupCode : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp nat_partrec_encodeLineGridLookup)

private lemma eval_curry_lineGridLookupCode (targetNodeCode : ℕ)
    (nbrs : List (ℕ × ℕ)) (d : ℕ) :
    (lineGridLookupCode.curry targetNodeCode).eval (Encodable.encode (nbrs, d)) =
      Part.some (((nbrs.find? (fun p ↦ p.1 == targetNodeCode)).map Prod.snd).getD 0) := by
  rw [Nat.Partrec.Code.eval_curry]
  have hspec :=
    Classical.choose_spec (Nat.Partrec.Code.exists_code.mp nat_partrec_encodeLineGridLookup)
  have hx := congrFun hspec (Encodable.encode (targetNodeCode, (nbrs, d)))
  have hpair :
      Nat.pair targetNodeCode (Encodable.encode (nbrs, d)) =
        Encodable.encode (targetNodeCode, (nbrs, d)) := by rfl
  rw [hpair, lineGridLookupCode, hx]
  simp [encodeLineGridLookup, lineGridLookupFun]

private lemma evalRule_curry_lineGridLookupCode {N : ℕ} {w v : GridNode N}
    (hadj : (lineGridGraph N).Adj w v ∨ w = v) (st : GridNode N → ℕ) (d : ℕ) :
    EncodedPlan.evalRule (lineGridGraph N) (lineGridLookupCode.curry (Encodable.encode w))
      v st d = st w := by
  have heval :=
    eval_curry_lineGridLookupCode (Encodable.encode w)
      (encodedInNeighborStates (lineGridGraph N) v st) (Encodable.encode d)
  rw [find?_encodedInNeighborStates_of_adj (lineGridGraph N) hadj st] at heval
  exact EncodedPlan.evalRule_of_eval_eq_some (lineGridGraph N)
    (lineGridLookupCode.curry (Encodable.encode w)) v st d (st w) heval

private noncomputable def lineGridEncodedEntry (i j idx : ℕ) : EncodedSingleIntervention :=
  let k := min i j + (idx + 1)
  let kprev := min i j + idx
  let nodeCoords := if j ≤ i then (k, j) else (i, k)
  let prevCoords := if j ≤ i then (kprev, j) else (i, kprev)
  ⟨Nat.pair nodeCoords.1 nodeCoords.2, k,
    lineGridLookupCode.curry (Nat.pair prevCoords.1 prevCoords.2)⟩

private noncomputable def lineGridEncodedPlanCoords (i j : ℕ) : EncodedPlan :=
  (List.range (max i j - min i j)).map (lineGridEncodedEntry i j)

/-- Syntactic `EncodedPlan` routing messages from `(min i j, min i j)` along the axis-aligned grid
path to `u = (i, j)`. -/
noncomputable def lineGridEncodedPlan {N : ℕ} (u : GridNode N) : EncodedPlan :=
  lineGridEncodedPlanCoords u.1.1 u.2.1

/-- Universal step function of the grid summarization machine (completely independent of `N` and
`L`): decodes `(N_adv, L_cap)` from `adv`, extracts `(i, j) := Nat.unpair uCode`, returns
`.inl none` when `L_cap < max i j - min i j`, and returns
`.inl (some (lineGridEncodedPlanCoords i j))` otherwise. -/
noncomputable def lineGridStep (x : List Bool × ℕ × List Bool) : SummarizationStep :=
  let L_cap := (decodeNatPairAdvice x.1).2
  let ij := Nat.unpair x.2.1
  let dist := max ij.1 ij.2 - min ij.1 ij.2
  if L_cap < dist then
    .inl none
  else
    .inl (some (lineGridEncodedPlanCoords ij.1 ij.2))

private lemma primrec_lineGridEncodedEntry :
    Primrec₂ fun (ij : ℕ × ℕ) (idx : ℕ) ↦ lineGridEncodedEntry ij.1 ij.2 idx := by
  have hi : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hj : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hidx : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.2 := Primrec.snd
  have hmin : Primrec fun p : (ℕ × ℕ) × ℕ ↦ min p.1.1 p.1.2 := Primrec.nat_min.comp hi hj
  have hkprev : Primrec fun p : (ℕ × ℕ) × ℕ ↦ min p.1.1 p.1.2 + p.2 :=
    Primrec.nat_add.comp hmin hidx
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ ↦ min p.1.1 p.1.2 + (p.2 + 1) :=
    Primrec.nat_add.comp hmin (Primrec.succ.comp hidx)
  have hle : PrimrecPred fun p : (ℕ × ℕ) × ℕ ↦ p.1.2 ≤ p.1.1 :=
    Primrec.nat_le.comp hj hi
  have hnodeCoords : Primrec fun p : (ℕ × ℕ) × ℕ ↦
      if p.1.2 ≤ p.1.1 then
        (min p.1.1 p.1.2 + (p.2 + 1), p.1.2)
      else
        (p.1.1, min p.1.1 p.1.2 + (p.2 + 1)) :=
    Primrec.ite hle (Primrec.pair hk hj) (Primrec.pair hi hk)
  have hprevCoords : Primrec fun p : (ℕ × ℕ) × ℕ ↦
      if p.1.2 ≤ p.1.1 then
        (min p.1.1 p.1.2 + p.2, p.1.2)
      else
        (p.1.1, min p.1.1 p.1.2 + p.2) :=
    Primrec.ite hle (Primrec.pair hkprev hj) (Primrec.pair hi hkprev)
  have hnodeCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦
      Nat.pair
        (if p.1.2 ≤ p.1.1 then (min p.1.1 p.1.2 + (p.2 + 1), p.1.2)
         else (p.1.1, min p.1.1 p.1.2 + (p.2 + 1))).1
        (if p.1.2 ≤ p.1.1 then (min p.1.1 p.1.2 + (p.2 + 1), p.1.2)
         else (p.1.1, min p.1.1 p.1.2 + (p.2 + 1))).2 :=
    Primrec₂.natPair.comp (Primrec.fst.comp hnodeCoords) (Primrec.snd.comp hnodeCoords)
  have hprevCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦
      Nat.pair
        (if p.1.2 ≤ p.1.1 then (min p.1.1 p.1.2 + p.2, p.1.2)
         else (p.1.1, min p.1.1 p.1.2 + p.2)).1
        (if p.1.2 ≤ p.1.1 then (min p.1.1 p.1.2 + p.2, p.1.2)
         else (p.1.1, min p.1.1 p.1.2 + p.2)).2 :=
    Primrec₂.natPair.comp (Primrec.fst.comp hprevCoords) (Primrec.snd.comp hprevCoords)
  have hrule : Primrec fun p : (ℕ × ℕ) × ℕ ↦
      lineGridLookupCode.curry
        (Nat.pair
          (if p.1.2 ≤ p.1.1 then (min p.1.1 p.1.2 + p.2, p.1.2)
           else (p.1.1, min p.1.1 p.1.2 + p.2)).1
          (if p.1.2 ≤ p.1.1 then (min p.1.1 p.1.2 + p.2, p.1.2)
           else (p.1.1, min p.1.1 p.1.2 + p.2)).2) :=
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const lineGridLookupCode) hprevCode
  exact (primrec_encodedSingleInterventionEquiv_symm.comp
    (Primrec.pair hnodeCode (Primrec.pair hk hrule))).of_eq
    fun _ ↦ encodedSingleInterventionEquiv_symm_apply _

private lemma primrec_lineGridEncodedPlanCoords :
    Primrec fun ij : ℕ × ℕ ↦ lineGridEncodedPlanCoords ij.1 ij.2 := by
  have hdist : Primrec fun ij : ℕ × ℕ ↦ max ij.1 ij.2 - min ij.1 ij.2 :=
    Primrec.nat_sub.comp (Primrec.nat_max.comp Primrec.fst Primrec.snd)
      (Primrec.nat_min.comp Primrec.fst Primrec.snd)
  exact Primrec.list_map (Primrec.list_range.comp hdist) primrec_lineGridEncodedEntry

/-- The universal step function `lineGridStep` is Turing-computable (in fact primitive
recursive). -/
theorem computable_lineGridStep : Computable lineGridStep := by
  have hL : Primrec fun x : List Bool × ℕ × List Bool ↦ (decodeNatPairAdvice x.1).2 :=
    Primrec.snd.comp (primrec_decodeNatPairAdvice.comp Primrec.fst)
  have hij : Primrec fun x : List Bool × ℕ × List Bool ↦ Nat.unpair x.2.1 :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
  have hdist : Primrec fun x : List Bool × ℕ × List Bool ↦
      max (Nat.unpair x.2.1).1 (Nat.unpair x.2.1).2 -
        min (Nat.unpair x.2.1).1 (Nat.unpair x.2.1).2 :=
    Primrec.nat_sub.comp
      (Primrec.nat_max.comp (Primrec.fst.comp hij) (Primrec.snd.comp hij))
      (Primrec.nat_min.comp (Primrec.fst.comp hij) (Primrec.snd.comp hij))
  have hplan : Primrec fun x : List Bool × ℕ × List Bool ↦
      lineGridEncodedPlanCoords (Nat.unpair x.2.1).1 (Nat.unpair x.2.1).2 :=
    primrec_lineGridEncodedPlanCoords.comp hij
  have hstep : Primrec lineGridStep :=
    Primrec.ite (Primrec.nat_lt.comp hL hdist)
      (Primrec.const (Sum.inl none : SummarizationStep))
      (Primrec.sumInl.comp (Primrec.option_some.comp hplan))
  exact hstep.to_comp

private lemma lineGridEncodedEntry_eq_of_lt {N : ℕ} (u : GridNode N) {idx : ℕ}
    (hidx : idx < gridDiagDist u) :
    let k : Fin N :=
      ⟨min u.1.1 u.2.1 + (idx + 1),
        Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hidx; omega) (max_lt u.1.2 u.2.2)⟩
    lineGridEncodedEntry u.1.1 u.2.1 idx =
      ⟨Encodable.encode (lineGridPathNode u k), k.1,
        lineGridLookupCode.curry
          (Encodable.encode (lineGridStepTowardDiag (lineGridPathNode u k)))⟩ := by
  intro k
  by_cases hle : u.2.1 ≤ u.1.1
  · have hkle : u.2.1 ≤ k.1 := by
      dsimp [k]
      omega
    have hprev :
        lineGridStepTowardDiag (lineGridPathNode u k) =
          (⟨min u.1.1 u.2.1 + idx,
            Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hidx; omega) (max_lt u.1.2 u.2.2)⟩,
           u.2) := by
      rw [lineGridPathNode_of_le hle, lineGridStepTowardDiag,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hkle hnot]
      ext <;> simp [k]
    have hnode : lineGridPathNode u k = (k, u.2) := lineGridPathNode_of_le hle k
    ext
    · dsimp only [lineGridEncodedEntry]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, hnode]
      rfl
    · rfl
    · dsimp only [lineGridEncodedEntry]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, hprev]
      rfl
  · have hlt : u.1.1 < u.2.1 := Nat.lt_of_not_ge hle
    have hklt : ¬ k.1 ≤ u.1.1 := by
      dsimp [k]
      omega
    have hprev :
        lineGridStepTowardDiag (lineGridPathNode u k) =
          (u.1, ⟨min u.1.1 u.2.1 + idx,
            Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hidx; omega) (max_lt u.1.2 u.2.2)⟩) := by
      rw [lineGridPathNode_of_lt hlt, lineGridStepTowardDiag,
        ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hklt]
      ext <;> simp [k]
    have hnode : lineGridPathNode u k = (u.1, k) := lineGridPathNode_of_lt hlt k
    ext
    · dsimp only [lineGridEncodedEntry]
      rw [ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hle, hnode]
      rfl
    · rfl
    · dsimp only [lineGridEncodedEntry]
      rw [ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hle, hprev]
      rfl

/-- Realizing `lineGridEncodedPlan u` produces the exact same site set `lineGridPathSites u` as
`lineGridInterventionPlan u`. -/
@[simp, grind =]
theorem sites_toInterventionPlan_lineGridEncodedPlan {N : ℕ} (u : GridNode N) :
    (EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u)).sites =
      lineGridPathSites u := by
  rw [EncodedPlan.sites_toInterventionPlan]
  ext s
  simp only [lineGridEncodedPlan, lineGridEncodedPlanCoords, List.mem_toFinset,
    List.mem_filterMap, List.mem_map, List.mem_range, ← gridDiagDist_def,
    mem_lineGridPathSites_iff]
  constructor
  · rintro ⟨e, ⟨idx, hidx, rfl⟩, hs⟩
    rw [lineGridEncodedEntry_eq_of_lt u hidx] at hs
    simp only [Encodable.encodek, Option.map_some, Option.some.injEq] at hs
    refine ⟨⟨min u.1.1 u.2.1 + (idx + 1),
      Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hidx; omega) (max_lt u.1.2 u.2.2)⟩,
      ⟨by dsimp; omega, by dsimp; rw [gridDiagDist] at hidx; omega⟩, hs⟩
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    let idx := k.1 - min u.1.1 u.2.1 - 1
    have hidx : idx < gridDiagDist u := by
      dsimp [idx]
      rw [gridDiagDist]
      omega
    have hk_eq : min u.1.1 u.2.1 + (idx + 1) = k.1 := by
      dsimp [idx]
      omega
    refine ⟨lineGridEncodedEntry u.1.1 u.2.1 idx, ⟨idx, hidx, rfl⟩, ?_⟩
    rw [lineGridEncodedEntry_eq_of_lt u hidx]
    have hk_fin :
        (⟨min u.1.1 u.2.1 + (idx + 1),
          Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hidx; omega) (max_lt u.1.2 u.2.2)⟩ :
            Fin N) = k :=
      Fin.ext hk_eq
    rw [hk_fin]
    simp [Encodable.encodek]

/-- Realizing `lineGridEncodedPlan u` has cardinality `gridDiagDist u`. -/
@[simp, grind =]
theorem card_toInterventionPlan_lineGridEncodedPlan {N : ℕ} (u : GridNode N) :
    (EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u)).card =
      gridDiagDist u := by
  rw [InterventionPlan.card_def, sites_toInterventionPlan_lineGridEncodedPlan,
    card_lineGridPathSites]

/-- On every site in `lineGridPathSites u`, the realized replacement rule of
`lineGridEncodedPlan u` coincides with `(lineGridInterventionPlan u).replaceFun`. -/
theorem replaceFun_toInterventionPlan_lineGridEncodedPlan {N : ℕ} (u : GridNode N)
    {p : GridNode N × ℕ} (hp : p ∈ lineGridPathSites u) :
    (EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u)).replaceFun p =
      (lineGridInterventionPlan u).replaceFun p := by
  rcases (mem_lineGridPathSites_iff u p).mp hp with ⟨k, ⟨hk1, hk2⟩, rfl⟩
  let ep := lineGridEncodedPlan u
  let pred : EncodedSingleIntervention → Bool :=
    fun e ↦ e.nodeCode == Encodable.encode (lineGridPathNode u k) && e.time == k.1
  let idx := k.1 - min u.1.1 u.2.1 - 1
  have hidx : idx < gridDiagDist u := by
    dsimp [idx]
    rw [gridDiagDist]
    omega
  have hk_eq : min u.1.1 u.2.1 + (idx + 1) = k.1 := by
    dsimp [idx]
    omega
  have hk_fin :
      (⟨min u.1.1 u.2.1 + (idx + 1),
        Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hidx; omega) (max_lt u.1.2 u.2.2)⟩ :
          Fin N) = k :=
    Fin.ext hk_eq
  have hentry_mem : lineGridEncodedEntry u.1.1 u.2.1 idx ∈ ep := by
    simp only [ep, lineGridEncodedPlan, lineGridEncodedPlanCoords, List.mem_map, List.mem_range,
      ← gridDiagDist_def]
    exact ⟨idx, hidx, rfl⟩
  have hentry_pred : pred (lineGridEncodedEntry u.1.1 u.2.1 idx) = true := by
    rw [lineGridEncodedEntry_eq_of_lt u hidx, hk_fin]
    simp [pred]
  have hisSome : (ep.find? pred).isSome :=
    List.find?_isSome.mpr ⟨_, hentry_mem, hentry_pred⟩
  obtain ⟨e, he_find⟩ := Option.isSome_iff_exists.mp hisSome
  have he_mem : e ∈ ep := List.mem_of_find?_eq_some he_find
  have he_pred : pred e = true := List.find?_some he_find
  simp only [ep, lineGridEncodedPlan, lineGridEncodedPlanCoords, List.mem_map, List.mem_range,
    ← gridDiagDist_def] at he_mem
  rcases he_mem with ⟨idx', hidx', rfl⟩
  rw [lineGridEncodedEntry_eq_of_lt u hidx'] at he_pred
  simp only [pred, Bool.and_eq_true, beq_iff_eq] at he_pred
  have hk'_fin :
      (⟨min u.1.1 u.2.1 + (idx' + 1),
        Nat.lt_of_le_of_lt (by rw [gridDiagDist] at hidx'; omega) (max_lt u.1.2 u.2.2)⟩ :
          Fin N) = k :=
    Fin.ext he_pred.2
  ext st d
  rw [EncodedPlan.replaceFun_toInterventionPlan, replaceFun_lineGridInterventionPlan]
  change (match ep.find? pred with
    | some e => EncodedPlan.evalRule (lineGridGraph N) e.rule (lineGridPathNode u k) st d
    | none => st (lineGridPathNode u k)) =
    st (lineGridStepTowardDiag (lineGridPathNode u k))
  rw [he_find, lineGridEncodedEntry_eq_of_lt u hidx', hk'_fin]
  exact evalRule_curry_lineGridLookupCode
    (Or.inl (lineGridAdj_lineGridStepTowardDiag (lineGridPathNode u k))) st d

/-- Realizing `lineGridEncodedPlan u` induces the exact same intervened I/O trajectory map as
`lineGridInterventionPlan u`. -/
@[simp, grind =]
theorem lineGridIO_toInterventionPlan_lineGridEncodedPlan {N : ℕ} [NeZero N] (u : GridNode N) :
    lineGridIO N (EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u)) =
      lineGridIO N (lineGridInterventionPlan u) := by
  ext m t v
  simp only [lineGridIO_apply]
  exact congrFun
    ((lineGridCircuit N).stateAtIntervened_congr
      (sites_toInterventionPlan_lineGridEncodedPlan u)
      (fun p hp ↦ replaceFun_toInterventionPlan_lineGridEncodedPlan u
        (sites_toInterventionPlan_lineGridEncodedPlan u ▸ hp))
      (lineGridInput N m) t) v

/-- Realizing `lineGridEncodedPlan u` is a minimal-cardinality intervention achieving
`lineGridTargetFamily N u`. -/
theorem isMinimalInterventionFor_toInterventionPlan_lineGridEncodedPlan {N : ℕ} [NeZero N]
    (u : GridNode N) :
    IsMinimalInterventionFor (lineGridIO N) (lineGridTargetFamily N u)
      (EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u)) := by
  rw [isMinimalInterventionFor_iff, lineGridIO_toInterventionPlan_lineGridEncodedPlan,
    card_toInterventionPlan_lineGridEncodedPlan]
  exact ⟨lineGridIO_lineGridInterventionPlan_mem u,
    fun _ hZ' ↦ gridDiagDist_le_card_of_mem_lineGridTargetFamily hZ'⟩

/-- Encoded summarization Turing machine for the $N \times N$ line-communication grid with
intervention budget `L`, pairing the universal step code
`SummarizationMachine.codeOfComputableStep computable_lineGridStep` with `O(log N)`-bit advice
`encodeNatPairAdvice N (min L N)`. -/
noncomputable def lineGridSummarization (N L : ℕ) : SummarizationMachine :=
  ⟨SummarizationMachine.codeOfComputableStep computable_lineGridStep,
    encodeNatPairAdvice N (min L N)⟩

/-- Universal constant bit overhead from the encoded program of `lineGridStep`. -/
noncomputable def lineGridProgConst : ℕ :=
  2 * Nat.clog 2
    (Encodable.encode (SummarizationMachine.codeOfComputableStep computable_lineGridStep) + 1) + 2

/-- Explicit $O(\log N)$ bit-length bound for `lineGridSummarization N L`, strictly independent of
the intervention budget `L`. -/
noncomputable def lineGridBitBound (N : ℕ) : ℕ :=
  lineGridProgConst + 3 * Nat.clog 2 (N + 1)

/-- For every grid size `N` and every intervention budget `L`,
`(lineGridSummarization N L).bitLength` is bounded by `lineGridBitBound N = O(log N)`. -/
theorem bitLength_lineGridSummarization_le (N L : ℕ) :
    (lineGridSummarization N L).bitLength ≤ lineGridBitBound N := by
  rw [lineGridSummarization, SummarizationMachine.bitLength_eq, length_encodeNatPairAdvice,
    lineGridBitBound, lineGridProgConst]
  dsimp only
  have hmono : Nat.clog 2 (min L N + 1) ≤ Nat.clog 2 (N + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.min_le_right L N) 1)
  omega

private lemma gridDiagDist_lt {N : ℕ} (u : GridNode N) : gridDiagDist u < N := by
  have hmax : max u.1.1 u.2.1 < N := max_lt u.1.2 u.2.2
  rw [gridDiagDist]
  omega

private lemma lineGridStep_encode_of_le {N L : ℕ} {u : GridNode N}
    (hle : gridDiagDist u ≤ L) :
    lineGridStep (encodeNatPairAdvice N (min L N), Encodable.encode u, []) =
      .inl (some (lineGridEncodedPlan u)) := by
  have hltN : gridDiagDist u < N := gridDiagDist_lt u
  have hmin : ¬ min L N < gridDiagDist u := by omega
  have henc : Encodable.encode u = Nat.pair u.1.1 u.2.1 := by rfl
  rw [henc]
  simp only [lineGridStep, decodeNatPairAdvice_encodeNatPairAdvice, Nat.unpair_pair,
    ← gridDiagDist_def, hmin, ↓reduceIte, lineGridEncodedPlan]

private lemma lineGridStep_encode_of_not_le {N L : ℕ} {u : GridNode N}
    (hnotle : ¬ gridDiagDist u ≤ L) :
    lineGridStep (encodeNatPairAdvice N (min L N), Encodable.encode u, []) = .inl none := by
  have hmin : min L N < gridDiagDist u := by omega
  have henc : Encodable.encode u = Nat.pair u.1.1 u.2.1 := by rfl
  rw [henc]
  simp only [lineGridStep, decodeNatPairAdvice_encodeNatPairAdvice, Nat.unpair_pair,
    ← gridDiagDist_def, hmin, ↓reduceIte]

/-- Zero-query operational evaluation of `lineGridSummarization N L` on destination node `u` when
`gridDiagDist u ≤ L`. -/
theorem evalWithOracle_lineGridSummarization_of_le {N L : ℕ}
    (oracle : InterventionOracle (lineGridGraph N) ℕ (GridNode N)) {u : GridNode N}
    (hle : gridDiagDist u ≤ L) :
    (lineGridSummarization N L).evalWithOracle (lineGridGraph N) oracle 0 u =
      Part.some
        (some (EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u))) := by
  simpa [lineGridSummarization] using
    SummarizationMachine.evalWithOracle_zero_of_computableStep (lineGridGraph N) oracle
      computable_lineGridStep (encodeNatPairAdvice N (min L N)) u (some (lineGridEncodedPlan u))
      (lineGridStep_encode_of_le hle)

/-- Zero-query operational evaluation of `lineGridSummarization N L` on destination node `u` when
`¬ gridDiagDist u ≤ L`. -/
theorem evalWithOracle_lineGridSummarization_of_not_le {N L : ℕ}
    (oracle : InterventionOracle (lineGridGraph N) ℕ (GridNode N)) {u : GridNode N}
    (hnotle : ¬ gridDiagDist u ≤ L) :
    (lineGridSummarization N L).evalWithOracle (lineGridGraph N) oracle 0 u =
      Part.some none := by
  simpa [lineGridSummarization] using
    SummarizationMachine.evalWithOracle_zero_of_computableStep (lineGridGraph N) oracle
      computable_lineGridStep (encodeNatPairAdvice N (min L N)) u none
      (lineGridStep_encode_of_not_le hnotle)

/-- For every nonempty grid size `N` (`[NeZero N]`), intervention budget `L`, and intervention
oracle, `lineGridSummarization N L` $(\mathcal{H}, L, \mathrm{lineGridBitBound}\,N, 0)$-reverse
engineers the $N \times N$ line-communication circuit with $O(\log N)$ bits and $0$ oracle
queries. -/
theorem isReverseEngineered_lineGrid (N : ℕ) [NeZero N] (L : ℕ)
    (oracle : InterventionOracle (lineGridGraph N) ℕ (GridNode N)) :
    IsReverseEngineered (lineGridIO N) (lineGridTargetFamily N) L
      (lineGridBitBound N) 0 oracle (lineGridSummarization N L) := by
  rw [isReverseEngineered_iff, isMinimalReverseEngineered_iff]
  refine ⟨bitLength_lineGridSummarization_le N L, fun u ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨Z, -, hZcard, hZmem⟩
    have hdist : gridDiagDist u ≤ L :=
      le_trans (gridDiagDist_le_card_of_mem_lineGridTargetFamily hZmem) hZcard
    refine ⟨EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u),
      evalWithOracle_lineGridSummarization_of_le oracle hdist, ?_,
      (isMinimalInterventionFor_toInterventionPlan_lineGridEncodedPlan
        u).to_isMinimalEncodedInterventionFor (isEncodedInterventionPlan_toInterventionPlan _ _)⟩
    simpa using hdist
  · intro hno
    have hnotle : ¬ gridDiagDist u ≤ L := fun hdist ↦
      hno ⟨EncodedPlan.toInterventionPlan (lineGridGraph N) ℕ (lineGridEncodedPlan u),
        isEncodedInterventionPlan_toInterventionPlan _ _,
        by rw [card_toInterventionPlan_lineGridEncodedPlan]; exact hdist,
        by rw [lineGridIO_toInterventionPlan_lineGridEncodedPlan]
           exact lineGridIO_lineGridInterventionPlan_mem u⟩
    exact evalWithOracle_lineGridSummarization_of_not_le oracle hnotle

/-- Concrete $4 \times 4$ off-diagonal verification: routing communication from `(0, 0)` to corner
node `(3, 0)` requires a minimal intervention plan of cardinality `3`, so budget `L = 2` halts with
`none` while budget `L = 3` halts with the realized `3`-site routing plan. -/
theorem lineGrid4_offDiag_minimal_check
    (oracle : InterventionOracle (lineGridGraph 4) ℕ (GridNode 4)) :
    let u : GridNode 4 := ((3 : Fin 4), (0 : Fin 4))
    let Z_u := EncodedPlan.toInterventionPlan (lineGridGraph 4) ℕ (lineGridEncodedPlan u)
    Z_u.card = 3 ∧
      IsMinimalInterventionFor (lineGridIO 4) (lineGridTargetFamily 4 u) Z_u ∧
      (∀ Z : InterventionPlan (lineGridGraph 4) ℕ,
        lineGridIO 4 Z ∈ lineGridTargetFamily 4 u → 3 ≤ Z.card) ∧
      (lineGridSummarization 4 2).evalWithOracle (lineGridGraph 4) oracle 0 u =
        Part.some none ∧
      (lineGridSummarization 4 3).evalWithOracle (lineGridGraph 4) oracle 0 u =
        Part.some (some Z_u) := by
  dsimp only
  have hdist : gridDiagDist ((3 : Fin 4), (0 : Fin 4)) = 3 := by
    simp [gridDiagDist]
  refine ⟨?_, isMinimalInterventionFor_toInterventionPlan_lineGridEncodedPlan _,
    fun Z hZ ↦ ?_, ?_, ?_⟩
  · rw [card_toInterventionPlan_lineGridEncodedPlan, hdist]
  · rw [← hdist]
    exact gridDiagDist_le_card_of_mem_lineGridTargetFamily hZ
  · exact evalWithOracle_lineGridSummarization_of_not_le oracle (by rw [hdist]; omega)
  · exact evalWithOracle_lineGridSummarization_of_le oracle (by rw [hdist])

end Papers.arxiv_2110_00889

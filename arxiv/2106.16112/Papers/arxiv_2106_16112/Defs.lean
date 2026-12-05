module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Clustering with Missing Values (`arXiv:2106.16112`)

This module defines the fundamental mathematical objects of Braverman, Jiang, Krauthgamer, and Wu,
*Coresets for Clustering with Missing Values* (`arXiv:2106.16112`), Sections 2 and 3:

## Main definitions

- `MissingPoint`: a point in `ℝ_?^d = (ℝ ∪ {?})^d`, represented as `Fin d → Option ℝ`.
- `presentCoords`: the set `I_x ⊆ Fin d` of non-missing coordinates of `x`.
- `IsJPoint`: a point with at most `j` missing coordinates (`|I_x| ≥ d - j`).
- `missingDist`, `centerDist`, `inducedDist`, `distToSet`: pairwise, center, `I`-induced, and
  point-to-center-set distances evaluated on available coordinates.
- `clusteringCost`, `weightedClusteringCost`: the `(k, z)`-clustering objective (Definition 2.1).
- `IsEpsCoreset`: an `ε`-coreset for `(k, z)`-clustering (Definition 2.2).
- `sensitivity`: the sensitivity `σ⋆_x` of a point `x ∈ X`
  (Equation `\label{eqn:sensitivity_full}`).
- `weightedBall`, `HasShatteringDimBound`, `weightedShatteringDim`, `maxShatteringDim`: weighted
  shattering dimension `sdim_v` and `sdim_max` (Definition 3.1).
- `IsKCenterCoreset`, `IsMetricKCenterCoreset`: `α`-coresets for `k`-Center on `ℝ_?^d` and on
  general pseudo-metric spaces (`main.tex:600-609`).
- `restrictPoint`, `restrictCenter`, `restrictDataset`, `preimageRestrict`: `I`-restricted points,
  datasets, and inverse images (`main.tex:752-761`).
- `IsJKDFamily`, `IsStrongJKDFamily`: `(j, k, d)`-families of coordinate subsets (Definition
  3.6, together with the `|J| ≤ j, |K| ≤ k` variant equivalent when
  `j + k ≤ d`).
-/

public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2106_16112

/-! ### Points with missing values and distances -/

/-- A point in `ℝ_?^d = (ℝ ∪ {?})^d`, where `none` represents a missing coordinate (`?`) and
`some r` represents a real coordinate `r`. -/
abbrev MissingPoint (d : ℕ) : Type := Fin d → Option ℝ

/-- Embed a full center `c ∈ ℝ^d` into `ℝ_?^d` with no missing coordinates. -/
@[expose] def ofEuclidean {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) : MissingPoint d :=
  fun i ↦ some (c.ofLp i)

/-- The set `I_x = {i ∈ Fin d | x i ≠ none}` of available (non-missing) coordinates of `x`. -/
def presentCoords {d : ℕ} (x : MissingPoint d) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ (x i).isSome

/-- The set of missing coordinates of `x`. -/
def missingCoords {d : ℕ} (x : MissingPoint d) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ (x i).isNone

/-- Membership in `presentCoords x`. -/
@[simp] theorem mem_presentCoords {d : ℕ} {x : MissingPoint d} {i : Fin d} :
    i ∈ presentCoords x ↔ (x i).isSome = true := by
  simp [presentCoords]

/-- Membership in `presentCoords x` in terms of `≠ none`. -/
theorem mem_presentCoords_iff_ne_none {d : ℕ} {x : MissingPoint d} {i : Fin d} :
    i ∈ presentCoords x ↔ x i ≠ none := by
  simp [presentCoords, Option.isSome_iff_ne_none]

/-- Membership in `missingCoords x`. -/
@[simp] theorem mem_missingCoords {d : ℕ} {x : MissingPoint d} {i : Fin d} :
    i ∈ missingCoords x ↔ x i = none := by
  simp [missingCoords, Option.isNone_iff_eq_none]

/-- `presentCoords x` and `missingCoords x` partition `Finset.univ`. -/
theorem card_presentCoords_add_card_missingCoords {d : ℕ} (x : MissingPoint d) :
    (presentCoords x).card + (missingCoords x).card = d := by
  have hdisj : Disjoint (presentCoords x) (missingCoords x) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    rw [mem_presentCoords_iff_ne_none] at hi
    rw [mem_missingCoords] at hm
    exact hi hm
  have hunion : presentCoords x ∪ missingCoords x = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_presentCoords_iff_ne_none, mem_missingCoords, Finset.mem_univ,
      iff_true]
    exact ne_or_eq (x i) none
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- `missingCoords x` is the complement of `presentCoords x`. -/
theorem missingCoords_eq_compl {d : ℕ} (x : MissingPoint d) :
    missingCoords x = (presentCoords x)ᶜ := by
  ext i
  simp [Option.isSome_iff_ne_none]

/-- A point `x ∈ ℝ_?^d` is a `j`-point if it has at most `j` missing coordinates (`|I_x| ≥ d - j`).
-/
def IsJPoint {d : ℕ} (j : ℕ) (x : MissingPoint d) : Prop :=
  (missingCoords x).card ≤ j

/-- Characterization of `IsJPoint` via missing-coordinate count. -/
theorem isJPoint_iff {d j : ℕ} {x : MissingPoint d} :
    IsJPoint j x ↔ (missingCoords x).card ≤ j := by exact Iff.rfl

/-- Characterization of `IsJPoint` via `|I_x| ≥ d - j`. -/
theorem isJPoint_iff_sub_le_card_presentCoords {d j : ℕ} {x : MissingPoint d} :
    IsJPoint j x ↔ d - j ≤ (presentCoords x).card := by
  have h := card_presentCoords_add_card_missingCoords x
  unfold IsJPoint
  omega

/-- Coordinate value of `x` at `i`, defaulting to `0` when missing (only evaluated for
`i ∈ presentCoords x`). -/
def coordVal {d : ℕ} (x : MissingPoint d) (i : Fin d) : ℝ :=
  (x i).getD 0

@[simp] theorem coordVal_of_some {d : ℕ} {x : MissingPoint d} {i : Fin d} {r : ℝ}
    (hx : x i = some r) : coordVal x i = r := by
  simp [coordVal, hx]

/-- The `I`-induced distance `dist_I(p, q) = √(∑_{i ∈ I} (p_i - q_i)^2)` on a subset
`I ⊆ Fin d`. -/
noncomputable def inducedDist {d : ℕ} (I : Finset (Fin d)) (x y : MissingPoint d) : ℝ :=
  Real.sqrt (∑ i ∈ I, (coordVal x i - coordVal y i) ^ 2)

/-- The missing-values distance `dist(x, y) = √(∑_{i ∈ I_x ∩ I_y} (x_i - y_i)^2)`. -/
noncomputable def missingDist {d : ℕ} (x y : MissingPoint d) : ℝ :=
  inducedDist (presentCoords x ∩ presentCoords y) x y

/-- Distance from a point `x ∈ ℝ_?^d` to a full center `c ∈ ℝ^d`, evaluated on `I_x`. -/
noncomputable def centerDist {d : ℕ} (x : MissingPoint d) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ i ∈ presentCoords x, (coordVal x i - c.ofLp i) ^ 2)

/-- `I`-induced distance from a point `x ∈ ℝ_?^d` to a full center `c ∈ ℝ^d`. -/
noncomputable def inducedCenterDist {d : ℕ} (I : Finset (Fin d)) (x : MissingPoint d)
    (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ i ∈ I, (coordVal x i - c.ofLp i) ^ 2)

/-- `centerDist` agrees with `missingDist` against `ofEuclidean c`. -/
theorem centerDist_eq_missingDist {d : ℕ} (x : MissingPoint d) (c : EuclideanSpace ℝ (Fin d)) :
    centerDist x c = missingDist x (ofEuclidean c) := by
  have hI : presentCoords x ∩ presentCoords (ofEuclidean c) = presentCoords x := by
    ext i
    simp [ofEuclidean]
  unfold centerDist missingDist inducedDist
  rw [hI]
  rfl

@[simp] theorem inducedDist_nonneg {d : ℕ} (I : Finset (Fin d)) (x y : MissingPoint d) :
    0 ≤ inducedDist I x y :=
  Real.sqrt_nonneg _

@[simp] theorem missingDist_nonneg {d : ℕ} (x y : MissingPoint d) : 0 ≤ missingDist x y :=
  Real.sqrt_nonneg _

@[simp] theorem centerDist_nonneg {d : ℕ} (x : MissingPoint d) (c : EuclideanSpace ℝ (Fin d)) :
    0 ≤ centerDist x c :=
  Real.sqrt_nonneg _

@[simp] theorem inducedCenterDist_nonneg {d : ℕ} (I : Finset (Fin d)) (x : MissingPoint d)
    (c : EuclideanSpace ℝ (Fin d)) : 0 ≤ inducedCenterDist I x c :=
  Real.sqrt_nonneg _

/-- Squared center distance identity. -/
theorem centerDist_sq {d : ℕ} (x : MissingPoint d) (c : EuclideanSpace ℝ (Fin d)) :
    centerDist x c ^ 2 = ∑ i ∈ presentCoords x, (coordVal x i - c.ofLp i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `centerDist` vanishes when `x` has no available coordinates. -/
theorem centerDist_eq_zero_of_presentCoords_empty {d : ℕ} {x : MissingPoint d}
    (h : presentCoords x = ∅) (c : EuclideanSpace ℝ (Fin d)) : centerDist x c = 0 := by
  unfold centerDist
  rw [h, Finset.sum_empty, Real.sqrt_zero]

/-- Each coordinate difference on `presentCoords x` is bounded by `centerDist x c`. -/
theorem abs_sub_le_centerDist {d : ℕ} {x : MissingPoint d} {i : Fin d} (hi : i ∈ presentCoords x)
    (c : EuclideanSpace ℝ (Fin d)) : |coordVal x i - c.ofLp i| ≤ centerDist x c := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold centerDist
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j ↦ (coordVal x j - c.ofLp j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hi)

/-- Squared `I`-induced center distance identity. -/
theorem inducedCenterDist_sq {d : ℕ} (I : Finset (Fin d)) (x : MissingPoint d)
    (c : EuclideanSpace ℝ (Fin d)) :
    inducedCenterDist I x c ^ 2 = ∑ i ∈ I, (coordVal x i - c.ofLp i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Monotonicity of `inducedCenterDist` with respect to coordinate subsets. -/
theorem inducedCenterDist_mono {d : ℕ} {I J : Finset (Fin d)} (hIJ : I ⊆ J) (x : MissingPoint d)
    (c : EuclideanSpace ℝ (Fin d)) :
    inducedCenterDist I x c ≤ inducedCenterDist J x c := by
  unfold inducedCenterDist
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hIJ fun _ _ _ ↦ sq_nonneg _)

/-- `inducedCenterDist I x c ≤ centerDist x c` whenever `I ⊆ presentCoords x`. -/
theorem inducedCenterDist_le_centerDist {d : ℕ} {I : Finset (Fin d)} {x : MissingPoint d}
    (hI : I ⊆ presentCoords x) (c : EuclideanSpace ℝ (Fin d)) :
    inducedCenterDist I x c ≤ centerDist x c := by
  exact inducedCenterDist_mono hI x c

/-- Each coordinate term is bounded by `inducedCenterDist`. -/
theorem abs_sub_le_inducedCenterDist {d : ℕ} {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I)
    (x : MissingPoint d) (c : EuclideanSpace ℝ (Fin d)) :
    |coordVal x i - c.ofLp i| ≤ inducedCenterDist I x c := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold inducedCenterDist
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j ↦ (coordVal x j - c.ofLp j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hi)

/-- Distance from `x ∈ ℝ_?^d` to a nonempty center set `C ⊂ ℝ^d`, defined as
`min_{c ∈ C} dist(x, c)` (and `0` if `C = ∅`, guarded by `C.Nonempty` in all theorems). -/
noncomputable def distToSet {d : ℕ} (x : MissingPoint d)
    (C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hC : C.Nonempty then C.inf' hC (fun c ↦ centerDist x c) else 0

/-- `distToSet` is always nonnegative. -/
@[simp] theorem distToSet_nonneg {d : ℕ} (x : MissingPoint d)
    (C : Finset (EuclideanSpace ℝ (Fin d))) : 0 ≤ distToSet x C := by
  unfold distToSet
  split_ifs with hC
  · exact Finset.le_inf' hC _ fun c _ ↦ centerDist_nonneg x c
  · exact le_rfl

/-- `distToSet x C ≤ centerDist x c` for every `c ∈ C`. -/
theorem distToSet_le_centerDist {d : ℕ} {x : MissingPoint d}
    {C : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ C) :
    distToSet x C ≤ centerDist x c := by
  have hC : C.Nonempty := ⟨c, hc⟩
  unfold distToSet
  simp only [hC, ↓reduceDIte]
  exact Finset.inf'_le _ hc

/-- `r ≤ distToSet x C` iff `r ≤ centerDist x c` for all `c ∈ C` (when `C.Nonempty`). -/
theorem le_distToSet_iff {d : ℕ} {x : MissingPoint d} {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC : C.Nonempty) {r : ℝ} :
    r ≤ distToSet x C ↔ ∀ c ∈ C, r ≤ centerDist x c := by
  unfold distToSet
  simp only [hC, ↓reduceDIte, Finset.le_inf'_iff]

/-- `r < distToSet x C` iff `r < centerDist x c` for all `c ∈ C` (when `C.Nonempty`). -/
theorem lt_distToSet_iff {d : ℕ} {x : MissingPoint d} {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC : C.Nonempty) {r : ℝ} :
    r < distToSet x C ↔ ∀ c ∈ C, r < centerDist x c := by
  unfold distToSet
  simp only [hC, ↓reduceDIte, Finset.lt_inf'_iff]

/-- There exists a nearest center `c ∈ C` attaining `distToSet x C`. -/
theorem exists_centerDist_eq_distToSet {d : ℕ} (x : MissingPoint d)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    ∃ c ∈ C, centerDist x c = distToSet x C := by
  unfold distToSet
  simp only [hC, ↓reduceDIte]
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hC (fun c ↦ centerDist x c)
  exact ⟨c, hc, hmin.symm⟩

/-- `I`-induced distance from `x` to a center set `C`. -/
noncomputable def inducedDistToSet {d : ℕ} (I : Finset (Fin d)) (x : MissingPoint d)
    (C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hC : C.Nonempty then C.inf' hC (fun c ↦ inducedCenterDist I x c) else 0

theorem inducedDistToSet_le_distToSet {d : ℕ} {I : Finset (Fin d)} {x : MissingPoint d}
    (hI : I ⊆ presentCoords x) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    inducedDistToSet I x C ≤ distToSet x C := by
  unfold inducedDistToSet distToSet
  split_ifs with hC
  · obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hC (fun c ↦ centerDist x c)
    rw [hmin]
    exact (Finset.inf'_le (f := fun c ↦ inducedCenterDist I x c) hc).trans
      (inducedCenterDist_le_centerDist hI c)
  · exact le_rfl

/-! ### `(k, z)`-Clustering, coresets, and sensitivity -/

/-- **Definition 2.1**: The `(k, z)`-clustering objective
`cost_z(X, C) = ∑_{x ∈ X} dist(x, C)^z`. -/
noncomputable def clusteringCost {d : ℕ} (z : ℝ) (X : Finset (MissingPoint d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ x ∈ X, distToSet x C ^ z

theorem clusteringCost_eq_sum {d : ℕ} (z : ℝ) (X : Finset (MissingPoint d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) :
    clusteringCost z X C = ∑ x ∈ X, distToSet x C ^ z := by rfl

/-- Weighted `(k, z)`-clustering cost `∑_{x ∈ S} w(x) · dist(x, C)^z`. -/
noncomputable def weightedClusteringCost {d : ℕ} (z : ℝ) (S : Finset (MissingPoint d))
    (w : MissingPoint d → ℝ) (C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ x ∈ S, w x * distToSet x C ^ z

theorem weightedClusteringCost_eq_sum {d : ℕ} (z : ℝ) (S : Finset (MissingPoint d))
    (w : MissingPoint d → ℝ) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    weightedClusteringCost z S w C = ∑ x ∈ S, w x * distToSet x C ^ z := by rfl

@[simp] theorem clusteringCost_nonneg {d : ℕ} (z : ℝ) (X : Finset (MissingPoint d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) : 0 ≤ clusteringCost z X C :=
  Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (distToSet_nonneg x C) z

theorem weightedClusteringCost_nonneg {d : ℕ} (z : ℝ) {S : Finset (MissingPoint d)}
    {w : MissingPoint d → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ weightedClusteringCost z S w C :=
  Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (Real.rpow_nonneg (distToSet_nonneg x C) z)

/-- **Definition 2.2**: A weighted subset `(S, w)` with `S ⊆ X` and
nonnegative weights `w` is an `ε`-coreset for `(k, z)`-clustering of `X` if for every `k`-subset
`C ⊂ ℝ^d`, `∑_{x ∈ S} w(x) dist(x, C)^z ∈ [(1 - ε) cost_z(X, C), (1 + ε) cost_z(X, C)]`. -/
def IsEpsCoreset {d : ℕ} (k : ℕ) (z ε : ℝ) (X S : Finset (MissingPoint d))
    (w : MissingPoint d → ℝ) : Prop :=
  S ⊆ X ∧ (∀ x ∈ S, 0 ≤ w x) ∧
    ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
      (1 - ε) * clusteringCost z X C ≤ weightedClusteringCost z S w C ∧
        weightedClusteringCost z S w C ≤ (1 + ε) * clusteringCost z X C

/-- Characterization of `IsEpsCoreset`. -/
theorem isEpsCoreset_iff {d k : ℕ} {z ε : ℝ} {X S : Finset (MissingPoint d)}
    {w : MissingPoint d → ℝ} :
    IsEpsCoreset k z ε X S w ↔
      S ⊆ X ∧ (∀ x ∈ S, 0 ≤ w x) ∧
        ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
          (1 - ε) * clusteringCost z X C ≤ weightedClusteringCost z S w C ∧
            weightedClusteringCost z S w C ≤ (1 + ε) * clusteringCost z X C := by
  exact Iff.rfl

/-- Characterization of `IsEpsCoreset` via absolute error `|wcost - cost| ≤ ε · cost`. -/
theorem isEpsCoreset_iff_abs {d : ℕ} {k : ℕ} {z ε : ℝ} {X S : Finset (MissingPoint d)}
    {w : MissingPoint d → ℝ} :
    IsEpsCoreset k z ε X S w ↔
      S ⊆ X ∧ (∀ x ∈ S, 0 ≤ w x) ∧
        ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
          |weightedClusteringCost z S w C - clusteringCost z X C| ≤ ε * clusteringCost z X C := by
  unfold IsEpsCoreset
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun C _ ↦ ?_
  rw [abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Sensitivity**:
`σ⋆_x := sup_{C ⊂ ℝ^d, |C| = k} dist(x, C)^z / cost_z(X, C)` (taken over all `k`-sets `C` with
positive clustering cost; `0` if no such `C` exists). -/
noncomputable def sensitivity {d : ℕ} (k : ℕ) (z : ℝ) (X : Finset (MissingPoint d))
    (x : MissingPoint d) : ℝ :=
  sSup ((fun C : Finset (EuclideanSpace ℝ (Fin d)) ↦
    distToSet x C ^ z / clusteringCost z X C) ''
      {C | C.card = k ∧ 0 < clusteringCost z X C})

/-- Every ratio `dist(x, C)^z / cost_z(X, C)` for `x ∈ X` is in `[0, 1]`. -/
theorem ratio_le_one {d : ℕ} {z : ℝ} {X : Finset (MissingPoint d)} {x : MissingPoint d}
    (hx : x ∈ X) {C : Finset (EuclideanSpace ℝ (Fin d))} (hpos : 0 < clusteringCost z X C) :
    distToSet x C ^ z / clusteringCost z X C ≤ 1 := by
  rw [div_le_one hpos]
  exact Finset.single_le_sum (f := fun y ↦ distToSet y C ^ z)
    (fun y _ ↦ Real.rpow_nonneg (distToSet_nonneg y C) z) hx

/-- Sensitivity is nonneg and bounded above by `1` for `x ∈ X`. -/
theorem sensitivity_nonneg {d : ℕ} (k : ℕ) (z : ℝ) (X : Finset (MissingPoint d))
    (x : MissingPoint d) : 0 ≤ sensitivity k z X x := by
  unfold sensitivity
  apply Real.sSup_nonneg
  rintro _ ⟨C, ⟨_, hpos⟩, rfl⟩
  exact div_nonneg (Real.rpow_nonneg (distToSet_nonneg x C) z) hpos.le

/-- `dist(x, C)^z / cost_z(X, C) ≤ sensitivity k z X x` whenever `x ∈ X`, `|C| = k`, and
`0 < cost_z(X, C)`. -/
theorem ratio_le_sensitivity {d : ℕ} {k : ℕ} {z : ℝ} {X : Finset (MissingPoint d)}
    {x : MissingPoint d} (hx : x ∈ X) {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC : C.card = k) (hpos : 0 < clusteringCost z X C) :
    distToSet x C ^ z / clusteringCost z X C ≤ sensitivity k z X x := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨C', ⟨_, hpos'⟩, rfl⟩
    exact ratio_le_one hx hpos'
  · exact ⟨C, ⟨hC, hpos⟩, rfl⟩

/-- `sensitivity k z X x ≤ b` iff every positive-cost `k`-center set satisfies
`dist(x, C)^z / cost_z(X, C) ≤ b` (for `0 ≤ b`). -/
theorem sensitivity_le_iff {d : ℕ} {k : ℕ} {z : ℝ} {X : Finset (MissingPoint d)}
    {x : MissingPoint d} (hx : x ∈ X) {b : ℝ} (hb : 0 ≤ b) :
    sensitivity k z X x ≤ b ↔
      ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k → 0 < clusteringCost z X C →
        distToSet x C ^ z / clusteringCost z X C ≤ b := by
  constructor
  · intro h C hC hpos
    exact (ratio_le_sensitivity hx hC hpos).trans h
  · intro h
    unfold sensitivity
    apply Real.sSup_le
    · rintro _ ⟨C, ⟨hC, hpos⟩, rfl⟩
      exact h C hC hpos
    · exact hb

/-! ### Weighted shattering dimension (Definition 3.1) -/

/-- Weighted metric ball `B^H_v(c, r) = {x ∈ H | v(x) · dist(x, c) ≤ r}` restricted to a finite
set `H ⊂ ℝ_?^d`. -/
noncomputable def weightedBall {d : ℕ} (v : MissingPoint d → ℝ≥0) (H : Finset (MissingPoint d))
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (MissingPoint d) := by
  classical
  exact H.filter fun x ↦ (v x : ℝ) * centerDist x c ≤ r

/-- Membership in `weightedBall`. -/
@[simp] theorem mem_weightedBall {d : ℕ} {v : MissingPoint d → ℝ≥0} {H : Finset (MissingPoint d)}
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} {x : MissingPoint d} :
    x ∈ weightedBall v H c r ↔ x ∈ H ∧ (v x : ℝ) * centerDist x c ≤ r := by
  classical
  simp [weightedBall]

/-- The finite collection of all weighted balls on `H` with center `c ∈ ℝ^d` and radius `r ≥ 0`. -/
noncomputable def weightedBallFamily {d : ℕ} (v : MissingPoint d → ℝ≥0)
    (H : Finset (MissingPoint d)) : Finset (Finset (MissingPoint d)) := by
  classical
  exact H.powerset.filter fun B ↦
    ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r ∧ weightedBall v H c r = B

/-- Membership in `weightedBallFamily`. -/
theorem mem_weightedBallFamily {d : ℕ} {v : MissingPoint d → ℝ≥0} {H B : Finset (MissingPoint d)} :
    B ∈ weightedBallFamily v H ↔
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r ∧ weightedBall v H c r = B := by
  classical
  simp only [weightedBallFamily, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨c, r, _, rfl⟩
  intro x hx
  exact (mem_weightedBall.1 hx).1

/-- Predicate expressing that `t` is a valid shattering dimension upper bound for weight `v`:
for every `H ⊂ ℝ_?^d` with `|H| ≥ 2`, `|{B^H_v(c, r) : c ∈ ℝ^d, r ≥ 0}| ≤ |H|^t`. -/
def HasShatteringDimBound {d : ℕ} (v : MissingPoint d → ℝ≥0) (t : ℕ) : Prop :=
  ∀ H : Finset (MissingPoint d), 2 ≤ H.card → (weightedBallFamily v H).card ≤ H.card ^ t

/-- Characterization of `HasShatteringDimBound`. -/
theorem hasShatteringDimBound_iff {d t : ℕ} {v : MissingPoint d → ℝ≥0} :
    HasShatteringDimBound v t ↔
      ∀ H : Finset (MissingPoint d), 2 ≤ H.card → (weightedBallFamily v H).card ≤ H.card ^ t := by
  exact Iff.rfl

/-- **Definition 3.1**: The weighted shattering dimension
`sdim_v(ℝ_?^d)`, defined as the infimum of all `t : ℕ` satisfying `HasShatteringDimBound v t`. -/
noncomputable def weightedShatteringDim {d : ℕ} (v : MissingPoint d → ℝ≥0) : ℕ∞ :=
  sInf {(t : ℕ∞) | ∃ n : ℕ, (n : ℕ∞) = t ∧ HasShatteringDimBound v n}

/-- **Definition 3.1**: The uniform weighted shattering dimension
`sdim_max(ℝ_?^d) = sup_{v : ℝ_?^d → ℝ_+} sdim_v(ℝ_?^d)`. -/
noncomputable def maxShatteringDim (d : ℕ) : ℕ∞ :=
  ⨆ v : MissingPoint d → ℝ≥0, weightedShatteringDim v

/-- If `HasShatteringDimBound v t` holds, then `weightedShatteringDim v ≤ t`. -/
theorem weightedShatteringDim_le_of_bound {d t : ℕ} {v : MissingPoint d → ℝ≥0}
    (h : HasShatteringDimBound v t) : weightedShatteringDim v ≤ t :=
  sInf_le ⟨t, rfl, h⟩

/-- If `HasShatteringDimBound v t` holds for all `v`, then `maxShatteringDim d ≤ t`. -/
theorem maxShatteringDim_le_of_bound {d t : ℕ}
    (h : ∀ v : MissingPoint d → ℝ≥0, HasShatteringDimBound v t) :
    maxShatteringDim d ≤ t :=
  iSup_le fun v ↦ weightedShatteringDim_le_of_bound (h v)

/-- If `maxShatteringDim d ≤ t`, then `HasShatteringDimBound v t` holds for every `v`. -/
theorem hasShatteringDimBound_of_maxShatteringDim_le {d t : ℕ}
    (h : maxShatteringDim d ≤ t) (v : MissingPoint d → ℝ≥0) :
    HasShatteringDimBound v t := by
  have hv : weightedShatteringDim v ≤ t := (le_iSup (fun w ↦ weightedShatteringDim w) v).trans h
  unfold weightedShatteringDim at hv
  set S : Set ℕ∞ := {(m : ℕ∞) | ∃ n : ℕ, (n : ℕ∞) = m ∧ HasShatteringDimBound v n}
  by_cases hne : S.Nonempty
  · have hmem : sInf S ∈ S := csInf_mem hne
    obtain ⟨n, hn_eq, hbn⟩ := hmem
    have hnt : n ≤ t := by
      rw [← hn_eq] at hv
      exact Nat.cast_le.1 hv
    intro H hH
    exact (hbn H hH).trans (Nat.pow_le_pow_right (by omega) hnt)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, sInf_empty] at hv
    exact absurd hv (not_le.2 (WithTop.coe_lt_top t))

/-! ### `k`-Center coresets, restricted datasets, and `(j, k, d)`-families -/

/-- Maximum distance from points of a finite set `X ⊂ ℝ_?^d` to a center set `C ⊂ ℝ^d` (`0` if
`X = ∅`). -/
noncomputable def maxDistToSet {d : ℕ} (X : Finset (MissingPoint d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hX : X.Nonempty then X.sup' hX (fun x ↦ distToSet x C) else 0

@[simp] theorem maxDistToSet_nonneg {d : ℕ} (X : Finset (MissingPoint d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) : 0 ≤ maxDistToSet X C := by
  unfold maxDistToSet
  split_ifs with hX
  · obtain ⟨x, hx⟩ := hX
    exact (distToSet_nonneg x C).trans (Finset.le_sup' (f := fun y ↦ distToSet y C) hx)
  · exact le_rfl

theorem distToSet_le_maxDistToSet {d : ℕ} {X : Finset (MissingPoint d)} {x : MissingPoint d}
    (hx : x ∈ X) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    distToSet x C ≤ maxDistToSet X C := by
  have hX : X.Nonempty := ⟨x, hx⟩
  unfold maxDistToSet
  simp only [hX, ↓reduceDIte]
  exact Finset.le_sup' (f := fun y ↦ distToSet y C) hx

theorem maxDistToSet_le_iff {d : ℕ} {X : Finset (MissingPoint d)} (hX : X.Nonempty)
    {C : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} :
    maxDistToSet X C ≤ r ↔ ∀ x ∈ X, distToSet x C ≤ r := by
  unfold maxDistToSet
  simp only [hX, ↓reduceDIte, Finset.sup'_le_iff]

theorem exists_distToSet_eq_maxDistToSet {d : ℕ} {X : Finset (MissingPoint d)} (hX : X.Nonempty)
    (C : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ x ∈ X, distToSet x C = maxDistToSet X C := by
  unfold maxDistToSet
  simp only [hX, ↓reduceDIte]
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' hX (fun y ↦ distToSet y C)
  exact ⟨x, hx, hmax.symm⟩

@[simp] theorem maxDistToSet_empty {d : ℕ} (C : Finset (EuclideanSpace ℝ (Fin d))) :
    maxDistToSet (∅ : Finset (MissingPoint d)) C = 0 := by
  simp [maxDistToSet]

/-- **Definition (`main.tex:600-609`)**: A subset `Y ⊆ X` is an `α`-coreset for `k`-Center on
`X ⊂ ℝ_?^d` if `max_{x ∈ X} dist(x, C) ≤ α · max_{y ∈ Y} dist(y, C)` for every `k`-subset
`C ⊂ ℝ^d`. -/
def IsKCenterCoreset {d : ℕ} (k : ℕ) (α : ℝ) (X Y : Finset (MissingPoint d)) : Prop :=
  Y ⊆ X ∧ ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
    maxDistToSet X C ≤ α * maxDistToSet Y C

theorem isKCenterCoreset_iff {d k : ℕ} {α : ℝ} {X Y : Finset (MissingPoint d)} :
    IsKCenterCoreset k α X Y ↔
      Y ⊆ X ∧ ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
        maxDistToSet X C ≤ α * maxDistToSet Y C := by
  exact Iff.rfl

/-- Distance from a point `x` to a finite set `C` in a general pseudo-metric space `M`. -/
noncomputable def metricDistToSet {M : Type*} [PseudoMetricSpace M] (x : M) (C : Finset M) : ℝ :=
  if hC : C.Nonempty then C.inf' hC (fun c ↦ dist x c) else 0

theorem le_metricDistToSet_iff {M : Type*} [PseudoMetricSpace M] {x : M} {C : Finset M}
    (hC : C.Nonempty) {r : ℝ} :
    r ≤ metricDistToSet x C ↔ ∀ c ∈ C, r ≤ dist x c := by
  unfold metricDistToSet
  simp only [hC, ↓reduceDIte, Finset.le_inf'_iff]

@[simp] theorem metricDistToSet_nonneg {M : Type*} [PseudoMetricSpace M] (x : M) (C : Finset M) :
    0 ≤ metricDistToSet x C := by
  unfold metricDistToSet
  split_ifs with hC
  · exact Finset.le_inf' hC _ fun c _ ↦ dist_nonneg
  · exact le_rfl

theorem metricDistToSet_le_dist {M : Type*} [PseudoMetricSpace M] {x c : M} {C : Finset M}
    (hc : c ∈ C) : metricDistToSet x C ≤ dist x c := by
  have hC : C.Nonempty := ⟨c, hc⟩
  unfold metricDistToSet
  simp only [hC, ↓reduceDIte]
  exact Finset.inf'_le (f := fun y ↦ dist x y) hc

theorem exists_dist_eq_metricDistToSet {M : Type*} [PseudoMetricSpace M] (x : M) {C : Finset M}
    (hC : C.Nonempty) : ∃ c ∈ C, dist x c = metricDistToSet x C := by
  unfold metricDistToSet
  simp only [hC, ↓reduceDIte]
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hC (fun y ↦ dist x y)
  exact ⟨c, hc, hmin.symm⟩

theorem metricDistToSet_anti {M : Type*} [PseudoMetricSpace M] (x : M) {B₁ B₂ : Finset M}
    (hB₁ : B₁.Nonempty) (hsub : B₁ ⊆ B₂) :
    metricDistToSet x B₂ ≤ metricDistToSet x B₁ := by
  obtain ⟨b, hb, hmin⟩ := exists_dist_eq_metricDistToSet x hB₁
  rw [← hmin]
  exact metricDistToSet_le_dist (hsub hb)

/-- Maximum distance from points of `A ⊆ M` to a center set `C ⊆ M` in a pseudo-metric space. -/
noncomputable def metricMaxDistToSet {M : Type*} [PseudoMetricSpace M] (A C : Finset M) : ℝ :=
  if hA : A.Nonempty then A.sup' hA (fun a ↦ metricDistToSet a C) else 0

@[simp] theorem metricMaxDistToSet_nonneg {M : Type*} [PseudoMetricSpace M] (A C : Finset M) :
    0 ≤ metricMaxDistToSet A C := by
  unfold metricMaxDistToSet
  split_ifs with hA
  · obtain ⟨a, ha⟩ := hA
    exact (metricDistToSet_nonneg a C).trans (Finset.le_sup' (f := fun y ↦ metricDistToSet y C) ha)
  · exact le_rfl

theorem metricDistToSet_le_metricMaxDistToSet {M : Type*} [PseudoMetricSpace M] {A C : Finset M}
    {a : M} (ha : a ∈ A) : metricDistToSet a C ≤ metricMaxDistToSet A C := by
  have hA : A.Nonempty := ⟨a, ha⟩
  unfold metricMaxDistToSet
  simp only [hA, ↓reduceDIte]
  exact Finset.le_sup' (f := fun y ↦ metricDistToSet y C) ha

theorem metricMaxDistToSet_le_iff {M : Type*} [PseudoMetricSpace M] {A C : Finset M}
    (hA : A.Nonempty) {r : ℝ} :
    metricMaxDistToSet A C ≤ r ↔ ∀ a ∈ A, metricDistToSet a C ≤ r := by
  unfold metricMaxDistToSet
  simp only [hA, ↓reduceDIte, Finset.sup'_le_iff]

theorem exists_metricDistToSet_eq_metricMaxDistToSet {M : Type*} [PseudoMetricSpace M]
    {A C : Finset M} (hA : A.Nonempty) :
    ∃ a ∈ A, metricDistToSet a C = metricMaxDistToSet A C := by
  unfold metricMaxDistToSet
  simp only [hA, ↓reduceDIte]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hA (fun y ↦ metricDistToSet y C)
  exact ⟨a, ha, hmax.symm⟩

@[simp] theorem metricMaxDistToSet_empty {M : Type*} [PseudoMetricSpace M] (C : Finset M) :
    metricMaxDistToSet (∅ : Finset M) C = 0 := by
  simp [metricMaxDistToSet]

/-- An `α`-coreset for `k`-Center on a finite subset `A` of a pseudo-metric space `M`:
`B ⊆ A` such that `max_{a ∈ A} dist(a, C) ≤ α · max_{b ∈ B} dist(b, C)` for every `k`-subset
`C ⊆ M`. -/
def IsMetricKCenterCoreset {M : Type*} [PseudoMetricSpace M] (k : ℕ) (α : ℝ)
    (A B : Finset M) : Prop :=
  B ⊆ A ∧ ∀ C : Finset M, C.card = k → metricMaxDistToSet A C ≤ α * metricMaxDistToSet B C

theorem isMetricKCenterCoreset_iff {M : Type*} [PseudoMetricSpace M] {k : ℕ} {α : ℝ}
    {A B : Finset M} :
    IsMetricKCenterCoreset k α A B ↔
      B ⊆ A ∧ ∀ C : Finset M, C.card = k → metricMaxDistToSet A C ≤ α * metricMaxDistToSet B C := by
  exact Iff.rfl

/-- **Definition (`main.tex:752-761`)**: Restriction `p_{|I} ∈ ℝ^I` of a point `p ∈ ℝ_?^d` to
coordinate subset `I ⊆ Fin d`. -/
def restrictPoint {d : ℕ} (I : Finset (Fin d)) (p : MissingPoint d) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i : I ↦ coordVal p i.1)

/-- Restriction `c_{|I} ∈ ℝ^I` of a full center `c ∈ ℝ^d` to coordinate subset `I ⊆ Fin d`. -/
def restrictCenter {d : ℕ} (I : Finset (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i : I ↦ c.ofLp i.1)

/-- Euclidean distance between `restrictPoint I p` and `restrictCenter I c` equals
`inducedCenterDist I p c`. -/
theorem dist_restrictPoint_restrictCenter {d : ℕ} (I : Finset (Fin d)) (p : MissingPoint d)
    (c : EuclideanSpace ℝ (Fin d)) :
    dist (restrictPoint I p) (restrictCenter I c) = inducedCenterDist I p c := by
  rw [EuclideanSpace.dist_eq]
  unfold inducedCenterDist restrictPoint restrictCenter
  congr 1
  calc ∑ i : I, dist (coordVal p i.1) (c.ofLp i.1) ^ 2
      = ∑ i : I, (coordVal p i.1 - c.ofLp i.1) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
    _ = ∑ i ∈ I, (coordVal p i - c.ofLp i) ^ 2 :=
        Finset.sum_coe_sort I (fun i ↦ (coordVal p i - c.ofLp i) ^ 2)

/-- The `I`-restricted dataset `X_{|I} = {p_{|I} | p ∈ X, I ⊆ I_p}` (`main.tex:756-757`). -/
noncomputable def restrictDataset {d : ℕ} (I : Finset (Fin d)) (X : Finset (MissingPoint d)) :
    Finset (EuclideanSpace ℝ I) := by
  classical
  exact (X.filter fun p ↦ I ⊆ presentCoords p).image (restrictPoint I)

/-- Preimage subset `Y^{-1} ⊆ X` of a subset `Y ⊆ X_{|I}`: points `p ∈ X` with `I ⊆ I_p` and
`p_{|I} ∈ Y` (`main.tex:758-760`). -/
noncomputable def preimageRestrict {d : ℕ} (I : Finset (Fin d)) (X : Finset (MissingPoint d))
    (Y : Finset (EuclideanSpace ℝ I)) : Finset (MissingPoint d) := by
  classical
  exact X.filter fun p ↦ I ⊆ presentCoords p ∧ restrictPoint I p ∈ Y

theorem preimageRestrict_subset {d : ℕ} (I : Finset (Fin d)) (X : Finset (MissingPoint d))
    (Y : Finset (EuclideanSpace ℝ I)) : preimageRestrict I X Y ⊆ X := by
  classical
  exact Finset.filter_subset _ _

theorem mem_preimageRestrict {d : ℕ} {I : Finset (Fin d)} {X : Finset (MissingPoint d)}
    {Y : Finset (EuclideanSpace ℝ I)} {p : MissingPoint d} :
    p ∈ preimageRestrict I X Y ↔ p ∈ X ∧ I ⊆ presentCoords p ∧ restrictPoint I p ∈ Y := by
  classical
  simp [preimageRestrict]

theorem restrictPoint_mem_restrictDataset {d : ℕ} {I : Finset (Fin d)}
    {X : Finset (MissingPoint d)} {p : MissingPoint d} (hp : p ∈ X)
    (hI : I ⊆ presentCoords p) : restrictPoint I p ∈ restrictDataset I X := by
  classical
  exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hI⟩, rfl⟩

theorem mem_restrictDataset {d : ℕ} {I : Finset (Fin d)} {X : Finset (MissingPoint d)}
    {q : EuclideanSpace ℝ I} :
    q ∈ restrictDataset I X ↔ ∃ p ∈ X, I ⊆ presentCoords p ∧ restrictPoint I p = q := by
  classical
  simp [restrictDataset, and_assoc]

/-- **Definition 3.6**: A family `ℐ ⊆ 2^{[d]}` is a `(j, k, d)`-family
if for every disjoint `J, K ⊆ Fin d` with `|J| = j` and `|K| = k`, there exists `I ∈ ℐ` with
`Disjoint I J` and `K ⊆ I`. -/
def IsJKDFamily (j k d : ℕ) (ℐ : Finset (Finset (Fin d))) : Prop :=
  ∀ J K : Finset (Fin d), Disjoint J K → J.card = j → K.card = k →
    ∃ I ∈ ℐ, Disjoint I J ∧ K ⊆ I

theorem isJKDFamily_iff {j k d : ℕ} {ℐ : Finset (Finset (Fin d))} :
    IsJKDFamily j k d ℐ ↔
      ∀ J K : Finset (Fin d), Disjoint J K → J.card = j → K.card = k →
        ∃ I ∈ ℐ, Disjoint I J ∧ K ⊆ I := by
  exact Iff.rfl

/-- Strong `(j, k, d)`-family: requires `Disjoint I J ∧ K ⊆ I` for all disjoint `J, K ⊆ Fin d`
with `|J| ≤ j` and `|K| ≤ k`. This agrees with `IsJKDFamily` whenever `j + k ≤ d` and remains
non-vacuous when `j + k > d`. -/
def IsStrongJKDFamily (j k d : ℕ) (ℐ : Finset (Finset (Fin d))) : Prop :=
  ∀ J K : Finset (Fin d), Disjoint J K → J.card ≤ j → K.card ≤ k →
    ∃ I ∈ ℐ, Disjoint I J ∧ K ⊆ I

theorem isStrongJKDFamily_iff {j k d : ℕ} {ℐ : Finset (Finset (Fin d))} :
    IsStrongJKDFamily j k d ℐ ↔
      ∀ J K : Finset (Fin d), Disjoint J K → J.card ≤ j → K.card ≤ k →
        ∃ I ∈ ℐ, Disjoint I J ∧ K ⊆ I := by
  exact Iff.rfl

/-- Every strong `(j, k, d)`-family is a `(j, k, d)`-family. -/
theorem IsStrongJKDFamily.isJKDFamily {j k d : ℕ} {ℐ : Finset (Finset (Fin d))}
    (h : IsStrongJKDFamily j k d ℐ) : IsJKDFamily j k d ℐ :=
  fun J K hJK hJ hK ↦ h J K hJK hJ.le hK.le

/-- When `j + k ≤ d`, `IsJKDFamily` and `IsStrongJKDFamily` are equivalent. -/
theorem isStrongJKDFamily_iff_isJKDFamily {j k d : ℕ} (hjk : j + k ≤ d)
    {ℐ : Finset (Finset (Fin d))} :
    IsStrongJKDFamily j k d ℐ ↔ IsJKDFamily j k d ℐ := by
  refine ⟨IsStrongJKDFamily.isJKDFamily, fun h J K hJK hJ hK ↦ ?_⟩
  have hcompl_card : (Finset.univ \ (J ∪ K)).card = d - (J.card + K.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hJK]
  have hneed : (j - J.card) + (k - K.card) ≤ (Finset.univ \ (J ∪ K)).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ :=
    Finset.exists_subset_card_eq (le_trans (Nat.le_add_right _ _) hneed)
  have hBneed : k - K.card ≤ ((Finset.univ \ (J ∪ K)) \ A).card := by
    rw [Finset.card_sdiff_of_subset hAsub, hAcard]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hBneed
  have hJA : Disjoint J A := by
    rw [Finset.disjoint_left]
    intro x hxJ hxA
    have := Finset.mem_sdiff.1 (hAsub hxA)
    exact this.2 (Finset.mem_union_left K hxJ)
  have hKB : Disjoint K B := by
    rw [Finset.disjoint_left]
    intro x hxK hxB
    have := Finset.mem_sdiff.1 (Finset.sdiff_subset (hBsub hxB))
    exact this.2 (Finset.mem_union_right J hxK)
  have hJB : Disjoint J B := by
    rw [Finset.disjoint_left]
    intro x hxJ hxB
    have := Finset.mem_sdiff.1 (Finset.sdiff_subset (hBsub hxB))
    exact this.2 (Finset.mem_union_left K hxJ)
  have hAK : Disjoint A K := by
    rw [Finset.disjoint_left]
    intro x hxA hxK
    have := Finset.mem_sdiff.1 (hAsub hxA)
    exact this.2 (Finset.mem_union_right J hxK)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.1 (hBsub hxB)).2 hxA
  have hJ'K' : Disjoint (J ∪ A) (K ∪ B) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hJK, hJB⟩, ⟨hAK, hAB⟩⟩
  have hJ'card : (J ∪ A).card = j := by
    rw [Finset.card_union_of_disjoint hJA, hAcard]; omega
  have hK'card : (K ∪ B).card = k := by
    rw [Finset.card_union_of_disjoint hKB, hBcard]; omega
  obtain ⟨I, hI, hIJ', hK'I⟩ := h (J ∪ A) (K ∪ B) hJ'K' hJ'card hK'card
  exact ⟨I, hI, Finset.disjoint_of_subset_right Finset.subset_union_left hIJ',
    Finset.subset_union_left.trans hK'I⟩

end Papers.arxiv_2106_16112

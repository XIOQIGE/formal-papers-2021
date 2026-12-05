module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalEnergy.Kernels
public import PaperLib.Order.Interval.Subdivision

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-Dimensional Extended Meshes and Horizon-Ball Quadrature Intersections

This module formalizes the one-dimensional mesh geometry and element–horizon ball intersection
characterizations for the nonlocal convection-dominated diffusion discretization on
$\Omega = (0, 1)$ in `arXiv:2107.07080v1` under standard Lean axioms:

1. **Extended meshes and collar decomposition (`IsOneDimExtendedMesh`,
   `unitPartitionOfExtendedMesh`)**: strictly increasing node partitions of
   $\Omega \cup \Omega_{\mathcal{I}_\delta} = (-\delta, 1 + \delta)$ with fixed collar cells
   $K_0 = (-\delta, 0)$ and $K_N = (1, 1 + \delta)$, collar set and almost-everywhere identities
   with `NonlocalPDE.interactionDomain (Set.Ioo 0 1) δ`, and interior restriction to strict
   interval subdivisions of $[0, 1]$.
2. **Initial seven-element mesh (`initialMeshNodes`, `initialUnitNodes`)**: the concrete initial
   extended discretization with five uniform interior elements on $(0, 1)$ and two exterior
   collar cells.
3. **Quadrature element–horizon intersections (`elementHorizonInter`)**: explicit interval formula
   $K_j \cap B_\delta(x_p) = (\max(a, x_p - \delta), \min(b, x_p + \delta))$ and cell-pair
   distance criteria for numerical integration.

## Main declarations

* `Papers.arxiv_2107_07080.IsOneDimExtendedMesh`,
  `Papers.arxiv_2107_07080.two_le_of_isOneDimExtendedMesh`,
  `Papers.arxiv_2107_07080.collar_Ioo_subset_interactionDomain`,
  `Papers.arxiv_2107_07080.collar_Ioc_union_Ico_eq_interactionDomain`,
  `Papers.arxiv_2107_07080.collar_Ioo_ae_eq_interactionDomain`.
* `Papers.arxiv_2107_07080.unitPartitionOfExtendedMesh`,
  `Papers.arxiv_2107_07080.isStrictIntervalSubdivision_unitPartitionOfExtendedMesh`.
* `Papers.arxiv_2107_07080.initialMeshNodes`,
  `Papers.arxiv_2107_07080.initialUnitNodes`,
  `Papers.arxiv_2107_07080.isOneDimExtendedMesh_initialMeshNodes`,
  `Papers.arxiv_2107_07080.isStrictIntervalSubdivision_initialUnitNodes`.
* `Papers.arxiv_2107_07080.elementHorizonInter`,
  `Papers.arxiv_2107_07080.elementHorizonInter_eq_Ioo`,
  `Papers.arxiv_2107_07080.elementHorizonInter_nonempty_iff`,
  `Papers.arxiv_2107_07080.exists_mem_Ioo_elementHorizonInter_nonempty_iff`,
  `Papers.arxiv_2107_07080.exists_mem_Icc_dist_le_iff`.

## Source correspondence

* `main.tex` (Section 4.2–4.3, lines 813–936):
  - Figure 1: `IsOneDimExtendedMesh`, `initialMeshNodes`, `initialUnitNodes`.
  - Algorithm 1: `elementHorizonInter`, `elementHorizonInter_eq_Ioo`,
    `exists_mem_Ioo_elementHorizonInter_nonempty_iff`, `exists_mem_Icc_dist_le_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set TopologicalSpace NonlocalPDE

/-! ### 1. Extended Partitions of $(-\delta, 1 + \delta)$ and Collar Decomposition -/

/-- A node vector `x : Fin (N + 2) → ℝ` is a one-dimensional extended mesh for horizon `δ > 0` if
`0 < δ`, `x` is strictly increasing, `x 0 = -δ`, `x 1 = 0`, `x N = 1`, and `x (N + 1) = 1 + δ`. -/
def IsOneDimExtendedMesh {N : ℕ} (δ : ℝ) (x : Fin (N + 2) → ℝ) : Prop :=
  0 < δ ∧ StrictMono x ∧ x 0 = -δ ∧ x 1 = 0 ∧
    x ⟨N, Nat.lt_add_of_pos_right two_pos⟩ = 1 ∧ x (Fin.last (N + 1)) = 1 + δ

/-- Definitional expansion of `IsOneDimExtendedMesh`. -/
theorem isOneDimExtendedMesh_def {N : ℕ} (δ : ℝ) (x : Fin (N + 2) → ℝ) :
    IsOneDimExtendedMesh δ x = (0 < δ ∧ StrictMono x ∧ x 0 = -δ ∧ x 1 = 0 ∧
      x ⟨N, Nat.lt_add_of_pos_right two_pos⟩ = 1 ∧ x (Fin.last (N + 1)) = 1 + δ) := by rfl

/-- Logical characterization of `IsOneDimExtendedMesh`. -/
@[simp, grind =]
theorem isOneDimExtendedMesh_iff {N : ℕ} {δ : ℝ} {x : Fin (N + 2) → ℝ} :
    IsOneDimExtendedMesh δ x ↔ 0 < δ ∧ StrictMono x ∧ x 0 = -δ ∧ x 1 = 0 ∧
      x ⟨N, Nat.lt_add_of_pos_right two_pos⟩ = 1 ∧ x (Fin.last (N + 1)) = 1 + δ := by rfl

/-- Any one-dimensional extended mesh satisfies `2 ≤ N`, ensuring at least one interior cell in
`(0, 1)` together with the two exterior collar cells. -/
theorem two_le_of_isOneDimExtendedMesh {N : ℕ} {δ : ℝ} {x : Fin (N + 2) → ℝ}
    (hx : IsOneDimExtendedMesh δ x) : 2 ≤ N := by
  rw [isOneDimExtendedMesh_iff] at hx
  by_contra hlt
  have hN : N < 2 := Nat.lt_of_not_le hlt
  interval_cases N
  · have h0 : x 0 = 1 := hx.2.2.2.2.1
    rw [hx.2.2.1] at h0
    linarith [hx.1]
  · have h1 : x 1 = 1 := hx.2.2.2.2.1
    rw [hx.2.2.2.1] at h1
    norm_num at h1

/-- The outer span `(x 0, x (N + 1))` of a one-dimensional extended mesh coincides with the
nonlocal extended domain `(-δ, 1 + δ)` of `(0, 1)`. -/
theorem Ioo_first_last_eq_extendedDomain {N : ℕ} {δ : ℝ} {x : Fin (N + 2) → ℝ}
    (hx : IsOneDimExtendedMesh δ x) :
    Set.Ioo (x 0) (x (Fin.last (N + 1))) =
      NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ := by
  rw [isOneDimExtendedMesh_iff] at hx
  rw [hx.2.2.1, hx.2.2.2.2.2, NonlocalPDE.extendedDomain_Ioo_zero_one hx.1]

/-- The union of the two open exterior collar elements `K_0 = (x 0, x 1)` and
`K_N = (x N, x (N + 1))` is contained in `NonlocalPDE.interactionDomain (Set.Ioo 0 1) δ`. -/
theorem collar_Ioo_subset_interactionDomain {N : ℕ} {δ : ℝ} {x : Fin (N + 2) → ℝ}
    (hx : IsOneDimExtendedMesh δ x) :
    Set.Ioo (x 0) (x 1) ∪
        Set.Ioo (x ⟨N, Nat.lt_add_of_pos_right two_pos⟩) (x (Fin.last (N + 1))) ⊆
      NonlocalPDE.interactionDomain (Set.Ioo (0 : ℝ) 1) δ := by
  rw [isOneDimExtendedMesh_iff] at hx
  rw [hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2,
    NonlocalPDE.interactionDomain_Ioo_zero_one]
  exact union_subset_union Ioo_subset_Ioc_self Ioo_subset_Ico_self

/-- Exact set identity between the half-open collar union `(x 0, x 1] ∪ [x N, x (N + 1))` and
`NonlocalPDE.interactionDomain (Set.Ioo 0 1) δ`. -/
theorem collar_Ioc_union_Ico_eq_interactionDomain {N : ℕ} {δ : ℝ} {x : Fin (N + 2) → ℝ}
    (hx : IsOneDimExtendedMesh δ x) :
    Set.Ioc (x 0) (x 1) ∪
        Set.Ico (x ⟨N, Nat.lt_add_of_pos_right two_pos⟩) (x (Fin.last (N + 1))) =
      NonlocalPDE.interactionDomain (Set.Ioo (0 : ℝ) 1) δ := by
  rw [isOneDimExtendedMesh_iff] at hx
  rw [hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2,
    NonlocalPDE.interactionDomain_Ioo_zero_one]

/-- Lebesgue almost-everywhere equality between the open collar union `K_0 ∪ K_N` and
`NonlocalPDE.interactionDomain (Set.Ioo 0 1) δ` (differing only at the boundary points `0` and
`1`). -/
theorem collar_Ioo_ae_eq_interactionDomain {N : ℕ} {δ : ℝ} {x : Fin (N + 2) → ℝ}
    (hx : IsOneDimExtendedMesh δ x) :
    (Set.Ioo (x 0) (x 1) ∪
        Set.Ioo (x ⟨N, Nat.lt_add_of_pos_right two_pos⟩) (x (Fin.last (N + 1))) : Set ℝ) =ᵐ[
      volume] NonlocalPDE.interactionDomain (Set.Ioo (0 : ℝ) 1) δ := by
  rw [← collar_Ioc_union_Ico_eq_interactionDomain hx]
  exact Ioo_ae_eq_Ioc.union Ioo_ae_eq_Ico

/-- Restriction of a one-dimensional extended mesh `x : Fin (M + 4) → ℝ` to the interior partition
of `[0, 1]` with `M + 2` nodes `0 = y 0 < ... < y (M + 1) = 1`. -/
def unitPartitionOfExtendedMesh {M : ℕ} (x : Fin (M + 4) → ℝ) (i : Fin (M + 2)) : ℝ :=
  x ⟨i.val + 1, by omega⟩

/-- Definitional formula for `unitPartitionOfExtendedMesh`. -/
theorem unitPartitionOfExtendedMesh_def {M : ℕ} (x : Fin (M + 4) → ℝ) (i : Fin (M + 2)) :
    unitPartitionOfExtendedMesh x i = x ⟨i.val + 1, by omega⟩ := by rfl

/-- Evaluation formula for `unitPartitionOfExtendedMesh`. -/
@[simp, grind =]
theorem unitPartitionOfExtendedMesh_apply {M : ℕ} (x : Fin (M + 4) → ℝ) (i : Fin (M + 2)) :
    unitPartitionOfExtendedMesh x i = x ⟨i.val + 1, by omega⟩ := by rfl

/-- The interior partition `unitPartitionOfExtendedMesh x` of any one-dimensional extended mesh is
a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_unitPartitionOfExtendedMesh {M : ℕ} {δ : ℝ}
    {x : Fin (M + 4) → ℝ} (hx : IsOneDimExtendedMesh δ x) :
    Order.IsStrictIntervalSubdivision (unitPartitionOfExtendedMesh x) 0 1 := by
  rw [isOneDimExtendedMesh_iff] at hx
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hx.2.1 (Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hij; omega))
  · simpa only [unitPartitionOfExtendedMesh_apply, Fin.val_zero, zero_add, Fin.mk_one]
      using hx.2.2.2.1
  · simpa only [unitPartitionOfExtendedMesh_apply, Fin.val_last] using hx.2.2.2.2.1

/-! ### 2. Concrete Seven-Element Initial Discretization -/

/-- Seven-element initial extended mesh on `(-δ, 1 + δ)` with five equal elements in `(0, 1)`. -/
def initialMeshNodes (δ : ℝ) : Fin 8 → ℝ :=
  ![-δ, 0, 1 / 5, 2 / 5, 3 / 5, 4 / 5, 1, 1 + δ]

/-- Definitional formula for `initialMeshNodes`. -/
theorem initialMeshNodes_def (δ : ℝ) :
    initialMeshNodes δ = ![-δ, 0, 1 / 5, 2 / 5, 3 / 5, 4 / 5, 1, 1 + δ] := by rfl

/-- Five-element uniform initial partition of `[0, 1]` with four interior nodes. -/
def initialUnitNodes : Fin 6 → ℝ :=
  ![0, 1 / 5, 2 / 5, 3 / 5, 4 / 5, 1]

/-- Definitional formula for `initialUnitNodes`. -/
theorem initialUnitNodes_def :
    initialUnitNodes = ![0, 1 / 5, 2 / 5, 3 / 5, 4 / 5, 1] := by rfl

/-- `initialMeshNodes δ` is a valid one-dimensional extended mesh for every `δ > 0`. -/
theorem isOneDimExtendedMesh_initialMeshNodes {δ : ℝ} (hδ : 0 < δ) :
    IsOneDimExtendedMesh δ (initialMeshNodes δ) := by
  rw [isOneDimExtendedMesh_iff]
  refine ⟨hδ, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, rfl, rfl, rfl, rfl⟩
  fin_cases i <;> norm_num [initialMeshNodes] <;> linarith

/-- Restricting `initialMeshNodes δ` to `[0, 1]` recovers `initialUnitNodes`. -/
@[simp, grind =]
theorem unitPartitionOfExtendedMesh_initialMeshNodes (δ : ℝ) :
    unitPartitionOfExtendedMesh (initialMeshNodes δ) = initialUnitNodes := by
  ext i
  fin_cases i <;> rfl

/-- `initialUnitNodes` is a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_initialUnitNodes :
    Order.IsStrictIntervalSubdivision initialUnitNodes 0 1 := by
  rw [← unitPartitionOfExtendedMesh_initialMeshNodes 1]
  exact isStrictIntervalSubdivision_unitPartitionOfExtendedMesh
    (isOneDimExtendedMesh_initialMeshNodes one_pos)

/-! ### 3. Quadrature Element–Horizon Ball Intersections -/

/-- Quadrature intersection `K_j ∩ B_δ(x_p)` between a one-dimensional element `(a, b)` and the
horizon ball centered at a quadrature point `x_p`. -/
def elementHorizonInter (a b δ x_p : ℝ) : Set ℝ :=
  Set.Ioo a b ∩ Metric.ball x_p δ

/-- Definitional formula for `elementHorizonInter`. -/
theorem elementHorizonInter_def (a b δ x_p : ℝ) :
    elementHorizonInter a b δ x_p = Set.Ioo a b ∩ Metric.ball x_p δ := by rfl

/-- Membership characterization of `elementHorizonInter`. -/
@[simp, grind =]
theorem mem_elementHorizonInter_iff (a b δ x_p y : ℝ) :
    y ∈ elementHorizonInter a b δ x_p ↔ a < y ∧ y < b ∧ dist y x_p < δ := by
  simp [elementHorizonInter, and_assoc]

/-- Explicit open-interval formula
`elementHorizonInter a b δ x_p = Set.Ioo (max a (x_p - δ)) (min b (x_p + δ))`. -/
theorem elementHorizonInter_eq_Ioo (a b δ x_p : ℝ) :
    elementHorizonInter a b δ x_p = Set.Ioo (max a (x_p - δ)) (min b (x_p + δ)) := by
  ext y
  simp only [mem_elementHorizonInter_iff, mem_Ioo, Real.dist_eq, abs_lt, lt_min_iff, max_lt_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨h1, h3, by linarith, by linarith⟩

/-- Nonemptiness criterion for the element–horizon ball intersection `K_j ∩ B_δ(x_p)`. -/
theorem elementHorizonInter_nonempty_iff (a b δ x_p : ℝ) :
    (elementHorizonInter a b δ x_p).Nonempty ↔ max a (x_p - δ) < min b (x_p + δ) := by
  rw [elementHorizonInter_eq_Ioo, Set.nonempty_Ioo]

/-- Exact cell-pair overlap criterion for open cells `(a_i, b_i)` and `(a_j, b_j)` at open
horizon `δ > 0`. -/
theorem exists_mem_Ioo_elementHorizonInter_nonempty_iff {a_i b_i a_j b_j δ : ℝ}
    (hi : a_i < b_i) (hj : a_j < b_j) (hδ : 0 < δ) :
    (∃ x_p ∈ Set.Ioo a_i b_i, (elementHorizonInter a_j b_j δ x_p).Nonempty) ↔
      a_j - b_i < δ ∧ a_i - b_j < δ := by
  simp only [elementHorizonInter_nonempty_iff, max_lt_iff, lt_min_iff, mem_Ioo]
  constructor
  · rintro ⟨x_p, ⟨h1, h2⟩, ⟨_, h3⟩, ⟨h4, _⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    let L := max a_i (a_j - δ)
    let R := min b_i (b_j + δ)
    have hLR : L < R := by
      simp only [L, R, max_lt_iff, lt_min_iff]
      exact ⟨⟨hi, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hL1 : a_i ≤ L := le_max_left a_i (a_j - δ)
    have hL2 : a_j - δ ≤ L := le_max_right a_i (a_j - δ)
    have hR1 : R ≤ b_i := min_le_left b_i (b_j + δ)
    have hR2 : R ≤ b_j + δ := min_le_right b_i (b_j + δ)
    exact ⟨(L + R) / 2, ⟨by linarith, by linarith⟩, ⟨hj, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact closed-cell distance criterion `dist([a_i, b_i], [a_j, b_j]) ≤ δ` for `δ ≥ 0`. -/
theorem exists_mem_Icc_dist_le_iff {a_i b_i a_j b_j δ : ℝ}
    (hi : a_i ≤ b_i) (hj : a_j ≤ b_j) (hδ : 0 ≤ δ) :
    (∃ x ∈ Set.Icc a_i b_i, ∃ y ∈ Set.Icc a_j b_j, dist x y ≤ δ) ↔
      a_j - b_i ≤ δ ∧ a_i - b_j ≤ δ := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rw [Real.dist_eq, abs_le] at hxy
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  · rintro ⟨h1, h2⟩
    rcases le_or_gt b_i a_j with hba | hab
    · exact ⟨b_i, ⟨hi, le_rfl⟩, a_j, ⟨le_rfl, hj⟩, by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]; linarith⟩
    · rcases le_or_gt b_j a_i with hba' | hab'
      · exact ⟨a_i, ⟨le_rfl, hi⟩, b_j, ⟨hj, le_rfl⟩, by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba')]; linarith⟩
      · let z := max a_i a_j
        refine ⟨z, ⟨le_max_left _ _, max_le hi hab.le⟩,
          z, ⟨le_max_right _ _, max_le hab'.le hj⟩, ?_⟩
        simpa [dist_self] using hδ

end Papers.arxiv_2107_07080

end

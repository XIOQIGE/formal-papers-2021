module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Krotz, Matthew R. Sweeney, Jeffrey
   D. Hyman, Juan M. Restrepo, Carl W. Gable, "Variable resolution Poisson-disk sampling for
   meshing discrete fracture networks", arXiv:2111.13742 (v1), https://arxiv.org/abs/2111.13742.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2111_13742.Defs

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Variable-Resolution Sampling Algorithm and Background-Grid Properties

Formalization of the Section 3 radius functions, sampling annulus bounds, background-grid cell
lists, grid-based acceptance equivalence, invariant preservation, and finite-packing termination
bound for variable-resolution Poisson-disk sampling.

## Main declarations

- `Papers.arxiv_2111_13742.rho2D_eq_clamp`, `Papers.arxiv_2111_13742.lipschitzWith_rho2D`:
  clamped representation, bounds, and `A`-Lipschitzness of the 2D piecewise-linear radius
  function `rho2D`.
- `Papers.arxiv_2111_13742.rho3DRadius_bounds`,
  `Papers.arxiv_2111_13742.lipschitzWith_rho3DRadius`: branch values, bounds, and
  `A`-Lipschitzness of the continuous 3D radius profile `rho3DRadius`.
- `Papers.arxiv_2111_13742.annulusInnerRadius_le_dist_of_emptyDisk`,
  `Papers.arxiv_2111_13742.dist_le_annulusOuterRadius_of_balls_meet`,
  `Papers.arxiv_2111_13742.mem_annulus_of_maximal_covering`: inner and outer sampling annulus
  bounds for Lipschitz inhibition radii.
- `Papers.arxiv_2111_13742.subsingleton_inter_cell_of_diam_lt`,
  `Papers.arxiv_2111_13742.mem_neighborCellsPlus_of_dist_le_inhibitionRadius`,
  `Papers.arxiv_2111_13742.dist_le_inhibitionRadius_of_mem_exclusionCellsMinus`,
  `Papers.arxiv_2111_13742.exists_conflict_of_mem_occupiedCells`: soundness of the cell-list
  neighborhoods `N⁺`, `N⁻`, and `G_occ`.
- `Papers.arxiv_2111_13742.GridAccepts`,
  `Papers.arxiv_2111_13742.gridAccepts_iff_forall_emptyDisk`,
  `Papers.arxiv_2111_13742.isEmptyDisk_insert_of_gridAccepts`,
  `Papers.arxiv_2111_13742.occupiedCells_insert`,
  `Papers.arxiv_2111_13742.card_le_of_isEmptyDisk_totallyBounded`: exactness of the
  grid-accelerated acceptance check, empty-disk invariant preservation, occupied-cell update, and
  uniform cardinality bound on totally bounded domains.

## Source correspondence

Corresponds to Section 3 (`sec:methods`, `eq:rho2d`, `eq:rho3d`, `fig:annulus`, `fig:grid`,
`sec:pseudo`, and Algorithm 1) of `arXiv:2111.13742v1` (`poisson.tex`).

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2111_13742

open scoped NNReal

private theorem abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [max_eq_right hac, max_eq_right hbc]
  · rw [max_eq_right hac, max_eq_left hcb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hca, max_eq_right hbc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hca, max_eq_left hcb]

private theorem abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · rw [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right hcb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hca, min_eq_left hbc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_right hca, min_eq_right hcb]

/-! ### Piecewise-linear 2D radius function `rho2D` -/

section Rho2D

variable {P : Type*} [PseudoMetricSpace P]

/-- Clamped piecewise-linear formula for `rho2D` when `0 ≤ H` and `0 ≤ R`. -/
theorem rho2D_eq_clamp (I : Set P) {H A R F : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (x : P) :
    rho2D I H A R F x =
      H / 2 + A * min (max (Metric.infDist x I - F * H) 0) (R * H) := by
  rw [rho2D_def]
  have hRH : 0 ≤ R * H := mul_nonneg hR hH
  split_ifs with h1 h2
  · rw [max_eq_right (sub_nonpos.mpr h1), min_eq_left hRH, mul_zero, add_zero]
  · have hpos : 0 ≤ Metric.infDist x I - F * H := by linarith
    have hle : Metric.infDist x I - F * H ≤ R * H := by linarith
    rw [max_eq_left hpos, min_eq_left hle]
    ring
  · have hgt : R * H ≤ Metric.infDist x I - F * H := by linarith
    have hpos : 0 ≤ Metric.infDist x I - F * H := hRH.trans hgt
    rw [max_eq_left hpos, min_eq_right hgt]
    ring

/-- Inside the constant-radius zone `infDist x I ≤ F * H`, `rho2D` equals `H / 2`. -/
theorem rho2D_eq_of_le (I : Set P) {H A R F : ℝ} {x : P}
    (hd : Metric.infDist x I ≤ F * H) :
    rho2D I H A R F x = H / 2 := by
  rw [rho2D_def, ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)]

/-- Inside the linear transition zone `F * H ≤ infDist x I ≤ (R + F) * H`, `rho2D` grows linearly
with slope `A`. -/
theorem rho2D_eq_of_mem_Icc (I : Set P) {H A R F : ℝ} {x : P}
    (hlo : F * H ≤ Metric.infDist x I) (hhi : Metric.infDist x I ≤ (R + F) * H) :
    rho2D I H A R F x = A * (Metric.infDist x I - F * H) + H / 2 := by
  rw [rho2D_def]
  split_ifs with h1
  · have heq : Metric.infDist x I = F * H := le_antisymm h1 hlo
    rw [heq, sub_self, mul_zero, zero_add]
  · rfl

/-- Beyond the transition zone `(R + F) * H ≤ infDist x I`, `rho2D` saturates at
`(A * R + 1 / 2) * H`. -/
theorem rho2D_eq_of_ge (I : Set P) {H A R F : ℝ} {x : P}
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hd : (R + F) * H ≤ Metric.infDist x I) :
    rho2D I H A R F x = (A * R + 1 / 2) * H := by
  rw [rho2D_eq_clamp I hH hR x]
  have hRH : 0 ≤ R * H := mul_nonneg hR hH
  have hge : R * H ≤ Metric.infDist x I - F * H := by linarith
  rw [max_eq_left (hRH.trans hge), min_eq_right hge]
  ring

/-- Lower bound `H / 2 ≤ rho2D` for nonnegative parameters `H`, `A`, `R`. -/
theorem half_le_rho2D (I : Set P) {H A R F : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (x : P) :
    H / 2 ≤ rho2D I H A R F x := by
  rw [rho2D_eq_clamp I hH hR x]
  have hmin : 0 ≤ min (max (Metric.infDist x I - F * H) 0) (R * H) :=
    le_min (le_max_right _ _) (mul_nonneg hR hH)
  exact le_add_of_nonneg_right (mul_nonneg hA hmin)

/-- Upper bound `rho2D ≤ (A * R + 1 / 2) * H` for nonnegative parameters `H`, `A`, `R`. -/
theorem rho2D_le_max (I : Set P) {H A R F : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (x : P) :
    rho2D I H A R F x ≤ (A * R + 1 / 2) * H := by
  rw [rho2D_eq_clamp I hH hR x]
  have hle : A * min (max (Metric.infDist x I - F * H) 0) (R * H) ≤ A * (R * H) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hA
  linarith

/-- Strict positivity `0 < rho2D` when `0 < H` and `0 ≤ A`, `0 ≤ R`. -/
theorem rho2D_pos (I : Set P) {H A R F : ℝ} (hH : 0 < H) (hA : 0 ≤ A) (hR : 0 ≤ R) (x : P) :
    0 < rho2D I H A R F x :=
  (half_pos hH).trans_le (half_le_rho2D I hH.le hA hR x)

/-- The piecewise-linear 2D inhibition radius `rho2D` is `A`-Lipschitz for `0 ≤ H` and `0 ≤ R`. -/
theorem lipschitzWith_rho2D (I : Set P) {H R F : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (A : ℝ≥0) :
    LipschitzWith A (rho2D I H (A : ℝ) R F) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [rho2D_eq_clamp I hH hR x, rho2D_eq_clamp I hH hR y, Real.dist_eq]
  have hsub :
      H / 2 + (A : ℝ) * min (max (Metric.infDist x I - F * H) 0) (R * H) -
        (H / 2 + (A : ℝ) * min (max (Metric.infDist y I - F * H) 0) (R * H)) =
      (A : ℝ) * (min (max (Metric.infDist x I - F * H) 0) (R * H) -
        min (max (Metric.infDist y I - F * H) 0) (R * H)) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg A.coe_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ A.coe_nonneg
  calc
    |min (max (Metric.infDist x I - F * H) 0) (R * H) -
        min (max (Metric.infDist y I - F * H) 0) (R * H)|
      ≤ |max (Metric.infDist x I - F * H) 0 - max (Metric.infDist y I - F * H) 0| :=
        abs_min_sub_min_le _ _ _
    _ ≤ |(Metric.infDist x I - F * H) - (Metric.infDist y I - F * H)| :=
        abs_max_sub_max_le _ _ _
    _ = dist (Metric.infDist x I) (Metric.infDist y I) := by
        rw [Real.dist_eq]
        ring_nf
    _ ≤ dist x y := by
        simpa using (Metric.lipschitz_infDist_pt I).dist_le_mul x y

end Rho2D

/-! ### Continuous 3D radius profile `rho3DRadius` -/

section Rho3D

/-- Inside the constant zone `d ≤ F * ρ₂`, `rho3DRadius` equals `ρ₂` whenever `ρ₂ ≤ ρMax`. -/
theorem rho3DRadius_eq_of_le {ρ₂ ρMax A F d : ℝ} (hρ : ρ₂ ≤ ρMax) (hd : d ≤ F * ρ₂) :
    rho3DRadius ρ₂ ρMax A F d = ρ₂ := by
  rw [rho3DRadius_apply, max_eq_left (sub_nonpos.mpr hd), mul_zero, add_zero, min_eq_right hρ]

/-- Inside the linear transition zone `F * ρ₂ ≤ d ≤ F * ρ₂ + (ρMax - ρ₂) / A`, `rho3DRadius`
grows linearly from `ρ₂` with slope `A`. -/
theorem rho3DRadius_eq_of_mem_Icc {ρ₂ ρMax A F d : ℝ} (hA : 0 < A)
    (hlo : F * ρ₂ ≤ d) (hhi : d ≤ F * ρ₂ + (ρMax - ρ₂) / A) :
    rho3DRadius ρ₂ ρMax A F d = ρ₂ + A * (d - F * ρ₂) := by
  rw [rho3DRadius_apply, max_eq_right (sub_nonneg.mpr hlo)]
  apply min_eq_right
  have h1 : d - F * ρ₂ ≤ (ρMax - ρ₂) / A := by linarith
  have h2 : A * (d - F * ρ₂) ≤ ρMax - ρ₂ := by
    calc
      A * (d - F * ρ₂) ≤ A * ((ρMax - ρ₂) / A) := mul_le_mul_of_nonneg_left h1 hA.le
      _ = ρMax - ρ₂ := by field_simp
  linarith

/-- Beyond `F * ρ₂ + (ρMax - ρ₂) / A`, `rho3DRadius` saturates at `ρMax` for `0 < A`. -/
theorem rho3DRadius_eq_of_ge {ρ₂ ρMax A F d : ℝ} (hA : 0 < A)
    (hd : F * ρ₂ + (ρMax - ρ₂) / A ≤ d) :
    rho3DRadius ρ₂ ρMax A F d = ρMax := by
  rw [rho3DRadius_apply]
  apply min_eq_left
  have h1 : (ρMax - ρ₂) / A ≤ max 0 (d - F * ρ₂) :=
    (show (ρMax - ρ₂) / A ≤ d - F * ρ₂ by linarith).trans (le_max_right _ _)
  have h2 : ρMax - ρ₂ ≤ A * max 0 (d - F * ρ₂) := by
    calc
      ρMax - ρ₂ = A * ((ρMax - ρ₂) / A) := by field_simp
      _ ≤ A * max 0 (d - F * ρ₂) := mul_le_mul_of_nonneg_left h1 hA.le
  linarith

/-- Range bounds `ρ₂ ≤ rho3DRadius ≤ ρMax` whenever `ρ₂ ≤ ρMax` and `0 ≤ A`. -/
theorem rho3DRadius_bounds {ρ₂ ρMax A F d : ℝ} (hρ : ρ₂ ≤ ρMax) (hA : 0 ≤ A) :
    ρ₂ ≤ rho3DRadius ρ₂ ρMax A F d ∧ rho3DRadius ρ₂ ρMax A F d ≤ ρMax := by
  rw [rho3DRadius_apply]
  refine ⟨le_min hρ ?_, min_le_left _ _⟩
  exact le_add_of_nonneg_right (mul_nonneg hA (le_max_left _ _))

/-- The continuous 3D radius profile `rho3DRadius` is `A`-Lipschitz in distance `d`. -/
theorem lipschitzWith_rho3DRadius (ρ₂ ρMax F : ℝ) (A : ℝ≥0) :
    LipschitzWith A (rho3DRadius ρ₂ ρMax (A : ℝ) F) := by
  refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
  rw [rho3DRadius_apply, rho3DRadius_apply, Real.dist_eq, Real.dist_eq]
  calc
    |min ρMax (ρ₂ + (A : ℝ) * max 0 (d₁ - F * ρ₂)) -
        min ρMax (ρ₂ + (A : ℝ) * max 0 (d₂ - F * ρ₂))|
      = |min (ρ₂ + (A : ℝ) * max 0 (d₁ - F * ρ₂)) ρMax -
          min (ρ₂ + (A : ℝ) * max 0 (d₂ - F * ρ₂)) ρMax| := by
        rw [min_comm ρMax, min_comm ρMax]
    _ ≤ |(ρ₂ + (A : ℝ) * max 0 (d₁ - F * ρ₂)) -
          (ρ₂ + (A : ℝ) * max 0 (d₂ - F * ρ₂))| :=
        abs_min_sub_min_le _ _ _
    _ = (A : ℝ) * |max (d₁ - F * ρ₂) 0 - max (d₂ - F * ρ₂) 0| := by
        rw [max_comm 0, max_comm 0]
        have hsub :
            ρ₂ + (A : ℝ) * max (d₁ - F * ρ₂) 0 - (ρ₂ + (A : ℝ) * max (d₂ - F * ρ₂) 0) =
              (A : ℝ) * (max (d₁ - F * ρ₂) 0 - max (d₂ - F * ρ₂) 0) := by
          ring
        rw [hsub, abs_mul, abs_of_nonneg A.coe_nonneg]
    _ ≤ (A : ℝ) * |(d₁ - F * ρ₂) - (d₂ - F * ρ₂)| :=
        mul_le_mul_of_nonneg_left (abs_max_sub_max_le _ _ _) A.coe_nonneg
    _ = (A : ℝ) * |d₁ - d₂| := by
        ring_nf

end Rho3D

/-! ### Sampling annulus inner and outer radii -/

section Annulus

variable {P : Type*} [PseudoMetricSpace P]

/-- Any point `y` satisfying the empty-disk separation `inhibitionRadius ρ x y ≤ dist x y` lies at
distance at least the inner annulus radius `ρ(x) / (1 + A)` from `x`. -/
theorem annulusInnerRadius_le_dist_of_emptyDisk {ρ : P → ℝ} {A : ℝ≥0}
    (hρ_lip : LipschitzWith A ρ) {x y : P} (hd : inhibitionRadius ρ x y ≤ dist x y) :
    annulusInnerRadius ρ (A : ℝ) x ≤ dist x y := by
  rw [annulusInnerRadius_apply]
  have hpos : (0 : ℝ) < 1 + (A : ℝ) := by linarith [A.coe_nonneg]
  rw [div_le_iff₀ hpos]
  have hlip : ρ x - ρ y ≤ (A : ℝ) * dist x y := by
    have h := hρ_lip.dist_le_mul x y
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  rw [inhibitionRadius_apply, min_le_iff] at hd
  rcases hd with hx | hy
  · nlinarith [A.coe_nonneg, dist_nonneg (x := x) (y := y)]
  · linarith

/-- Any point strictly inside the inner annulus radius strictly violates the empty-disk condition
with `x`. -/
theorem dist_lt_inhibitionRadius_of_lt_annulusInnerRadius {ρ : P → ℝ} {A : ℝ≥0}
    (hρ_lip : LipschitzWith A ρ) {x y : P} (hd : dist x y < annulusInnerRadius ρ (A : ℝ) x) :
    dist x y < inhibitionRadius ρ x y := by
  by_contra h
  exact hd.not_ge (annulusInnerRadius_le_dist_of_emptyDisk hρ_lip (not_lt.mp h))

/-- Any point within the closed inner annulus radius satisfies
`dist x y ≤ inhibitionRadius ρ x y`. -/
theorem dist_le_inhibitionRadius_of_le_annulusInnerRadius {ρ : P → ℝ} {A : ℝ≥0}
    (hρ_lip : LipschitzWith A ρ) {x y : P} (hd : dist x y ≤ annulusInnerRadius ρ (A : ℝ) x) :
    dist x y ≤ inhibitionRadius ρ x y := by
  rw [annulusInnerRadius_apply] at hd
  have hpos : (0 : ℝ) < 1 + (A : ℝ) := by linarith [A.coe_nonneg]
  have hmul : dist x y * (1 + (A : ℝ)) ≤ ρ x := (le_div_iff₀ hpos).mp hd
  have hlip : ρ x - ρ y ≤ (A : ℝ) * dist x y := by
    have h := hρ_lip.dist_le_mul x y
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  rw [inhibitionRadius_apply]
  refine le_min ?_ ?_
  · nlinarith [A.coe_nonneg, dist_nonneg (x := x) (y := y)]
  · linarith

/-- When `A < 1` and two points satisfy `dist x y ≤ ρ x + ρ y` (for instance, when their closed
disks of radii `ρ x` and `ρ y` meet), their distance is at most the outer annulus radius
`2 * ρ(x) / (1 - A)`. -/
theorem dist_le_annulusOuterRadius_of_balls_meet {ρ : P → ℝ} {A : ℝ≥0}
    (hρ_lip : LipschitzWith A ρ) (hA : (A : ℝ) < 1) {x y : P}
    (hmeet : dist x y ≤ ρ x + ρ y) :
    dist x y ≤ annulusOuterRadius ρ (A : ℝ) x := by
  rw [annulusOuterRadius_apply]
  have hpos : (0 : ℝ) < 1 - (A : ℝ) := sub_pos.mpr hA
  rw [le_div_iff₀ hpos]
  have hlip : ρ y - ρ x ≤ (A : ℝ) * dist x y := by
    have h := hρ_lip.dist_le_mul y x
    rw [Real.dist_eq, dist_comm] at h
    exact (le_abs_self _).trans h
  linarith

/-- Beyond the outer annulus radius `2 * ρ(x) / (1 - A)` (for `A < 1`), the closed inhibition
disks around `x` and `y` are disjoint. -/
theorem disjoint_closedBall_of_annulusOuterRadius_lt {ρ : P → ℝ} {A : ℝ≥0}
    (hρ_lip : LipschitzWith A ρ) (hA : (A : ℝ) < 1) {x y : P}
    (hd : annulusOuterRadius ρ (A : ℝ) x < dist x y) :
    Disjoint (Metric.closedBall x (ρ x)) (Metric.closedBall y (ρ y)) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_closedBall, dist_comm] at hzx
  rw [Metric.mem_closedBall] at hzy
  have hmeet : dist x y ≤ ρ x + ρ y := (dist_triangle x z y).trans (add_le_add hzx hzy)
  exact hd.not_ge (dist_le_annulusOuterRadius_of_balls_meet hρ_lip hA hmeet)

/-- In a variable-radius maximal Poisson-disk sampling with `R ≤ inhibitionRadius ρ` and
`A`-Lipschitz `ρ` (`A < 1`), any sample point `y ≠ x` covering a point `z` with `dist x z ≤ ρ x`
lies inside the closed sampling annulus around `x`. -/
theorem mem_annulus_of_maximal_covering {Ω X : Set P} {ρ : P → ℝ} {R : P → P → ℝ} {A : ℝ≥0}
    (hX : IsVariableMaximalPDS Ω X ρ R) (hρ_lip : LipschitzWith A ρ)
    (hR : ∀ u v, R u v ≤ inhibitionRadius ρ u v) (hA : (A : ℝ) < 1)
    {x y z : P} (hx : x ∈ X) (hxz : dist x z ≤ ρ x)
    (hy : y ∈ X) (hzy : dist z y ≤ R z y) (hyx : y ≠ x) :
    annulusInnerRadius ρ (A : ℝ) x ≤ dist x y ∧
      dist x y ≤ annulusOuterRadius ρ (A : ℝ) x := by
  rw [isVariableMaximalPDS_iff] at hX
  refine ⟨?_, ?_⟩
  · have hempty : inhibitionRadius ρ x y ≤ dist x y :=
      (isEmptyDisk_iff _ _).mp hX.1 x hx y hy hyx.symm
    exact annulusInnerRadius_le_dist_of_emptyDisk hρ_lip hempty
  · have hzy_le : dist z y ≤ ρ y :=
      hzy.trans ((hR z y).trans (inhibitionRadius_le_right ρ z y))
    have hmeet : dist x y ≤ ρ x + ρ y :=
      (dist_triangle x z y).trans (add_le_add hxz hzy_le)
    exact dist_le_annulusOuterRadius_of_balls_meet hρ_lip hA hmeet

/-- Existential maximal-covering form of `mem_annulus_of_maximal_covering`: any point `z ∈ Ω` with
`dist x z ≤ ρ x` that is not covered by `x` itself (`R z x < dist z x`) is covered by some sample
point `y ∈ X`, `y ≠ x`, lying in the sampling annulus around `x`. -/
theorem exists_mem_annulus_of_maximal_covering {Ω X : Set P} {ρ : P → ℝ} {R : P → P → ℝ}
    {A : ℝ≥0} (hX : IsVariableMaximalPDS Ω X ρ R) (hρ_lip : LipschitzWith A ρ)
    (hR : ∀ u v, R u v ≤ inhibitionRadius ρ u v) (hA : (A : ℝ) < 1)
    {x z : P} (hx : x ∈ X) (hz : z ∈ Ω) (hxz : dist x z ≤ ρ x) (hnotx : R z x < dist z x) :
    ∃ y ∈ X, y ≠ x ∧ annulusInnerRadius ρ (A : ℝ) x ≤ dist x y ∧
      dist x y ≤ annulusOuterRadius ρ (A : ℝ) x := by
  have hcov : IsMaximalCovering Ω X R := ((isVariableMaximalPDS_iff Ω X ρ R).mp hX).2
  obtain ⟨y, hy, hzy⟩ := (isMaximalCovering_iff Ω X R).mp hcov z hz
  have hyx : y ≠ x := by
    rintro rfl
    exact hnotx.not_ge hzy
  exact ⟨y, hy, hyx, mem_annulus_of_maximal_covering hX hρ_lip hR hA hx hxz hy hzy hyx⟩

end Annulus

/-! ### Background grid cell lists `N⁺`, `N⁻`, and `G_occ` -/

section GridCells

variable {P : Type*} [PseudoMetricSpace P]

/-- A bounded grid cell of diameter strictly less than the minimum inhibition radius `rMin`
contains at most one point of any empty-disk sample set `X`. -/
theorem subsingleton_inter_cell_of_diam_lt {X g : Set P} {ρ : P → ℝ} {rMin : ℝ}
    (hX : IsEmptyDisk X (inhibitionRadius ρ)) (hr : ∀ x ∈ X, rMin ≤ ρ x)
    (hg : Bornology.IsBounded g) (hdiam : Metric.diam g < rMin) :
    (X ∩ g).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h1 : rMin ≤ inhibitionRadius ρ x y := by
    rw [inhibitionRadius_apply]
    exact le_min (hr x hx.1) (hr y hy.1)
  have h2 : inhibitionRadius ρ x y ≤ dist x y :=
    (isEmptyDisk_iff _ _).mp hX x hx.1 y hy.1 hxy
  have h3 : dist x y ≤ Metric.diam g :=
    Metric.dist_le_diam_of_mem hg hx.2 hy.2
  linarith

/-- Under the strict empty-disk condition, a bounded grid cell of diameter at most `rMin` already
contains at most one sample point. -/
theorem subsingleton_inter_cell_of_strictEmptyDisk {X g : Set P} {ρ : P → ℝ} {rMin : ℝ}
    (hX : IsStrictEmptyDisk X (inhibitionRadius ρ)) (hr : ∀ x ∈ X, rMin ≤ ρ x)
    (hg : Bornology.IsBounded g) (hdiam : Metric.diam g ≤ rMin) :
    (X ∩ g).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h1 : rMin ≤ inhibitionRadius ρ x y := by
    rw [inhibitionRadius_apply]
    exact le_min (hr x hx.1) (hr y hy.1)
  have h2 : inhibitionRadius ρ x y < dist x y :=
    (isStrictEmptyDisk_iff _ _).mp hX x hx.1 y hy.1 hxy
  have h3 : dist x y ≤ Metric.diam g :=
    Metric.dist_le_diam_of_mem hg hx.2 hy.2
  linarith

/-- Every cell `g ∈ G` containing a point `y` within `inhibitionRadius ρ x y` of `x ∈ C x` belongs
to the conflict-search cell list `neighborCellsPlus G C ρ x`. -/
theorem mem_neighborCellsPlus_of_dist_le_inhibitionRadius {G : Set (Set P)} {C : P → Set P}
    {ρ : P → ℝ} {x y : P} {g : Set P} (hx : x ∈ C x) (hg : g ∈ G) (hy : y ∈ g)
    (hdist : dist x y ≤ inhibitionRadius ρ x y) :
    g ∈ neighborCellsPlus G C ρ x := by
  rw [mem_neighborCellsPlus_iff]
  refine ⟨hg, ?_⟩
  exact (PaperLib.Metric.setDist_le_dist_of_mem hx hy).trans
    (hdist.trans (inhibitionRadius_le_left ρ x y))

/-- Skipping cells outside `neighborCellsPlus G C ρ x` can never miss an empty-disk conflict:
every point `y` in any cell `g ∈ G \ N⁺(x)` satisfies `inhibitionRadius ρ x y < dist x y`. -/
theorem inhibitionRadius_lt_dist_of_notMem_neighborCellsPlus {G : Set (Set P)} {C : P → Set P}
    {ρ : P → ℝ} {x y : P} {g : Set P} (hx : x ∈ C x) (hg : g ∈ G)
    (hnot : g ∉ neighborCellsPlus G C ρ x) (hy : y ∈ g) :
    inhibitionRadius ρ x y < dist x y := by
  by_contra h
  exact hnot (mem_neighborCellsPlus_of_dist_le_inhibitionRadius hx hg hy (not_lt.mp h))

/-- Every point `y` in an exclusion cell `g ∈ exclusionCellsMinus G C ρ A x` lies within the
inhibition radius of `x ∈ C x`. -/
theorem dist_le_inhibitionRadius_of_mem_exclusionCellsMinus {G : Set (Set P)} {C : P → Set P}
    {ρ : P → ℝ} {A : ℝ≥0} {x y : P} {g : Set P} (hρ_lip : LipschitzWith A ρ)
    (hx : x ∈ C x) (hg : g ∈ exclusionCellsMinus G C ρ (A : ℝ) x) (hy : y ∈ g) :
    dist x y ≤ inhibitionRadius ρ x y := by
  have ⟨hbdd, hdiam⟩ := (mem_exclusionCellsMinus_iff.mp hg).2
  have hxy : dist x y ≤ annulusInnerRadius ρ (A : ℝ) x :=
    (Metric.dist_le_diam_of_mem hbdd (Or.inr hx) (Or.inl hy)).trans hdiam
  exact dist_le_inhibitionRadius_of_le_annulusInnerRadius hρ_lip hxy

/-- Every point `p` in any occupied cell `g ∈ occupiedCells G C ρ A X` lies within the inhibition
radius of some accepted point `x ∈ X`. -/
theorem exists_conflict_of_mem_occupiedCell {G : Set (Set P)} {C : P → Set P}
    {ρ : P → ℝ} {A : ℝ≥0} {X : Set P} {g : Set P} {p : P}
    (hρ_lip : LipschitzWith A ρ) (hC_mem : ∀ u ∈ X, u ∈ C u)
    (hg : g ∈ occupiedCells G C ρ (A : ℝ) X) (hp : p ∈ g) :
    ∃ x ∈ X, dist x p ≤ inhibitionRadius ρ x p := by
  obtain ⟨x, hx, hmem⟩ := mem_occupiedCells_iff.mp hg
  exact ⟨x, hx, dist_le_inhibitionRadius_of_mem_exclusionCellsMinus hρ_lip (hC_mem x hx) hmem hp⟩

/-- If a candidate's cell `C p` lies in `occupiedCells G C ρ A X`, then `p` lies within the
inhibition radius of some accepted point `x ∈ X`. -/
theorem exists_conflict_of_mem_occupiedCells {G : Set (Set P)} {C : P → Set P}
    {ρ : P → ℝ} {A : ℝ≥0} {X : Set P} {p : P}
    (hρ_lip : LipschitzWith A ρ) (hC_mem : ∀ u, u ∈ C u)
    (hocc : C p ∈ occupiedCells G C ρ (A : ℝ) X) :
    ∃ x ∈ X, dist x p ≤ inhibitionRadius ρ x p :=
  exists_conflict_of_mem_occupiedCell hρ_lip (fun u _ ↦ hC_mem u) hocc (hC_mem p)

end GridCells

/-! ### Grid-accelerated acceptance, invariant preservation, and termination -/

section Algorithm1

variable {P : Type*} [PseudoMetricSpace P]

/-- Grid-accelerated candidate acceptance predicate: candidate `p` passes the cell-list check
against `X` if every sample point `y ∈ X` contained in a cell `g ∈ neighborCellsPlus G C ρ p`
satisfies `inhibitionRadius ρ p y ≤ dist p y`. -/
def GridAccepts (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (X : Set P) (p : P) : Prop :=
  ∀ g ∈ neighborCellsPlus G C ρ p, ∀ y ∈ X ∩ g, inhibitionRadius ρ p y ≤ dist p y

/-- Unfolding lemma for `GridAccepts`. -/
theorem gridAccepts_def (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (X : Set P) (p : P) :
    GridAccepts G C ρ X p ↔
      ∀ g ∈ neighborCellsPlus G C ρ p, ∀ y ∈ X ∩ g, inhibitionRadius ρ p y ≤ dist p y := by
  rfl

/-- Characterization of `GridAccepts` as a `simp` lemma. -/
@[simp]
theorem gridAccepts_iff (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (X : Set P) (p : P) :
    GridAccepts G C ρ X p ↔
      ∀ g ∈ neighborCellsPlus G C ρ p, ∀ y ∈ X ∩ g, inhibitionRadius ρ p y ≤ dist p y := by
  rfl

/-- Exactness of the cell-list acceptance test: checking only points in cells of
`neighborCellsPlus G C ρ p` is equivalent to checking every sample point `y ∈ X`. -/
theorem gridAccepts_iff_forall_emptyDisk {G : Set (Set P)} {C : P → Set P} {ρ : P → ℝ}
    {X : Set P} {p : P} (hC_mem : ∀ u, u ∈ C u) (hC_in : ∀ u ∈ X, C u ∈ G) :
    GridAccepts G C ρ X p ↔ ∀ y ∈ X, inhibitionRadius ρ p y ≤ dist p y := by
  rw [gridAccepts_iff]
  constructor
  · intro hacc y hy
    by_contra hlt
    have hle : dist p y ≤ inhibitionRadius ρ p y := (not_le.mp hlt).le
    have hcell : C y ∈ neighborCellsPlus G C ρ p :=
      mem_neighborCellsPlus_of_dist_le_inhibitionRadius (hC_mem p) (hC_in y hy) (hC_mem y) hle
    exact hlt (hacc (C y) hcell y ⟨hy, hC_mem y⟩)
  · intro hall g _ y hy
    exact hall y hy.1

/-- Accepting a candidate `p` that satisfies `GridAccepts` preserves the empty-disk invariant for
`insert p X`. -/
theorem isEmptyDisk_insert_of_gridAccepts {G : Set (Set P)} {C : P → Set P} {ρ : P → ℝ}
    {X : Set P} {p : P} (hX : IsEmptyDisk X (inhibitionRadius ρ))
    (hC_mem : ∀ u, u ∈ C u) (hC_in : ∀ u ∈ X, C u ∈ G) (hacc : GridAccepts G C ρ X p) :
    IsEmptyDisk (insert p X) (inhibitionRadius ρ) := by
  have hp : ∀ y ∈ X, inhibitionRadius ρ p y ≤ dist p y :=
    (gridAccepts_iff_forall_emptyDisk hC_mem hC_in).mp hacc
  rw [isEmptyDisk_iff]
  intro x hx y hy hxy
  rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
  · exact (hxy rfl).elim
  · exact hp y hy'
  · rw [inhibitionRadius_comm, dist_comm]
    exact hp x hx'
  · exact (isEmptyDisk_iff _ _).mp hX x hx' y hy' hxy

/-- Exact incremental update rule for the occupied cell set `G_occ` upon inserting an accepted
point `p` into `X`. -/
theorem occupiedCells_insert (G : Set (Set P)) (C : P → Set P) (ρ : P → ℝ) (A : ℝ)
    (X : Set P) (p : P) :
    occupiedCells G C ρ A (insert p X) =
      occupiedCells G C ρ A X ∪ exclusionCellsMinus G C ρ A p := by
  ext g
  simp only [mem_occupiedCells_iff, Set.mem_insert_iff, Set.mem_union]
  constructor
  · rintro ⟨x, rfl | hx, hmem⟩
    · exact Or.inr hmem
    · exact Or.inl ⟨x, hx, hmem⟩
  · rintro (⟨x, hx, hmem⟩ | hmem)
    · exact ⟨x, Or.inr hx, hmem⟩
    · exact ⟨p, Or.inl rfl, hmem⟩

/-- Finite-packing termination bound: on a totally bounded domain `Ω` with a uniform positive
lower bound `0 < rMin ≤ ρ x`, there is a finite upper bound `M` on the cardinality of every
finite empty-disk sample set `X ⊆ Ω`. -/
theorem card_le_of_isEmptyDisk_totallyBounded {Ω : Set P} {ρ : P → ℝ} {rMin : ℝ}
    (hΩ : TotallyBounded Ω) (hrMin : 0 < rMin) (hρ : ∀ x ∈ Ω, rMin ≤ ρ x) :
    ∃ M : ℕ, ∀ X : Finset P, (X : Set P) ⊆ Ω →
      IsEmptyDisk (X : Set P) (inhibitionRadius ρ) → X.card ≤ M := by
  classical
  obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.mp hΩ (rMin / 2) (half_pos hrMin)
  have hcov' : ∀ x ∈ Ω, ∃ t, t ∈ T ∧ x ∈ Metric.ball t (rMin / 2) := fun x hx ↦ by
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨t, ht, hxt⟩
  refine ⟨hT.toFinset.card, fun X hXΩ hX ↦ ?_⟩
  let f : P → P := fun x ↦ if hx : x ∈ Ω then (hcov' x hx).choose else x
  have hf_mem : ∀ {x : P} (hx : x ∈ Ω), f x ∈ T ∧ x ∈ Metric.ball (f x) (rMin / 2) := by
    intro x hx
    have hfx : f x = (hcov' x hx).choose := by simp [f, hx]
    rw [hfx]
    exact (hcov' x hx).choose_spec
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    have hxΩ : x ∈ Ω := hXΩ hx
    exact hT.mem_toFinset.mpr (hf_mem hxΩ).1
  · intro x hx y hy hxy
    by_contra hne
    have hxΩ : x ∈ Ω := hXΩ hx
    have hyΩ : y ∈ Ω := hXΩ hy
    have hxt : dist x (f x) < rMin / 2 := Metric.mem_ball.mp (hf_mem hxΩ).2
    have hyt : dist y (f x) < rMin / 2 := by
      rw [hxy]
      exact Metric.mem_ball.mp (hf_mem hyΩ).2
    have hdist_lt : dist x y < rMin := by
      have htri : dist x y ≤ dist x (f x) + dist (f x) y := dist_triangle x (f x) y
      rw [dist_comm (f x) y] at htri
      linarith
    have hr_le : rMin ≤ inhibitionRadius ρ x y := by
      rw [inhibitionRadius_apply]
      exact le_min (hρ x hxΩ) (hρ y hyΩ)
    have hempty : inhibitionRadius ρ x y ≤ dist x y :=
      (isEmptyDisk_iff _ _).mp hX x hx y hy hne
    linarith

end Algorithm1

end Papers.arxiv_2111_13742

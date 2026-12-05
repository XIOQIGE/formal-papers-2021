module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Balisacan, Monique Chyba, Corey
   Shanbrom, George Wilkens, "Geometric methods for efficient planar swimming of copepod
   nauplii", arXiv:2104.09610 (v1), https://arxiv.org/abs/2104.09610, DOI:
   https://doi.org/10.3390/mi12060706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Copepod Microswimmer Kinematic Model and Control Vector Fields

This module formalizes the kinematic configuration space, resistance matrix `M`, force vectors
`K_i`, non-overlap constraints, and driftless affine control vector fields `F_1, F_2` for the
planar slender-body Stokes-flow copepod swimmer from Section 2 of
`arXiv:2104.09610v1`.

## Main declarations
- `Papers.arxiv_2104_09610.mkState5`: constructs a state `(x, y, φ, θ₁, θ₂)` in the canonical
  Euclidean state space `EuclideanSpace ℝ (Fin 5)`.
- `Papers.arxiv_2104_09610.sixLegConstraint`,
  `Papers.arxiv_2104_09610.twoLegBoxConstraint`: non-overlap angular constraints (`eq: constraint`
  and `eq: constraint 2 legs`).
- `Papers.arxiv_2104_09610.resistanceMatrix`, `Papers.arxiv_2104_09610.forceVector`: the
  `3 × 3` resistance matrix `M` (`eq: M`) and leg force vectors `K_i` (`eq: K`, `Ki`).
- `Papers.arxiv_2104_09610.resistanceMatrix_isSymm`,
  `Papers.arxiv_2104_09610.resistanceMatrix_posDef`: symmetry of `M` for all `n` and positive
  definiteness of `M` for `1 ≤ n ≤ 2`.
- `Papers.arxiv_2104_09610.copepodF1`, `Papers.arxiv_2104_09610.copepodF2`: explicit two-legged
  control vector fields (`eq: 2legF1`, `eq: 2legF2`), verified to satisfy `M · (F_i)_{1..3} = K_i`,
  `C^∞` smoothness, leg-exchange symmetry, time-reversibility, `SE(2)` equivariance, and
  bisector-frame reduction.

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 2.1 (`eq: constraint`), Section 2.2
  (`eq: K`, `eq: M`), Section 2.3 (`Ki`, `eq: Control System`, `eq: Control System 2 legs`,
  `eq: 2legF1`, `eq: 2legF2`), Section 3 (`eq: constraint 2 legs`).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2104_09610

open Real Matrix

@[expose] public section

/-- Construct a configuration state `(x, y, φ, θ₁, θ₂)` of the two-legged planar copepod
in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def mkState5 (x y φ θ₁ θ₂ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![x, y, φ, θ₁, θ₂]

/-- Definitional unfolding of `mkState5`. -/
lemma mkState5_def :
    mkState5 = fun x y φ θ₁ θ₂ ↦ WithLp.toLp 2 (![x, y, φ, θ₁, θ₂] : Fin 5 → ℝ) :=
  rfl

@[simp]
lemma mkState5_apply_zero (x y φ θ₁ θ₂ : ℝ) : mkState5 x y φ θ₁ θ₂ 0 = x := rfl

@[simp]
lemma mkState5_apply_one (x y φ θ₁ θ₂ : ℝ) : mkState5 x y φ θ₁ θ₂ 1 = y := rfl

@[simp]
lemma mkState5_apply_two (x y φ θ₁ θ₂ : ℝ) : mkState5 x y φ θ₁ θ₂ 2 = φ := rfl

@[simp]
lemma mkState5_apply_three (x y φ θ₁ θ₂ : ℝ) : mkState5 x y φ θ₁ θ₂ 3 = θ₁ := rfl

@[simp]
lemma mkState5_apply_four (x y φ θ₁ θ₂ : ℝ) : mkState5 x y φ θ₁ θ₂ 4 = θ₂ := rfl

/-- Coordinate decomposition of any `q : EuclideanSpace ℝ (Fin 5)`. -/
lemma state5_eq_mkState5 (q : EuclideanSpace ℝ (Fin 5)) :
    q = mkState5 (q 0) (q 1) (q 2) (q 3) (q 4) := by
  ext i
  fin_cases i <;> rfl

/-- Extensionality for two states in `EuclideanSpace ℝ (Fin 5)` via their five coordinates. -/
theorem state5_ext {q₁ q₂ : EuclideanSpace ℝ (Fin 5)}
    (h0 : q₁ 0 = q₂ 0) (h1 : q₁ 1 = q₂ 1) (h2 : q₁ 2 = q₂ 2)
    (h3 : q₁ 3 = q₂ 3) (h4 : q₁ 4 = q₂ 4) : q₁ = q₂ := by
  ext i
  fin_cases i <;> assumption

/-- Non-overlap leg-angle constraint `0 ≤ θ₁ ≤ θ₂ ≤ θ₃ ≤ π ≤ θ₄ ≤ θ₅ ≤ θ₆ ≤ 2π` for the
six-legged planar copepod (`eq: constraint`). -/
def sixLegConstraint (θ : Fin 6 → ℝ) : Prop :=
  0 ≤ θ 0 ∧ θ 0 ≤ θ 1 ∧ θ 1 ≤ θ 2 ∧ θ 2 ≤ Real.pi ∧
    Real.pi ≤ θ 3 ∧ θ 3 ≤ θ 4 ∧ θ 4 ≤ θ 5 ∧ θ 5 ≤ 2 * Real.pi

/-- Definitional unfolding of `sixLegConstraint`. -/
lemma sixLegConstraint_def (θ : Fin 6 → ℝ) :
    sixLegConstraint θ =
      (0 ≤ θ 0 ∧ θ 0 ≤ θ 1 ∧ θ 1 ≤ θ 2 ∧ θ 2 ≤ Real.pi ∧
        Real.pi ≤ θ 3 ∧ θ 3 ≤ θ 4 ∧ θ 4 ≤ θ 5 ∧ θ 5 ≤ 2 * Real.pi) :=
  rfl

/-- Constraint box `0 ≤ θ₁ ≤ π ≤ θ₂ ≤ 2π` keeping each leg of the two-legged copepod on
its respective side of the body (`eq: constraint 2 legs`). -/
def twoLegBoxConstraint (q : EuclideanSpace ℝ (Fin 5)) : Prop :=
  0 ≤ q 3 ∧ q 3 ≤ Real.pi ∧ Real.pi ≤ q 4 ∧ q 4 ≤ 2 * Real.pi

/-- Definitional unfolding of `twoLegBoxConstraint`. -/
lemma twoLegBoxConstraint_def (q : EuclideanSpace ℝ (Fin 5)) :
    twoLegBoxConstraint q = (0 ≤ q 3 ∧ q 3 ≤ Real.pi ∧ Real.pi ≤ q 4 ∧ q 4 ≤ 2 * Real.pi) :=
  rfl

/-- Characterization of `twoLegBoxConstraint` in coordinates. -/
@[simp]
lemma twoLegBoxConstraint_iff (q : EuclideanSpace ℝ (Fin 5)) :
    twoLegBoxConstraint q ↔ 0 ≤ q 3 ∧ q 3 ≤ Real.pi ∧ Real.pi ≤ q 4 ∧ q 4 ≤ 2 * Real.pi :=
  Iff.rfl

/-- The `3 × 3` slender-body Stokes resistance matrix `M` (`eq: M`) for an `n`-legged planar
copepod at body orientation `φ` and relative leg angles `θ : Fin n → ℝ`, where `α_i = θ_i + φ`. -/
noncomputable def resistanceMatrix {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => ∑ i : Fin n, (1 + Real.sin (θ i + φ) ^ 2)
    | 0, 1 => -∑ i : Fin n, Real.sin (θ i + φ) * Real.cos (θ i + φ)
    | 0, 2 => -∑ i : Fin n, Real.sin (θ i + φ)
    | 1, 0 => -∑ i : Fin n, Real.sin (θ i + φ) * Real.cos (θ i + φ)
    | 1, 1 => ∑ i : Fin n, (1 + Real.cos (θ i + φ) ^ 2)
    | 1, 2 => ∑ i : Fin n, Real.cos (θ i + φ)
    | 2, 0 => -∑ i : Fin n, Real.sin (θ i + φ)
    | 2, 1 => ∑ i : Fin n, Real.cos (θ i + φ)
    | 2, 2 => 2

/-- Definitional unfolding of `resistanceMatrix`. -/
lemma resistanceMatrix_def {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) :
    resistanceMatrix φ θ =
      Matrix.of fun r c ↦
        match r, c with
        | 0, 0 => ∑ i : Fin n, (1 + Real.sin (θ i + φ) ^ 2)
        | 0, 1 => -∑ i : Fin n, Real.sin (θ i + φ) * Real.cos (θ i + φ)
        | 0, 2 => -∑ i : Fin n, Real.sin (θ i + φ)
        | 1, 0 => -∑ i : Fin n, Real.sin (θ i + φ) * Real.cos (θ i + φ)
        | 1, 1 => ∑ i : Fin n, (1 + Real.cos (θ i + φ) ^ 2)
        | 1, 2 => ∑ i : Fin n, Real.cos (θ i + φ)
        | 2, 0 => -∑ i : Fin n, Real.sin (θ i + φ)
        | 2, 1 => ∑ i : Fin n, Real.cos (θ i + φ)
        | 2, 2 => 2 :=
  rfl

/-- The `i`-th hydrodynamic force column vector `K_i = (sin α_i, -cos α_i, -2/3)^T` (`Ki`)
for `α_i = θ_i + φ`. -/
noncomputable def forceVector {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) (i : Fin n) : Fin 3 → ℝ :=
  ![Real.sin (θ i + φ), -Real.cos (θ i + φ), -(2 / 3 : ℝ)]

/-- Definitional unfolding of `forceVector`. -/
lemma forceVector_def {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    forceVector φ θ i = ![Real.sin (θ i + φ), -Real.cos (θ i + φ), -(2 / 3 : ℝ)] :=
  rfl

@[simp]
lemma forceVector_zero {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    forceVector φ θ i 0 = Real.sin (θ i + φ) := rfl

@[simp]
lemma forceVector_one {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    forceVector φ θ i 1 = -Real.cos (θ i + φ) := rfl

@[simp]
lemma forceVector_two {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    forceVector φ θ i 2 = -(2 / 3 : ℝ) := rfl

/-- The resistance matrix `resistanceMatrix φ θ` is symmetric for any number of legs `n`. -/
theorem resistanceMatrix_isSymm {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) :
    (resistanceMatrix φ θ).IsSymm := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [resistanceMatrix]

/-- Exact sum-of-squares expansion of the quadratic form `vᵀ M v` of `resistanceMatrix φ θ`. -/
theorem resistanceMatrix_quadForm {n : ℕ} (φ : ℝ) (θ : Fin n → ℝ) (v : Fin 3 → ℝ) :
    (∑ r : Fin 3, ∑ c : Fin 3, v r * resistanceMatrix φ θ r c * v c) =
      (n : ℝ) * (v 0 ^ 2 + v 1 ^ 2) +
        (∑ i : Fin n, (v 0 * Real.sin (θ i + φ) - v 1 * Real.cos (θ i + φ) - v 2) ^ 2) +
        (2 - (n : ℝ)) * v 2 ^ 2 := by
  simp only [Fin.sum_univ_three, resistanceMatrix, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul, neg_mul, mul_neg]
  have hsum :
      (∑ i : Fin n, (v 0 * Real.sin (θ i + φ) - v 1 * Real.cos (θ i + φ) - v 2) ^ 2) =
      (∑ i : Fin n,
        (v 0 * Real.sin (θ i + φ) ^ 2 * v 0 +
          -(v 0 * (Real.sin (θ i + φ) * Real.cos (θ i + φ)) * v 1) +
          -(v 0 * Real.sin (θ i + φ) * v 2) +
          (-(v 1 * (Real.sin (θ i + φ) * Real.cos (θ i + φ)) * v 0) +
            v 1 * Real.cos (θ i + φ) ^ 2 * v 1 +
            v 1 * Real.cos (θ i + φ) * v 2) +
          (-(v 2 * Real.sin (θ i + φ) * v 0) + v 2 * Real.cos (θ i + φ) * v 1))) +
        (n : ℝ) * v 2 ^ 2 := by
    have hconst : (n : ℝ) * v 2 ^ 2 = ∑ _i : Fin n, v 2 ^ 2 := by simp [nsmul_eq_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h00 : (∑ i : Fin n, v 0 * (1 + Real.sin (θ i + φ) ^ 2) * v 0) =
      (n : ℝ) * v 0 ^ 2 + ∑ i : Fin n, v 0 * Real.sin (θ i + φ) ^ 2 * v 0 := by
    have hc : (n : ℝ) * v 0 ^ 2 = ∑ _i : Fin n, v 0 ^ 2 := by simp [nsmul_eq_mul]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h11 : (∑ i : Fin n, v 1 * (1 + Real.cos (θ i + φ) ^ 2) * v 1) =
      (n : ℝ) * v 1 ^ 2 + ∑ i : Fin n, v 1 * Real.cos (θ i + φ) ^ 2 * v 1 := by
    have hc : (n : ℝ) * v 1 ^ 2 = ∑ _i : Fin n, v 1 ^ 2 := by simp [nsmul_eq_mul]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h00, h11, hsum]
  have hcomb :
      (∑ i : Fin n, v 0 * Real.sin (θ i + φ) ^ 2 * v 0) +
        -(∑ i : Fin n, v 0 * (Real.sin (θ i + φ) * Real.cos (θ i + φ)) * v 1) +
        -(∑ i : Fin n, v 0 * Real.sin (θ i + φ) * v 2) +
        (-(∑ i : Fin n, v 1 * (Real.sin (θ i + φ) * Real.cos (θ i + φ)) * v 0) +
          (∑ i : Fin n, v 1 * Real.cos (θ i + φ) ^ 2 * v 1) +
          ∑ i : Fin n, v 1 * Real.cos (θ i + φ) * v 2) +
        (-(∑ i : Fin n, v 2 * Real.sin (θ i + φ) * v 0) +
          ∑ i : Fin n, v 2 * Real.cos (θ i + φ) * v 1) =
      ∑ i : Fin n,
        (v 0 * Real.sin (θ i + φ) ^ 2 * v 0 +
          -(v 0 * (Real.sin (θ i + φ) * Real.cos (θ i + φ)) * v 1) +
          -(v 0 * Real.sin (θ i + φ) * v 2) +
          (-(v 1 * (Real.sin (θ i + φ) * Real.cos (θ i + φ)) * v 0) +
            v 1 * Real.cos (θ i + φ) ^ 2 * v 1 +
            v 1 * Real.cos (θ i + φ) * v 2) +
          (-(v 2 * Real.sin (θ i + φ) * v 0) + v 2 * cos (θ i + φ) * v 1)) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  linarith

/-- The resistance matrix `resistanceMatrix φ θ` is positive definite for `1 ≤ n ≤ 2`
(covering the one-legged and two-legged copepod models). -/
theorem resistanceMatrix_posDef {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (φ : ℝ) (θ : Fin n → ℝ) :
    (resistanceMatrix φ θ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨resistanceMatrix_isSymm φ θ, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ (resistanceMatrix φ θ).mulVec v =
      ∑ r : Fin 3, ∑ c : Fin 3, v r * resistanceMatrix φ θ r c * v c := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hquad, resistanceMatrix_quadForm]
  have hi0 : Nonempty (Fin n) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn1⟩⟩
  obtain ⟨i₀⟩ := hi0
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2' : (n : ℝ) ≤ 2 := Nat.cast_le.mpr hn2
  have hsum_nonneg :
      0 ≤ ∑ i : Fin n, (v 0 * Real.sin (θ i + φ) - v 1 * Real.cos (θ i + φ) - v 2) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases hv01 : v 0 = 0 ∧ v 1 = 0
  · have hv2 : v 2 ≠ 0 := by
      intro h2
      exact hv (funext fun j ↦ by fin_cases j <;> simp [hv01.1, hv01.2, h2])
    have hv2_sq : 0 < v 2 ^ 2 := sq_pos_of_ne_zero hv2
    have hpos_i0 : 0 < (v 0 * Real.sin (θ i₀ + φ) - v 1 * Real.cos (θ i₀ + φ) - v 2) ^ 2 := by
      simpa [hv01.1, hv01.2] using hv2_sq
    have hsum_pos :
        0 < ∑ i : Fin n, (v 0 * Real.sin (θ i + φ) - v 1 * Real.cos (θ i + φ) - v 2) ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hpos_i0⟩
    have hrem : 0 ≤ (2 - (n : ℝ)) * v 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    simp only [hv01.1, hv01.2] at hsum_pos ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero, zero_add]
    linarith
  · have hv01_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by tauto
    have hv01_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases hv01_or with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hfirst : 0 < (n : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := mul_pos (by linarith) hv01_sq
    have hrem : 0 ≤ (2 - (n : ℝ)) * v 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- Explicit first control vector field `F₁` (`eq: 2legF1`) of the two-legged planar copepod on
`EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def copepodF1 (q : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let φ := q 2
  let θ₁ := q 3
  let θ₂ := q 4
  let d := 24 * (Real.cos (θ₁ - θ₂) - 3)
  mkState5
    (-(Real.sin (θ₁ - 2 * θ₂ - φ) - Real.sin (2 * θ₁ - θ₂ + φ) +
        17 * Real.sin (θ₁ + φ) - 7 * Real.sin (θ₂ + φ)) / d)
    (-(Real.cos (θ₁ - 2 * θ₂ - φ) + Real.cos (2 * θ₁ - θ₂ + φ) -
        17 * Real.cos (θ₁ + φ) + 7 * Real.cos (θ₂ + φ)) / d)
    ((Real.cos (θ₁ - θ₂) - 3) / 12)
    1
    0

/-- Definitional unfolding of `copepodF1`. -/
lemma copepodF1_def :
    copepodF1 = fun q : EuclideanSpace ℝ (Fin 5) ↦
      let φ := q 2
      let θ₁ := q 3
      let θ₂ := q 4
      let d := 24 * (Real.cos (θ₁ - θ₂) - 3)
      mkState5
        (-(Real.sin (θ₁ - 2 * θ₂ - φ) - Real.sin (2 * θ₁ - θ₂ + φ) +
            17 * Real.sin (θ₁ + φ) - 7 * Real.sin (θ₂ + φ)) / d)
        (-(Real.cos (θ₁ - 2 * θ₂ - φ) + Real.cos (2 * θ₁ - θ₂ + φ) -
            17 * Real.cos (θ₁ + φ) + 7 * Real.cos (θ₂ + φ)) / d)
        ((Real.cos (θ₁ - θ₂) - 3) / 12)
        1
        0 :=
  rfl

/-- Explicit second control vector field `F₂` (`eq: 2legF2`) of the two-legged planar copepod on
`EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def copepodF2 (q : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let φ := q 2
  let θ₁ := q 3
  let θ₂ := q 4
  let d := 24 * (Real.cos (θ₁ - θ₂) - 3)
  mkState5
    (-(Real.sin (θ₁ - 2 * θ₂ - φ) - Real.sin (2 * θ₁ - θ₂ + φ) +
        17 * Real.sin (θ₂ + φ) - 7 * Real.sin (θ₁ + φ)) / d)
    (-(Real.cos (θ₁ - 2 * θ₂ - φ) + Real.cos (2 * θ₁ - θ₂ + φ) -
        17 * Real.cos (θ₂ + φ) + 7 * Real.cos (θ₁ + φ)) / d)
    ((Real.cos (θ₁ - θ₂) - 3) / 12)
    0
    1

/-- Definitional unfolding of `copepodF2`. -/
lemma copepodF2_def :
    copepodF2 = fun q : EuclideanSpace ℝ (Fin 5) ↦
      let φ := q 2
      let θ₁ := q 3
      let θ₂ := q 4
      let d := 24 * (Real.cos (θ₁ - θ₂) - 3)
      mkState5
        (-(Real.sin (θ₁ - 2 * θ₂ - φ) - Real.sin (2 * θ₁ - θ₂ + φ) +
            17 * Real.sin (θ₂ + φ) - 7 * Real.sin (θ₁ + φ)) / d)
        (-(Real.cos (θ₁ - 2 * θ₂ - φ) + Real.cos (2 * θ₁ - θ₂ + φ) -
            17 * Real.cos (θ₂ + φ) + 7 * Real.cos (θ₁ + φ)) / d)
        ((Real.cos (θ₁ - θ₂) - 3) / 12)
        0
        1 :=
  rfl

@[simp]
lemma copepodF1_apply_zero (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF1 q 0 =
      -(Real.sin (q 3 - 2 * q 4 - q 2) - Real.sin (2 * q 3 - q 4 + q 2) +
          17 * Real.sin (q 3 + q 2) - 7 * Real.sin (q 4 + q 2)) /
        (24 * (Real.cos (q 3 - q 4) - 3)) :=
  rfl

@[simp]
lemma copepodF1_apply_one (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF1 q 1 =
      -(Real.cos (q 3 - 2 * q 4 - q 2) + Real.cos (2 * q 3 - q 4 + q 2) -
          17 * Real.cos (q 3 + q 2) + 7 * Real.cos (q 4 + q 2)) /
        (24 * (Real.cos (q 3 - q 4) - 3)) :=
  rfl

@[simp]
lemma copepodF1_apply_two (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF1 q 2 = (Real.cos (q 3 - q 4) - 3) / 12 := rfl

@[simp]
lemma copepodF1_apply_three (q : EuclideanSpace ℝ (Fin 5)) : copepodF1 q 3 = 1 := rfl

@[simp]
lemma copepodF1_apply_four (q : EuclideanSpace ℝ (Fin 5)) : copepodF1 q 4 = 0 := rfl

@[simp]
lemma copepodF2_apply_zero (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF2 q 0 =
      -(Real.sin (q 3 - 2 * q 4 - q 2) - Real.sin (2 * q 3 - q 4 + q 2) +
          17 * Real.sin (q 4 + q 2) - 7 * Real.sin (q 3 + q 2)) /
        (24 * (Real.cos (q 3 - q 4) - 3)) :=
  rfl

@[simp]
lemma copepodF2_apply_one (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF2 q 1 =
      -(Real.cos (q 3 - 2 * q 4 - q 2) + Real.cos (2 * q 3 - q 4 + q 2) -
          17 * Real.cos (q 4 + q 2) + 7 * Real.cos (q 3 + q 2)) /
        (24 * (Real.cos (q 3 - q 4) - 3)) :=
  rfl

@[simp]
lemma copepodF2_apply_two (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF2 q 2 = (Real.cos (q 3 - q 4) - 3) / 12 := rfl

@[simp]
lemma copepodF2_apply_three (q : EuclideanSpace ℝ (Fin 5)) : copepodF2 q 3 = 0 := rfl

@[simp]
lemma copepodF2_apply_four (q : EuclideanSpace ℝ (Fin 5)) : copepodF2 q 4 = 1 := rfl

/-- The denominator `24 * (cos(θ₁ - θ₂) - 3)` appearing in `copepodF1` and `copepodF2` is
strictly negative and hence never vanishes. -/
lemma denom_twoLeg_ne_zero (ψ : ℝ) : 24 * (Real.cos ψ - 3) ≠ 0 := by
  have hcos : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  linarith

/-- Bisector-frame simplified components of `copepodF1`: in the frame rotated by
`χ = (θ₁ + θ₂)/2 + φ` with `ψ = θ₁ - θ₂`, the first two components of `copepodF1` simplify
to `R(χ) (-sin(ψ/2)/(cos ψ - 3), -cos(ψ/2)/6)`. -/
theorem copepodF1_bisector_components (q : EuclideanSpace ℝ (Fin 5)) :
    let ψ := q 3 - q 4
    let χ := (q 3 + q 4) / 2 + q 2
    let w1x := -Real.sin (ψ / 2) / (Real.cos ψ - 3)
    let w1y := -Real.cos (ψ / 2) / 6
    copepodF1 q 0 = Real.cos χ * w1x - Real.sin χ * w1y ∧
      copepodF1 q 1 = Real.sin χ * w1x + Real.cos χ * w1y := by
  dsimp only [copepodF1]
  rw [mkState5_apply_zero, mkState5_apply_one]
  set φ := q 2
  set θ₁ := q 3
  set θ₂ := q 4
  set ψ := θ₁ - θ₂
  set χ := (θ₁ + θ₂) / 2 + φ
  have hd : Real.cos ψ - 3 ≠ 0 := by have := Real.cos_le_one ψ; linarith
  have h24 : 24 * (Real.cos ψ - 3) ≠ 0 := denom_twoLeg_ne_zero ψ
  have ha1 : θ₁ + φ = χ + ψ / 2 := by dsimp [χ, ψ]; ring
  have ha2 : θ₂ + φ = χ - ψ / 2 := by dsimp [χ, ψ]; ring
  have hb1 : θ₁ - 2 * θ₂ - φ = (3 * ψ / 2) - χ := by dsimp [χ, ψ]; ring
  have hb2 : 2 * θ₁ - θ₂ + φ = χ + (3 * ψ / 2) := by dsimp [χ, ψ]; ring
  have hsin_diff :
      Real.sin (θ₁ - 2 * θ₂ - φ) - Real.sin (2 * θ₁ - θ₂ + φ) =
        -2 * Real.sin χ * Real.cos (3 * ψ / 2) := by
    rw [hb1, hb2]
    clear_value χ
    generalize 3 * ψ / 2 = u
    rw [Real.sin_sub, Real.sin_add]
    ring
  have hcos_sum :
      Real.cos (θ₁ - 2 * θ₂ - φ) + Real.cos (2 * θ₁ - θ₂ + φ) =
        2 * Real.cos χ * Real.cos (3 * ψ / 2) := by
    rw [hb1, hb2]
    clear_value χ
    generalize 3 * ψ / 2 = u
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hsin_17_7 :
      17 * Real.sin (θ₁ + φ) - 7 * Real.sin (θ₂ + φ) =
        10 * Real.sin χ * Real.cos (ψ / 2) + 24 * Real.cos χ * Real.sin (ψ / 2) := by
    rw [ha1, ha2, Real.sin_add, Real.sin_sub]
    ring
  have hcos_17_7 :
      -17 * Real.cos (θ₁ + φ) + 7 * Real.cos (θ₂ + φ) =
        -10 * Real.cos χ * Real.cos (ψ / 2) + 24 * Real.sin χ * Real.sin (ψ / 2) := by
    rw [ha1, ha2, Real.cos_add, Real.cos_sub]
    ring
  have hcos3 : Real.cos (3 * ψ / 2) = Real.cos (ψ / 2) * (2 * Real.cos ψ - 1) := by
    have h1 : 3 * ψ / 2 = ψ / 2 + ψ := by ring
    have h2 : ψ = ψ / 2 + ψ / 2 := by ring
    rw [h1, Real.cos_add]
    have hsin_psi : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
      conv_lhs => rw [h2]
      rw [Real.sin_add]; ring
    have hcos_psi : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
      conv_lhs => rw [h2]
      rw [Real.cos_add]
      linear_combination -Real.sin_sq_add_cos_sq (ψ / 2)
    rw [hsin_psi]
    linear_combination -2 * Real.cos (ψ / 2) * Real.sin_sq_add_cos_sq (ψ / 2) -
      Real.cos (ψ / 2) * hcos_psi
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  constructor
  · rw [div_eq_iff h24]
    field_simp [hd, h6]
    rw [show θ₁ * 2 - θ₂ + φ = 2 * θ₁ - θ₂ + φ by ring]
    linear_combination -6 * hsin_diff - 6 * hsin_17_7 + 12 * Real.sin χ * hcos3
  · rw [div_eq_iff h24]
    field_simp [hd, h6]
    rw [show θ₁ * 2 - θ₂ + φ = 2 * θ₁ - θ₂ + φ by ring]
    linear_combination -6 * hcos_sum - 6 * hcos_17_7 - 12 * Real.cos χ * hcos3

/-- Bisector-frame simplified components of `copepodF2`: in the frame rotated by
`χ = (θ₁ + θ₂)/2 + φ` with `ψ = θ₁ - θ₂`, the first two components of `copepodF2` simplify
to `R(χ) (sin(ψ/2)/(cos ψ - 3), -cos(ψ/2)/6)`. -/
theorem copepodF2_bisector_components (q : EuclideanSpace ℝ (Fin 5)) :
    let ψ := q 3 - q 4
    let χ := (q 3 + q 4) / 2 + q 2
    let w2x := Real.sin (ψ / 2) / (Real.cos ψ - 3)
    let w2y := -Real.cos (ψ / 2) / 6
    copepodF2 q 0 = Real.cos χ * w2x - Real.sin χ * w2y ∧
      copepodF2 q 1 = Real.sin χ * w2x + Real.cos χ * w2y := by
  dsimp only [copepodF2]
  rw [mkState5_apply_zero, mkState5_apply_one]
  set φ := q 2
  set θ₁ := q 3
  set θ₂ := q 4
  set ψ := θ₁ - θ₂
  set χ := (θ₁ + θ₂) / 2 + φ
  have hd : Real.cos ψ - 3 ≠ 0 := by have := Real.cos_le_one ψ; linarith
  have h24 : 24 * (Real.cos ψ - 3) ≠ 0 := denom_twoLeg_ne_zero ψ
  have ha1 : θ₁ + φ = χ + ψ / 2 := by dsimp [χ, ψ]; ring
  have ha2 : θ₂ + φ = χ - ψ / 2 := by dsimp [χ, ψ]; ring
  have hb1 : θ₁ - 2 * θ₂ - φ = (3 * ψ / 2) - χ := by dsimp [χ, ψ]; ring
  have hb2 : 2 * θ₁ - θ₂ + φ = χ + (3 * ψ / 2) := by dsimp [χ, ψ]; ring
  have hsin_diff :
      Real.sin (θ₁ - 2 * θ₂ - φ) - Real.sin (2 * θ₁ - θ₂ + φ) =
        -2 * Real.sin χ * Real.cos (3 * ψ / 2) := by
    rw [hb1, hb2]
    clear_value χ
    generalize 3 * ψ / 2 = u
    rw [Real.sin_sub, Real.sin_add]
    ring
  have hcos_sum :
      Real.cos (θ₁ - 2 * θ₂ - φ) + Real.cos (2 * θ₁ - θ₂ + φ) =
        2 * Real.cos χ * Real.cos (3 * ψ / 2) := by
    rw [hb1, hb2]
    clear_value χ
    generalize 3 * ψ / 2 = u
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hsin_17_7 :
      17 * Real.sin (θ₂ + φ) - 7 * Real.sin (θ₁ + φ) =
        10 * Real.sin χ * Real.cos (ψ / 2) - 24 * Real.cos χ * Real.sin (ψ / 2) := by
    rw [ha1, ha2, Real.sin_add, Real.sin_sub]
    ring
  have hcos_17_7 :
      -17 * Real.cos (θ₂ + φ) + 7 * Real.cos (θ₁ + φ) =
        -10 * Real.cos χ * Real.cos (ψ / 2) - 24 * Real.sin χ * Real.sin (ψ / 2) := by
    rw [ha1, ha2, Real.cos_add, Real.cos_sub]
    ring
  have hcos3 : Real.cos (3 * ψ / 2) = Real.cos (ψ / 2) * (2 * Real.cos ψ - 1) := by
    have h1 : 3 * ψ / 2 = ψ / 2 + ψ := by ring
    have h2 : ψ = ψ / 2 + ψ / 2 := by ring
    rw [h1, Real.cos_add]
    have hsin_psi : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
      conv_lhs => rw [h2]
      rw [Real.sin_add]; ring
    have hcos_psi : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
      conv_lhs => rw [h2]
      rw [Real.cos_add]
      linear_combination -Real.sin_sq_add_cos_sq (ψ / 2)
    rw [hsin_psi]
    linear_combination -2 * Real.cos (ψ / 2) * Real.sin_sq_add_cos_sq (ψ / 2) -
      Real.cos (ψ / 2) * hcos_psi
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  constructor
  · rw [div_eq_iff h24]
    field_simp [hd, h6]
    rw [show θ₁ * 2 - θ₂ + φ = 2 * θ₁ - θ₂ + φ by ring]
    linear_combination -6 * hsin_diff - 6 * hsin_17_7 + 12 * Real.sin χ * hcos3
  · rw [div_eq_iff h24]
    field_simp [hd, h6]
    rw [show θ₁ * 2 - θ₂ + φ = 2 * θ₁ - θ₂ + φ by ring]
    linear_combination -6 * hcos_sum - 6 * hcos_17_7 - 12 * Real.cos χ * hcos3

/-- Verification that the first three components of `copepodF1` solve the two-legged
hydrodynamic balance `M · (F₁)_{1..3} = K₁` (`eq: 2legF1`). -/
theorem resistanceMatrix_two_mul_F1 (q : EuclideanSpace ℝ (Fin 5)) :
    (resistanceMatrix (q 2) ![q 3, q 4]).mulVec ![copepodF1 q 0, copepodF1 q 1, copepodF1 q 2] =
      forceVector (q 2) ![q 3, q 4] 0 := by
  obtain ⟨hx, hy⟩ := copepodF1_bisector_components q
  have hcos_psi : Real.cos (q 3 - q 4) = 2 * Real.cos ((q 3 - q 4) / 2) ^ 2 - 1 := by
    conv_lhs => rw [show q 3 - q 4 = (q 3 - q 4) / 2 + (q 3 - q 4) / 2 by ring]
    rw [Real.cos_add]
    linear_combination -Real.sin_sq_add_cos_sq ((q 3 - q 4) / 2)
  have hd : Real.cos (q 3 - q 4) - 3 ≠ 0 := by have := Real.cos_le_one (q 3 - q 4); linarith
  have ha1 : q 3 + q 2 = ((q 3 + q 4) / 2 + q 2) + (q 3 - q 4) / 2 := by ring
  have ha2 : q 4 + q 2 = ((q 3 + q 4) / 2 + q 2) - (q 3 - q 4) / 2 := by ring
  have hsin3 : ∀ x : ℝ, Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) :=
    fun x ↦ by linear_combination Real.sin x * Real.sin_sq x
  ext r
  fin_cases r <;> {
    rw [copepodF1_apply_two, hx, hy]
    dsimp [Matrix.mulVec, dotProduct, resistanceMatrix, forceVector]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [ha1, ha2]
    generalize q 3 - q 4 = ψ at hcos_psi hd ⊢
    generalize (q 3 + q 4) / 2 + q 2 = χ
    rw [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub, hcos_psi]
    rw [hcos_psi] at hd
    field_simp [hd]
    ring_nf
    simp only [Real.sin_sq, hsin3]
    ring
  }

/-- Verification that the first three components of `copepodF2` solve the two-legged
hydrodynamic balance `M · (F₂)_{1..3} = K₂` (`eq: 2legF2`). -/
theorem resistanceMatrix_two_mul_F2 (q : EuclideanSpace ℝ (Fin 5)) :
    (resistanceMatrix (q 2) ![q 3, q 4]).mulVec ![copepodF2 q 0, copepodF2 q 1, copepodF2 q 2] =
      forceVector (q 2) ![q 3, q 4] 1 := by
  obtain ⟨hx, hy⟩ := copepodF2_bisector_components q
  have hcos_psi : Real.cos (q 3 - q 4) = 2 * Real.cos ((q 3 - q 4) / 2) ^ 2 - 1 := by
    conv_lhs => rw [show q 3 - q 4 = (q 3 - q 4) / 2 + (q 3 - q 4) / 2 by ring]
    rw [Real.cos_add]
    linear_combination -Real.sin_sq_add_cos_sq ((q 3 - q 4) / 2)
  have hd : Real.cos (q 3 - q 4) - 3 ≠ 0 := by have := Real.cos_le_one (q 3 - q 4); linarith
  have ha1 : q 3 + q 2 = ((q 3 + q 4) / 2 + q 2) + (q 3 - q 4) / 2 := by ring
  have ha2 : q 4 + q 2 = ((q 3 + q 4) / 2 + q 2) - (q 3 - q 4) / 2 := by ring
  have hsin3 : ∀ x : ℝ, Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) :=
    fun x ↦ by linear_combination Real.sin x * Real.sin_sq x
  ext r
  fin_cases r <;> {
    rw [copepodF2_apply_two, hx, hy]
    dsimp [Matrix.mulVec, dotProduct, resistanceMatrix, forceVector]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [ha1, ha2]
    generalize q 3 - q 4 = ψ at hcos_psi hd ⊢
    generalize (q 3 + q 4) / 2 + q 2 = χ
    rw [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub, hcos_psi]
    rw [hcos_psi] at hd
    field_simp [hd]
    ring_nf
    simp only [Real.sin_sq, hsin3]
    ring
  }

/-- Leg-exchange symmetry (`θ₁ ↔ θ₂`) sends `copepodF1` to `copepodF2` (with components 3 and 4
swapped). -/
theorem copepodF1_swap_legs (x y φ θ₁ θ₂ : ℝ) :
    let q := mkState5 x y φ θ₁ θ₂
    let qSwap := mkState5 x y φ θ₂ θ₁
    copepodF2 q = mkState5 (copepodF1 qSwap 0) (copepodF1 qSwap 1) (copepodF1 qSwap 2) 0 1 := by
  have hcos : Real.cos (θ₁ - θ₂) = Real.cos (θ₂ - θ₁) := by
    rw [show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, Real.cos_neg]
  have ha : θ₁ - 2 * θ₂ - φ = -(2 * θ₂ - θ₁ + φ) := by ring
  have hb : 2 * θ₁ - θ₂ + φ = -(θ₂ - 2 * θ₁ - φ) := by ring
  ext i
  fin_cases i
  · change -(Real.sin (θ₁ - 2 * θ₂ - φ) - Real.sin (2 * θ₁ - θ₂ + φ) +
        17 * Real.sin (θ₂ + φ) - 7 * Real.sin (θ₁ + φ)) / (24 * (Real.cos (θ₁ - θ₂) - 3)) =
      -(Real.sin (θ₂ - 2 * θ₁ - φ) - Real.sin (2 * θ₂ - θ₁ + φ) +
        17 * Real.sin (θ₂ + φ) - 7 * Real.sin (θ₁ + φ)) / (24 * (Real.cos (θ₂ - θ₁) - 3))
    rw [hcos, ha, hb, Real.sin_neg, Real.sin_neg]
    ring
  · change -(Real.cos (θ₁ - 2 * θ₂ - φ) + Real.cos (2 * θ₁ - θ₂ + φ) -
        17 * Real.cos (θ₂ + φ) + 7 * Real.cos (θ₁ + φ)) / (24 * (Real.cos (θ₁ - θ₂) - 3)) =
      -(Real.cos (θ₂ - 2 * θ₁ - φ) + Real.cos (2 * θ₂ - θ₁ + φ) -
        17 * Real.cos (θ₂ + φ) + 7 * Real.cos (θ₁ + φ)) / (24 * (Real.cos (θ₂ - θ₁) - 3))
    rw [hcos, ha, hb, Real.cos_neg, Real.cos_neg]
    ring
  · change (Real.cos (θ₁ - θ₂) - 3) / 12 = (Real.cos (θ₂ - θ₁) - 3) / 12
    rw [hcos]
  · rfl
  · rfl

/-- Translation invariance of `copepodF1` and `copepodF2` in the planar coordinates `(x, y)`. -/
theorem copepodF_translation_invariant (x y x' y' φ θ₁ θ₂ : ℝ) :
    copepodF1 (mkState5 x y φ θ₁ θ₂) = copepodF1 (mkState5 x' y' φ θ₁ θ₂) ∧
      copepodF2 (mkState5 x y φ θ₁ θ₂) = copepodF2 (mkState5 x' y' φ θ₁ θ₂) :=
  ⟨rfl, rfl⟩

/-- Rigid-body rotational equivariance of `copepodF1` and `copepodF2` under `φ ↦ φ + τ`. -/
theorem copepodF_rotation_equivariant (x y φ τ θ₁ θ₂ : ℝ) :
    let q := mkState5 x y φ θ₁ θ₂
    let qRot := mkState5 (x * Real.cos τ - y * Real.sin τ)
      (x * Real.sin τ + y * Real.cos τ) (φ + τ) θ₁ θ₂
    copepodF1 qRot =
      mkState5 (copepodF1 q 0 * Real.cos τ - copepodF1 q 1 * Real.sin τ)
        (copepodF1 q 0 * Real.sin τ + copepodF1 q 1 * Real.cos τ)
        (copepodF1 q 2) 1 0 ∧
    copepodF2 qRot =
      mkState5 (copepodF2 q 0 * Real.cos τ - copepodF2 q 1 * Real.sin τ)
        (copepodF2 q 0 * Real.sin τ + copepodF2 q 1 * Real.cos τ)
        (copepodF2 q 2) 0 1 := by
  dsimp only [copepodF1, copepodF2]
  simp only [mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
    mkState5_apply_three, mkState5_apply_four]
  have hd : 24 * (Real.cos (θ₁ - θ₂) - 3) ≠ 0 := denom_twoLeg_ne_zero (θ₁ - θ₂)
  have h1 : θ₁ - 2 * θ₂ - (φ + τ) = (θ₁ - 2 * θ₂ - φ) - τ := by ring
  have h2 : 2 * θ₁ - θ₂ + (φ + τ) = (2 * θ₁ - θ₂ + φ) + τ := by ring
  have h3 : θ₁ + (φ + τ) = (θ₁ + φ) + τ := by ring
  have h4 : θ₂ + (φ + τ) = (θ₂ + φ) + τ := by ring
  refine ⟨?_, ?_⟩ <;> {
    ext i
    fin_cases i <;>
      simp [h1, h2, h3, h4, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub] <;>
      ring
  }

/-- Smoothness (`C^∞`) of the first control vector field `copepodF1` on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem contDiff_copepodF1 : ContDiff ℝ ⊤ copepodF1 := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ q i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦
      24 * (Real.cos (q 3 - q 4) - 3)) :=
    contDiff_const.mul ((Real.contDiff_cos.comp ((hc 3).sub (hc 4))).sub contDiff_const)
  have hd_ne : ∀ q : EuclideanSpace ℝ (Fin 5), 24 * (Real.cos (q 3 - q 4) - 3) ≠ 0 :=
    fun q ↦ denom_twoLeg_ne_zero (q 3 - q 4)
  have hf0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ copepodF1 q 0) := by
    have hnum : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦
        -(Real.sin (q 3 - 2 * q 4 - q 2) - Real.sin (2 * q 3 - q 4 + q 2) +
            17 * Real.sin (q 3 + q 2) - 7 * Real.sin (q 4 + q 2))) :=
      (((Real.contDiff_sin.comp (((hc 3).sub (contDiff_const.mul (hc 4))).sub (hc 2))).sub
        (Real.contDiff_sin.comp (((contDiff_const.mul (hc 3)).sub (hc 4)).add (hc 2)))).add
        (contDiff_const.mul (Real.contDiff_sin.comp ((hc 3).add (hc 2)))) |>.sub
        (contDiff_const.mul (Real.contDiff_sin.comp ((hc 4).add (hc 2))))).neg
    exact hnum.div hd hd_ne
  have hf1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ copepodF1 q 1) := by
    have hnum : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦
        -(Real.cos (q 3 - 2 * q 4 - q 2) + Real.cos (2 * q 3 - q 4 + q 2) -
            17 * Real.cos (q 3 + q 2) + 7 * Real.cos (q 4 + q 2))) :=
      (((Real.contDiff_cos.comp (((hc 3).sub (contDiff_const.mul (hc 4))).sub (hc 2))).add
        (Real.contDiff_cos.comp (((contDiff_const.mul (hc 3)).sub (hc 4)).add (hc 2)))).sub
        (contDiff_const.mul (Real.contDiff_cos.comp ((hc 3).add (hc 2)))) |>.add
        (contDiff_const.mul (Real.contDiff_cos.comp ((hc 4).add (hc 2))))).neg
    exact hnum.div hd hd_ne
  have hf2 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ copepodF1 q 2) :=
    ((Real.contDiff_cos.comp ((hc 3).sub (hc 4))).sub contDiff_const).div_const 12
  have hpi : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ (copepodF1 q).ofLp) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
    · exact contDiff_const
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp hpi

/-- Smoothness (`C^∞`) of the second control vector field `copepodF2` on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem contDiff_copepodF2 : ContDiff ℝ ⊤ copepodF2 := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ q i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦
      24 * (Real.cos (q 3 - q 4) - 3)) :=
    contDiff_const.mul ((Real.contDiff_cos.comp ((hc 3).sub (hc 4))).sub contDiff_const)
  have hd_ne : ∀ q : EuclideanSpace ℝ (Fin 5), 24 * (Real.cos (q 3 - q 4) - 3) ≠ 0 :=
    fun q ↦ denom_twoLeg_ne_zero (q 3 - q 4)
  have hf0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ copepodF2 q 0) := by
    have hnum : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦
        -(Real.sin (q 3 - 2 * q 4 - q 2) - Real.sin (2 * q 3 - q 4 + q 2) +
            17 * Real.sin (q 4 + q 2) - 7 * Real.sin (q 3 + q 2))) :=
      (((Real.contDiff_sin.comp (((hc 3).sub (contDiff_const.mul (hc 4))).sub (hc 2))).sub
        (Real.contDiff_sin.comp (((contDiff_const.mul (hc 3)).sub (hc 4)).add (hc 2)))).add
        (contDiff_const.mul (Real.contDiff_sin.comp ((hc 4).add (hc 2)))) |>.sub
        (contDiff_const.mul (Real.contDiff_sin.comp ((hc 3).add (hc 2))))).neg
    exact hnum.div hd hd_ne
  have hf1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ copepodF2 q 1) := by
    have hnum : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦
        -(Real.cos (q 3 - 2 * q 4 - q 2) + Real.cos (2 * q 3 - q 4 + q 2) -
            17 * Real.cos (q 4 + q 2) + 7 * Real.cos (q 3 + q 2))) :=
      (((Real.contDiff_cos.comp (((hc 3).sub (contDiff_const.mul (hc 4))).sub (hc 2))).add
        (Real.contDiff_cos.comp (((contDiff_const.mul (hc 3)).sub (hc 4)).add (hc 2)))).sub
        (contDiff_const.mul (Real.contDiff_cos.comp ((hc 4).add (hc 2)))) |>.add
        (contDiff_const.mul (Real.contDiff_cos.comp ((hc 3).add (hc 2))))).neg
    exact hnum.div hd hd_ne
  have hf2 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ copepodF2 q 2) :=
    ((Real.contDiff_cos.comp ((hc 3).sub (hc 4))).sub contDiff_const).div_const 12
  have hpi : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 5) ↦ (copepodF2 q).ofLp) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
    · exact contDiff_const
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp hpi

/-- Time-reversibility of the two-legged copepod control system (`Section 2.3`): if `q(t)` solves
`q'(t) = u₁(t) F₁(q(t)) + u₂(t) F₂(q(t))` on `[0, 2π]`, then `q̃(t) = q(2π - t)` solves the
same system with time-reversed negated controls `ũ_i(t) = -u_i(2π - t)`. -/
theorem copepod_time_reversible
    {q : ℝ → EuclideanSpace ℝ (Fin 5)} {u₁ u₂ : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (u₁ t • copepodF1 (q t) + u₂ t • copepodF2 (q t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ q (2 * Real.pi - s))
      ((-u₁ (2 * Real.pi - t)) • copepodF1 (q (2 * Real.pi - t)) +
        (-u₂ (2 * Real.pi - t)) • copepodF2 (q (2 * Real.pi - t))) t := by
  have hrev : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi - s) (-1) t := by
    simpa only [sub_eq_add_neg] using (hasDerivAt_neg t).const_add (2 * Real.pi)
  have hcomp := (hq (2 * Real.pi - t)).scomp t hrev
  convert hcomp using 2
  · rfl
  rw [neg_one_smul, neg_add, neg_smul, neg_smul]

end

end Papers.arxiv_2104_09610

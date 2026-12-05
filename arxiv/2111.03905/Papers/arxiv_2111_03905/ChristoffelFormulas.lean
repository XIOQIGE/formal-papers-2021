module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2111_03905.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Inverse Fisher Metric, Metric Partial Derivatives, and 27 Christoffel Symbols

Formalizes Section 4.1 (`elsarticle-template.tex:449-602`) of Alexandre L. M. Levada's
*Geodesic curves in Gaussian random field manifolds* (`arXiv:2111.03905v1`), using standard
Lean axioms only:

1. **Inverse Fisher metric tensor (`elsarticle-template.tex:465-483`)**:
   - Block-diagonal `3 × 3` inverse metric components `gmrfInvFisher11`, `gmrfInvFisher22`,
     `gmrfInvFisher23`, `gmrfInvFisher33`, the symmetric matrix `gmrfInvFisherMatrix`,
     explicit determinant `gmrfFisherMatrix_det`, and exact inverse identities.
2. **Metric tensor partial derivatives (`elsarticle-template.tex:485-505`)**:
   - Closed-form derivatives `dSigma2_gmrfFisher*` and `dBeta_gmrfFisher*` (correcting the
     missing `1/4` factor in `∂_{σ²} g₂₂` and `∂_β g₂₂`, and the spurious `β` in `∂_β g₃₃`),
     Kronecker tensorial identities `*_kronecker`, `gmrfFisherPartial`, and `HasDerivAt`
     theorems for all coordinates of `gmrfFisherMatrix`.
3. **27 Christoffel symbols & geodesic acceleration (`elsarticle-template.tex:454, 507-602`)**:
   - Koszul formula `gmrfChristoffel`, lower-index symmetry, all 13 vanishing symbols, all 14
     nonzero symbols (10 distinct values), matrices `gmrfChristoffelMatrix`, quadratic
     geodesic acceleration `gmrfGeodesicAccel`, and the `β = 0, R₁ = 0` specialization.

## Main declarations

- `Papers.arxiv_2111_03905.gmrfInvFisher11`, `gmrfInvFisher22`, `gmrfInvFisher23`,
  `gmrfInvFisher33`, `gmrfInvFisherMatrix`, `gmrfFisherMatrix_det`, `gmrfFisherMatrix_inv`:
  inverse `3 × 3` Fisher metric tensor and matrix inversion.
- `Papers.arxiv_2111_03905.dSigma2_gmrfFisher11`..`dBeta_gmrfFisher33`,
  `dSigma2_gmrfFisher22_kronecker`..`dBeta_gmrfFisher33_kronecker`, `gmrfFisherPartial`,
  `hasDerivAt_gmrfFisherMatrix_coord`: closed-form coordinate derivatives of the Fisher metric.
- `Papers.arxiv_2111_03905.gmrfChristoffel`, `gmrfChristoffel_symm`, `gmrfChristoffel_000`..
  `gmrfChristoffel_222`, `gmrfChristoffelMatrix`, `gmrfGeodesicAccel`,
  `gmrfGeodesicAccel_eq_quad`: all 27 explicit Christoffel symbols and quadratic acceleration.

## Source correspondence

- Section 4 and Section 4.1 (`elsarticle-template.tex:454, 465-602`).

## Formalization Notes

- Compiled `∂_{σ²} g₂₂` (`elsarticle-template.tex:491`) and `∂_β g₂₂`
  (`elsarticle-template.tex:502`) propagate the missing `1 / 4` factor from `g₂₂`, and compiled
  `∂_β g₃₃` (`elsarticle-template.tex:504`) includes a spurious `β` in `6 β R₁ R₂`; the
  repaired derivatives (`dSigma2_gmrfFisher22`, `dBeta_gmrfFisher22`, `dBeta_gmrfFisher33`) are
  verified via `HasDerivAt` and used in `gmrfChristoffel`.
-/

public section

namespace Papers.arxiv_2111_03905

open Matrix
open scoped BigOperators Kronecker

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-! ### 1. Inverse Fisher metric tensor (`elsarticle-template.tex:465-483`) -/

section InverseFisherMetric

/-- `(1, 1)` entry `g^{11} = g_{11}⁻¹` of the inverse Fisher metric tensor. -/
noncomputable def gmrfInvFisher11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  (gmrfFisher11 Δ R₁ R₂ θ)⁻¹

/-- Definitional unfolding of `gmrfInvFisher11`. -/
lemma gmrfInvFisher11_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisher11 Δ R₁ R₂ θ = (gmrfFisher11 Δ R₁ R₂ θ)⁻¹ := by rfl

/-- `(2, 2)` entry `g^{22} = g_{33} / (g_{22} g_{33} - g_{23}²)` of `g⁻¹`. -/
noncomputable def gmrfInvFisher22 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  gmrfFisher33 R₁ R₂ θ /
    (gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2)

/-- Definitional unfolding of `gmrfInvFisher22`. -/
lemma gmrfInvFisher22_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisher22 R₁ R₂ θ =
      gmrfFisher33 R₁ R₂ θ /
        (gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2) := by rfl

/-- `(2, 3)` = `(3, 2)` entry `g^{23} = g_{23} / (g_{23}² - g_{22} g_{33})` of `g⁻¹`. -/
noncomputable def gmrfInvFisher23 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  gmrfFisher23 R₁ R₂ θ /
    ((gmrfFisher23 R₁ R₂ θ) ^ 2 - gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ)

/-- Definitional unfolding of `gmrfInvFisher23`. -/
lemma gmrfInvFisher23_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisher23 R₁ R₂ θ =
      gmrfFisher23 R₁ R₂ θ /
        ((gmrfFisher23 R₁ R₂ θ) ^ 2 - gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ) := by rfl

/-- `(3, 3)` entry `g^{33} = g_{22} / (g_{22} g_{33} - g_{23}²)` of `g⁻¹`. -/
noncomputable def gmrfInvFisher33 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  gmrfFisher22 R₁ R₂ θ /
    (gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2)

/-- Definitional unfolding of `gmrfInvFisher33`. -/
lemma gmrfInvFisher33_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisher33 R₁ R₂ θ =
      gmrfFisher22 R₁ R₂ θ /
        (gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2) := by rfl

/-- Block-diagonal `3 × 3` symmetric inverse Fisher metric matrix `g⁻¹(θ)`. -/
noncomputable def gmrfInvFisherMatrix (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => gmrfInvFisher11 Δ R₁ R₂ θ
    | 1, 1 => gmrfInvFisher22 R₁ R₂ θ
    | 1, 2 => gmrfInvFisher23 R₁ R₂ θ
    | 2, 1 => gmrfInvFisher23 R₁ R₂ θ
    | 2, 2 => gmrfInvFisher33 R₁ R₂ θ
    | _, _ => 0

/-- Definitional unfolding of `gmrfInvFisherMatrix`. -/
lemma gmrfInvFisherMatrix_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => gmrfInvFisher11 Δ R₁ R₂ θ
      | 1, 1 => gmrfInvFisher22 R₁ R₂ θ
      | 1, 2 => gmrfInvFisher23 R₁ R₂ θ
      | 2, 1 => gmrfInvFisher23 R₁ R₂ θ
      | 2, 2 => gmrfInvFisher33 R₁ R₂ θ
      | _, _ => 0 := by rfl

/-- Entry evaluations of `gmrfInvFisherMatrix`. -/
@[simp, grind =] lemma gmrfInvFisherMatrix_00 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 0 0 = gmrfInvFisher11 Δ R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_01 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 0 1 = 0 := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_02 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 0 2 = 0 := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_10 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 1 0 = 0 := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 1 1 = gmrfInvFisher22 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_12 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 1 2 = gmrfInvFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_20 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 2 0 = 0 := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_21 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 2 1 = gmrfInvFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfInvFisherMatrix_22 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ 2 2 = gmrfInvFisher33 R₁ R₂ θ := by rfl

/-- Symmetry of `gmrfInvFisherMatrix`. -/
lemma gmrfInvFisherMatrix_isSymm (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    (gmrfInvFisherMatrix Δ R₁ R₂ θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit determinant of the block-diagonal `3 × 3` Fisher metric matrix. -/
theorem gmrfFisherMatrix_det (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    (gmrfFisherMatrix Δ R₁ R₂ θ).det =
      gmrfFisher11 Δ R₁ R₂ θ *
        (gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [gmrfFisherMatrix_00, gmrfFisherMatrix_01, gmrfFisherMatrix_02,
    gmrfFisherMatrix_10, gmrfFisherMatrix_11, gmrfFisherMatrix_12,
    gmrfFisherMatrix_20, gmrfFisherMatrix_21, gmrfFisherMatrix_22]
  ring

/-- Nonvanishing of the Fisher metric determinant under block nondegeneracy. -/
theorem gmrfFisherMatrix_det_ne_zero {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (h11 : gmrfFisher11 Δ R₁ R₂ θ ≠ 0)
    (hsub : gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2 ≠ 0) :
    (gmrfFisherMatrix Δ R₁ R₂ θ).det ≠ 0 := by
  rw [gmrfFisherMatrix_det]
  exact mul_ne_zero h11 hsub

/-- Right-inverse identity `g * g⁻¹ = 1` for the Fisher metric matrix. -/
theorem gmrfFisherMatrix_mul_gmrfInvFisherMatrix {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (h11 : gmrfFisher11 Δ R₁ R₂ θ ≠ 0)
    (hsub : gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2 ≠ 0) :
    gmrfFisherMatrix Δ R₁ R₂ θ * gmrfInvFisherMatrix Δ R₁ R₂ θ = 1 := by
  have hsub' :
      (gmrfFisher23 R₁ R₂ θ) ^ 2 - gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ ≠ 0 := by
    intro h; apply hsub; linarith
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
      gmrfFisherMatrix_00, gmrfFisherMatrix_01, gmrfFisherMatrix_02,
      gmrfInvFisherMatrix_00, gmrfInvFisherMatrix_10, gmrfInvFisherMatrix_20,
      gmrfInvFisher11_def, mul_zero, add_zero]
    exact mul_inv_cancel₀ h11
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
      gmrfFisherMatrix_10, gmrfFisherMatrix_11, gmrfFisherMatrix_12,
      gmrfInvFisherMatrix_01, gmrfInvFisherMatrix_11, gmrfInvFisherMatrix_21,
      gmrfInvFisher22_def, gmrfInvFisher23_def, zero_mul, zero_add]
    field_simp [hsub, hsub']; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_three,
      gmrfFisherMatrix_10, gmrfFisherMatrix_11, gmrfFisherMatrix_12,
      gmrfInvFisherMatrix_02, gmrfInvFisherMatrix_12, gmrfInvFisherMatrix_22,
      gmrfInvFisher23_def, gmrfInvFisher33_def, zero_mul, zero_add]
    change gmrfFisher22 R₁ R₂ θ * (gmrfFisher23 R₁ R₂ θ /
        ((gmrfFisher23 R₁ R₂ θ) ^ 2 - gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ)) +
      gmrfFisher23 R₁ R₂ θ * (gmrfFisher22 R₁ R₂ θ /
        (gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2)) = 0
    rw [show (gmrfFisher23 R₁ R₂ θ) ^ 2 - gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ =
      -(gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2) by ring,
      div_neg]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [Matrix.mul_apply, Fin.sum_univ_three,
      gmrfFisherMatrix_20, gmrfFisherMatrix_21, gmrfFisherMatrix_22,
      gmrfInvFisherMatrix_01, gmrfInvFisherMatrix_11, gmrfInvFisherMatrix_21,
      gmrfInvFisher22_def, gmrfInvFisher23_def, zero_mul, zero_add]
    change gmrfFisher23 R₁ R₂ θ * (gmrfFisher33 R₁ R₂ θ /
        (gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2)) +
      gmrfFisher33 R₁ R₂ θ * (gmrfFisher23 R₁ R₂ θ /
        ((gmrfFisher23 R₁ R₂ θ) ^ 2 - gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ)) = 0
    rw [show (gmrfFisher23 R₁ R₂ θ) ^ 2 - gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ =
      -(gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2) by ring,
      div_neg]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
      gmrfFisherMatrix_20, gmrfFisherMatrix_21, gmrfFisherMatrix_22,
      gmrfInvFisherMatrix_02, gmrfInvFisherMatrix_12, gmrfInvFisherMatrix_22,
      gmrfInvFisher23_def, gmrfInvFisher33_def, zero_mul, zero_add]
    field_simp [hsub, hsub']; ring

/-- Left-inverse identity `g⁻¹ * g = 1` for the Fisher metric matrix. -/
theorem gmrfInvFisherMatrix_mul_gmrfFisherMatrix {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (h11 : gmrfFisher11 Δ R₁ R₂ θ ≠ 0)
    (hsub : gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2 ≠ 0) :
    gmrfInvFisherMatrix Δ R₁ R₂ θ * gmrfFisherMatrix Δ R₁ R₂ θ = 1 := by
  have hT := congrArg Matrix.transpose (gmrfFisherMatrix_mul_gmrfInvFisherMatrix h11 hsub)
  rw [Matrix.transpose_mul, (gmrfFisherMatrix_isSymm Δ R₁ R₂ θ).eq,
    (gmrfInvFisherMatrix_isSymm Δ R₁ R₂ θ).eq, Matrix.transpose_one] at hT
  exact hT

/-- The matrix inverse `(gmrfFisherMatrix Δ R₁ R₂ θ)⁻¹` equals `gmrfInvFisherMatrix Δ R₁ R₂ θ`. -/
theorem gmrfFisherMatrix_inv {Δ : ℕ} {R₁ R₂ : ℝ} {θ : Fin 3 → ℝ}
    (h11 : gmrfFisher11 Δ R₁ R₂ θ ≠ 0)
    (hsub : gmrfFisher22 R₁ R₂ θ * gmrfFisher33 R₁ R₂ θ - (gmrfFisher23 R₁ R₂ θ) ^ 2 ≠ 0) :
    (gmrfFisherMatrix Δ R₁ R₂ θ)⁻¹ = gmrfInvFisherMatrix Δ R₁ R₂ θ :=
  Matrix.inv_eq_right_inv (gmrfFisherMatrix_mul_gmrfInvFisherMatrix h11 hsub)

end InverseFisherMetric

/-! ### 2. Metric tensor partial derivatives (`elsarticle-template.tex:485-505`) -/

section MetricPartials

/-- Partial derivative `∂_{σ²} g₁₁` of the `(1, 1)` Fisher metric component with respect to
`θ₁ = σ²`. -/
noncomputable def dSigma2_gmrfFisher11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 2) * (1 - θ 2 * (Δ : ℝ)) ^ 2 +
    (2 / (θ 1) ^ 3) * (1 - θ 2 * (Δ : ℝ)) ^ 2 * (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂)

/-- Definitional unfolding of `dSigma2_gmrfFisher11`. -/
lemma dSigma2_gmrfFisher11_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dSigma2_gmrfFisher11 Δ R₁ R₂ θ =
      -(1 / (θ 1) ^ 2) * (1 - θ 2 * (Δ : ℝ)) ^ 2 +
        (2 / (θ 1) ^ 3) * (1 - θ 2 * (Δ : ℝ)) ^ 2 *
          (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) := by rfl

/-- Exact partial derivative `∂_{σ²} g₂₂` (with `(3/4) β⁴` matching exact `g₂₂`). -/
noncomputable def dSigma2_gmrfFisher22 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 3) + (3 / (θ 1) ^ 4) * (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) -
    (4 / (θ 1) ^ 5) *
      (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + (3 / 4 : ℝ) * (θ 2) ^ 4 * R₂ ^ 2)

/-- Definitional unfolding of `dSigma2_gmrfFisher22`. -/
lemma dSigma2_gmrfFisher22_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dSigma2_gmrfFisher22 R₁ R₂ θ =
      -(1 / (θ 1) ^ 3) + (3 / (θ 1) ^ 4) * (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) -
        (4 / (θ 1) ^ 5) *
          (3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ +
            (3 / 4 : ℝ) * (θ 2) ^ 4 * R₂ ^ 2) := by rfl

/-- Partial derivative `∂_{σ²} g₂₃`. -/
noncomputable def dSigma2_gmrfFisher23 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(2 / (θ 1) ^ 3) * (R₁ - θ 2 * R₂) +
    (3 / (2 * (θ 1) ^ 4)) *
      (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 3 * (θ 2) ^ 3 * R₂ ^ 2)

/-- Definitional unfolding of `dSigma2_gmrfFisher23`. -/
lemma dSigma2_gmrfFisher23_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dSigma2_gmrfFisher23 R₁ R₂ θ =
      -(2 / (θ 1) ^ 3) * (R₁ - θ 2 * R₂) +
        (3 / (2 * (θ 1) ^ 4)) *
          (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 3 * (θ 2) ^ 3 * R₂ ^ 2) := by rfl

/-- Partial derivative `∂_{σ²} g₃₃`. -/
noncomputable def dSigma2_gmrfFisher33 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 2) * R₂ -
    (2 / (θ 1) ^ 3) * (2 * R₁ ^ 2 - 6 * θ 2 * R₁ * R₂ + 3 * (θ 2) ^ 2 * R₂ ^ 2)

/-- Definitional unfolding of `dSigma2_gmrfFisher33`. -/
lemma dSigma2_gmrfFisher33_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dSigma2_gmrfFisher33 R₁ R₂ θ =
      -(1 / (θ 1) ^ 2) * R₂ -
        (2 / (θ 1) ^ 3) * (2 * R₁ ^ 2 - 6 * θ 2 * R₁ * R₂ + 3 * (θ 2) ^ 2 * R₂ ^ 2) := by rfl

/-- Partial derivative `∂_β g₁₁`. -/
noncomputable def dBeta_gmrfFisher11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / θ 1) * (2 * (Δ : ℝ) * (1 - θ 2 * (Δ : ℝ))) *
      (1 - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / θ 1) -
    (1 / (θ 1) ^ 2) * (1 - θ 2 * (Δ : ℝ)) ^ 2 * (2 * R₁ - 2 * θ 2 * R₂)

/-- Definitional unfolding of `dBeta_gmrfFisher11`. -/
lemma dBeta_gmrfFisher11_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dBeta_gmrfFisher11 Δ R₁ R₂ θ =
      -(1 / θ 1) * (2 * (Δ : ℝ) * (1 - θ 2 * (Δ : ℝ))) *
          (1 - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / θ 1) -
        (1 / (θ 1) ^ 2) * (1 - θ 2 * (Δ : ℝ)) ^ 2 * (2 * R₁ - 2 * θ 2 * R₂) := by rfl

/-- Exact partial derivative `∂_β g₂₂` (fixing `+12 β³` in the compiled source to `+3 β³`). -/
noncomputable def dBeta_gmrfFisher22 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 3) * (2 * R₁ - 2 * θ 2 * R₂) +
    (1 / (θ 1) ^ 4) * (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 3 * (θ 2) ^ 3 * R₂ ^ 2)

/-- Definitional unfolding of `dBeta_gmrfFisher22`. -/
lemma dBeta_gmrfFisher22_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dBeta_gmrfFisher22 R₁ R₂ θ =
      -(1 / (θ 1) ^ 3) * (2 * R₁ - 2 * θ 2 * R₂) +
        (1 / (θ 1) ^ 4) *
          (6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 3 * (θ 2) ^ 3 * R₂ ^ 2) := by rfl

/-- Partial derivative `∂_β g₂₃`. -/
noncomputable def dBeta_gmrfFisher23 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 2) * R₂ -
    (1 / (2 * (θ 1) ^ 3)) * (6 * R₁ ^ 2 - 18 * θ 2 * R₁ * R₂ + 9 * (θ 2) ^ 2 * R₂ ^ 2)

/-- Definitional unfolding of `dBeta_gmrfFisher23`. -/
lemma dBeta_gmrfFisher23_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dBeta_gmrfFisher23 R₁ R₂ θ =
      -(1 / (θ 1) ^ 2) * R₂ -
        (1 / (2 * (θ 1) ^ 3)) *
          (6 * R₁ ^ 2 - 18 * θ 2 * R₁ * R₂ + 9 * (θ 2) ^ 2 * R₂ ^ 2) := by rfl

/-- Exact partial derivative `∂_β g₃₃` (fixing the spurious `β` on `6 ‖ρ ⊗ Σₚ⁻‖₊` in the
compiled source). -/
noncomputable def dBeta_gmrfFisher33 (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  -(1 / (θ 1) ^ 2) * (6 * R₁ * R₂ - 6 * θ 2 * R₂ ^ 2)

/-- Definitional unfolding of `dBeta_gmrfFisher33`. -/
lemma dBeta_gmrfFisher33_def (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    dBeta_gmrfFisher33 R₁ R₂ θ =
      -(1 / (θ 1) ^ 2) * (6 * R₁ * R₂ - 6 * θ 2 * R₂ ^ 2) := by rfl

/-- Kronecker tensorial expansion of `dSigma2_gmrfFisher22`. -/
theorem dSigma2_gmrfFisher22_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    dSigma2_gmrfFisher22 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      -(1 / (θ 1) ^ 3) +
        (3 / (θ 1) ^ 4) * (2 * θ 2 * vecEntrySum ρ - (θ 2) ^ 2 * matEntrySum sigmaM) -
        (4 / (θ 1) ^ 5) *
          (3 * (θ 2) ^ 2 *
              matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            3 * (θ 2) ^ 3 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
            (3 / 4 : ℝ) * (θ 2) ^ 4 * matEntrySum (sigmaM ⊗ₖ sigmaM)) := by
  rw [dSigma2_gmrfFisher22_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Kronecker tensorial expansion of `dSigma2_gmrfFisher23`. -/
theorem dSigma2_gmrfFisher23_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    dSigma2_gmrfFisher23 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      -(2 / (θ 1) ^ 3) * (vecEntrySum ρ - θ 2 * matEntrySum sigmaM) +
        (3 / (2 * (θ 1) ^ 4)) *
          (6 * θ 2 *
              matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            9 * (θ 2) ^ 2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
            3 * (θ 2) ^ 3 * matEntrySum (sigmaM ⊗ₖ sigmaM)) := by
  rw [dSigma2_gmrfFisher23_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Kronecker tensorial expansion of `dSigma2_gmrfFisher33`. -/
theorem dSigma2_gmrfFisher33_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    dSigma2_gmrfFisher33 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      -(1 / (θ 1) ^ 2) * matEntrySum sigmaM -
        (2 / (θ 1) ^ 3) *
          (2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            6 * θ 2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
            3 * (θ 2) ^ 2 * matEntrySum (sigmaM ⊗ₖ sigmaM)) := by
  rw [dSigma2_gmrfFisher33_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Kronecker tensorial expansion of `dBeta_gmrfFisher22`. -/
theorem dBeta_gmrfFisher22_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    dBeta_gmrfFisher22 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      -(1 / (θ 1) ^ 3) * (2 * vecEntrySum ρ - 2 * θ 2 * matEntrySum sigmaM) +
        (1 / (θ 1) ^ 4) *
          (6 * θ 2 *
              matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            9 * (θ 2) ^ 2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
            3 * (θ 2) ^ 3 * matEntrySum (sigmaM ⊗ₖ sigmaM)) := by
  rw [dBeta_gmrfFisher22_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Kronecker tensorial expansion of `dBeta_gmrfFisher23`. -/
theorem dBeta_gmrfFisher23_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    dBeta_gmrfFisher23 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      -(1 / (θ 1) ^ 2) * matEntrySum sigmaM -
        (1 / (2 * (θ 1) ^ 3)) *
          (6 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ Matrix.replicateRow Unit ρ) -
            18 * θ 2 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) +
            9 * (θ 2) ^ 2 * matEntrySum (sigmaM ⊗ₖ sigmaM)) := by
  rw [dBeta_gmrfFisher23_def, matEntrySum_replicateRow_kronecker_replicateRow,
    matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Kronecker tensorial expansion of `dBeta_gmrfFisher33`. -/
theorem dBeta_gmrfFisher33_kronecker {η : Type*} [Fintype η] (ρ : η → ℝ)
    (sigmaM : Matrix η η ℝ) (θ : Fin 3 → ℝ) :
    dBeta_gmrfFisher33 (vecEntrySum ρ) (matEntrySum sigmaM) θ =
      -(1 / (θ 1) ^ 2) *
        (6 * matEntrySum (Matrix.replicateRow Unit ρ ⊗ₖ sigmaM) -
          6 * θ 2 * matEntrySum (sigmaM ⊗ₖ sigmaM)) := by
  rw [dBeta_gmrfFisher33_def, matEntrySum_replicateRow_kronecker, matEntrySum_kronecker]
  ring

/-- Partial derivative `∂_{θ_k} g_{ij}` of the `3 × 3` Fisher metric tensor. -/
noncomputable def gmrfFisherPartial (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k i j : Fin 3) : ℝ :=
  match k, i, j with
  | 1, 0, 0 => dSigma2_gmrfFisher11 Δ R₁ R₂ θ
  | 1, 1, 1 => dSigma2_gmrfFisher22 R₁ R₂ θ
  | 1, 1, 2 => dSigma2_gmrfFisher23 R₁ R₂ θ
  | 1, 2, 1 => dSigma2_gmrfFisher23 R₁ R₂ θ
  | 1, 2, 2 => dSigma2_gmrfFisher33 R₁ R₂ θ
  | 2, 0, 0 => dBeta_gmrfFisher11 Δ R₁ R₂ θ
  | 2, 1, 1 => dBeta_gmrfFisher22 R₁ R₂ θ
  | 2, 1, 2 => dBeta_gmrfFisher23 R₁ R₂ θ
  | 2, 2, 1 => dBeta_gmrfFisher23 R₁ R₂ θ
  | 2, 2, 2 => dBeta_gmrfFisher33 R₁ R₂ θ
  | _, _, _ => 0

/-- Definitional unfolding of `gmrfFisherPartial`. -/
lemma gmrfFisherPartial_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) (k i j : Fin 3) :
    gmrfFisherPartial Δ R₁ R₂ θ k i j =
      match k, i, j with
      | 1, 0, 0 => dSigma2_gmrfFisher11 Δ R₁ R₂ θ
      | 1, 1, 1 => dSigma2_gmrfFisher22 R₁ R₂ θ
      | 1, 1, 2 => dSigma2_gmrfFisher23 R₁ R₂ θ
      | 1, 2, 1 => dSigma2_gmrfFisher23 R₁ R₂ θ
      | 1, 2, 2 => dSigma2_gmrfFisher33 R₁ R₂ θ
      | 2, 0, 0 => dBeta_gmrfFisher11 Δ R₁ R₂ θ
      | 2, 1, 1 => dBeta_gmrfFisher22 R₁ R₂ θ
      | 2, 1, 2 => dBeta_gmrfFisher23 R₁ R₂ θ
      | 2, 2, 1 => dBeta_gmrfFisher23 R₁ R₂ θ
      | 2, 2, 2 => dBeta_gmrfFisher33 R₁ R₂ θ
      | _, _, _ => 0 := by rfl

/-- Coordinate evaluations of `gmrfFisherPartial`. -/
@[simp, grind =] lemma gmrfFisherPartial_0 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (i j : Fin 3) : gmrfFisherPartial Δ R₁ R₂ θ 0 i j = 0 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] lemma gmrfFisherPartial_01 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k : Fin 3) : gmrfFisherPartial Δ R₁ R₂ θ k 0 1 = 0 := by fin_cases k <;> rfl
@[simp, grind =] lemma gmrfFisherPartial_02 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k : Fin 3) : gmrfFisherPartial Δ R₁ R₂ θ k 0 2 = 0 := by fin_cases k <;> rfl
@[simp, grind =] lemma gmrfFisherPartial_10 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k : Fin 3) : gmrfFisherPartial Δ R₁ R₂ θ k 1 0 = 0 := by fin_cases k <;> rfl
@[simp, grind =] lemma gmrfFisherPartial_20 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k : Fin 3) : gmrfFisherPartial Δ R₁ R₂ θ k 2 0 = 0 := by fin_cases k <;> rfl
@[simp, grind =] lemma gmrfFisherPartial_1_00 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 1 0 0 = dSigma2_gmrfFisher11 Δ R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_1_11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 1 1 1 = dSigma2_gmrfFisher22 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_1_12 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 1 1 2 = dSigma2_gmrfFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_1_21 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 1 2 1 = dSigma2_gmrfFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_1_22 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 1 2 2 = dSigma2_gmrfFisher33 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_2_00 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 2 0 0 = dBeta_gmrfFisher11 Δ R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_2_11 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 2 1 1 = dBeta_gmrfFisher22 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_2_12 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 2 1 2 = dBeta_gmrfFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_2_21 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 2 2 1 = dBeta_gmrfFisher23 R₁ R₂ θ := by rfl
@[simp, grind =] lemma gmrfFisherPartial_2_22 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfFisherPartial Δ R₁ R₂ θ 2 2 2 = dBeta_gmrfFisher33 R₁ R₂ θ := by rfl

/-- Symmetry `∂_k g_{ij} = ∂_k g_{ji}` of the Fisher metric partial derivatives. -/
lemma gmrfFisherPartial_symm (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) (k i j : Fin 3) :
    gmrfFisherPartial Δ R₁ R₂ θ k i j = gmrfFisherPartial Δ R₁ R₂ θ k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

private lemma hasDerivAt_const_div_pow (c s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / t ^ n) (-(c * (n : ℝ)) / s ^ (n + 1)) s := by
  have hmul := ((hasDerivAt_pow n s).inv (pow_ne_zero n hs)).const_mul c
  have hfn : (fun t : ℝ ↦ c / t ^ n) = fun t : ℝ ↦ c * (t ^ n)⁻¹ := by
    ext t; exact div_eq_mul_inv c (t ^ n)
  rw [hfn]
  convert hmul using 1
  rcases n with _ | m
  · exact absurd hn (by decide)
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hs]
    ring

private lemma hasDerivAt_mul_pow_eq (c d : ℝ) (n : ℕ) (x : ℝ) (f : ℝ → ℝ)
    (hf : ∀ t, f t = c * t ^ n) (hd : d = c * (n : ℝ) * x ^ (n - 1)) :
    HasDerivAt f d x := by
  have hfn : f = fun t ↦ c * t ^ n := funext hf
  rw [hfn, hd]
  simpa [mul_assoc] using (hasDerivAt_pow n x).const_mul c

/-- Derivative of `gmrfFisher11` with respect to `μ = θ 0`. -/
theorem hasDerivAt_gmrfFisher11_mu (Δ : ℕ) (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun m : ℝ ↦ gmrfFisher11 Δ R₁ R₂ (gmrfParamVec m σ2 β)) 0 μ := by
  have hfn : (fun m : ℝ ↦ gmrfFisher11 Δ R₁ R₂ (gmrfParamVec m σ2 β)) =
      fun _ ↦ gmrfFisher11 Δ R₁ R₂ (gmrfParamVec μ σ2 β) := by
    ext m; simp only [gmrfFisher11_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn]; exact hasDerivAt_const μ _

/-- Derivative of `gmrfFisher22` with respect to `μ = θ 0`. -/
theorem hasDerivAt_gmrfFisher22_mu (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun m : ℝ ↦ gmrfFisher22 R₁ R₂ (gmrfParamVec m σ2 β)) 0 μ := by
  have hfn : (fun m : ℝ ↦ gmrfFisher22 R₁ R₂ (gmrfParamVec m σ2 β)) =
      fun _ ↦ gmrfFisher22 R₁ R₂ (gmrfParamVec μ σ2 β) := by
    ext m; simp only [gmrfFisher22_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn]; exact hasDerivAt_const μ _

/-- Derivative of `gmrfFisher23` with respect to `μ = θ 0`. -/
theorem hasDerivAt_gmrfFisher23_mu (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun m : ℝ ↦ gmrfFisher23 R₁ R₂ (gmrfParamVec m σ2 β)) 0 μ := by
  have hfn : (fun m : ℝ ↦ gmrfFisher23 R₁ R₂ (gmrfParamVec m σ2 β)) =
      fun _ ↦ gmrfFisher23 R₁ R₂ (gmrfParamVec μ σ2 β) := by
    ext m; simp only [gmrfFisher23_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn]; exact hasDerivAt_const μ _

/-- Derivative of `gmrfFisher33` with respect to `μ = θ 0`. -/
theorem hasDerivAt_gmrfFisher33_mu (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun m : ℝ ↦ gmrfFisher33 R₁ R₂ (gmrfParamVec m σ2 β)) 0 μ := by
  have hfn : (fun m : ℝ ↦ gmrfFisher33 R₁ R₂ (gmrfParamVec m σ2 β)) =
      fun _ ↦ gmrfFisher33 R₁ R₂ (gmrfParamVec μ σ2 β) := by
    ext m; simp only [gmrfFisher33_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn]; exact hasDerivAt_const μ _

/-- Derivative of `gmrfFisher11` with respect to `σ² = θ 1` when `σ² ≠ 0`. -/
theorem hasDerivAt_gmrfFisher11_var (Δ : ℕ) (R₁ R₂ μ : ℝ) {σ2 : ℝ} (hvar : σ2 ≠ 0) (β : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gmrfFisher11 Δ R₁ R₂ (gmrfParamVec μ s β))
      (dSigma2_gmrfFisher11 Δ R₁ R₂ (gmrfParamVec μ σ2 β)) σ2 := by
  set a : ℝ := (1 - β * (Δ : ℝ)) ^ 2
  set b : ℝ := 2 * β * R₁ - β ^ 2 * R₂
  have hfn : (fun s : ℝ ↦ gmrfFisher11 Δ R₁ R₂ (gmrfParamVec μ s β)) =
      fun s : ℝ ↦ a / s ^ 1 - (a * b) / s ^ 2 := by
    ext s; rw [gmrfFisher11_def, gmrfParamVec_one, gmrfParamVec_two]; dsimp only [a, b]
    rw [pow_one]; ring
  rw [hfn, dSigma2_gmrfFisher11_def, gmrfParamVec_one, gmrfParamVec_two]
  convert (hasDerivAt_const_div_pow a σ2 1 (by norm_num) hvar).fun_sub
    (hasDerivAt_const_div_pow (a * b) σ2 2 (by norm_num) hvar) using 1
  dsimp only [a, b]; field_simp [hvar]; ring

/-- Derivative of `gmrfFisher22` with respect to `σ² = θ 1` when `σ² ≠ 0`. -/
theorem hasDerivAt_gmrfFisher22_var (R₁ R₂ μ : ℝ) {σ2 : ℝ} (hvar : σ2 ≠ 0) (β : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gmrfFisher22 R₁ R₂ (gmrfParamVec μ s β))
      (dSigma2_gmrfFisher22 R₁ R₂ (gmrfParamVec μ σ2 β)) σ2 := by
  set a : ℝ := (1 / 2 : ℝ)
  set b : ℝ := 2 * β * R₁ - β ^ 2 * R₂
  set c : ℝ := 3 * β ^ 2 * R₁ ^ 2 - 3 * β ^ 3 * R₁ * R₂ + (3 / 4 : ℝ) * β ^ 4 * R₂ ^ 2
  have hfn : (fun s : ℝ ↦ gmrfFisher22 R₁ R₂ (gmrfParamVec μ s β)) =
      fun s : ℝ ↦ a / s ^ 2 - b / s ^ 3 + c / s ^ 4 := by
    ext s; rw [gmrfFisher22_def, gmrfParamVec_one, gmrfParamVec_two]; dsimp only [a, b, c]; ring
  rw [hfn, dSigma2_gmrfFisher22_def, gmrfParamVec_one, gmrfParamVec_two]
  have h1 := hasDerivAt_const_div_pow a σ2 2 (by norm_num) hvar
  have h2 := hasDerivAt_const_div_pow b σ2 3 (by norm_num) hvar
  have h3 := hasDerivAt_const_div_pow c σ2 4 (by norm_num) hvar
  convert (h1.fun_sub h2).fun_add h3 using 1
  dsimp only [a, b, c]; field_simp [hvar]; ring

/-- Derivative of `gmrfFisher23` with respect to `σ² = θ 1` when `σ² ≠ 0`. -/
theorem hasDerivAt_gmrfFisher23_var (R₁ R₂ μ : ℝ) {σ2 : ℝ} (hvar : σ2 ≠ 0) (β : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gmrfFisher23 R₁ R₂ (gmrfParamVec μ s β))
      (dSigma2_gmrfFisher23 R₁ R₂ (gmrfParamVec μ σ2 β)) σ2 := by
  set a : ℝ := R₁ - β * R₂
  set b : ℝ := (1 / 2 : ℝ) * (6 * β * R₁ ^ 2 - 9 * β ^ 2 * R₁ * R₂ + 3 * β ^ 3 * R₂ ^ 2)
  have hfn : (fun s : ℝ ↦ gmrfFisher23 R₁ R₂ (gmrfParamVec μ s β)) =
      fun s : ℝ ↦ a / s ^ 2 - b / s ^ 3 := by
    ext s; rw [gmrfFisher23_def, gmrfParamVec_one, gmrfParamVec_two]; dsimp only [a, b]; ring
  rw [hfn, dSigma2_gmrfFisher23_def, gmrfParamVec_one, gmrfParamVec_two]
  convert (hasDerivAt_const_div_pow a σ2 2 (by norm_num) hvar).fun_sub
    (hasDerivAt_const_div_pow b σ2 3 (by norm_num) hvar) using 1
  dsimp only [a, b]; field_simp [hvar]; ring

/-- Derivative of `gmrfFisher33` with respect to `σ² = θ 1` when `σ² ≠ 0`. -/
theorem hasDerivAt_gmrfFisher33_var (R₁ R₂ μ : ℝ) {σ2 : ℝ} (hvar : σ2 ≠ 0) (β : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gmrfFisher33 R₁ R₂ (gmrfParamVec μ s β))
      (dSigma2_gmrfFisher33 R₁ R₂ (gmrfParamVec μ σ2 β)) σ2 := by
  set b : ℝ := 2 * R₁ ^ 2 - 6 * β * R₁ * R₂ + 3 * β ^ 2 * R₂ ^ 2
  have hfn : (fun s : ℝ ↦ gmrfFisher33 R₁ R₂ (gmrfParamVec μ s β)) =
      fun s : ℝ ↦ R₂ / s ^ 1 + b / s ^ 2 := by
    ext s; rw [gmrfFisher33_def, gmrfParamVec_one, gmrfParamVec_two, pow_one]
  rw [hfn, dSigma2_gmrfFisher33_def, gmrfParamVec_one, gmrfParamVec_two]
  convert (hasDerivAt_const_div_pow R₂ σ2 1 (by norm_num) hvar).fun_add
    (hasDerivAt_const_div_pow b σ2 2 (by norm_num) hvar) using 1
  dsimp only [b]; field_simp [hvar]; ring

/-- Derivative of `gmrfFisher11` with respect to `β = θ 2`. -/
theorem hasDerivAt_gmrfFisher11_beta (Δ : ℕ) (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ gmrfFisher11 Δ R₁ R₂ (gmrfParamVec μ σ2 b))
      (dBeta_gmrfFisher11 Δ R₁ R₂ (gmrfParamVec μ σ2 β)) β := by
  have hfn : (fun b : ℝ ↦ gmrfFisher11 Δ R₁ R₂ (gmrfParamVec μ σ2 b)) =
      fun b : ℝ ↦ ((1 - b * (Δ : ℝ)) ^ 2 / σ2) * (1 - (2 * b * R₁ - b ^ 2 * R₂) / σ2) := by
    ext b; rw [gmrfFisher11_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn, dBeta_gmrfFisher11_def, gmrfParamVec_one, gmrfParamVec_two]
  have hlin : HasDerivAt (fun b : ℝ ↦ 1 - b * (Δ : ℝ)) (-(Δ : ℝ)) β := by
    simpa using (hasDerivAt_const β (1 : ℝ)).fun_sub ((hasDerivAt_id β).mul_const (Δ : ℝ))
  have hsq : HasDerivAt (fun b : ℝ ↦ (1 - b * (Δ : ℝ)) ^ 2)
      (2 * (1 - β * (Δ : ℝ)) * -(Δ : ℝ)) β := by
    simpa [pow_one] using hlin.fun_pow 2
  have h2b := (hasDerivAt_mul_pow_eq (2 * R₁) (2 * R₁) 1 β
    (fun b ↦ 2 * b * R₁) (fun _ ↦ by ring) (by ring)).fun_sub
    (hasDerivAt_mul_pow_eq R₂ (2 * β * R₂) 2 β (fun b ↦ b ^ 2 * R₂)
      (fun _ ↦ by ring) (by ring))
  have hf2 : HasDerivAt (fun b : ℝ ↦ 1 - (2 * b * R₁ - b ^ 2 * R₂) / σ2)
      (-(2 * R₁ - 2 * β * R₂) / σ2) β := by
    convert (hasDerivAt_const β (1 : ℝ)).fun_sub (h2b.div_const σ2) using 1; ring
  convert (hsq.div_const σ2).fun_mul hf2 using 1
  by_cases hs : σ2 = 0
  · simp [hs]
  · field_simp [hs]; ring

/-- Derivative of `gmrfFisher22` with respect to `β = θ 2`. -/
theorem hasDerivAt_gmrfFisher22_beta (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ gmrfFisher22 R₁ R₂ (gmrfParamVec μ σ2 b))
      (dBeta_gmrfFisher22 R₁ R₂ (gmrfParamVec μ σ2 β)) β := by
  have hfn : (fun b : ℝ ↦ gmrfFisher22 R₁ R₂ (gmrfParamVec μ σ2 b)) =
      fun b : ℝ ↦ 1 / (2 * σ2 ^ 2) - (2 * b * R₁ - b ^ 2 * R₂) / σ2 ^ 3 +
        (3 * b ^ 2 * R₁ ^ 2 - 3 * b ^ 3 * R₁ * R₂ + (3 / 4 : ℝ) * b ^ 4 * R₂ ^ 2) /
          σ2 ^ 4 := by
    ext b; rw [gmrfFisher22_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn, dBeta_gmrfFisher22_def, gmrfParamVec_one, gmrfParamVec_two]
  have h1 := (hasDerivAt_mul_pow_eq (2 * R₁) (2 * R₁) 1 β
    (fun b ↦ 2 * b * R₁) (fun _ ↦ by ring) (by ring)).fun_sub
    (hasDerivAt_mul_pow_eq R₂ (2 * β * R₂) 2 β (fun b ↦ b ^ 2 * R₂)
      (fun _ ↦ by ring) (by ring))
  have ha := hasDerivAt_mul_pow_eq (3 * R₁ ^ 2) (6 * β * R₁ ^ 2) 2 β
    (fun b ↦ 3 * b ^ 2 * R₁ ^ 2) (fun _ ↦ by ring) (by ring)
  have hb := hasDerivAt_mul_pow_eq (3 * R₁ * R₂) (9 * β ^ 2 * R₁ * R₂) 3 β
    (fun b ↦ 3 * b ^ 3 * R₁ * R₂) (fun _ ↦ by ring) (by ring)
  have hc := hasDerivAt_mul_pow_eq ((3 / 4 : ℝ) * R₂ ^ 2) (3 * β ^ 3 * R₂ ^ 2) 4 β
    (fun b ↦ (3 / 4 : ℝ) * b ^ 4 * R₂ ^ 2) (fun _ ↦ by ring) (by ring)
  have h2 := (ha.fun_sub hb).fun_add hc
  convert ((hasDerivAt_const β (1 / (2 * σ2 ^ 2))).fun_sub (h1.div_const (σ2 ^ 3))).fun_add
    (h2.div_const (σ2 ^ 4)) using 1
  by_cases hs : σ2 = 0
  · simp [hs]
  · field_simp [hs]; ring

/-- Derivative of `gmrfFisher23` with respect to `β = θ 2`. -/
theorem hasDerivAt_gmrfFisher23_beta (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ gmrfFisher23 R₁ R₂ (gmrfParamVec μ σ2 b))
      (dBeta_gmrfFisher23 R₁ R₂ (gmrfParamVec μ σ2 β)) β := by
  have hfn : (fun b : ℝ ↦ gmrfFisher23 R₁ R₂ (gmrfParamVec μ σ2 b)) =
      fun b : ℝ ↦ (R₁ - b * R₂) / σ2 ^ 2 -
        (6 * b * R₁ ^ 2 - 9 * b ^ 2 * R₁ * R₂ + 3 * b ^ 3 * R₂ ^ 2) / (2 * σ2 ^ 3) := by
    ext b; rw [gmrfFisher23_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn, dBeta_gmrfFisher23_def, gmrfParamVec_one, gmrfParamVec_two]
  have h1 : HasDerivAt (fun b : ℝ ↦ R₁ - b * R₂) (-R₂) β := by
    simpa using (hasDerivAt_const β R₁).fun_sub ((hasDerivAt_id β).mul_const R₂)
  have ha := hasDerivAt_mul_pow_eq (6 * R₁ ^ 2) (6 * R₁ ^ 2) 1 β
    (fun b ↦ 6 * b * R₁ ^ 2) (fun _ ↦ by ring) (by ring)
  have hb := hasDerivAt_mul_pow_eq (9 * R₁ * R₂) (18 * β * R₁ * R₂) 2 β
    (fun b ↦ 9 * b ^ 2 * R₁ * R₂) (fun _ ↦ by ring) (by ring)
  have hc := hasDerivAt_mul_pow_eq (3 * R₂ ^ 2) (9 * β ^ 2 * R₂ ^ 2) 3 β
    (fun b ↦ 3 * b ^ 3 * R₂ ^ 2) (fun _ ↦ by ring) (by ring)
  have h2 := (ha.fun_sub hb).fun_add hc
  convert (h1.div_const (σ2 ^ 2)).fun_sub (h2.div_const (2 * σ2 ^ 3)) using 1
  by_cases hs : σ2 = 0
  · simp [hs]
  · field_simp [hs]

/-- Derivative of `gmrfFisher33` with respect to `β = θ 2`. -/
theorem hasDerivAt_gmrfFisher33_beta (R₁ R₂ μ σ2 β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ gmrfFisher33 R₁ R₂ (gmrfParamVec μ σ2 b))
      (dBeta_gmrfFisher33 R₁ R₂ (gmrfParamVec μ σ2 β)) β := by
  have hfn : (fun b : ℝ ↦ gmrfFisher33 R₁ R₂ (gmrfParamVec μ σ2 b)) =
      fun b : ℝ ↦ R₂ / σ2 + (2 * R₁ ^ 2 - 6 * b * R₁ * R₂ + 3 * b ^ 2 * R₂ ^ 2) / σ2 ^ 2 := by
    ext b; rw [gmrfFisher33_def, gmrfParamVec_one, gmrfParamVec_two]
  rw [hfn, dBeta_gmrfFisher33_def, gmrfParamVec_one, gmrfParamVec_two]
  have hb := hasDerivAt_mul_pow_eq (6 * R₁ * R₂) (6 * R₁ * R₂) 1 β
    (fun b ↦ 6 * b * R₁ * R₂) (fun _ ↦ by ring) (by ring)
  have hc := hasDerivAt_mul_pow_eq (3 * R₂ ^ 2) (6 * β * R₂ ^ 2) 2 β
    (fun b ↦ 3 * b ^ 2 * R₂ ^ 2) (fun _ ↦ by ring) (by ring)
  have h2 := ((hasDerivAt_const β (2 * R₁ ^ 2)).fun_sub hb).fun_add hc
  convert (hasDerivAt_const β (R₂ / σ2)).fun_add (h2.div_const (σ2 ^ 2)) using 1
  by_cases hs : σ2 = 0
  · simp [hs]
  · field_simp [hs]; ring

private lemma gmrfParamVec_eta (θ : Fin 3 → ℝ) :
    gmrfParamVec (θ 0) (θ 1) (θ 2) = θ := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp

private lemma update_zero_eq_paramVec (θ : Fin 3 → ℝ) (t : ℝ) :
    Function.update θ 0 t = gmrfParamVec t (θ 1) (θ 2) := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp

private lemma update_one_eq_paramVec (θ : Fin 3 → ℝ) (t : ℝ) :
    Function.update θ 1 t = gmrfParamVec (θ 0) t (θ 2) := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp

private lemma update_two_eq_paramVec (θ : Fin 3 → ℝ) (t : ℝ) :
    Function.update θ 2 t = gmrfParamVec (θ 0) (θ 1) t := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp

/-- Coordinate derivative of every entry of `gmrfFisherMatrix` along any parameter axis `k`
when `θ 1 ≠ 0`. -/
theorem hasDerivAt_gmrfFisherMatrix_coord (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (hvar : θ 1 ≠ 0) (k i j : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ gmrfFisherMatrix Δ R₁ R₂ (Function.update θ k t) i j)
      (gmrfFisherPartial Δ R₁ R₂ θ k i j) (θ k) := by
  rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl
  · simp only [gmrfFisherMatrix_00, gmrfFisherPartial_0, update_zero_eq_paramVec]
    exact hasDerivAt_gmrfFisher11_mu Δ R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_01, gmrfFisherPartial_0]; exact hasDerivAt_const (θ 0) 0
  · simp only [gmrfFisherMatrix_02, gmrfFisherPartial_0]; exact hasDerivAt_const (θ 0) 0
  · simp only [gmrfFisherMatrix_10, gmrfFisherPartial_0]; exact hasDerivAt_const (θ 0) 0
  · simp only [gmrfFisherMatrix_11, gmrfFisherPartial_0, update_zero_eq_paramVec]
    exact hasDerivAt_gmrfFisher22_mu R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_12, gmrfFisherPartial_0, update_zero_eq_paramVec]
    exact hasDerivAt_gmrfFisher23_mu R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_20, gmrfFisherPartial_0]; exact hasDerivAt_const (θ 0) 0
  · simp only [gmrfFisherMatrix_21, gmrfFisherPartial_0, update_zero_eq_paramVec]
    exact hasDerivAt_gmrfFisher23_mu R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_22, gmrfFisherPartial_0, update_zero_eq_paramVec]
    exact hasDerivAt_gmrfFisher33_mu R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_00, gmrfFisherPartial_1_00, update_one_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher11_var Δ R₁ R₂ (θ 0) hvar (θ 2)
  · simp only [gmrfFisherMatrix_01, gmrfFisherPartial_01]; exact hasDerivAt_const (θ 1) 0
  · simp only [gmrfFisherMatrix_02, gmrfFisherPartial_02]; exact hasDerivAt_const (θ 1) 0
  · simp only [gmrfFisherMatrix_10, gmrfFisherPartial_10]; exact hasDerivAt_const (θ 1) 0
  · simp only [gmrfFisherMatrix_11, gmrfFisherPartial_1_11, update_one_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher22_var R₁ R₂ (θ 0) hvar (θ 2)
  · simp only [gmrfFisherMatrix_12, gmrfFisherPartial_1_12, update_one_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher23_var R₁ R₂ (θ 0) hvar (θ 2)
  · simp only [gmrfFisherMatrix_20, gmrfFisherPartial_20]; exact hasDerivAt_const (θ 1) 0
  · simp only [gmrfFisherMatrix_21, gmrfFisherPartial_1_21, update_one_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher23_var R₁ R₂ (θ 0) hvar (θ 2)
  · simp only [gmrfFisherMatrix_22, gmrfFisherPartial_1_22, update_one_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher33_var R₁ R₂ (θ 0) hvar (θ 2)
  · simp only [gmrfFisherMatrix_00, gmrfFisherPartial_2_00, update_two_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher11_beta Δ R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_01, gmrfFisherPartial_01]; exact hasDerivAt_const (θ 2) 0
  · simp only [gmrfFisherMatrix_02, gmrfFisherPartial_02]; exact hasDerivAt_const (θ 2) 0
  · simp only [gmrfFisherMatrix_10, gmrfFisherPartial_10]; exact hasDerivAt_const (θ 2) 0
  · simp only [gmrfFisherMatrix_11, gmrfFisherPartial_2_11, update_two_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher22_beta R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_12, gmrfFisherPartial_2_12, update_two_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher23_beta R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_20, gmrfFisherPartial_20]; exact hasDerivAt_const (θ 2) 0
  · simp only [gmrfFisherMatrix_21, gmrfFisherPartial_2_21, update_two_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher23_beta R₁ R₂ (θ 0) (θ 1) (θ 2)
  · simp only [gmrfFisherMatrix_22, gmrfFisherPartial_2_22, update_two_eq_paramVec]
    simpa only [gmrfParamVec_eta] using hasDerivAt_gmrfFisher33_beta R₁ R₂ (θ 0) (θ 1) (θ 2)

end MetricPartials

/-! ### 3. The 27 Christoffel symbols and geodesic acceleration (`elsarticle-template.tex`) -/

section ChristoffelSymbols

/-- Christoffel symbol of the second kind `Γ_{ij}^k` defined via the Koszul formula
`(1/2) ∑_m (∂_i g_{jm} + ∂_j g_{im} - ∂_m g_{ij}) g^{mk}`. -/
noncomputable def gmrfChristoffel (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (i j k : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 3,
    (gmrfFisherPartial Δ R₁ R₂ θ i j m + gmrfFisherPartial Δ R₁ R₂ θ j i m -
      gmrfFisherPartial Δ R₁ R₂ θ m i j) *
      gmrfInvFisherMatrix Δ R₁ R₂ θ m k

/-- Definitional unfolding of `gmrfChristoffel`. -/
lemma gmrfChristoffel_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) (i j k : Fin 3) :
    gmrfChristoffel Δ R₁ R₂ θ i j k =
      (1 / 2 : ℝ) * ∑ m : Fin 3,
        (gmrfFisherPartial Δ R₁ R₂ θ i j m + gmrfFisherPartial Δ R₁ R₂ θ j i m -
          gmrfFisherPartial Δ R₁ R₂ θ m i j) *
          gmrfInvFisherMatrix Δ R₁ R₂ θ m k := by rfl

/-- Symmetry `Γ_{ij}^k = Γ_{ji}^k` of the Christoffel symbols in their lower indices. -/
theorem gmrfChristoffel_symm (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) (i j k : Fin 3) :
    gmrfChristoffel Δ R₁ R₂ θ i j k = gmrfChristoffel Δ R₁ R₂ θ j i k := by
  rw [gmrfChristoffel_def, gmrfChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [add_comm (gmrfFisherPartial Δ R₁ R₂ θ i j m), gmrfFisherPartial_symm Δ R₁ R₂ θ m i j]

/-- Vanishing Christoffel symbol `Γ_{00}^0 = 0` (paper `Γ_{11}^1`). -/
theorem gmrfChristoffel_000 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 0 0 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Vanishing Christoffel symbol `Γ_{01}^1 = 0` (paper `Γ_{12}^2`). -/
theorem gmrfChristoffel_011 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 1 1 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Vanishing Christoffel symbol `Γ_{10}^1 = 0` (paper `Γ_{21}^2`). -/
theorem gmrfChristoffel_101 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 0 1 = 0 := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_011 Δ R₁ R₂ θ

/-- Vanishing Christoffel symbol `Γ_{01}^2 = 0` (paper `Γ_{12}^3`). -/
theorem gmrfChristoffel_012 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 1 2 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Vanishing Christoffel symbol `Γ_{10}^2 = 0` (paper `Γ_{21}^3`). -/
theorem gmrfChristoffel_102 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 0 2 = 0 := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_012 Δ R₁ R₂ θ

/-- Vanishing Christoffel symbol `Γ_{02}^1 = 0` (paper `Γ_{13}^2`). -/
theorem gmrfChristoffel_021 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 2 1 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Vanishing Christoffel symbol `Γ_{20}^1 = 0` (paper `Γ_{31}^2`). -/
theorem gmrfChristoffel_201 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 0 1 = 0 := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_021 Δ R₁ R₂ θ

/-- Vanishing Christoffel symbol `Γ_{02}^2 = 0` (paper `Γ_{13}^3`). -/
theorem gmrfChristoffel_022 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 2 2 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Vanishing Christoffel symbol `Γ_{20}^2 = 0` (paper `Γ_{31}^3`). -/
theorem gmrfChristoffel_202 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 0 2 = 0 := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_022 Δ R₁ R₂ θ

/-- Vanishing Christoffel symbol `Γ_{11}^0 = 0` (paper `Γ_{22}^1`). -/
theorem gmrfChristoffel_110 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 1 0 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Vanishing Christoffel symbol `Γ_{12}^0 = 0` (paper `Γ_{23}^1`). -/
theorem gmrfChristoffel_120 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 2 0 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Vanishing Christoffel symbol `Γ_{21}^0 = 0` (paper `Γ_{32}^1`). -/
theorem gmrfChristoffel_210 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 1 0 = 0 := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_120 Δ R₁ R₂ θ

/-- Vanishing Christoffel symbol `Γ_{22}^0 = 0` (paper `Γ_{33}^1`). -/
theorem gmrfChristoffel_220 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 2 0 = 0 := by
  simp [gmrfChristoffel_def, Fin.sum_univ_three]

/-- Explicit formula for `Γ_{00}^1` (paper `Γ_{11}^2`). -/
theorem gmrfChristoffel_001 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 0 1 =
      -(1 / 2 : ℝ) *
        (dSigma2_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher22 R₁ R₂ θ +
          dBeta_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{00}^2` (paper `Γ_{11}^3`). -/
theorem gmrfChristoffel_002 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 0 2 =
      -(1 / 2 : ℝ) *
        (dSigma2_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ +
          dBeta_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher33 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{01}^0` (paper `Γ_{12}^1`). -/
theorem gmrfChristoffel_010 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 1 0 =
      (1 / 2 : ℝ) * dSigma2_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher11 Δ R₁ R₂ θ := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{10}^0` (paper `Γ_{21}^1`). -/
theorem gmrfChristoffel_100 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 0 0 =
      (1 / 2 : ℝ) * dSigma2_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher11 Δ R₁ R₂ θ := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_010 Δ R₁ R₂ θ

/-- Explicit formula for `Γ_{02}^0` (paper `Γ_{13}^1`). -/
theorem gmrfChristoffel_020 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 0 2 0 =
      (1 / 2 : ℝ) * dBeta_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher11 Δ R₁ R₂ θ := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{20}^0` (paper `Γ_{31}^1`). -/
theorem gmrfChristoffel_200 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 0 0 =
      (1 / 2 : ℝ) * dBeta_gmrfFisher11 Δ R₁ R₂ θ * gmrfInvFisher11 Δ R₁ R₂ θ := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_020 Δ R₁ R₂ θ

/-- Explicit formula for `Γ_{11}^1` (paper `Γ_{22}^2`). -/
theorem gmrfChristoffel_111 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 1 1 =
      (1 / 2 : ℝ) *
        (dSigma2_gmrfFisher22 R₁ R₂ θ * gmrfInvFisher22 R₁ R₂ θ +
          (2 * dSigma2_gmrfFisher23 R₁ R₂ θ - dBeta_gmrfFisher22 R₁ R₂ θ) *
            gmrfInvFisher23 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{11}^2` (paper `Γ_{22}^3`). -/
theorem gmrfChristoffel_112 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 1 2 =
      (1 / 2 : ℝ) *
        (dSigma2_gmrfFisher22 R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ +
          (2 * dSigma2_gmrfFisher23 R₁ R₂ θ - dBeta_gmrfFisher22 R₁ R₂ θ) *
            gmrfInvFisher33 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{12}^1` (paper `Γ_{23}^2`). -/
theorem gmrfChristoffel_121 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 2 1 =
      (1 / 2 : ℝ) *
        (dBeta_gmrfFisher22 R₁ R₂ θ * gmrfInvFisher22 R₁ R₂ θ +
          dSigma2_gmrfFisher33 R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{21}^1` (paper `Γ_{32}^2`). -/
theorem gmrfChristoffel_211 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 1 1 =
      (1 / 2 : ℝ) *
        (dBeta_gmrfFisher22 R₁ R₂ θ * gmrfInvFisher22 R₁ R₂ θ +
          dSigma2_gmrfFisher33 R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ) := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_121 Δ R₁ R₂ θ

/-- Explicit formula for `Γ_{12}^2` (paper `Γ_{23}^3`). -/
theorem gmrfChristoffel_122 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 1 2 2 =
      (1 / 2 : ℝ) *
        (dBeta_gmrfFisher22 R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ +
          dSigma2_gmrfFisher33 R₁ R₂ θ * gmrfInvFisher33 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{21}^2` (paper `Γ_{32}^3`). -/
theorem gmrfChristoffel_212 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 1 2 =
      (1 / 2 : ℝ) *
        (dBeta_gmrfFisher22 R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ +
          dSigma2_gmrfFisher33 R₁ R₂ θ * gmrfInvFisher33 R₁ R₂ θ) := by
  rw [gmrfChristoffel_symm]; exact gmrfChristoffel_122 Δ R₁ R₂ θ

/-- Explicit formula for `Γ_{22}^1` (paper `Γ_{33}^2`). -/
theorem gmrfChristoffel_221 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 2 1 =
      (1 / 2 : ℝ) *
        ((2 * dBeta_gmrfFisher23 R₁ R₂ θ - dSigma2_gmrfFisher33 R₁ R₂ θ) *
            gmrfInvFisher22 R₁ R₂ θ +
          dBeta_gmrfFisher33 R₁ R₂ θ * gmrfInvFisher23 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- Explicit formula for `Γ_{22}^2` (paper `Γ_{33}^3`). -/
theorem gmrfChristoffel_222 (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) :
    gmrfChristoffel Δ R₁ R₂ θ 2 2 2 =
      (1 / 2 : ℝ) *
        ((2 * dBeta_gmrfFisher23 R₁ R₂ θ - dSigma2_gmrfFisher33 R₁ R₂ θ) *
            gmrfInvFisher23 R₁ R₂ θ +
          dBeta_gmrfFisher33 R₁ R₂ θ * gmrfInvFisher33 R₁ R₂ θ) := by
  conv_lhs => simp [gmrfChristoffel_def, Fin.sum_univ_three]
  ring

/-- `3 × 3` symmetric matrix `Γ^k` whose `(i, j)` entry is `Γ_{ij}^k`. -/
noncomputable def gmrfChristoffelMatrix (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ gmrfChristoffel Δ R₁ R₂ θ i j k

/-- Definitional unfolding of `gmrfChristoffelMatrix`. -/
lemma gmrfChristoffelMatrix_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) (k : Fin 3) :
    gmrfChristoffelMatrix Δ R₁ R₂ θ k =
      Matrix.of fun i j ↦ gmrfChristoffel Δ R₁ R₂ θ i j k := by rfl

/-- Entry evaluation of `gmrfChristoffelMatrix`. -/
@[simp, grind =] lemma gmrfChristoffelMatrix_apply (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ)
    (k i j : Fin 3) :
    gmrfChristoffelMatrix Δ R₁ R₂ θ k i j = gmrfChristoffel Δ R₁ R₂ θ i j k := by rfl

/-- Symmetry of each Christoffel matrix `Γ^k`. -/
lemma gmrfChristoffelMatrix_isSymm (Δ : ℕ) (R₁ R₂ : ℝ) (θ : Fin 3 → ℝ) (k : Fin 3) :
    (gmrfChristoffelMatrix Δ R₁ R₂ θ k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gmrfChristoffelMatrix_apply]
  exact gmrfChristoffel_symm Δ R₁ R₂ θ j i k

/-- Geodesic acceleration vector `k ↦ - ∑_{i,j} Γ_{ij}^k α_i α_j` appearing on the
right-hand side of the first-order geodesic system. -/
noncomputable def gmrfGeodesicAccel (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ -(∑ i : Fin 3, ∑ j : Fin 3, gmrfChristoffel Δ R₁ R₂ θ i j k * α i * α j)

/-- Definitional unfolding of `gmrfGeodesicAccel`. -/
lemma gmrfGeodesicAccel_def (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α =
      fun k ↦ -(∑ i : Fin 3, ∑ j : Fin 3, gmrfChristoffel Δ R₁ R₂ θ i j k * α i * α j) := by
  rfl

/-- Coordinate evaluation of `gmrfGeodesicAccel`. -/
@[simp, grind =] lemma gmrfGeodesicAccel_apply (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ)
    (k : Fin 3) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α k =
      -(∑ i : Fin 3, ∑ j : Fin 3, gmrfChristoffel Δ R₁ R₂ θ i j k * α i * α j) := by rfl

/-- Quadratic-form identity `- ∑_{i,j} Γ_{ij}^k α_i α_j = - αᵀ Γ^k α`. -/
theorem gmrfGeodesicAccel_eq_quad (Δ : ℕ) (R₁ R₂ : ℝ) (θ α : Fin 3 → ℝ) (k : Fin 3) :
    gmrfGeodesicAccel Δ R₁ R₂ θ α k =
      -(α ⬝ᵥ (gmrfChristoffelMatrix Δ R₁ R₂ θ k *ᵥ α)) := by
  rw [gmrfGeodesicAccel_apply, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gmrfChristoffelMatrix_apply]
  ring

/-- At `R₁ = 0` and `β = 0` with `σ² ≠ 0` and `R₂ ≠ 0`, `Γ_{11}^1 = -1 / σ²`. -/
theorem gmrfChristoffel_111_beta_zero (Δ : ℕ) {R₂ : ℝ} (hR₂ : R₂ ≠ 0) (μ : ℝ)
    {σ2 : ℝ} (hvar : σ2 ≠ 0) :
    gmrfChristoffel Δ 0 R₂ (gmrfParamVec μ σ2 0) 1 1 1 = -(1 / σ2) := by
  rw [gmrfChristoffel_111, dSigma2_gmrfFisher22_def, dSigma2_gmrfFisher23_def,
    dBeta_gmrfFisher22_def, gmrfInvFisher22_def, gmrfInvFisher23_def,
    gmrfFisher22_def, gmrfFisher23_def, gmrfFisher33_def]
  simp only [gmrfParamVec_one, gmrfParamVec_two]
  field_simp [hvar, hR₂]
  ring

/-- At `R₁ = 0` and `β = 0`, `Γ_{11}^2 = 0`. -/
theorem gmrfChristoffel_112_beta_zero (Δ : ℕ) (R₂ μ σ2 : ℝ) :
    gmrfChristoffel Δ 0 R₂ (gmrfParamVec μ σ2 0) 1 1 2 = 0 := by
  rw [gmrfChristoffel_112, dSigma2_gmrfFisher23_def, dBeta_gmrfFisher22_def,
    gmrfInvFisher23_def, gmrfFisher23_def]
  simp only [gmrfParamVec_one, gmrfParamVec_two]
  ring

end ChristoffelSymbols

end Papers.arxiv_2111_03905

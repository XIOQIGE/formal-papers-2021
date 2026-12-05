module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# DFBGN QR-Based Subspace Interpolation (`arXiv:2102.12016`, Section 4.1)

Formalization of Section 4.1 (`sec_reduced_subspace_interp`, lines 1145–1175) of Coralia Cartis
and Lindon Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares
Optimization* (`dfbgn.tex`, `arXiv:2102.12016`), built on
`Mathlib`, `TauCeti`, and `PaperLib` carriers in `namespace Papers.arxiv_2102_12016`.

## Main declarations

- **QR-based subspace interpolation and minimal Frobenius norm equivalence**:
  - `Papers.arxiv_2102_12016.dispMatrix`, `Papers.arxiv_2102_12016.residualDiffMatrix`,
    `Papers.arxiv_2102_12016.subspaceInterpJacobian`,
    `Papers.arxiv_2102_12016.subspaceInterpJacobian_eq_transpose_mul_inv`,
    `Papers.arxiv_2102_12016.transpose_col_eq_mulVec_col_of_qr`,
    `Papers.arxiv_2102_12016.row_eq_mulVec_col_of_qr`,
    `Papers.arxiv_2102_12016.sub_eq_toLp_mulVec_of_qr`,
    `Papers.arxiv_2102_12016.isLowerTriangular_transpose_of_isUpperTriangular`,
    `Papers.arxiv_2102_12016.transpose_mul_subspaceInterpJacobian_transpose`,
    `Papers.arxiv_2102_12016.exists_subspaceInterp_qr`,
    `Papers.arxiv_2102_12016.mul_subspaceInterp_full_transpose`,
    `Papers.arxiv_2102_12016.subspaceInterp_full_interpolates`,
    `Papers.arxiv_2102_12016.frobenius_norm_sq_eq_mul_add_mul_one_sub`,
    `Papers.arxiv_2102_12016.subspaceInterp_minimal_frobenius`,
    `Papers.arxiv_2102_12016.subspaceInterp_minimal_frobenius_model`,
    `Papers.arxiv_2102_12016.subspaceModel_eq_fullSpaceModel`.
- **Non-vacuity witness**:
  - `Papers.arxiv_2102_12016.subspaceInterp_fin3_witness`.

## Source correspondence

- Section 4.1 (``):
  - `\eqref{eq_qr_decomp}`: `transpose_col_eq_mulVec_col_of_qr`, `row_eq_mulVec_col_of_qr`,
    `sub_eq_toLp_mulVec_of_qr`, `exists_subspaceInterp_qr`.
  - `\eqref{eq_reduced_interp_system}`: `dispMatrix`, `residualDiffMatrix`,
    `subspaceInterpJacobian`, `transpose_mul_subspaceInterpJacobian_transpose`,
    `subspaceModel_eq_fullSpaceModel`.
  - Minimal Frobenius norm characterization (lines 1168–1170): `mul_subspaceInterp_full_transpose`,
    `subspaceInterp_full_interpolates`, `frobenius_norm_sq_eq_mul_add_mul_one_sub`,
    `subspaceInterp_minimal_frobenius`, `subspaceInterp_minimal_frobenius_model`.
  - Non-vacuity witness: `subspaceInterp_fin3_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12016

open scoped InnerProductSpace Matrix

/-! ### 1. QR-based subspace interpolation and minimal Frobenius norm equivalence -/

section SubspaceInterpolation

open scoped Matrix.Norms.Frobenius

/-- Displacement matrix `W ∈ ℝ^{p × n}` whose `t`-th row is `(y t - x)ᵀ`. -/
def dispMatrix {n p : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun t i ↦ (y t - x).ofLp i
theorem dispMatrix_def {n p : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    dispMatrix x y = Matrix.of fun t i ↦ (y t - x).ofLp i := rfl
@[simp, grind =] theorem dispMatrix_apply {n p : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin p) (i : Fin n) :
    dispMatrix x y t i = (y t - x).ofLp i := rfl
@[simp, grind =] theorem dispMatrix_row {n p : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin p) :
    (dispMatrix x y).row t = (y t - x).ofLp := rfl

/-- Residual difference matrix `B ∈ ℝ^{p × m}` whose `t`-th row is `(r (y t) - r x)ᵀ`. -/
def residualDiffMatrix {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun t j ↦ (r (y t) - r x).ofLp j
theorem residualDiffMatrix_def {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    residualDiffMatrix r x y = Matrix.of fun t j ↦ (r (y t) - r x).ofLp j := rfl
@[simp, grind =] theorem residualDiffMatrix_apply {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin p) (j : Fin m) :
    residualDiffMatrix r x y t j = (r (y t) - r x).ofLp j := rfl
@[simp, grind =] theorem residualDiffMatrix_row {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (y : Fin p → EuclideanSpace ℝ (Fin n)) (t : Fin p) :
    (residualDiffMatrix r x y).row t = (r (y t) - r x).ofLp := rfl

/-- Reduced subspace Jacobian `Ĵ ∈ ℝ^{m × p}` solving the forward-substitution system
`Rᵀ Ĵᵀ = B`, defined as `(Rᵀ⁻¹ * B)ᵀ`. -/
noncomputable def subspaceInterpJacobian {m p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  (Rᵀ⁻¹ * B)ᵀ
theorem subspaceInterpJacobian_def {m p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) :
    subspaceInterpJacobian R B = (Rᵀ⁻¹ * B)ᵀ := rfl
@[simp, grind =] theorem subspaceInterpJacobian_transpose {m p : ℕ}
    (R : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    (subspaceInterpJacobian R B)ᵀ = Rᵀ⁻¹ * B := by simp [subspaceInterpJacobian]

/-- Equivalent form `subspaceInterpJacobian R B = Bᵀ * R⁻¹`. -/
theorem subspaceInterpJacobian_eq_transpose_mul_inv {m p : ℕ}
    (R : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    subspaceInterpJacobian R B = Bᵀ * R⁻¹ := by
  rw [subspaceInterpJacobian_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose]

/-- Under `Wᵀ = Q * R`, every column of `Wᵀ` lies in the range of `Q`: `Wᵀ.col t = Q *ᵥ R.col t`. -/
theorem transpose_col_eq_mulVec_col_of_qr {n p : ℕ} {W : Matrix (Fin p) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQR : Wᵀ = Q * R) (t : Fin p) : Wᵀ.col t = Q *ᵥ R.col t := by
  rw [hQR, Matrix.col_mul_eq_mulVec_col]

/-- Under `Wᵀ = Q * R`, every row of `W` lies in the range of `Q`: `W.row t = Q *ᵥ R.col t`. -/
theorem row_eq_mulVec_col_of_qr {n p : ℕ} {W : Matrix (Fin p) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQR : Wᵀ = Q * R) (t : Fin p) : W.row t = Q *ᵥ R.col t :=
  transpose_col_eq_mulVec_col_of_qr hQR t

/-- Under `(dispMatrix x y)ᵀ = Q * R`, every displacement `y t - x` equals `Q *ᵥ R.col t`. -/
theorem sub_eq_toLp_mulVec_of_qr {n p : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {y : Fin p → EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQR : (dispMatrix x y)ᵀ = Q * R) (t : Fin p) :
    y t - x = WithLp.toLp 2 (Q *ᵥ R.col t) := by
  ext i
  simpa using congrFun (row_eq_mulVec_col_of_qr hQR t) i

/-- When `R` is upper triangular, `Rᵀ` is lower triangular. -/
theorem isLowerTriangular_transpose_of_isUpperTriangular {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsUpperTriangular) :
    Rᵀ.IsLowerTriangular := fun _ _ hij ↦ hR hij

private lemma isUnit_transpose_of_isUnit {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : IsUnit R) : IsUnit Rᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hR ⊢
  simpa only [Matrix.det_transpose] using hR

/-- When `IsUnit R`, `subspaceInterpJacobian R B` solves
`Rᵀ * (subspaceInterpJacobian R B)ᵀ = B`. -/
theorem transpose_mul_subspaceInterpJacobian_transpose {m p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : IsUnit R) (B : Matrix (Fin p) (Fin m) ℝ) :
    Rᵀ * (subspaceInterpJacobian R B)ᵀ = B := by
  let _ : Invertible Rᵀ := (isUnit_transpose_of_isUnit hR).invertible
  rw [subspaceInterpJacobian_transpose, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
    Matrix.one_mul]

/-- Thin QR factorization for a full-row-rank displacement matrix `W ∈ ℝ^{p × n}` (`p ≤ n`):
there exist `Q` with orthonormal columns and upper-triangular invertible `R` with positive
diagonal such that `Wᵀ = Q * R`. -/
theorem exists_subspaceInterp_qr {n p : ℕ} (hpn : p ≤ n)
    (W : Matrix (Fin p) (Fin n) ℝ) (hrank : Wᵀ.rank = p) :
    ∃ (Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin p, 0 < R j j) ∧
        IsUnit R ∧ Wᵀ = Q * R := by
  obtain ⟨Q, R, hQ, hR_tri, _, hQR, hpos⟩ := Matrix.exists_thin_qr_factorization hpn Wᵀ
  have hR_pos : ∀ j : Fin p, 0 < R j j := hpos hrank
  have hdet : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j).ne'
  exact ⟨Q, R, hQ, hR_tri, hR_pos, (Matrix.isUnit_iff_isUnit_det R).mpr hdet, hQR⟩

private lemma transpose_mul_self_of_isUnitaryCols {n p : ℕ}
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsUnitaryCols) : Qᵀ * Q = 1 := by
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ

/-- The lifted full-space Jacobian `J := subspaceInterpJacobian R B * Qᵀ` satisfies the
full-space interpolation equations `W * Jᵀ = B`. -/
theorem mul_subspaceInterp_full_transpose {m n p : ℕ}
    {W : Matrix (Fin p) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} (B : Matrix (Fin p) (Fin m) ℝ)
    (hQR : Wᵀ = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R) :
    W * (subspaceInterpJacobian R B * Qᵀ)ᵀ = B := by
  have hW : W = Rᵀ * Qᵀ := by rw [← Matrix.transpose_transpose W, hQR, Matrix.transpose_mul]
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_self_of_isUnitaryCols hQ
  rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.one_mul,
    transpose_mul_subspaceInterpJacobian_transpose hR B]

private lemma dispMatrix_mul_transpose_apply {m n p : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n))
    (J' : Matrix (Fin m) (Fin n) ℝ) (t : Fin p) (j : Fin m) :
    (dispMatrix x y * J'ᵀ) t j = (J'.toEuclideanLin (y t - x)).ofLp j := by
  simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    mul_comm]

/-- Euclidean-space interpolation form of `mul_subspaceInterp_full_transpose`: the full-space
linear model `s ↦ r x + J s` with `J := subspaceInterpJacobian R (residualDiffMatrix r x y) * Qᵀ`
interpolates `r` at all points `y t`. -/
theorem subspaceInterp_full_interpolates {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQR : (dispMatrix x y)ᵀ = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (t : Fin p) :
    r x + (subspaceInterpJacobian R (residualDiffMatrix r x y) * Qᵀ).toEuclideanLin (y t - x) =
      r (y t) := by
  have hW := mul_subspaceInterp_full_transpose (residualDiffMatrix r x y) hQR hQ hR
  ext j
  have hij := congrFun (congrFun hW t) j
  rw [dispMatrix_mul_transpose_apply, residualDiffMatrix_apply] at hij
  simp only [PiLp.add_apply, PiLp.sub_apply] at hij ⊢
  linarith

private lemma frobenius_inner_mul_proj_mul_one_sub_eq_zero {m n p : ℕ}
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsUnitaryCols) (J' : Matrix (Fin m) (Fin n) ℝ) :
    ⟪J' * (Q * Qᵀ), J' * (1 - Q * Qᵀ)⟫_ℝ = 0 := by
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_self_of_isUnitaryCols hQ
  have hproj : (1 - Q * Qᵀ) * (Q * Qᵀ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQtQ,
      Matrix.one_mul, sub_self]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hcyc : ((Q * Qᵀ * J'ᵀ) * (J' * (1 - Q * Qᵀ))).trace =
      ((1 - Q * Qᵀ) * (Q * Qᵀ * J'ᵀ) * J').trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (Q * Qᵀ * J'ᵀ) J' (1 - Q * Qᵀ)
  rw [hcyc, ← Matrix.mul_assoc (1 - Q * Qᵀ) (Q * Qᵀ) J'ᵀ, hproj, Matrix.zero_mul,
    Matrix.zero_mul, Matrix.trace_zero]

private lemma frobenius_norm_sq_mul_proj_eq {m n p : ℕ}
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsUnitaryCols) (J' : Matrix (Fin m) (Fin n) ℝ) :
    ‖J' * (Q * Qᵀ)‖ ^ 2 = ‖J' * Q‖ ^ 2 := by
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_self_of_isUnitaryCols hQ
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ),
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [RCLike.re_to_real, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcyc : ((Q * Qᵀ * J'ᵀ) * (J' * (Q * Qᵀ))).trace =
      ((Qᵀ * Q) * (Qᵀ * J'ᵀ * (J' * Q))).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle Q (Qᵀ * J'ᵀ * (J' * Q)) Qᵀ
  rw [hcyc, hQtQ, Matrix.one_mul, Matrix.mul_assoc]

/-- Pythagorean Frobenius norm identity for a unitary-column projection `Q * Qᵀ`:
`‖J'‖_F² = ‖J' * Q‖_F² + ‖J' * (1 - Q * Qᵀ)‖_F²`. -/
theorem frobenius_norm_sq_eq_mul_add_mul_one_sub {m n p : ℕ}
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsUnitaryCols) (J' : Matrix (Fin m) (Fin n) ℝ) :
    ‖J'‖ ^ 2 = ‖J' * Q‖ ^ 2 + ‖J' * (1 - Q * Qᵀ)‖ ^ 2 := by
  have hsplit : J' = J' * (Q * Qᵀ) + J' * (1 - Q * Qᵀ) := by
    rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  conv_lhs => rw [hsplit]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (frobenius_inner_mul_proj_mul_one_sub_eq_zero hQ J')
  simpa only [← sq, frobenius_norm_sq_mul_proj_eq hQ J'] using hpyth

/-- **Minimal Frobenius norm equivalence (`dfbgn.tex` lines 1168–1170)**: among all
`J' ∈ ℝ^{m × n}` satisfying `W * J'ᵀ = B`, the lifted subspace Jacobian
`J := subspaceInterpJacobian R B * Qᵀ` satisfies `‖J'‖_F² = ‖J‖_F² + ‖J' - J‖_F²`, hence
`‖J‖_F ≤ ‖J'‖_F` with equality iff `J' = J`. -/
theorem subspaceInterp_minimal_frobenius {m n p : ℕ}
    {W : Matrix (Fin p) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    (hQR : Wᵀ = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    {J' : Matrix (Fin m) (Fin n) ℝ} (hJ' : W * J'ᵀ = B) :
    let J := subspaceInterpJacobian R B * Qᵀ
    J' * Q = subspaceInterpJacobian R B ∧
      ‖J'‖ ^ 2 = ‖J‖ ^ 2 + ‖J' - J‖ ^ 2 ∧
      ‖J‖ ≤ ‖J'‖ ∧ (‖J'‖ = ‖J‖ ↔ J' = J) := by
  intro J
  let _ : Invertible R := hR.invertible
  have hJW : J' * Wᵀ = Bᵀ := by rw [← Matrix.transpose_transpose J', ← Matrix.transpose_mul, hJ']
  have hJQ : J' * Q = subspaceInterpJacobian R B := by
    calc J' * Q = (J' * Q) * (R * R⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = (J' * (Q * R)) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * R⁻¹ := by rw [← hQR, hJW]
      _ = subspaceInterpJacobian R B := (subspaceInterpJacobian_eq_transpose_mul_inv R B).symm
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_self_of_isUnitaryCols hQ
  have hJ_one_sub : J * (1 - Q * Qᵀ) = 0 := by
    dsimp [J]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQtQ,
      Matrix.one_mul, sub_self]
  have hJ_mul_Q : J * Q = subspaceInterpJacobian R B := by
    dsimp [J]; rw [Matrix.mul_assoc, hQtQ, Matrix.mul_one]
  have hJ_norm_sq : ‖J‖ ^ 2 = ‖subspaceInterpJacobian R B‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_mul_add_mul_one_sub hQ J, hJ_mul_Q, hJ_one_sub, norm_zero]
    ring
  have hdiff : J' * (1 - Q * Qᵀ) = J' - J := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hJQ]
  have hpyth : ‖J'‖ ^ 2 = ‖J‖ ^ 2 + ‖J' - J‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_mul_add_mul_one_sub hQ J', hJQ, ← hJ_norm_sq, hdiff]
  have hle : ‖J‖ ≤ ‖J'‖ :=
    (sq_le_sq₀ (norm_nonneg J) (norm_nonneg J')).mp (by linarith [sq_nonneg ‖J' - J‖])
  refine ⟨hJQ, hpyth, hle, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have hzero : ‖J' - J‖ ^ 2 = 0 := by rw [heq] at hpyth; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Euclidean-space minimal Frobenius norm characterization (`dfbgn.tex` lines 1168–1170): any
full-space Jacobian `J'` whose linear model `s ↦ r x + J' s` interpolates `r` at `y t` satisfies
`‖J‖_F ≤ ‖J'‖_F`, with equality iff `J' = J`. -/
theorem subspaceInterp_minimal_frobenius_model {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQR : (dispMatrix x y)ᵀ = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    {J' : Matrix (Fin m) (Fin n) ℝ}
    (hinterp : ∀ t : Fin p, r x + J'.toEuclideanLin (y t - x) = r (y t)) :
    let J := subspaceInterpJacobian R (residualDiffMatrix r x y) * Qᵀ
    ‖J‖ ≤ ‖J'‖ ∧ (‖J'‖ = ‖J‖ ↔ J' = J) := by
  have hWJ' : dispMatrix x y * J'ᵀ = residualDiffMatrix r x y := by
    ext t j
    rw [dispMatrix_mul_transpose_apply, residualDiffMatrix_apply]
    have ht := congrFun (congrArg WithLp.ofLp (hinterp t)) j
    simp only [PiLp.add_apply, PiLp.sub_apply] at ht ⊢
    linarith
  have hmin := subspaceInterp_minimal_frobenius hQR hQ hR hWJ'
  exact ⟨hmin.2.2.1, hmin.2.2.2⟩

/-- On the active subspace `s = Q *ᵥ sHat`, the reduced subspace linear model agrees identically
with the full-space minimal-norm model `s ↦ r x + J s`. -/
theorem subspaceModel_eq_fullSpaceModel {m n p : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsUnitaryCols)
    (R : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (sHat : EuclideanSpace ℝ (Fin p)) :
    r x + (subspaceInterpJacobian R B).toEuclideanLin sHat =
      r x + (subspaceInterpJacobian R B * Qᵀ).toEuclideanLin (WithLp.toLp 2 (Q *ᵥ sHat.ofLp)) := by
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_self_of_isUnitaryCols hQ
  congr 1; ext j
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, hQtQ, Matrix.mul_one]

end SubspaceInterpolation

/-! ### 2. Concrete non-degenerate witness and sharpness check -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Concrete `n = 3, p = 2, m = 2` witness for QR subspace interpolation and strict Frobenius
norm minimality (`‖J‖_F < ‖J'‖_F`). -/
theorem subspaceInterp_fin3_witness :
    let Q : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then 3 else 0
    let W : Matrix (Fin 2) (Fin 3) ℝ := (Q * R)ᵀ
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 then 2 else 3 * j.val + 1
    let J := subspaceInterpJacobian R B * Qᵀ
    let J' : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ J i j + (if j = 2 then 1 else 0)
    Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ IsUnit R ∧ Wᵀ = Q * R ∧
      W * Jᵀ = B ∧ W * J'ᵀ = B ∧ J' ≠ J ∧ ‖J‖ < ‖J'‖ := by
  intro Q R W B J J'
  have hQ : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hR_tri : R.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; simp [R]
  have hR_unit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr <| by
    rw [Matrix.det_fin_two]; norm_num [R]
  have hQR : Wᵀ = Q * R := by simp [W]
  have hWJ : W * Jᵀ = B := mul_subspaceInterp_full_transpose B hQR hQ hR_unit
  have hW_col2 : ∀ t : Fin 2, W t 2 = 0 := fun t ↦ by
    fin_cases t <;> simp [W, Q, R, Matrix.mul_apply]
  have hWJ' : W * J'ᵀ = B := by
    rw [← hWJ]; ext t i; rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    fin_cases k <;> simp [J', hW_col2 t]
  have hJ'_ne : J' ≠ J := fun heq ↦ by
    have h02 := congrFun (congrFun heq 0) 2; simp [J'] at h02
  have hmin := subspaceInterp_minimal_frobenius hQR hQ hR_unit hWJ'
  exact ⟨hQ, hR_tri, hR_unit, hQR, hWJ, hWJ', hJ'_ne,
    lt_of_le_of_ne hmin.2.2.1 (Ne.symm (mt hmin.2.2.2.mp hJ'_ne))⟩

end Witnesses

end Papers.arxiv_2102_12016

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.AlgorithmDefs
public import PaperLib.Analysis.Matrix.HermitianInverse

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Scaled Memoryless L-BFGS Matrix Algebra, Secant Equation, and Lower Eigenvalue Bound

This module develops the algebraic and spectral lower-bound properties of the curvature-safeguarded
scaled memoryless L-BFGS inverse-Hessian updating matrix `lbfgsMatrix`, its closed-form
Sherman--Morrison--Woodbury inverse `lbfgsInvMatrix`, and the matrix-free search direction
`lbfgsDirection` on finite-dimensional Euclidean spaces `EuclideanSpace ℝ n`.

## Main declarations

- **Curvature safeguard consequences**: `inner_ne_zero_of_safeguard`,
  `inner_symm_ne_zero_of_safeguard`, `left_ne_zero_of_safeguard`, `right_ne_zero_of_safeguard`,
  `norm_left_ne_zero_of_safeguard`, `norm_right_ne_zero_of_safeguard`,
  `norm_left_pos_of_safeguard`, `norm_right_pos_of_safeguard`.
- **Branch and zero-argument evaluation**: `lbfgsDirection_of_gt`, `lbfgsDirection_of_le`,
  `lbfgsDirection_zero_mid`, `lbfgsMatrix_of_gt`, `lbfgsMatrix_of_le`, `lbfgsMatrix_zero_right`,
  `lbfgsInvMatrix_of_gt`, `lbfgsInvMatrix_of_le`, `lbfgsInvMatrix_zero_right`.
- **Symmetry and Hermitian structure**: `transpose_lbfgsMatrix`, `isSymm_lbfgsMatrix`,
  `isHermitian_lbfgsMatrix`, `transpose_lbfgsInvMatrix`, `isSymm_lbfgsInvMatrix`,
  `isHermitian_lbfgsInvMatrix`.
- **Linear-operator action, invariance, and secant equation**: `toEuclideanLin_lbfgsMatrix_of_gt`,
  `toEuclideanLin_lbfgsMatrix_of_le`, `toEuclideanLin_lbfgsInvMatrix_of_gt`,
  `toEuclideanLin_lbfgsInvMatrix_of_le`, `toEuclideanLin_lbfgsMatrix_of_orth`,
  `lbfgsMatrix_eq_one_of_smul`, `toEuclideanLin_lbfgsMatrix_secant`.
- **Sherman--Morrison--Woodbury inverse**: `lbfgsMatrix_mul_lbfgsInvMatrix`,
  `lbfgsInvMatrix_mul_lbfgsMatrix`, `isUnit_lbfgsMatrix`, `inv_lbfgsMatrix`.
- **Positive definiteness and Lemma 2.1 strict lower bound `1 / 2`**:
  `inner_lbfgsInvMatrix_of_gt`, `posDef_lbfgsInvMatrix_of_nonneg`, `posDef_lbfgsInvMatrix`,
  `posDef_lbfgsMatrix_of_nonneg`, `posDef_lbfgsMatrix`, `inner_eigenvectorBasis_lbfgsInvMatrix`,
  `half_lt_eigenvalues_lbfgsMatrix_of_nonneg`, `half_lt_eigenvalues_lbfgsMatrix`,
  `half_mul_norm_sq_le_inner_lbfgsMatrix_of_nonneg`, `half_mul_norm_sq_le_inner_lbfgsMatrix`,
  `half_mul_norm_sq_lt_inner_lbfgsMatrix_of_nonneg`, `half_mul_norm_sq_lt_inner_lbfgsMatrix`,
  `half_lt_minEigenvalue_lbfgsMatrix_of_nonneg`, `half_lt_minEigenvalue_lbfgsMatrix`.

## Source correspondence

From `arXiv:2101.07055v1` (`ptctrlbfgs.tex`), Section 2.3:

- Equation `\eqref{LBFGS}` (lines 467--473): `lbfgsMatrix_of_gt`, `lbfgsMatrix_of_le`.
- Scaling quasi-Newton secant equation (line 481): `toEuclideanLin_lbfgsMatrix_secant`.
- Sherman--Morrison--Woodbury inverse formula (lines 487--488):
  `lbfgsMatrix_mul_lbfgsInvMatrix`, `lbfgsInvMatrix_mul_lbfgsMatrix`, `inv_lbfgsMatrix`.
- Lemma 2.1 (`\label{LEMHLB}`, lines 499--582): `posDef_lbfgsMatrix`,
  `half_lt_eigenvalues_lbfgsMatrix`, `half_mul_norm_sq_lt_inner_lbfgsMatrix`,
  `half_lt_minEigenvalue_lbfgsMatrix`, `toEuclideanLin_lbfgsMatrix_of_orth`,
  `lbfgsMatrix_eq_one_of_smul`.
- Matrix-free search direction `\eqref{SEXPTC}` (lines 586--603):
  `lbfgsDirection_of_gt`, `lbfgsDirection_of_le`.

## Formalization notes

In Section 2.3 (lines 478 and 485), the prose writes non-strict inequality
`|⟪s, y⟫_ℝ| ≥ θ * ‖s‖ ^ 2` when invoking the active branch of `\eqref{LBFGS}`, whereas
`\eqref{LBFGS}` (line 470) and `\eqref{SEXPTC}` (line 593) define the non-identity update under
strict inequality `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|` and fall back to `1` at equality. Here
`toEuclideanLin_lbfgsMatrix_secant` uses the strict safeguard `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|` matching
`\eqref{LBFGS}`, while `lbfgsInvMatrix` uses the same condition so `inv_lbfgsMatrix` holds
unconditionally for all `0 ≤ θ` and `s, y`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_07055

/-! ### Curvature Safeguard Consequences and Branch Evaluation -/

section SafeguardAndDirection

variable {n : Type*} [Fintype n]

/-- Under `0 ≤ θ` and the strict curvature safeguard `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, the inner product
`⟪s, y⟫_ℝ` is nonzero. -/
theorem inner_ne_zero_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : ⟪s, y⟫_ℝ ≠ 0 :=
  abs_pos.mp ((mul_nonneg hθ (sq_nonneg ‖s‖)).trans_lt hcurv)

/-- Under `0 ≤ θ` and the strict curvature safeguard `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, the symmetric
inner product `⟪y, s⟫_ℝ` is nonzero. -/
theorem inner_symm_ne_zero_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : ⟪y, s⟫_ℝ ≠ 0 := by
  rw [real_inner_comm]; exact inner_ne_zero_of_safeguard hθ hcurv

/-- Under `0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, the step vector `s` is nonzero. -/
theorem left_ne_zero_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : s ≠ 0 :=
  fun hs ↦ inner_ne_zero_of_safeguard hθ hcurv (by simp [hs])

/-- Under `0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, the gradient-difference vector `y` is nonzero. -/
theorem right_ne_zero_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : y ≠ 0 :=
  fun hy ↦ inner_ne_zero_of_safeguard hθ hcurv (by simp [hy])

/-- Under `0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, the norm `‖s‖` is nonzero. -/
theorem norm_left_ne_zero_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : ‖s‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (left_ne_zero_of_safeguard hθ hcurv)

/-- Under `0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, the norm `‖y‖` is nonzero. -/
theorem norm_right_ne_zero_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : ‖y‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (right_ne_zero_of_safeguard hθ hcurv)

/-- Under `0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, `0 < ‖s‖`. -/
theorem norm_left_pos_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : 0 < ‖s‖ :=
  norm_pos_iff.mpr (left_ne_zero_of_safeguard hθ hcurv)

/-- Under `0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`, `0 < ‖y‖`. -/
theorem norm_right_pos_of_safeguard {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) : 0 < ‖y‖ :=
  norm_pos_iff.mpr (right_ne_zero_of_safeguard hθ hcurv)

/-- Evaluation of `lbfgsDirection` in the active curvature branch `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`. -/
theorem lbfgsDirection_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) (pg : EuclideanSpace ℝ n) :
    lbfgsDirection θ s y pg =
      -pg + (⟪s, pg⟫_ℝ / ⟪y, s⟫_ℝ) • y + (⟪y, pg⟫_ℝ / ⟪y, s⟫_ℝ) • s
        - (2 * ‖y‖ ^ 2 * ⟪s, pg⟫_ℝ / ⟪y, s⟫_ℝ ^ 2) • s := by
  simp only [lbfgsDirection_def, hcurv, ↓reduceIte]

/-- Evaluation of `lbfgsDirection` in the safeguarded fallback branch `|⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2`. -/
theorem lbfgsDirection_of_le {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : |⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2) (pg : EuclideanSpace ℝ n) :
    lbfgsDirection θ s y pg = -pg := by
  simp only [lbfgsDirection_def, not_lt.mpr hcurv, ↓reduceIte]

@[simp, grind =]
theorem lbfgsDirection_zero_mid {θ : ℝ} (hθ : 0 ≤ θ) (s pg : EuclideanSpace ℝ n) :
    lbfgsDirection θ s 0 pg = -pg :=
  lbfgsDirection_of_le
    (by simp only [inner_zero_right, abs_zero]; exact mul_nonneg hθ (sq_nonneg ‖s‖)) pg

end SafeguardAndDirection

/-! ### Scaled Memoryless L-BFGS Matrix and Sherman--Morrison--Woodbury Inverse -/

section MatrixAlgebraAndSecant

private lemma transpose_vecMulVec_real {m : Type*} (u v : m → ℝ) :
    (Matrix.vecMulVec u v).transpose = Matrix.vecMulVec v u := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Evaluation of `lbfgsMatrix` in the active curvature branch `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`. -/
theorem lbfgsMatrix_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    lbfgsMatrix θ s y =
      1 - (1 / ⟪y, s⟫_ℝ) • (Matrix.vecMulVec y.ofLp s.ofLp + Matrix.vecMulVec s.ofLp y.ofLp)
        + (2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2) • Matrix.vecMulVec s.ofLp s.ofLp := by
  simp only [lbfgsMatrix_def, hcurv, ↓reduceIte]

/-- Evaluation of `lbfgsMatrix` in the safeguarded fallback branch `|⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2`. -/
theorem lbfgsMatrix_of_le {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : |⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2) : lbfgsMatrix θ s y = 1 := by
  simp only [lbfgsMatrix_def, not_lt.mpr hcurv, ↓reduceIte]

@[simp, grind =]
theorem lbfgsMatrix_zero_right {θ : ℝ} (hθ : 0 ≤ θ) (s : EuclideanSpace ℝ n) :
    lbfgsMatrix θ s 0 = 1 :=
  lbfgsMatrix_of_le
    (by simp only [inner_zero_right, abs_zero]; exact mul_nonneg hθ (sq_nonneg ‖s‖))

/-- Evaluation of `lbfgsInvMatrix` in the active curvature branch `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`. -/
theorem lbfgsInvMatrix_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    lbfgsInvMatrix θ s y =
      1 - (1 / ‖s‖ ^ 2) • Matrix.vecMulVec s.ofLp s.ofLp
        + (1 / ‖y‖ ^ 2) • Matrix.vecMulVec y.ofLp y.ofLp := by
  simp only [lbfgsInvMatrix_def, hcurv, ↓reduceIte]

/-- Evaluation of `lbfgsInvMatrix` in the safeguarded fallback branch
`|⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2`. -/
theorem lbfgsInvMatrix_of_le {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : |⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2) : lbfgsInvMatrix θ s y = 1 := by
  simp only [lbfgsInvMatrix_def, not_lt.mpr hcurv, ↓reduceIte]

@[simp, grind =]
theorem lbfgsInvMatrix_zero_right {θ : ℝ} (hθ : 0 ≤ θ) (s : EuclideanSpace ℝ n) :
    lbfgsInvMatrix θ s 0 = 1 :=
  lbfgsInvMatrix_of_le
    (by simp only [inner_zero_right, abs_zero]; exact mul_nonneg hθ (sq_nonneg ‖s‖))

@[simp, grind =]
theorem transpose_lbfgsMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y).transpose = lbfgsMatrix θ s y := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · rw [lbfgsMatrix_of_gt hcurv]
    simp only [transpose_add, transpose_sub, transpose_one, transpose_smul,
      transpose_vecMulVec_real]
    rw [add_comm (Matrix.vecMulVec s.ofLp y.ofLp) (Matrix.vecMulVec y.ofLp s.ofLp)]
  · rw [lbfgsMatrix_of_le (not_lt.mp hcurv), transpose_one]

/-- `lbfgsMatrix θ s y` is symmetric for all `θ`, `s`, and `y`. -/
theorem isSymm_lbfgsMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y).IsSymm := transpose_lbfgsMatrix θ s y

/-- `lbfgsMatrix θ s y` is Hermitian for all `θ`, `s`, and `y`. -/
theorem isHermitian_lbfgsMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_lbfgsMatrix θ s y)

@[simp, grind =]
theorem transpose_lbfgsInvMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    (lbfgsInvMatrix θ s y).transpose = lbfgsInvMatrix θ s y := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · rw [lbfgsInvMatrix_of_gt hcurv]
    simp only [transpose_add, transpose_sub, transpose_one, transpose_smul,
      transpose_vecMulVec_real]
  · rw [lbfgsInvMatrix_of_le (not_lt.mp hcurv), transpose_one]

/-- `lbfgsInvMatrix θ s y` is symmetric for all `θ`, `s`, and `y`. -/
theorem isSymm_lbfgsInvMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    (lbfgsInvMatrix θ s y).IsSymm := transpose_lbfgsInvMatrix θ s y

/-- `lbfgsInvMatrix θ s y` is Hermitian for all `θ`, `s`, and `y`. -/
theorem isHermitian_lbfgsInvMatrix (θ : ℝ) (s y : EuclideanSpace ℝ n) :
    (lbfgsInvMatrix θ s y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_lbfgsInvMatrix θ s y)

private lemma toEuclideanLin_one_apply (z : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin z = z := by simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℝ) (z : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin z = A.toEuclideanLin (B.toEuclideanLin z) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_vecMulVec (a b z : EuclideanSpace ℝ n) :
    (Matrix.vecMulVec a.ofLp b.ofLp).toEuclideanLin z = ⟪b, z⟫_ℝ • a := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `(lbfgsMatrix θ s y).toEuclideanLin` in the active branch
`θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`. -/
theorem toEuclideanLin_lbfgsMatrix_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) (z : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y).toEuclideanLin z =
      z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y - (⟪y, z⟫_ℝ / ⟪y, s⟫_ℝ) • s
        + (2 * ‖y‖ ^ 2 * ⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ ^ 2) • s := by
  rw [lbfgsMatrix_of_gt hcurv]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_vecMulVec, smul_add, smul_smul,
    one_div, inv_mul_eq_div, div_mul_eq_mul_div]
  abel

/-- Action of `(lbfgsMatrix θ s y).toEuclideanLin` in the fallback branch
`|⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2`. -/
theorem toEuclideanLin_lbfgsMatrix_of_le {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : |⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2) (z : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y).toEuclideanLin z = z := by
  rw [lbfgsMatrix_of_le hcurv, toEuclideanLin_one_apply]

/-- Action of `(lbfgsInvMatrix θ s y).toEuclideanLin` in the active branch
`θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`. -/
theorem toEuclideanLin_lbfgsInvMatrix_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) (z : EuclideanSpace ℝ n) :
    (lbfgsInvMatrix θ s y).toEuclideanLin z =
      z - (⟪s, z⟫_ℝ / ‖s‖ ^ 2) • s + (⟪y, z⟫_ℝ / ‖y‖ ^ 2) • y := by
  rw [lbfgsInvMatrix_of_gt hcurv]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_vecMulVec, smul_smul, one_div,
    inv_mul_eq_div]

/-- Action of `(lbfgsInvMatrix θ s y).toEuclideanLin` in the fallback branch
`|⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2`. -/
theorem toEuclideanLin_lbfgsInvMatrix_of_le {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : |⟪s, y⟫_ℝ| ≤ θ * ‖s‖ ^ 2) (z : EuclideanSpace ℝ n) :
    (lbfgsInvMatrix θ s y).toEuclideanLin z = z := by
  rw [lbfgsInvMatrix_of_le hcurv, toEuclideanLin_one_apply]

/-- Every vector orthogonal to both `s` and `y` is fixed by `(lbfgsMatrix θ s y).toEuclideanLin`
with eigenvalue `1`. -/
theorem toEuclideanLin_lbfgsMatrix_of_orth (θ : ℝ) {s y z : EuclideanSpace ℝ n}
    (hzs : ⟪z, s⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) :
    (lbfgsMatrix θ s y).toEuclideanLin z = z := by
  have hsz : ⟪s, z⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hyz : ⟪y, z⟫_ℝ = 0 := by rwa [real_inner_comm]
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · rw [toEuclideanLin_lbfgsMatrix_of_gt hcurv, hsz, hyz]; simp
  · exact toEuclideanLin_lbfgsMatrix_of_le (not_lt.mp hcurv) z

/-- When `y` is a scalar multiple of `s`, `lbfgsMatrix θ s y` reduces to the identity matrix `1`. -/
theorem lbfgsMatrix_eq_one_of_smul (θ : ℝ) {s y : EuclideanSpace ℝ n} {t : ℝ}
    (hy : y = t • s) : lbfgsMatrix θ s y = 1 := by
  subst hy
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, t • s⟫_ℝ|
  · by_cases hs : s = 0
    · simp [hs]
    · by_cases ht : t = 0
      · subst ht; simp [lbfgsMatrix_def]
      · apply Matrix.toEuclideanLin.injective
        refine LinearMap.ext fun z ↦ ?_
        have hs_ne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
        have hys : ⟪t • s, s⟫_ℝ = t * ‖s‖ ^ 2 := by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have hyn : ‖t • s‖ ^ 2 = t ^ 2 * ‖s‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hyz : ⟪t • s, z⟫_ℝ = t * ⟪s, z⟫_ℝ := by
          rw [inner_smul_left, RCLike.conj_to_real]
        rw [toEuclideanLin_lbfgsMatrix_of_gt hcurv, toEuclideanLin_one_apply, hys, hyn, hyz]
        have hc1 : (⟪s, z⟫_ℝ / (t * ‖s‖ ^ 2)) • (t • s) = (⟪s, z⟫_ℝ / ‖s‖ ^ 2) • s := by
          rw [smul_smul]; congr 1; field_simp [ht, hs_ne]
        have hc2 : t * ⟪s, z⟫_ℝ / (t * ‖s‖ ^ 2) = ⟪s, z⟫_ℝ / ‖s‖ ^ 2 :=
          mul_div_mul_left _ _ ht
        have hc3 : 2 * (t ^ 2 * ‖s‖ ^ 2) * ⟪s, z⟫_ℝ / (t * ‖s‖ ^ 2) ^ 2 =
            2 * (⟪s, z⟫_ℝ / ‖s‖ ^ 2) := by field_simp [ht, hs_ne]
        rw [hc1, hc2, hc3, two_mul, add_smul]; abel
  · exact lbfgsMatrix_of_le (not_lt.mp hcurv)

/-- Scaling quasi-Newton secant property: in the active branch `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|` with
`0 ≤ θ`, `(lbfgsMatrix θ s y).toEuclideanLin y = (‖y‖ ^ 2 / ⟪y, s⟫_ℝ) • s`. -/
theorem toEuclideanLin_lbfgsMatrix_secant {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    (lbfgsMatrix θ s y).toEuclideanLin y = (‖y‖ ^ 2 / ⟪y, s⟫_ℝ) • s := by
  have hys : ⟪y, s⟫_ℝ ≠ 0 := inner_symm_ne_zero_of_safeguard hθ hcurv
  rw [toEuclideanLin_lbfgsMatrix_of_gt hcurv, real_inner_comm y s, div_self hys, one_smul,
    sub_self, zero_sub, real_inner_self_eq_norm_sq]
  have hcoef : 2 * ‖y‖ ^ 2 * ⟪y, s⟫_ℝ / ⟪y, s⟫_ℝ ^ 2 = 2 * (‖y‖ ^ 2 / ⟪y, s⟫_ℝ) := by
    field_simp [hys]
  rw [hcoef, two_mul, add_smul]; abel

private lemma toEuclideanLin_lbfgsMatrix_self_left {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    (lbfgsMatrix θ s y).toEuclideanLin s =
      -((‖s‖ ^ 2 / ⟪y, s⟫_ℝ) • y) + (2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2) • s := by
  have hys : ⟪y, s⟫_ℝ ≠ 0 := inner_symm_ne_zero_of_safeguard hθ hcurv
  rw [toEuclideanLin_lbfgsMatrix_of_gt hcurv, div_self hys, one_smul, real_inner_self_eq_norm_sq]
  abel

/-- Right inverse identity `lbfgsMatrix θ s y * lbfgsInvMatrix θ s y = 1` for `0 ≤ θ`. -/
theorem lbfgsMatrix_mul_lbfgsInvMatrix {θ : ℝ} (hθ : 0 ≤ θ) (s y : EuclideanSpace ℝ n) :
    lbfgsMatrix θ s y * lbfgsInvMatrix θ s y = 1 := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun z ↦ ?_
    rw [toEuclideanLin_mul_apply, toEuclideanLin_one_apply,
      toEuclideanLin_lbfgsInvMatrix_of_gt hcurv]
    simp only [map_add, map_sub, map_smul]
    rw [toEuclideanLin_lbfgsMatrix_of_gt hcurv z, toEuclideanLin_lbfgsMatrix_self_left hθ hcurv,
      toEuclideanLin_lbfgsMatrix_secant hθ hcurv]
    have hs_ne : ‖s‖ ≠ 0 := norm_left_ne_zero_of_safeguard hθ hcurv
    have hy_ne : ‖y‖ ≠ 0 := norm_right_ne_zero_of_safeguard hθ hcurv
    have h1 : (⟪s, z⟫_ℝ / ‖s‖ ^ 2) • (-((‖s‖ ^ 2 / ⟪y, s⟫_ℝ) • y) +
        (2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2) • s) =
        -((⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y) + (2 * ‖y‖ ^ 2 * ⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ ^ 2) • s := by
      rw [smul_add, smul_neg, smul_smul, smul_smul]
      congr 1
      · congr 2; field_simp [hs_ne]
      · congr 1; field_simp [hs_ne]
    have h2 : (⟪y, z⟫_ℝ / ‖y‖ ^ 2) • ((‖y‖ ^ 2 / ⟪y, s⟫_ℝ) • s) =
        (⟪y, z⟫_ℝ / ⟪y, s⟫_ℝ) • s := by
      rw [smul_smul]; congr 1; field_simp [hy_ne]
    rw [h1, h2]; abel
  · rw [lbfgsMatrix_of_le (not_lt.mp hcurv), lbfgsInvMatrix_of_le (not_lt.mp hcurv), mul_one]

/-- Left inverse identity `lbfgsInvMatrix θ s y * lbfgsMatrix θ s y = 1` for `0 ≤ θ`. -/
theorem lbfgsInvMatrix_mul_lbfgsMatrix {θ : ℝ} (hθ : 0 ≤ θ) (s y : EuclideanSpace ℝ n) :
    lbfgsInvMatrix θ s y * lbfgsMatrix θ s y = 1 := by
  rw [← transpose_lbfgsMatrix θ s y, ← transpose_lbfgsInvMatrix θ s y, ← Matrix.transpose_mul,
    lbfgsMatrix_mul_lbfgsInvMatrix hθ s y, Matrix.transpose_one]

/-- `lbfgsMatrix θ s y` is invertible (`IsUnit`) for all `0 ≤ θ` and `s, y`. -/
theorem isUnit_lbfgsMatrix {θ : ℝ} (hθ : 0 ≤ θ) (s y : EuclideanSpace ℝ n) :
    IsUnit (lbfgsMatrix θ s y) :=
  ⟨⟨lbfgsMatrix θ s y, lbfgsInvMatrix θ s y,
    lbfgsMatrix_mul_lbfgsInvMatrix hθ s y, lbfgsInvMatrix_mul_lbfgsMatrix hθ s y⟩, rfl⟩

/-- Exact Sherman--Morrison--Woodbury inverse formula `(lbfgsMatrix θ s y)⁻¹ = lbfgsInvMatrix θ s y`
for `0 ≤ θ`. -/
theorem inv_lbfgsMatrix {θ : ℝ} (hθ : 0 ≤ θ) (s y : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y)⁻¹ = lbfgsInvMatrix θ s y :=
  Matrix.inv_eq_right_inv (lbfgsMatrix_mul_lbfgsInvMatrix hθ s y)

end MatrixAlgebraAndSecant

/-! ### Symmetric Positive Definiteness and Strict Lower Eigenvalue Bound `1 / 2` -/

section PositiveDefinitenessAndLowerBound

private lemma norm_sq_sub_inner_sq_div {m : Type*} [Fintype m] {a : EuclideanSpace ℝ m}
    (ha : a ≠ 0) (z : EuclideanSpace ℝ m) :
    ‖z‖ ^ 2 - ⟪a, z⟫_ℝ ^ 2 / ‖a‖ ^ 2 = ‖z - (⟪a, z⟫_ℝ / ‖a‖ ^ 2) • a‖ ^ 2 := by
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [← real_inner_self_eq_norm_sq (z - _), inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq z, real_inner_self_eq_norm_sq a, real_inner_comm z a]
  field_simp [ha2]; ring

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eigenvectorBasis_ne_zero {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvectorBasis i ≠ 0 := by
  intro h0
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Active-branch quadratic-form identity for `lbfgsInvMatrix θ s y`. -/
theorem inner_lbfgsInvMatrix_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) (z : EuclideanSpace ℝ n) :
    ⟪z, (lbfgsInvMatrix θ s y).toEuclideanLin z⟫_ℝ =
      (‖z‖ ^ 2 - ⟪s, z⟫_ℝ ^ 2 / ‖s‖ ^ 2) + ⟪y, z⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
  rw [toEuclideanLin_lbfgsInvMatrix_of_gt hcurv, inner_add_right, inner_sub_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm z s, real_inner_comm z y]
  ring

private lemma inner_lbfgsInvMatrix_pos {θ : ℝ} (hθ : 0 ≤ θ) (s y : EuclideanSpace ℝ n)
    {z : EuclideanSpace ℝ n} (hz : z ≠ 0) :
    0 < ⟪z, (lbfgsInvMatrix θ s y).toEuclideanLin z⟫_ℝ := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · have hs : s ≠ 0 := left_ne_zero_of_safeguard hθ hcurv
    have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_right_pos_of_safeguard hθ hcurv)
    have hys : ⟪y, s⟫_ℝ ≠ 0 := inner_symm_ne_zero_of_safeguard hθ hcurv
    rw [inner_lbfgsInvMatrix_of_gt hcurv, norm_sq_sub_inner_sq_div hs]
    set r := z - (⟪s, z⟫_ℝ / ‖s‖ ^ 2) • s
    have hnn1 : 0 ≤ ‖r‖ ^ 2 := sq_nonneg ‖r‖
    have hnn2 : 0 ≤ ⟪y, z⟫_ℝ ^ 2 / ‖y‖ ^ 2 := div_nonneg (sq_nonneg _) hy2.le
    by_contra! hle
    have hr0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hyz0 : ⟪y, z⟫_ℝ = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hy2.ne')
    have hz_eq : z = (⟪s, z⟫_ℝ / ‖s‖ ^ 2) • s := sub_eq_zero.mp hr0
    have hc_ne : ⟪s, z⟫_ℝ / ‖s‖ ^ 2 ≠ 0 := fun hc0 ↦ hz (by rw [hz_eq, hc0, zero_smul])
    rw [hz_eq, inner_smul_right] at hyz0
    exact mul_ne_zero hc_ne hys hyz0
  · rw [toEuclideanLin_lbfgsInvMatrix_of_le (not_lt.mp hcurv), real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)

private lemma inner_lbfgsInvMatrix_lt_two_mul_norm_sq {θ : ℝ} (hθ : 0 ≤ θ)
    (s y : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n} (hz : z ≠ 0) :
    ⟪z, (lbfgsInvMatrix θ s y).toEuclideanLin z⟫_ℝ < 2 * ‖z‖ ^ 2 := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_left_pos_of_safeguard hθ hcurv)
    have hy : y ≠ 0 := right_ne_zero_of_safeguard hθ hcurv
    have hsy : ⟪s, y⟫_ℝ ≠ 0 := inner_ne_zero_of_safeguard hθ hcurv
    have hdiff : 2 * ‖z‖ ^ 2 - ⟪z, (lbfgsInvMatrix θ s y).toEuclideanLin z⟫_ℝ =
        ⟪s, z⟫_ℝ ^ 2 / ‖s‖ ^ 2 + ‖z - (⟪y, z⟫_ℝ / ‖y‖ ^ 2) • y‖ ^ 2 := by
      rw [inner_lbfgsInvMatrix_of_gt hcurv, ← norm_sq_sub_inner_sq_div hy]; ring
    set r := z - (⟪y, z⟫_ℝ / ‖y‖ ^ 2) • y
    have hnn1 : 0 ≤ ⟪s, z⟫_ℝ ^ 2 / ‖s‖ ^ 2 := div_nonneg (sq_nonneg _) hs2.le
    have hnn2 : 0 ≤ ‖r‖ ^ 2 := sq_nonneg ‖r‖
    by_contra! hge
    have hr0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hsz0 : ⟪s, z⟫_ℝ = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hs2.ne')
    have hz_eq : z = (⟪y, z⟫_ℝ / ‖y‖ ^ 2) • y := sub_eq_zero.mp hr0
    have hc_ne : ⟪y, z⟫_ℝ / ‖y‖ ^ 2 ≠ 0 := fun hc0 ↦ hz (by rw [hz_eq, hc0, zero_smul])
    rw [hz_eq, inner_smul_right] at hsz0
    exact mul_ne_zero hc_ne hsy hsz0
  · rw [toEuclideanLin_lbfgsInvMatrix_of_le (not_lt.mp hcurv), real_inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hz)]

/-- `lbfgsInvMatrix θ s y` is symmetric positive definite for all `0 ≤ θ` and `s, y`. -/
theorem posDef_lbfgsInvMatrix_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (s y : EuclideanSpace ℝ n) :
    (lbfgsInvMatrix θ s y).PosDef := by
  set hB := isHermitian_lbfgsInvMatrix θ s y
  rw [hB.posDef_iff_eigenvalues_pos]
  intro i
  have hpos := inner_lbfgsInvMatrix_pos hθ s y (eigenvectorBasis_ne_zero hB i)
  have heig : ⟪hB.eigenvectorBasis i,
      (lbfgsInvMatrix θ s y).toEuclideanLin (hB.eigenvectorBasis i)⟫_ℝ = hB.eigenvalues i := by
    rw [hB.toEuclideanLin_eigenvectorBasis i, inner_smul_right, real_inner_self_eq_norm_sq,
      hB.eigenvectorBasis.norm_eq_one i, one_pow, mul_one, RCLike.ofReal_real_eq_id, id_eq]
  rwa [heig] at hpos

/-- `lbfgsInvMatrix θ s y` is symmetric positive definite for all `0 < θ` and `s, y`. -/
theorem posDef_lbfgsInvMatrix {θ : ℝ} (hθ : 0 < θ) (s y : EuclideanSpace ℝ n) :
    (lbfgsInvMatrix θ s y).PosDef :=
  posDef_lbfgsInvMatrix_of_nonneg hθ.le s y

/-- `lbfgsMatrix θ s y` is symmetric positive definite for all `0 ≤ θ` and `s, y`. -/
theorem posDef_lbfgsMatrix_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (s y : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y).PosDef := by
  have hinv : (lbfgsInvMatrix θ s y)⁻¹ = lbfgsMatrix θ s y :=
    Matrix.inv_eq_right_inv (lbfgsInvMatrix_mul_lbfgsMatrix hθ s y)
  exact hinv ▸ (posDef_lbfgsInvMatrix_of_nonneg hθ s y).inv

/-- `lbfgsMatrix θ s y` is symmetric positive definite for all `0 < θ` and `s, y`. -/
theorem posDef_lbfgsMatrix {θ : ℝ} (hθ : 0 < θ) (s y : EuclideanSpace ℝ n) :
    (lbfgsMatrix θ s y).PosDef :=
  posDef_lbfgsMatrix_of_nonneg hθ.le s y

/-- Rayleigh quotient of `lbfgsInvMatrix θ s y` at the `i`-th eigenvector of `lbfgsMatrix θ s y`
equals the reciprocal eigenvalue `(eigenvalues i)⁻¹`. -/
theorem inner_eigenvectorBasis_lbfgsInvMatrix {θ : ℝ} (hθ : 0 ≤ θ)
    (s y : EuclideanSpace ℝ n) (i : n) :
    let hH := isHermitian_lbfgsMatrix θ s y
    ⟪hH.eigenvectorBasis i,
      (lbfgsInvMatrix θ s y).toEuclideanLin (hH.eigenvectorBasis i)⟫_ℝ =
      (hH.eigenvalues i)⁻¹ := by
  intro hH
  set v := hH.eigenvectorBasis i
  set μ := hH.eigenvalues i
  have hμ : 0 < μ := (posDef_lbfgsMatrix_of_nonneg hθ s y).eigenvalues_pos i
  have heig : (lbfgsMatrix θ s y).toEuclideanLin v = μ • v := hH.toEuclideanLin_eigenvectorBasis i
  have hid : (lbfgsInvMatrix θ s y).toEuclideanLin ((lbfgsMatrix θ s y).toEuclideanLin v) = v := by
    rw [← toEuclideanLin_mul_apply, lbfgsInvMatrix_mul_lbfgsMatrix hθ s y, toEuclideanLin_one_apply]
  have hBv : (lbfgsInvMatrix θ s y).toEuclideanLin v = μ⁻¹ • v := by
    rw [heig, map_smul] at hid
    calc (lbfgsInvMatrix θ s y).toEuclideanLin v
        = μ⁻¹ • (μ • (lbfgsInvMatrix θ s y).toEuclideanLin v) := by
          rw [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
      _ = μ⁻¹ • v := by rw [hid]
  rw [hBv, inner_smul_right, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.norm_eq_one i,
    one_pow, mul_one]

/-- Every eigenvalue of `lbfgsMatrix θ s y` is strictly greater than `1 / 2` for `0 ≤ θ`. -/
theorem half_lt_eigenvalues_lbfgsMatrix_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ)
    (s y : EuclideanSpace ℝ n) (i : n) :
    (1 / 2 : ℝ) < (isHermitian_lbfgsMatrix θ s y).eigenvalues i := by
  set hH := isHermitian_lbfgsMatrix θ s y
  have hμ : 0 < hH.eigenvalues i := (posDef_lbfgsMatrix_of_nonneg hθ s y).eigenvalues_pos i
  have hlt := inner_lbfgsInvMatrix_lt_two_mul_norm_sq hθ s y (eigenvectorBasis_ne_zero hH i)
  rw [inner_eigenvectorBasis_lbfgsInvMatrix hθ s y i, hH.eigenvectorBasis.norm_eq_one i,
    one_pow, mul_one] at hlt
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hmul := mul_lt_mul_of_pos_right hlt hμ
  rwa [inv_mul_cancel₀ hμ.ne', mul_comm] at hmul

/-- Every eigenvalue of `lbfgsMatrix θ s y` is strictly greater than `1 / 2` for `0 < θ`. -/
theorem half_lt_eigenvalues_lbfgsMatrix {θ : ℝ} (hθ : 0 < θ)
    (s y : EuclideanSpace ℝ n) (i : n) :
    (1 / 2 : ℝ) < (isHermitian_lbfgsMatrix θ s y).eigenvalues i :=
  half_lt_eigenvalues_lbfgsMatrix_of_nonneg hθ.le s y i

private lemma inner_lbfgsMatrix_eq_sum_eigenvalues (θ : ℝ) (s y z : EuclideanSpace ℝ n) :
    let hH := isHermitian_lbfgsMatrix θ s y
    ⟪z, (lbfgsMatrix θ s y).toEuclideanLin z⟫_ℝ =
      ∑ i : n, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr z i‖ ^ 2 := by
  intro hH
  have hq := hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis
    (fun i ↦ hH.eigenvectorBasis.repr z i)
  rwa [hH.eigenvectorBasis.sum_repr z] at hq

/-- Non-strict quadratic-form lower bound `(1 / 2) * ‖z‖ ^ 2 ≤ ⟪z, H z⟫_ℝ` for `0 ≤ θ`. -/
theorem half_mul_norm_sq_le_inner_lbfgsMatrix_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ)
    (s y z : EuclideanSpace ℝ n) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ⟪z, (lbfgsMatrix θ s y).toEuclideanLin z⟫_ℝ := by
  set b := (isHermitian_lbfgsMatrix θ s y).eigenvectorBasis
  have hsum : ∑ i : n, ‖b.repr z i‖ ^ 2 = ‖z‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right z
  rw [inner_lbfgsMatrix_eq_sum_eigenvalues θ s y z, ← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (half_lt_eigenvalues_lbfgsMatrix_of_nonneg hθ s y i).le
      (sq_nonneg _)

/-- Non-strict quadratic-form lower bound `(1 / 2) * ‖z‖ ^ 2 ≤ ⟪z, H z⟫_ℝ` for `0 < θ`. -/
theorem half_mul_norm_sq_le_inner_lbfgsMatrix {θ : ℝ} (hθ : 0 < θ)
    (s y z : EuclideanSpace ℝ n) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ⟪z, (lbfgsMatrix θ s y).toEuclideanLin z⟫_ℝ :=
  half_mul_norm_sq_le_inner_lbfgsMatrix_of_nonneg hθ.le s y z

/-- Strict quadratic-form lower bound `(1 / 2) * ‖z‖ ^ 2 < ⟪z, H z⟫_ℝ` for `0 ≤ θ` and `z ≠ 0`. -/
theorem half_mul_norm_sq_lt_inner_lbfgsMatrix_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ)
    (s y : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n} (hz : z ≠ 0) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 < ⟪z, (lbfgsMatrix θ s y).toEuclideanLin z⟫_ℝ := by
  set b := (isHermitian_lbfgsMatrix θ s y).eigenvectorBasis
  have hsum : ∑ i : n, ‖b.repr z i‖ ^ 2 = ‖z‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right z
  have hpos : 0 < ∑ i : n, ‖b.repr z i‖ ^ 2 := hsum.symm ▸ sq_pos_of_pos (norm_pos_iff.mpr hz)
  obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ : ∃ i₀ ∈ Finset.univ, 0 < ‖b.repr z i₀‖ ^ 2 := by
    by_contra! hall
    linarith [Finset.sum_nonpos fun i hi ↦ hall i hi]
  rw [inner_lbfgsMatrix_eq_sum_eigenvalues θ s y z, ← hsum, Finset.mul_sum]
  exact Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_right
      (half_lt_eigenvalues_lbfgsMatrix_of_nonneg hθ s y i).le (sq_nonneg _))
    ⟨i₀, hi₀_mem, mul_lt_mul_of_pos_right
      (half_lt_eigenvalues_lbfgsMatrix_of_nonneg hθ s y i₀) hi₀_pos⟩

/-- Strict quadratic-form lower bound `(1 / 2) * ‖z‖ ^ 2 < ⟪z, H z⟫_ℝ` for `0 < θ` and `z ≠ 0`. -/
theorem half_mul_norm_sq_lt_inner_lbfgsMatrix {θ : ℝ} (hθ : 0 < θ)
    (s y : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n} (hz : z ≠ 0) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 < ⟪z, (lbfgsMatrix θ s y).toEuclideanLin z⟫_ℝ :=
  half_mul_norm_sq_lt_inner_lbfgsMatrix_of_nonneg hθ.le s y hz

/-- On a nonempty finite index type, `1 / 2 < minEigenvalue` of `lbfgsMatrix θ s y` for `0 ≤ θ`. -/
theorem half_lt_minEigenvalue_lbfgsMatrix_of_nonneg [Nonempty n] {θ : ℝ} (hθ : 0 ≤ θ)
    (s y : EuclideanSpace ℝ n) :
    (1 / 2 : ℝ) < (isHermitian_lbfgsMatrix θ s y).minEigenvalue := by
  obtain ⟨i, hi⟩ := (isHermitian_lbfgsMatrix θ s y).isLeast_range_eigenvalues_minEigenvalue.1
  exact hi ▸ half_lt_eigenvalues_lbfgsMatrix_of_nonneg hθ s y i

/-- On a nonempty finite index type, `1 / 2 < minEigenvalue` of `lbfgsMatrix θ s y` for `0 < θ`. -/
theorem half_lt_minEigenvalue_lbfgsMatrix [Nonempty n] {θ : ℝ} (hθ : 0 < θ)
    (s y : EuclideanSpace ℝ n) :
    (1 / 2 : ℝ) < (isHermitian_lbfgsMatrix θ s y).minEigenvalue :=
  half_lt_minEigenvalue_lbfgsMatrix_of_nonneg hθ.le s y

end PositiveDefinitenessAndLowerBound

end Papers.arxiv_2101_07055

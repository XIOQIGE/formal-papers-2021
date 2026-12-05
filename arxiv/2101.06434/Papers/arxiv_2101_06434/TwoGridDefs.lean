module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Two-Grid Multigrid Operators, Galerkin Projector, and Smoothing/Approximation Predicates

Formalization of the weighted Euclidean operator-norm framework, Algorithm 1
(`\label{alg:Two_grid}`),
algebraic Galerkin projector $\pi_A$, and Ruge–Stüben smoothing/approximation predicates of Section
2.1 (`\label{sect:two_grid}`) of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`),
under standard Lean axioms.

## Main declarations

* `hermitianNormSq`, `hermitianNorm`, `hermitianOpNorm`: Hermitian-weighted quadratic form
  $\|x\|_X^2 = \mathrm{Re}(x^H X x)$, norm $\|x\|_X = \|X^{1/2} x\|_2$, and operator norm
  $\|M\|_X = \|X^{1/2} M X^{-1/2}\|_2$ with `Matrix.energyNorm` bridge and $A$-adjoint symmetry.
* `galerkinProjector`, `tgmStep`, `tgmIterMatrix`: Galerkin coarse projector
  $\pi_A = P (P^H A P)^{-1} P^H A$, idempotence, $A$-self-adjointness, exact $A$-norm bounds, and
  Algorithm 1 iteration step with exact error propagation recurrence `tgmStep_sub_inv_mulVec`.
* `SatisfiesPreSmoothing`, `SatisfiesPostSmoothing`, `SatisfiesProjectedPreSmoothing`,
  `SatisfiesApproxProperty`: Ruge–Stüben smoothing and approximation predicates, orthogonal-residual
  and Loewner-order characterizations, and coarse-error $A$-to-$A^2$ inequality.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), `\label{sect:two_grid}` (lines
135–199):
* Lines 140–145: `hermitianNormSq`, `hermitianNorm`, `hermitianNorm_eq_energyNorm`,
  `hermitianNorm_eq_norm_sqrt`, `hermitianOpNorm`, `hermitianOpNorm_le_iff`,
  `hermitianOpNorm_inv_mul_conjTranspose_mul`.
* `\label{alg:Two_grid}` (lines 147–179): `galerkinProjector`, `galerkinProjector_mul_self`,
  `mul_galerkinProjector_eq_conjTranspose_mul`, `hermitianOpNorm_galerkinProjector_eq_one`,
  `tgmStep`, `tgmIterMatrix`, `tgmStep_sub_inv_mulVec`.
* `\label{teoconv}` predicates (lines 181–190): `SatisfiesPreSmoothing`, `SatisfiesPostSmoothing`,
  `SatisfiesProjectedPreSmoothing`, `SatisfiesApproxProperty`,
  `satisfiesApproxProperty_iff_loewner`,
  `hermitianNormSq_amgErrorPropagation_le_mul_sq`.

## Formalization notes

See `TwoGridConvergence.lean` and `README.md` (`## Formalization Notes`) for `\label{teoconv}`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Hermitian-Weighted Euclidean Norms and Induced Operator Norm -/

section HermitianNormBasic
variable {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]

/-- The real quadratic form $\|x\|_X^2 = \mathrm{Re}(x^H X x)$ associated with `X` on `I → 𝕜`. -/
@[expose] def hermitianNormSq (X : Matrix I I 𝕜) (x : I → 𝕜) : ℝ := RCLike.re (star x ⬝ᵥ (X *ᵥ x))
/-- Definitional expansion of `hermitianNormSq`. -/
theorem hermitianNormSq_def (X : Matrix I I 𝕜) (x : I → 𝕜) :
    hermitianNormSq X x = RCLike.re (star x ⬝ᵥ (X *ᵥ x)) := by rfl
@[simp, grind =] theorem hermitianNormSq_zero_right (X : Matrix I I 𝕜) :
    hermitianNormSq X 0 = 0 := by simp [hermitianNormSq_def]
@[simp, grind =] theorem hermitianNormSq_zero_left (x : I → 𝕜) :
    hermitianNormSq (0 : Matrix I I 𝕜) x = 0 := by simp [hermitianNormSq_def]
@[simp, grind =] theorem hermitianNormSq_neg (X : Matrix I I 𝕜) (x : I → 𝕜) :
    hermitianNormSq X (-x) = hermitianNormSq X x := by simp [hermitianNormSq_def, mulVec_neg]

private lemma inner_toLp_toLp (x y : I → 𝕜) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_𝕜 = star x ⬝ᵥ y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.star_def,
    mul_comm]

private lemma re_star_dotProduct_self (x : I → 𝕜) :
    RCLike.re (star x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := by
  simpa [RCLike.ofReal_pow] using congr_arg RCLike.re
    ((inner_toLp_toLp x x).symm.trans (inner_self_eq_norm_sq_to_K _))

@[simp, grind =] theorem hermitianNormSq_one [DecidableEq I] (x : I → 𝕜) :
    hermitianNormSq (1 : Matrix I I 𝕜) x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [hermitianNormSq_def, one_mulVec, re_star_dotProduct_self]
/-- Quadratic scalar homogeneity `hermitianNormSq X (c • x) = ‖c‖ ^ 2 * hermitianNormSq X x`. -/
theorem hermitianNormSq_smul (X : Matrix I I 𝕜) (c : 𝕜) (x : I → 𝕜) :
    hermitianNormSq X (c • x) = ‖c‖ ^ 2 * hermitianNormSq X x := by
  rw [hermitianNormSq_def, hermitianNormSq_def, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]

/-- The Hermitian-weighted Euclidean seminorm/norm $\|x\|_X = \sqrt{\mathrm{Re}(x^H X x)}$. -/
noncomputable def hermitianNorm (X : Matrix I I 𝕜) (x : I → 𝕜) : ℝ :=
  Real.sqrt (hermitianNormSq X x)
/-- Definitional expansion of `hermitianNorm`. -/
theorem hermitianNorm_def (X : Matrix I I 𝕜) (x : I → 𝕜) :
    hermitianNorm X x = Real.sqrt (hermitianNormSq X x) := by rfl
@[simp, grind =] theorem hermitianNorm_zero_right (X : Matrix I I 𝕜) :
    hermitianNorm X 0 = 0 := by simp [hermitianNorm_def]
@[simp, grind =] theorem hermitianNorm_zero_left (x : I → 𝕜) :
    hermitianNorm (0 : Matrix I I 𝕜) x = 0 := by simp [hermitianNorm_def]
@[simp, grind =] theorem hermitianNorm_neg (X : Matrix I I 𝕜) (x : I → 𝕜) :
    hermitianNorm X (-x) = hermitianNorm X x := by simp [hermitianNorm_def]
@[simp, grind =] theorem hermitianNorm_one [DecidableEq I] (x : I → 𝕜) :
    hermitianNorm (1 : Matrix I I 𝕜) x = ‖WithLp.toLp 2 x‖ := by
  rw [hermitianNorm_def, hermitianNormSq_one, Real.sqrt_sq (norm_nonneg _)]
/-- `hermitianNorm` is unconditionally nonnegative. -/
theorem hermitianNorm_nonneg (X : Matrix I I 𝕜) (x : I → 𝕜) : 0 ≤ hermitianNorm X x :=
  Real.sqrt_nonneg _
/-- Scalar homogeneity `hermitianNorm X (c • x) = ‖c‖ * hermitianNorm X x`. -/
theorem hermitianNorm_smul (X : Matrix I I 𝕜) (c : 𝕜) (x : I → 𝕜) :
    hermitianNorm X (c • x) = ‖c‖ * hermitianNorm X x := by
  rw [hermitianNorm_def, hermitianNorm_def, hermitianNormSq_smul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]
/-- For positive-semidefinite `X`, `hermitianNormSq X x` is nonnegative. -/
theorem hermitianNormSq_nonneg_of_posSemidef {X : Matrix I I 𝕜} (hX : X.PosSemidef) (x : I → 𝕜) :
    0 ≤ hermitianNormSq X x := (RCLike.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg x)).1
/-- For positive-semidefinite `X`, `hermitianNorm X x ^ 2 = hermitianNormSq X x`. -/
theorem sq_hermitianNorm_of_posSemidef {X : Matrix I I 𝕜} (hX : X.PosSemidef) (x : I → 𝕜) :
    hermitianNorm X x ^ 2 = hermitianNormSq X x :=
  Real.sq_sqrt (hermitianNormSq_nonneg_of_posSemidef hX x)
/-- Strict positivity of `hermitianNormSq X x` on nonzero vectors when `X` is positive definite. -/
theorem hermitianNormSq_pos_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef) {x : I → 𝕜} (hx : x ≠ 0) :
    0 < hermitianNormSq X x := hX.re_dotProduct_pos hx
/-- Strict positivity of `hermitianNorm X x` on nonzero vectors when `X` is positive definite. -/
theorem hermitianNorm_pos_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef) {x : I → 𝕜} (hx : x ≠ 0) :
    0 < hermitianNorm X x := Real.sqrt_pos.mpr (hermitianNormSq_pos_of_posDef hX hx)
/-- Definiteness of `hermitianNormSq X` for positive-definite `X`. -/
theorem hermitianNormSq_eq_zero_iff_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef) {x : I → 𝕜} :
    hermitianNormSq X x = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ by_contra fun hx ↦ (hermitianNormSq_pos_of_posDef hX hx).ne' h0,
   fun hx ↦ by rw [hx, hermitianNormSq_zero_right]⟩
/-- Definiteness of `hermitianNorm X` for positive-definite `X`. -/
theorem hermitianNorm_eq_zero_iff_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef) {x : I → 𝕜} :
    hermitianNorm X x = 0 ↔ x = 0 := by
  rw [hermitianNorm_def, Real.sqrt_eq_zero (hermitianNormSq_nonneg_of_posSemidef hX.posSemidef x),
    hermitianNormSq_eq_zero_iff_of_posDef hX]
end HermitianNormBasic

section HermitianNormEuclidean
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inner_toLp_toEuclideanLin (X : Matrix I I 𝕜) (x y : I → 𝕜) :
    ⟪WithLp.toLp 2 x, X.toEuclideanLin (WithLp.toLp 2 y)⟫_𝕜 = star x ⬝ᵥ (X *ᵥ y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct, Pi.star_apply,
    RCLike.star_def, mul_comm]

private lemma hermitianNormSq_diagonal_ofReal (w : I → ℝ) (x : I → 𝕜) :
    hermitianNormSq (diagonal fun i ↦ RCLike.ofReal (w i)) x = ∑ i : I, w i * ‖x i‖ ^ 2 := by
  have h := re_inner_toEuclideanLin_diagonal_apply_self w (WithLp.toLp 2 x)
  rw [← inner_conj_symm, RCLike.conj_re, inner_toLp_toEuclideanLin] at h
  simpa only [hermitianNormSq_def, WithLp.ofLp_toLp, mul_comm (‖x _‖ ^ 2)] using h

/-- Bridge from `hermitianNorm` on `I → 𝕜` to `Matrix.energyNorm` on `EuclideanSpace 𝕜 I`. -/
theorem hermitianNorm_eq_energyNorm (X : Matrix I I 𝕜) (x : I → 𝕜) :
    hermitianNorm X x = X.energyNorm (WithLp.toLp 2 x) := by
  rw [hermitianNorm_def, hermitianNormSq_def, energyNorm_def, inner_toLp_toEuclideanLin]
/-- For positive-semidefinite `X`, $\|x\|_X^2 = \|X^{1/2} x\|_2^2$. -/
theorem hermitianNormSq_eq_norm_sqrt_sq {X : Matrix I I 𝕜} (hX : X.PosSemidef)
    (x : I → 𝕜) : hermitianNormSq X x = ‖(CFC.sqrt X).toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
  have hS_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hS_sq : (CFC.sqrt X)ᴴ * (1 : Matrix I I 𝕜) * CFC.sqrt X = X := by
    rw [Matrix.mul_one, hS_herm.eq, CFC.sqrt_mul_sqrt_self X hX.nonneg]
  have hinner := (CFC.sqrt X).inner_toEuclideanLin_toEuclideanLin 1 (WithLp.toLp 2 x)
  rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, ← toEuclideanLin, hS_sq,
    inner_self_eq_norm_sq_to_K, inner_toLp_toEuclideanLin] at hinner
  simpa [hermitianNormSq_def, RCLike.ofReal_pow] using (congr_arg RCLike.re hinner).symm
/-- For positive-semidefinite `X`, $\|x\|_X = \|X^{1/2} x\|_2$. -/
theorem hermitianNorm_eq_norm_sqrt {X : Matrix I I 𝕜} (hX : X.PosSemidef) (x : I → 𝕜) :
    hermitianNorm X x = ‖(CFC.sqrt X).toEuclideanLin (WithLp.toLp 2 x)‖ := by
  rw [hermitianNorm_def, hermitianNormSq_eq_norm_sqrt_sq hX, Real.sqrt_sq (norm_nonneg _)]
/-- For any Hermitian matrix `A`, $\|x\|_{A^2}^2 = \|A x\|_2^2$. -/
theorem hermitianNormSq_sq_of_isHermitian {A : Matrix I I 𝕜} (hA : A.IsHermitian) (x : I → 𝕜) :
    hermitianNormSq (A ^ 2) x = ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 := by
  rw [hermitianNormSq_def, sq, ← mulVec_mulVec, ← re_star_dotProduct_self]
  congr 1; rw [star_mulVec, dotProduct_mulVec, hA.eq]
/-- For any Hermitian matrix `A`, $\|x\|_{A^2} = \|A x\|_2$. -/
theorem hermitianNorm_sq_of_isHermitian {A : Matrix I I 𝕜} (hA : A.IsHermitian) (x : I → 𝕜) :
    hermitianNorm (A ^ 2) x = ‖WithLp.toLp 2 (A *ᵥ x)‖ := by
  rw [hermitianNorm_def, hermitianNormSq_sq_of_isHermitian hA, Real.sqrt_sq (norm_nonneg _)]
end HermitianNormEuclidean

section HermitianNormTriangle
variable {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]
/-- Triangle inequality $\|x + y\|_X \le \|x\|_X + \|y\|_X$ for positive-semidefinite `X`. -/
theorem hermitianNorm_add_le_of_posSemidef {X : Matrix I I 𝕜} (hX : X.PosSemidef) (x y : I → 𝕜) :
    hermitianNorm X (x + y) ≤ hermitianNorm X x + hermitianNorm X y := by
  classical
  rw [hermitianNorm_eq_norm_sqrt hX, hermitianNorm_eq_norm_sqrt hX, hermitianNorm_eq_norm_sqrt hX,
    WithLp.toLp_add, map_add]; exact norm_add_le _ _
/-- Triangle inequality $\|x + y\|_X \le \|x\|_X + \|y\|_X$ for positive-definite `X`. -/
theorem hermitianNorm_add_le_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef) (x y : I → 𝕜) :
    hermitianNorm X (x + y) ≤ hermitianNorm X x + hermitianNorm X y :=
  hermitianNorm_add_le_of_posSemidef hX.posSemidef x y
end HermitianNormTriangle

section HermitianOpNorm
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The `X`-weighted Euclidean operator norm $\|M\|_X = \|X^{1/2} M X^{-1/2}\|_2$. -/
noncomputable def hermitianOpNorm (X M : Matrix I I 𝕜) : ℝ := ‖CFC.sqrt X * M * (CFC.sqrt X)⁻¹‖
/-- Definitional expansion of `hermitianOpNorm`. -/
theorem hermitianOpNorm_def (X M : Matrix I I 𝕜) :
    hermitianOpNorm X M = ‖CFC.sqrt X * M * (CFC.sqrt X)⁻¹‖ := by rfl
@[simp, grind =] theorem hermitianOpNorm_zero_right (X : Matrix I I 𝕜) :
    hermitianOpNorm X (0 : Matrix I I 𝕜) = 0 := by simp [hermitianOpNorm_def]
@[simp, grind =] theorem hermitianOpNorm_zero_left (M : Matrix I I 𝕜) :
    hermitianOpNorm (0 : Matrix I I 𝕜) M = 0 := by simp [hermitianOpNorm_def]
@[simp, grind =] theorem hermitianOpNorm_one_left (M : Matrix I I 𝕜) :
    hermitianOpNorm (1 : Matrix I I 𝕜) M = ‖M‖ := by simp [hermitianOpNorm_def, CFC.sqrt_one]
/-- `hermitianOpNorm` is unconditionally nonnegative. -/
theorem hermitianOpNorm_nonneg (X M : Matrix I I 𝕜) : 0 ≤ hermitianOpNorm X M := norm_nonneg _

private lemma mul_inv_cfcSqrt_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef) :
    CFC.sqrt X * (CFC.sqrt X)⁻¹ = 1 :=
  mul_nonsing_inv _ ((CFC.sqrt X).isUnit_iff_isUnit_det.mp hX.isStrictlyPositive.isUnit_cfcSqrt)

private lemma inv_mul_cfcSqrt_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef) :
    (CFC.sqrt X)⁻¹ * CFC.sqrt X = 1 :=
  nonsing_inv_mul _ ((CFC.sqrt X).isUnit_iff_isUnit_det.mp hX.isStrictlyPositive.isUnit_cfcSqrt)

@[simp] theorem hermitianOpNorm_one [Nonempty I] {X : Matrix I I 𝕜} (hX : X.PosDef) :
    hermitianOpNorm X (1 : Matrix I I 𝕜) = 1 := by
  rw [hermitianOpNorm_def, Matrix.mul_one, mul_inv_cfcSqrt_of_posDef hX, norm_one]
/-- Submultiplicativity $\|M N\|_X \le \|M\|_X \|N\|_X$ for positive-definite `X`. -/
theorem hermitianOpNorm_mul_le {X : Matrix I I 𝕜} (hX : X.PosDef) (M N : Matrix I I 𝕜) :
    hermitianOpNorm X (M * N) ≤ hermitianOpNorm X M * hermitianOpNorm X N := by
  rw [hermitianOpNorm_def, hermitianOpNorm_def, hermitianOpNorm_def]
  have hconj : CFC.sqrt X * (M * N) * (CFC.sqrt X)⁻¹ =
      (CFC.sqrt X * M * (CFC.sqrt X)⁻¹) * (CFC.sqrt X * N * (CFC.sqrt X)⁻¹) := by
    rw [show CFC.sqrt X * (M * N) * (CFC.sqrt X)⁻¹ =
      CFC.sqrt X * M * ((CFC.sqrt X)⁻¹ * CFC.sqrt X) * N * (CFC.sqrt X)⁻¹ by
      rw [inv_mul_cfcSqrt_of_posDef hX, Matrix.mul_one, Matrix.mul_assoc (CFC.sqrt X) M N]]
    simp only [Matrix.mul_assoc]
  rw [hconj]; exact l2_opNorm_mul _ _

private lemma cfcSqrt_conj_mulVec_of_posDef {X : Matrix I I 𝕜} (hX : X.PosDef)
    (M : Matrix I I 𝕜) (x : I → 𝕜) :
    (CFC.sqrt X).toEuclideanLin (WithLp.toLp 2 (M *ᵥ x)) =
      toEuclideanCLM (n := I) (𝕜 := 𝕜) (CFC.sqrt X * M * (CFC.sqrt X)⁻¹)
        ((CFC.sqrt X).toEuclideanLin (WithLp.toLp 2 x)) := by
  apply WithLp.ofLp_injective 2
  change CFC.sqrt X *ᵥ (M *ᵥ x) = (CFC.sqrt X * M * (CFC.sqrt X)⁻¹) *ᵥ (CFC.sqrt X *ᵥ x)
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (CFC.sqrt X * M) (CFC.sqrt X)⁻¹ (CFC.sqrt X),
    inv_mul_cfcSqrt_of_posDef hX, Matrix.mul_one]

/-- Fundamental vector bound $\|M x\|_X \le \|M\|_X \|x\|_X$ for positive-definite `X`. -/
theorem hermitianNorm_mulVec_le_hermitianOpNorm {X : Matrix I I 𝕜} (hX : X.PosDef)
    (M : Matrix I I 𝕜) (x : I → 𝕜) :
    hermitianNorm X (M *ᵥ x) ≤ hermitianOpNorm X M * hermitianNorm X x := by
  rw [hermitianNorm_eq_norm_sqrt hX.posSemidef, hermitianNorm_eq_norm_sqrt hX.posSemidef,
    cfcSqrt_conj_mulVec_of_posDef hX, hermitianOpNorm_def, ← l2_opNorm_toEuclideanCLM]
  exact (toEuclideanCLM (n := I) (𝕜 := 𝕜) (CFC.sqrt X * M * (CFC.sqrt X)⁻¹)).le_opNorm _

/-- Sharp variational characterization of `hermitianOpNorm` for positive-definite `X` and
`0 ≤ c`: $\|M\|_X \le c \iff \forall x,\; \|M x\|_X \le c \|x\|_X$. -/
theorem hermitianOpNorm_le_iff {X : Matrix I I 𝕜} (hX : X.PosDef) (M : Matrix I I 𝕜) {c : ℝ}
    (hc : 0 ≤ c) :
    hermitianOpNorm X M ≤ c ↔ ∀ x : I → 𝕜, hermitianNorm X (M *ᵥ x) ≤ c * hermitianNorm X x := by
  refine ⟨fun hle x ↦ (hermitianNorm_mulVec_le_hermitianOpNorm hX M x).trans
    (mul_le_mul_of_nonneg_right hle (hermitianNorm_nonneg X x)), fun hbound ↦ ?_⟩
  rw [hermitianOpNorm_def, ← l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (n := I) (𝕜 := 𝕜) (CFC.sqrt X * M * (CFC.sqrt X)⁻¹)).opNorm_le_bound hc
    fun w ↦ ?_
  let x : I → 𝕜 := (CFC.sqrt X)⁻¹ *ᵥ w.ofLp
  have hSx : (CFC.sqrt X).toEuclideanLin (WithLp.toLp 2 x) = w := WithLp.ofLp_injective 2 (by
    change CFC.sqrt X *ᵥ ((CFC.sqrt X)⁻¹ *ᵥ w.ofLp) = w.ofLp
    rw [mulVec_mulVec, mul_inv_cfcSqrt_of_posDef hX, one_mulVec])
  have hMx := cfcSqrt_conj_mulVec_of_posDef hX M x; rw [hSx] at hMx
  rw [← hMx, ← hermitianNorm_eq_norm_sqrt hX.posSemidef, ← hSx,
    ← hermitianNorm_eq_norm_sqrt hX.posSemidef]; exact hbound x

/-- Squared variational characterization of `hermitianOpNorm` for positive-definite `X` and
`0 ≤ c`: $\|M\|_X \le \sqrt{c} \iff \forall x,\; \|M x\|_X^2 \le c \|x\|_X^2$. -/
theorem hermitianOpNorm_le_sqrt_iff {X : Matrix I I 𝕜} (hX : X.PosDef) (M : Matrix I I 𝕜) {c : ℝ}
    (hc : 0 ≤ c) : hermitianOpNorm X M ≤ Real.sqrt c ↔
      ∀ x : I → 𝕜, hermitianNormSq X (M *ᵥ x) ≤ c * hermitianNormSq X x := by
  rw [hermitianOpNorm_le_iff hX M (Real.sqrt_nonneg c)]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hsq := pow_le_pow_left₀ (hermitianNorm_nonneg X (M *ᵥ x)) (h x) 2
    rwa [sq_hermitianNorm_of_posSemidef hX.posSemidef, mul_pow, Real.sq_sqrt hc,
      sq_hermitianNorm_of_posSemidef hX.posSemidef] at hsq
  · rw [hermitianNorm_def, hermitianNorm_def, ← Real.sqrt_mul hc]; exact Real.sqrt_le_sqrt (h x)

/-- **`A`-adjoint operator norm symmetry**: `hermitianOpNorm A (A⁻¹ * Mᴴ * A) = hermitianOpNorm A M`
for positive-definite `A`. -/
theorem hermitianOpNorm_inv_mul_conjTranspose_mul {A : Matrix I I 𝕜} (hA : A.PosDef)
    (M : Matrix I I 𝕜) : hermitianOpNorm A (A⁻¹ * Mᴴ * A) = hermitianOpNorm A M := by
  set S := CFC.sqrt A
  have hS_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hA_inv : A⁻¹ = S⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hS_sq, Matrix.mul_assoc S S (S⁻¹ * S⁻¹), ← Matrix.mul_assoc S S⁻¹ S⁻¹,
      mul_inv_cfcSqrt_of_posDef hA, Matrix.one_mul, mul_inv_cfcSqrt_of_posDef hA]
  have hconj : S * (A⁻¹ * Mᴴ * A) * S⁻¹ = (S * M * S⁻¹)ᴴ := by
    calc S * (A⁻¹ * Mᴴ * A) * S⁻¹
        = (S * S⁻¹) * S⁻¹ * Mᴴ * S * (S * S⁻¹) := by
            rw [hA_inv, ← hS_sq]; simp only [Matrix.mul_assoc]
      _ = (S * M * S⁻¹)ᴴ := by
            rw [mul_inv_cfcSqrt_of_posDef hA, Matrix.one_mul, Matrix.mul_one, conjTranspose_mul,
              conjTranspose_mul, conjTranspose_nonsing_inv, hS_herm.eq, Matrix.mul_assoc]
  rw [hermitianOpNorm_def, hermitianOpNorm_def, hconj, l2_opNorm_conjTranspose]
end HermitianOpNorm

/-! ### 2. Algebraic Galerkin Projector and Two-Grid Method (`\label{alg:Two_grid}`) -/

section GalerkinProjectorAlgebraic
variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]

/-- The algebraic Galerkin coarse-grid projector $\pi_A = P (P^H A P)^{-1} P^H A$. -/
noncomputable def galerkinProjector (A : Matrix I I R) (P : Matrix I J R) : Matrix I I R :=
  amgCoarseCorrection Pᴴ A P * A
/-- Definitional expansion of `galerkinProjector`. -/
theorem galerkinProjector_def (A : Matrix I I R) (P : Matrix I J R) :
    galerkinProjector A P = amgCoarseCorrection Pᴴ A P * A := by rfl
@[simp, grind =] theorem galerkinProjector_zero_left (P : Matrix I J R) :
    galerkinProjector (0 : Matrix I I R) P = 0 := by simp [galerkinProjector_def]
@[simp, grind =] theorem galerkinProjector_zero_right (A : Matrix I I R) :
    galerkinProjector A (0 : Matrix I J R) = 0 := by simp [galerkinProjector_def]
/-- Complementary decomposition `1 - galerkinProjector A P = amgErrorPropagation Pᴴ A P`. -/
theorem one_sub_galerkinProjector [DecidableEq I] (A : Matrix I I R) (P : Matrix I J R) :
    1 - galerkinProjector A P = amgErrorPropagation Pᴴ A P := by
  rw [amgErrorPropagation_def, galerkinProjector_def]
/-- Whenever `amgCoarseMatrix Pᴴ A P` is a unit, `galerkinProjector A P * P = P`. -/
theorem galerkinProjector_mul_prolongation {A : Matrix I I R} {P : Matrix I J R}
    (hAc : IsUnit (amgCoarseMatrix Pᴴ A P)) : galerkinProjector A P * P = P := by
  calc galerkinProjector A P * P
      = P * ((amgCoarseMatrix Pᴴ A P)⁻¹ * amgCoarseMatrix Pᴴ A P) := by
          rw [galerkinProjector_def, amgCoarseCorrection_def, amgCoarseMatrix_def]
          simp only [Matrix.mul_assoc]
    _ = P := by
          rw [nonsing_inv_mul _ ((amgCoarseMatrix Pᴴ A P).isUnit_iff_isUnit_det.mp hAc),
            Matrix.mul_one]
/-- **Idempotence of the Galerkin projector** when `amgCoarseMatrix Pᴴ A P` is a unit. -/
theorem galerkinProjector_mul_self {A : Matrix I I R} {P : Matrix I J R}
    (hAc : IsUnit (amgCoarseMatrix Pᴴ A P)) :
    galerkinProjector A P * galerkinProjector A P = galerkinProjector A P := by
  calc galerkinProjector A P * galerkinProjector A P
      = (galerkinProjector A P * P) * ((amgCoarseMatrix Pᴴ A P)⁻¹ * Pᴴ * A) := by
          nth_rw 2 [galerkinProjector_def]; rw [amgCoarseCorrection_def]
          simp only [Matrix.mul_assoc]
    _ = galerkinProjector A P := by
          rw [galerkinProjector_mul_prolongation hAc, galerkinProjector_def,
            amgCoarseCorrection_def]; simp only [Matrix.mul_assoc]
/-- **`A`-self-adjointness of the Galerkin projector** when `A` is Hermitian. -/
theorem mul_galerkinProjector_eq_conjTranspose_mul {A : Matrix I I R} (hA : A.IsHermitian)
    (P : Matrix I J R) : A * galerkinProjector A P = (galerkinProjector A P)ᴴ * A := by
  rw [galerkinProjector_def, amgCoarseCorrection_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    (isHermitian_amgCoarseMatrix hA P).eq, hA.eq]; simp only [Matrix.mul_assoc]
/-- **`A`-self-adjointness of the Hermitian Galerkin error propagation operator**. -/
theorem mul_amgErrorPropagation_eq_conjTranspose_mul [DecidableEq I] {A : Matrix I I R}
    (hA : A.IsHermitian) (P : Matrix I J R) :
    A * amgErrorPropagation Pᴴ A P = (amgErrorPropagation Pᴴ A P)ᴴ * A := by
  rw [← one_sub_galerkinProjector, Matrix.mul_sub, Matrix.mul_one, conjTranspose_sub,
    conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
    mul_galerkinProjector_eq_conjTranspose_mul hA P]
end GalerkinProjectorAlgebraic

section GalerkinProjectorNorm
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

private lemma l2_opNorm_eq_zero_or_one_of_isHermitian_idempotent {B : Matrix I I 𝕜}
    (hH : B.IsHermitian) (hIdem : B * B = B) : ‖B‖ = 0 ∨ ‖B‖ = 1 := by
  have hsq : ‖B‖ * ‖B‖ = ‖B‖ := by rw [← l2_opNorm_conjTranspose_mul_self, hH.eq, hIdem]
  rcases mul_eq_zero.mp (show ‖B‖ * (‖B‖ - 1) = 0 by linear_combination hsq) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- For positive-definite `A`, `CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹` is
Hermitian. -/
theorem isHermitian_sqrt_mul_galerkinProjector_mul_inv {A : Matrix I I 𝕜} (hA : A.PosDef)
    (P : Matrix I J 𝕜) :
    (CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹).IsHermitian := by
  set S := CFC.sqrt A; set Q := galerkinProjector A P
  have hS_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hS_herm.eq]
  calc S⁻¹ * (Qᴴ * S)
      = S⁻¹ * (Qᴴ * S * (S * S⁻¹)) := by rw [mul_inv_cfcSqrt_of_posDef hA, Matrix.mul_one]
    _ = S⁻¹ * (Qᴴ * (S * S)) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (A * Q) * S⁻¹ := by
          rw [hS_sq, ← mul_galerkinProjector_eq_conjTranspose_mul hA.isHermitian P]
    _ = (S⁻¹ * S) * S * Q * S⁻¹ := by (conv_lhs => rw [← hS_sq]); simp only [Matrix.mul_assoc]
    _ = S * Q * S⁻¹ := by rw [inv_mul_cfcSqrt_of_posDef hA, Matrix.one_mul]

/-- For positive-definite `A` and injective `P`, `CFC.sqrt A * galerkinProjector A P *
(CFC.sqrt A)⁻¹` is idempotent. -/
theorem sqrt_mul_galerkinProjector_mul_inv_mul_self {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) :
    (CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹) *
        (CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹) =
      CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹ := by
  calc (CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹) *
          (CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹)
      = CFC.sqrt A * galerkinProjector A P * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) *
          galerkinProjector A P * (CFC.sqrt A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt A * (galerkinProjector A P * galerkinProjector A P) * (CFC.sqrt A)⁻¹ := by
          rw [inv_mul_cfcSqrt_of_posDef hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹ := by
          rw [galerkinProjector_mul_self (posDef_amgCoarseMatrix hA hP).isUnit]

/-- The Galerkin error propagation operator has `A`-weighted operator norm at most `1`. -/
theorem hermitianOpNorm_amgErrorPropagation_le_one {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) :
    hermitianOpNorm A (amgErrorPropagation Pᴴ A P) ≤ 1 := by
  rw [← Real.sqrt_one, hermitianOpNorm_le_sqrt_iff hA _ zero_le_one]
  intro x; rw [one_mul]; exact amgErrorPropagation_energy_re_le hA hP x

/-- The Galerkin coarse-grid projector has `A`-weighted operator norm at most `1`. -/
theorem hermitianOpNorm_galerkinProjector_le_one {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) :
    hermitianOpNorm A (galerkinProjector A P) ≤ 1 := by
  rw [hermitianOpNorm_def]
  rcases l2_opNorm_eq_zero_or_one_of_isHermitian_idempotent
    (isHermitian_sqrt_mul_galerkinProjector_mul_inv hA P)
    (sqrt_mul_galerkinProjector_mul_inv_mul_self hA hP) with h0 | h1 <;> linarith

/-- When `P ≠ 0` has full column rank and `A` is positive definite, the Galerkin projector has exact
`A`-weighted operator norm `1`. -/
theorem hermitianOpNorm_galerkinProjector_eq_one {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) (hP0 : P ≠ 0) :
    hermitianOpNorm A (galerkinProjector A P) = 1 := by
  rw [hermitianOpNorm_def]
  rcases l2_opNorm_eq_zero_or_one_of_isHermitian_idempotent
    (isHermitian_sqrt_mul_galerkinProjector_mul_inv hA P)
    (sqrt_mul_galerkinProjector_mul_inv_mul_self hA hP) with h0 | h1
  · exfalso
    have hB0 : CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹ = 0 := norm_eq_zero.mp h0
    have hQ0 : galerkinProjector A P = 0 := by
      calc galerkinProjector A P
          = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * galerkinProjector A P * (CFC.sqrt A)⁻¹) *
              CFC.sqrt A := by
              simp only [Matrix.mul_assoc]; rw [inv_mul_cfcSqrt_of_posDef hA, Matrix.mul_one,
                ← Matrix.mul_assoc, inv_mul_cfcSqrt_of_posDef hA, Matrix.one_mul]
        _ = 0 := by rw [hB0, Matrix.mul_zero, Matrix.zero_mul]
    have hPP := galerkinProjector_mul_prolongation (posDef_amgCoarseMatrix hA hP).isUnit
    rw [hQ0, Matrix.zero_mul] at hPP; exact hP0 hPP.symm
  · exact h1
end GalerkinProjectorNorm

section TwoGridStepDef
variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]
/-- Concrete Algorithm 1 step of the Two-Grid Method (`TGM`) for `A *ᵥ x = b`. -/
noncomputable def tgmStep (A : Matrix I I R) (S_pre : (I → R) → (I → R)) (ν_pre : ℕ)
    (S_post : (I → R) → (I → R)) (ν_post : ℕ) (P : Matrix I J R) (b x : I → R) : I → R :=
  let x_tilde := S_pre^[ν_pre] x
  S_post^[ν_post] (x_tilde + P *ᵥ ((amgCoarseMatrix Pᴴ A P)⁻¹ *ᵥ (Pᴴ *ᵥ (b - A *ᵥ x_tilde))))
/-- Definitional expansion of `tgmStep`. -/
theorem tgmStep_def (A : Matrix I I R) (S_pre : (I → R) → (I → R)) (ν_pre : ℕ)
    (S_post : (I → R) → (I → R)) (ν_post : ℕ) (P : Matrix I J R) (b x : I → R) :
    tgmStep A S_pre ν_pre S_post ν_post P b x =
      S_post^[ν_post] (S_pre^[ν_pre] x +
        P *ᵥ ((amgCoarseMatrix Pᴴ A P)⁻¹ *ᵥ (Pᴴ *ᵥ (b - A *ᵥ S_pre^[ν_pre] x)))) := by rfl
end TwoGridStepDef

section TwoGridAlgorithm
variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [StarRing R]

/-- The Two-Grid Method (TGM) iteration matrix
`V_post ^ ν_post * amgErrorPropagation Pᴴ A P * V_pre ^ ν_pre`. -/
noncomputable def tgmIterMatrix (A : Matrix I I R) (V_pre : Matrix I I R) (ν_pre : ℕ)
    (V_post : Matrix I I R) (ν_post : ℕ) (P : Matrix I J R) : Matrix I I R :=
  V_post ^ ν_post * amgErrorPropagation Pᴴ A P * V_pre ^ ν_pre
/-- Definitional expansion of `tgmIterMatrix`. -/
theorem tgmIterMatrix_def (A : Matrix I I R) (V_pre : Matrix I I R) (ν_pre : ℕ)
    (V_post : Matrix I I R) (ν_post : ℕ) (P : Matrix I J R) :
    tgmIterMatrix A V_pre ν_pre V_post ν_post P =
      V_post ^ ν_post * amgErrorPropagation Pᴴ A P * V_pre ^ ν_pre := by rfl
@[simp, grind =] theorem tgmIterMatrix_zero_pre (A : Matrix I I R) (V_pre V_post : Matrix I I R)
    (ν_post : ℕ) (P : Matrix I J R) :
    tgmIterMatrix A V_pre 0 V_post ν_post P = V_post ^ ν_post * amgErrorPropagation Pᴴ A P := by
  simp [tgmIterMatrix_def]
@[simp, grind =] theorem tgmIterMatrix_zero_post (A : Matrix I I R) (V_pre : Matrix I I R)
    (ν_pre : ℕ) (V_post : Matrix I I R) (P : Matrix I J R) :
    tgmIterMatrix A V_pre ν_pre V_post 0 P = amgErrorPropagation Pᴴ A P * V_pre ^ ν_pre := by
  simp [tgmIterMatrix_def]
@[simp, grind =] theorem tgmIterMatrix_one_one (A : Matrix I I R) (V_pre V_post : Matrix I I R)
    (P : Matrix I J R) :
    tgmIterMatrix A V_pre 1 V_post 1 P = V_post * amgErrorPropagation Pᴴ A P * V_pre := by
  simp [tgmIterMatrix_def]

private lemma iterate_smoother_sub_eq {I' R' : Type*} [Fintype I'] [DecidableEq I'] [CommRing R']
    {S : (I' → R') → (I' → R')} {V : Matrix I' I' R'} {x_star : I' → R'}
    (hS : ∀ z : I' → R', S z - x_star = V *ᵥ (z - x_star)) (ν : ℕ) (z : I' → R') :
    S^[ν] z - x_star = (V ^ ν) *ᵥ (z - x_star) := by
  induction ν with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hS, ih, mulVec_mulVec, ← pow_succ']

/-- **Exact TGM error recurrence**: when `A` is a unit and the pre- and post-smoother steps satisfy
`S z - A⁻¹ *ᵥ b = V *ᵥ (z - A⁻¹ *ᵥ b)`, one step of `tgmStep` propagates `x - A⁻¹ *ᵥ b` by
`tgmIterMatrix A V_pre ν_pre V_post ν_post P`. -/
theorem tgmStep_sub_inv_mulVec {A : Matrix I I R} (hA : IsUnit A)
    {S_pre : (I → R) → (I → R)} {V_pre : Matrix I I R} (ν_pre : ℕ)
    {S_post : (I → R) → (I → R)} {V_post : Matrix I I R} (ν_post : ℕ) (P : Matrix I J R)
    (b : I → R) (hPre : ∀ z : I → R, S_pre z - A⁻¹ *ᵥ b = V_pre *ᵥ (z - A⁻¹ *ᵥ b))
    (hPost : ∀ z : I → R, S_post z - A⁻¹ *ᵥ b = V_post *ᵥ (z - A⁻¹ *ᵥ b)) (x : I → R) :
    tgmStep A S_pre ν_pre S_post ν_post P b x - A⁻¹ *ᵥ b =
      tgmIterMatrix A V_pre ν_pre V_post ν_post P *ᵥ (x - A⁻¹ *ᵥ b) := by
  set x_star := A⁻¹ *ᵥ b; set x_tilde := S_pre^[ν_pre] x
  have hAx_star : A *ᵥ x_star = b := by
    rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
  have hr : b - A *ᵥ x_tilde = -(A *ᵥ (x_tilde - x_star)) := by rw [mulVec_sub, hAx_star, neg_sub]
  have hcorr : (x_tilde + P *ᵥ ((amgCoarseMatrix Pᴴ A P)⁻¹ *ᵥ (Pᴴ *ᵥ (b - A *ᵥ x_tilde)))) -
      x_star = amgErrorPropagation Pᴴ A P *ᵥ (x_tilde - x_star) := by
    rw [hr, mulVec_neg, mulVec_neg, mulVec_neg, ← sub_eq_add_neg, sub_right_comm,
      amgErrorPropagation_def, sub_mulVec, one_mulVec, amgCoarseCorrection_def]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [tgmStep_def, iterate_smoother_sub_eq hPost ν_post, hcorr,
    iterate_smoother_sub_eq hPre ν_pre, tgmIterMatrix_def, mulVec_mulVec, mulVec_mulVec]
end TwoGridAlgorithm

/-! ### 3. Ruge–Stüben Smoothing and Approximation Properties (`\label{teoconv}`) -/

section SmoothingDefs
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Pre-smoothing property `(a)`: $\alpha_{\mathrm{pre}} > 0$ and
$\|V_{\mathrm{pre}} x\|_A^2 \le \|x\|_A^2 - \alpha_{\mathrm{pre}} \|V_{\mathrm{pre}} x\|_{A^2}^2$.
-/
@[expose] def SatisfiesPreSmoothing (A V_pre : Matrix I I 𝕜) (α_pre : ℝ) : Prop :=
  0 < α_pre ∧ ∀ x : I → 𝕜, hermitianNormSq A (V_pre *ᵥ x) ≤
    hermitianNormSq A x - α_pre * hermitianNormSq (A ^ 2) (V_pre *ᵥ x)
/-- Definitional expansion of `SatisfiesPreSmoothing`. -/
theorem satisfiesPreSmoothing_def (A V_pre : Matrix I I 𝕜) (α_pre : ℝ) :
    SatisfiesPreSmoothing A V_pre α_pre ↔ 0 < α_pre ∧ ∀ x : I → 𝕜,
      hermitianNormSq A (V_pre *ᵥ x) ≤
        hermitianNormSq A x - α_pre * hermitianNormSq (A ^ 2) (V_pre *ᵥ x) := by rfl
@[simp, grind =] theorem satisfiesPreSmoothing_iff {A V_pre : Matrix I I 𝕜} {α_pre : ℝ} :
    SatisfiesPreSmoothing A V_pre α_pre ↔ 0 < α_pre ∧ ∀ x : I → 𝕜,
      hermitianNormSq A (V_pre *ᵥ x) ≤
        hermitianNormSq A x - α_pre * hermitianNormSq (A ^ 2) (V_pre *ᵥ x) := by rfl

/-- Post-smoothing property `(b)`: $\alpha_{\mathrm{post}} > 0$ and
$\|V_{\mathrm{post}} x\|_A^2 \le \|x\|_A^2 - \alpha_{\mathrm{post}} \|x\|_{A^2}^2$. -/
@[expose] def SatisfiesPostSmoothing (A V_post : Matrix I I 𝕜) (α_post : ℝ) : Prop :=
  0 < α_post ∧ ∀ x : I → 𝕜,
    hermitianNormSq A (V_post *ᵥ x) ≤ hermitianNormSq A x - α_post * hermitianNormSq (A ^ 2) x
/-- Definitional expansion of `SatisfiesPostSmoothing`. -/
theorem satisfiesPostSmoothing_def (A V_post : Matrix I I 𝕜) (α_post : ℝ) :
    SatisfiesPostSmoothing A V_post α_post ↔ 0 < α_post ∧ ∀ x : I → 𝕜,
      hermitianNormSq A (V_post *ᵥ x) ≤
        hermitianNormSq A x - α_post * hermitianNormSq (A ^ 2) x := by rfl
@[simp, grind =] theorem satisfiesPostSmoothing_iff {A V_post : Matrix I I 𝕜} {α_post : ℝ} :
    SatisfiesPostSmoothing A V_post α_post ↔ 0 < α_post ∧ ∀ x : I → 𝕜,
      hermitianNormSq A (V_post *ᵥ x) ≤
        hermitianNormSq A x - α_post * hermitianNormSq (A ^ 2) x := by rfl

/-- Ruge–Stüben coarse-projected pre-smoothing property: $\alpha_{\mathrm{pre}} > 0$ and
$\|V_{\mathrm{pre}} x\|_A^2 \le \|x\|_A^2 - \alpha_{\mathrm{pre}} \|E_c V_{\mathrm{pre}}
x\|_{A^2}^2$. -/
@[expose] def SatisfiesProjectedPreSmoothing [Fintype J] [DecidableEq J]
    (A : Matrix I I 𝕜) (P : Matrix I J 𝕜) (V_pre : Matrix I I 𝕜) (α_pre : ℝ) : Prop :=
  0 < α_pre ∧ ∀ x : I → 𝕜, hermitianNormSq A (V_pre *ᵥ x) ≤ hermitianNormSq A x -
    α_pre * hermitianNormSq (A ^ 2) (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x))
/-- Definitional expansion of `SatisfiesProjectedPreSmoothing`. -/
theorem satisfiesProjectedPreSmoothing_def [Fintype J] [DecidableEq J]
    (A : Matrix I I 𝕜) (P : Matrix I J 𝕜) (V_pre : Matrix I I 𝕜) (α_pre : ℝ) :
    SatisfiesProjectedPreSmoothing A P V_pre α_pre ↔ 0 < α_pre ∧ ∀ x : I → 𝕜,
      hermitianNormSq A (V_pre *ᵥ x) ≤ hermitianNormSq A x -
        α_pre * hermitianNormSq (A ^ 2) (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x)) := by rfl
@[simp, grind =] theorem satisfiesProjectedPreSmoothing_iff [Fintype J] [DecidableEq J]
    {A : Matrix I I 𝕜} {P : Matrix I J 𝕜} {V_pre : Matrix I I 𝕜} {α_pre : ℝ} :
    SatisfiesProjectedPreSmoothing A P V_pre α_pre ↔ 0 < α_pre ∧ ∀ x : I → 𝕜,
      hermitianNormSq A (V_pre *ᵥ x) ≤ hermitianNormSq A x -
        α_pre * hermitianNormSq (A ^ 2) (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x)) := by rfl
end SmoothingDefs

section ApproxPropertyDef
variable {I J 𝕜 : Type*} [Fintype I] [Fintype J] [RCLike 𝕜]

/-- Approximation property `(c)`: $\gamma > 0$ and $\forall x,\; \exists y,\;
\|x - P y\|_2^2 \le \gamma \|x\|_A^2$. -/
@[expose] def SatisfiesApproxProperty (A : Matrix I I 𝕜) (P : Matrix I J 𝕜) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ x : I → 𝕜, ∃ y : J → 𝕜, ‖WithLp.toLp 2 (x - P *ᵥ y)‖ ^ 2 ≤ γ * hermitianNormSq A x
/-- Definitional expansion of `SatisfiesApproxProperty`. -/
theorem satisfiesApproxProperty_def (A : Matrix I I 𝕜) (P : Matrix I J 𝕜) (γ : ℝ) :
    SatisfiesApproxProperty A P γ ↔ 0 < γ ∧ ∀ x : I → 𝕜, ∃ y : J → 𝕜,
      ‖WithLp.toLp 2 (x - P *ᵥ y)‖ ^ 2 ≤ γ * hermitianNormSq A x := by rfl
@[simp, grind =] theorem satisfiesApproxProperty_iff {A : Matrix I I 𝕜} {P : Matrix I J 𝕜} {γ : ℝ} :
    SatisfiesApproxProperty A P γ ↔ 0 < γ ∧ ∀ x : I → 𝕜, ∃ y : J → 𝕜,
      ‖WithLp.toLp 2 (x - P *ᵥ y)‖ ^ 2 ≤ γ * hermitianNormSq A x := by rfl

/-- Whenever `Fintype.card J < Fintype.card I`, `P.mulVec` cannot be surjective. -/
theorem not_surjective_mulVec_of_card_lt (P : Matrix I J 𝕜)
    (hcard : Fintype.card J < Fintype.card I) : ¬ Function.Surjective P.mulVec := by
  intro hsurj; have hle := LinearMap.finrank_range_le P.mulVecLin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi (R := 𝕜),
    Module.finrank_pi (R := 𝕜)] at hle; omega

private lemma isUnit_gram_of_injective [DecidableEq J] {P : Matrix I J 𝕜}
    (hP : Function.Injective P.mulVec) : IsUnit (Pᴴ * P) := by
  classical simpa only [Matrix.mul_one] using (PosDef.one.conjTranspose_mul_mul_same hP).isUnit
end ApproxPropertyDef

section ApproxPropertyTheory
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

private lemma orthResidual_pythagorean {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec)
    (x : I → 𝕜) (y : J → 𝕜) : ‖WithLp.toLp 2 (x - P *ᵥ y)‖ ^ 2 =
      ‖WithLp.toLp 2 ((1 - P * (Pᴴ * P)⁻¹ * Pᴴ) *ᵥ x)‖ ^ 2 +
        ‖WithLp.toLp 2 (P *ᵥ ((Pᴴ * P)⁻¹ *ᵥ (Pᴴ *ᵥ x) - y))‖ ^ 2 := by
  have hGram_unit : IsUnit (amgCoarseMatrix Pᴴ (1 : Matrix I I 𝕜) P) := by
    simpa [amgCoarseMatrix_def] using isUnit_gram_of_injective hP
  have hOrth : (1 - P * (Pᴴ * P)⁻¹ * Pᴴ) = amgErrorPropagation Pᴴ (1 : Matrix I I 𝕜) P := by
    simp [amgErrorPropagation_def, amgCoarseCorrection_def, amgCoarseMatrix_def]
  let y_star : J → 𝕜 := (Pᴴ * P)⁻¹ *ᵥ (Pᴴ *ᵥ x)
  let r : I → 𝕜 := (1 - P * (Pᴴ * P)⁻¹ * Pᴴ) *ᵥ x; let d : I → 𝕜 := P *ᵥ (y_star - y)
  have hdecomp : x - P *ᵥ y = r + d := by
    simp only [r, d, y_star, sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc, mulVec_sub]
    abel
  have hPr : Pᴴ *ᵥ r = 0 := by
    have h0 := restriction_mul_mul_amgErrorPropagation hGram_unit; rw [Matrix.mul_one] at h0
    simp only [r, hOrth, mulVec_mulVec, h0, zero_mulVec]
  have horth_inner : ⟪WithLp.toLp 2 r, WithLp.toLp 2 d⟫_𝕜 = 0 := by
    have hdot : star d ⬝ᵥ r = 0 := by
      simp only [d, star_mulVec, ← dotProduct_mulVec, hPr, dotProduct_zero]
    rw [← inner_conj_symm, inner_toLp_toLp, hdot, map_zero]
  rw [hdecomp, WithLp.toLp_add, norm_add_sq (𝕜 := 𝕜), horth_inner, map_zero, mul_zero, add_zero]

/-- **Orthogonal-residual characterization of `SatisfiesApproxProperty`**. -/
theorem satisfiesApproxProperty_iff_orthResidual {A : Matrix I I 𝕜} {P : Matrix I J 𝕜}
    (hP : Function.Injective P.mulVec) {γ : ℝ} :
    SatisfiesApproxProperty A P γ ↔ 0 < γ ∧ ∀ x : I → 𝕜,
      ‖WithLp.toLp 2 ((1 - P * (Pᴴ * P)⁻¹ * Pᴴ) *ᵥ x)‖ ^ 2 ≤ γ * hermitianNormSq A x := by
  rw [satisfiesApproxProperty_def]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ⟨(Pᴴ * P)⁻¹ *ᵥ (Pᴴ *ᵥ x), ?_⟩⟩
  · rcases h x with ⟨y, hy⟩; rw [orthResidual_pythagorean hP x y] at hy
    linarith [sq_nonneg ‖WithLp.toLp 2 (P *ᵥ ((Pᴴ * P)⁻¹ *ᵥ (Pᴴ *ᵥ x) - y))‖]
  · rw [orthResidual_pythagorean hP x ((Pᴴ * P)⁻¹ *ᵥ (Pᴴ *ᵥ x)), sub_self, mulVec_zero,
      WithLp.toLp_zero, norm_zero]; linarith [h x]

/-- **Loewner-order characterization of `SatisfiesApproxProperty`**: for Hermitian `A` and injective
`P`, `SatisfiesApproxProperty A P γ ↔ 0 < γ ∧ 1 - P * (Pᴴ * P)⁻¹ * Pᴴ ≤ (γ : 𝕜) • A`. -/
theorem satisfiesApproxProperty_iff_loewner {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) {γ : ℝ} :
    SatisfiesApproxProperty A P γ ↔ 0 < γ ∧ 1 - P * (Pᴴ * P)⁻¹ * Pᴴ ≤ ((γ : ℝ) : 𝕜) • A := by
  rw [satisfiesApproxProperty_iff_orthResidual hP, Matrix.le_iff]
  set Q_orth : Matrix I I 𝕜 := 1 - P * (Pᴴ * P)⁻¹ * Pᴴ
  have hQ_herm : Q_orth.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      (isHermitian_conjTranspose_mul_self P).eq, ← Matrix.mul_assoc]
  have hQ_idem : Q_orth * Q_orth = Q_orth := by
    have hOrth : Q_orth = amgErrorPropagation Pᴴ (1 : Matrix I I 𝕜) P := by
      simp [Q_orth, amgErrorPropagation_def, amgCoarseCorrection_def, amgCoarseMatrix_def]
    rw [hOrth]; exact amgErrorPropagation_mul_self
      (by simpa [amgCoarseMatrix_def] using isUnit_gram_of_injective hP)
  have hH_herm : (((γ : ℝ) : 𝕜) • A - Q_orth).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
      hA.eq, hQ_herm.eq]
  have hQ_quad : ∀ x : I → 𝕜,
      ‖WithLp.toLp 2 (Q_orth *ᵥ x)‖ ^ 2 = RCLike.re (star x ⬝ᵥ (Q_orth *ᵥ x)) := fun x ↦ by
    rw [← re_star_dotProduct_self, star_mulVec, dotProduct_mulVec, hQ_herm.eq, vecMul_vecMul,
      hQ_idem, ← dotProduct_mulVec]
  refine and_congr_right fun _ ↦ ?_; rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hH_herm, fun x ↦ RCLike.nonneg_iff.mpr
    ⟨?_, hH_herm.im_star_dotProduct_mulVec_self x⟩⟩, fun ⟨_, h⟩ x ↦ ?_⟩
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), map_sub, RCLike.smul_re, ← hermitianNormSq_def,
      ← hQ_quad]; exact sub_nonneg.mpr (h x)
  · have hre := (RCLike.nonneg_iff.mp (h x)).1
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), map_sub, RCLike.smul_re, ← hermitianNormSq_def,
      ← hQ_quad] at hre; exact sub_nonneg.mp hre

/-- **Coarse-error `A`-to-`A²` inequality on `range(amgErrorPropagation)`**: for
`w = amgErrorPropagation Pᴴ A P *ᵥ u`, `hermitianNormSq A w ≤ γ * hermitianNormSq (A ^ 2) w`. -/
theorem hermitianNormSq_amgErrorPropagation_le_mul_sq {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) {γ : ℝ}
    (hApprox : SatisfiesApproxProperty A P γ) (u : I → 𝕜) :
    let w := amgErrorPropagation Pᴴ A P *ᵥ u
    hermitianNormSq A w ≤ γ * hermitianNormSq (A ^ 2) w := by
  dsimp only; set w := amgErrorPropagation Pᴴ A P *ᵥ u
  have hAc := (posDef_amgCoarseMatrix hA hP).isUnit
  rcases (satisfiesApproxProperty_def A P γ).mp hApprox with ⟨hγ, hApp⟩
  rcases hApp w with ⟨y, hy⟩
  have horth : star (P *ᵥ y) ⬝ᵥ (A *ᵥ w) = 0 := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
    have h0 : (Pᴴ * A) *ᵥ w = 0 := by
      simp only [w, mulVec_mulVec]; rw [restriction_mul_mul_amgErrorPropagation hAc, zero_mulVec]
    rw [h0, dotProduct_zero]
  have hcs : hermitianNormSq A w ≤ ‖WithLp.toLp 2 (w - P *ᵥ y)‖ * ‖WithLp.toLp 2 (A *ᵥ w)‖ := by
    have hAw : hermitianNormSq A w =
        RCLike.re ⟪WithLp.toLp 2 (w - P *ᵥ y), WithLp.toLp 2 (A *ᵥ w)⟫_𝕜 := by
      rw [inner_toLp_toLp, star_sub, sub_dotProduct, horth, sub_zero, hermitianNormSq_def]
    rw [hAw]; exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hw_nonneg := hermitianNormSq_nonneg_of_posSemidef hA.posSemidef w
  have hsq : hermitianNormSq A w ^ 2 ≤ hermitianNormSq A w * (γ * hermitianNormSq (A ^ 2) w) := by
    calc hermitianNormSq A w ^ 2
        ≤ ‖WithLp.toLp 2 (w - P *ᵥ y)‖ ^ 2 * hermitianNormSq (A ^ 2) w := by
          rw [hermitianNormSq_sq_of_isHermitian hA.isHermitian, ← mul_pow]
          exact pow_le_pow_left₀ hw_nonneg hcs 2
      _ ≤ (γ * hermitianNormSq A w) * hermitianNormSq (A ^ 2) w :=
          mul_le_mul_of_nonneg_right hy
            (by rw [hermitianNormSq_sq_of_isHermitian hA.isHermitian]; positivity)
      _ = hermitianNormSq A w * (γ * hermitianNormSq (A ^ 2) w) := by ring
  rcases eq_or_lt_of_le hw_nonneg with hw0 | hw_pos
  · rw [← hw0]
    exact mul_nonneg hγ.le (by rw [hermitianNormSq_sq_of_isHermitian hA.isHermitian]; positivity)
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) hw_pos
end ApproxPropertyTheory

end Papers.arxiv_2101_06434

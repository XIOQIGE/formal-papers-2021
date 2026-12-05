module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagi Buchatsky and Eran Treister, "Full
   waveform inversion using extended and simultaneous sources", arXiv:2102.06014 (v2),
   https://arxiv.org/abs/2102.06014. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Discrete Helmholtz FWI Operator, Sensitivity Calculus, and Gauss–Newton Descent
Formalizes the discrete acoustic Helmholtz forward problem, weighted Hermitian data misfit norms,
zero-mean data acquisition expectation, exact Fréchet sensitivity calculus, Gauss–Newton Hessian
positivity, and Armijo sufficient decrease for Full Waveform Inversion (FWI) (`arXiv:2102.06014v2`).

## Main declarations

* Embeddings & Helmholtz: `Papers.arxiv_2102_06014.ofRealVec`,
  `Papers.arxiv_2102_06014.ofRealMat`, `Papers.arxiv_2102_06014.helmholtzOp`,
  `Papers.arxiv_2102_06014.helmholtzOp_zero_freq`,
  `Papers.arxiv_2102_06014.helmholtzOp_mulVec`,
  `Papers.arxiv_2102_06014.helmholtzOp_add_model`.
* Weighted & $\ell_1$ norms: `Papers.arxiv_2102_06014.weightedVecNormSq`,
  `Papers.arxiv_2102_06014.weightedMatNormSq`,
  `Papers.arxiv_2102_06014.weightedMatNormSq_eq_sum_cols`,
  `Papers.arxiv_2102_06014.weightedVecNormSq_one`,
  `Papers.arxiv_2102_06014.weightedMatNormSq_one`,
  `Papers.arxiv_2102_06014.weightedMatNormSq_one_eq_frobenius`,
  `Papers.arxiv_2102_06014.complexEntryL1Norm`,
  `Papers.arxiv_2102_06014.continuous_complexEntryL1Norm`,
  `Papers.arxiv_2102_06014.tendsto_complexEntryL1Norm_cocompact`.
* Data expectation: `Papers.arxiv_2102_06014.integral_dObs_eq`,
  `Papers.arxiv_2102_06014.integral_dObs_eq_fwiState`.
* Sensitivity, Gauss–Newton & Armijo: `Papers.arxiv_2102_06014.fwiState`,
  `Papers.arxiv_2102_06014.fwiJacobian`, `Papers.arxiv_2102_06014.mulVecOfRealCLM`,
  `Papers.arxiv_2102_06014.dotProductCLM`, `Papers.arxiv_2102_06014.hasFDerivAt_fwiState`,
  `Papers.arxiv_2102_06014.fwiMisfitTerm`, `Papers.arxiv_2102_06014.fwiMisfit`,
  `Papers.arxiv_2102_06014.fwiMisfitTermGrad`, `Papers.arxiv_2102_06014.fwiMisfitGrad`,
  `Papers.arxiv_2102_06014.hasFDerivAt_fwiMisfitTerm`,
  `Papers.arxiv_2102_06014.hasFDerivAt_fwiMisfit`,
  `Papers.arxiv_2102_06014.fwiLinearizedMisfit`,
  `Papers.arxiv_2102_06014.fwiLinearizedMisfit_eq`,
  `Papers.arxiv_2102_06014.fwiLinearizedMisfit_add_quadReg_eq`,
  `Papers.arxiv_2102_06014.fwiGaussNewtonHessian`,
  `Papers.arxiv_2102_06014.fwiGaussNewtonHessian_isSymm`,
  `Papers.arxiv_2102_06014.fwiGaussNewtonHessian_posSemidef`,
  `Papers.arxiv_2102_06014.fwiGaussNewtonHessian_posDef`,
  `Papers.arxiv_2102_06014.dotProduct_neg_of_posDef_mulVec`,
  `Papers.arxiv_2102_06014.exists_armijo_of_hasFDerivAt`,
  `Papers.arxiv_2102_06014.exists_armijo_of_gaussNewton`,
  `Papers.arxiv_2102_06014.exists_armijo_fwi_gaussNewton`.
* Witnesses & formalization notes:
  `Papers.arxiv_2102_06014.helmholtz_gaussNewton_witness_fin_two`,
  `Papers.arxiv_2102_06014.helmholtz_singular_and_hessian_not_posDef_fin_two`,
  `Papers.arxiv_2102_06014.fwi_sens_literal_counterexample_fin_one`,
  `Papers.arxiv_2102_06014.fwi_hessian_literal_counterexample_fin_one`.

## Source correspondence

* `main.tex`: `` -> `helmholtzOp`,
  `helmholtzOp_mulVec`; `` -> `integral_dObs_eq`, `integral_dObs_eq_fwiState`;
  ``, `` -> `weightedVecNormSq`,
  `weightedMatNormSq`, `complexEntryL1Norm`, `fwiMisfit`; ``,
  `` -> `fwiState`, `fwiJacobian`, `hasFDerivAt_fwiState`; `` ->
  `fwiMisfitGrad`, `hasFDerivAt_fwiMisfit`, `fwiMisfitGrad_unitCov_ofReal`; ``,
  line 326 -> `fwiLinearizedMisfit`, `fwiLinearizedMisfit_eq`,
  `fwiLinearizedMisfit_add_quadReg_eq`, `fwiGaussNewtonHessian`,
  `fwiGaussNewtonHessian_posSemidef`, `fwiGaussNewtonHessian_posDef`,
  `dotProduct_neg_of_posDef_mulVec`, `exists_armijo_fwi_gaussNewton`.

## Formalization notes

* `` (line 331) omits `q_s` in `q_s + z_s` and subscript `j` on `\omega^2`
  (`fwi_sens_literal_counterexample_fin_one`).
* Both `` (line 318) and `` (line 324) omit factor `2`,
  covariance weights `\Sigma_{sj}^{-1}`, and Hermitian conjugation (using real transposes
  instead of real-part Hermitian adjoints). Both `fwiMisfitGrad` and `fwiGaussNewtonHessian` now
  consistently carry factor `2` on the misfit sum (matching `fwiMisfit` without `1/2` and
  `quadSmoothRegHessian = 2 • Opᵀ * Op`), as witnessed by `fwiMisfitGrad_unitCov_ofReal`,
  `fwiGaussNewtonHessian_eq_unitCov_ofReal`, `fwiLinearizedMisfit_eq`, and
  `fwi_hessian_literal_counterexample_fin_one`.
-/

public section
namespace Papers.arxiv_2102_06014
noncomputable section
open Filter MeasureTheory Topology
open scoped ComplexConjugate ComplexOrder Matrix

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### 1. Real-to-Complex Embeddings and Discrete Helmholtz Operator -/

section Embeddings
variable {M N P : Type*}

/-- Lift a real vector `v : N → ℝ` entrywise to `N → ℂ`. -/
def ofRealVec (v : N → ℝ) : N → ℂ := fun i ↦ (v i : ℂ)
theorem ofRealVec_def (v : N → ℝ) : ofRealVec v = fun i ↦ (v i : ℂ) := by rfl
@[simp, grind =] theorem ofRealVec_apply (v : N → ℝ) (i : N) : ofRealVec v i = (v i : ℂ) := by rfl
@[simp] theorem ofRealVec_add (u v : N → ℝ) :
    ofRealVec (u + v) = ofRealVec u + ofRealVec v := by ext i; simp
@[simp] theorem ofRealVec_sub (u v : N → ℝ) :
    ofRealVec (u - v) = ofRealVec u - ofRealVec v := by ext i; simp
@[simp] theorem ofRealVec_smul (c : ℝ) (v : N → ℝ) :
    ofRealVec (c • v) = c • ofRealVec v := by ext i; simp [Complex.real_smul]
@[simp] theorem star_ofRealVec (v : N → ℝ) : star (ofRealVec v) = ofRealVec v := by ext i; simp
/-- `ofRealVec` is injective. -/
theorem ofRealVec_injective : Function.Injective (ofRealVec : (N → ℝ) → (N → ℂ)) :=
  fun _ _ h ↦ funext fun i ↦ Complex.ofReal_injective (congrFun h i)
/-- Lift a real matrix `A : Matrix M N ℝ` entrywise to `Matrix M N ℂ`. -/
def ofRealMat (A : Matrix M N ℝ) : Matrix M N ℂ := A.map Complex.ofReal
theorem ofRealMat_def (A : Matrix M N ℝ) : ofRealMat A = A.map Complex.ofReal := by rfl
@[simp, grind =] theorem ofRealMat_apply (A : Matrix M N ℝ) (i : M) (j : N) :
    ofRealMat A i j = (A i j : ℂ) := by rfl
@[simp] theorem ofRealMat_one [DecidableEq N] : ofRealMat (1 : Matrix N N ℝ) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
@[simp] theorem ofRealMat_transpose (A : Matrix M N ℝ) : (ofRealMat A)ᵀ = ofRealMat Aᵀ := by rfl
@[simp] theorem conjTranspose_ofRealMat (A : Matrix M N ℝ) :
    (ofRealMat A)ᴴ = ofRealMat Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
/-- Action of a real matrix lifted to `ℂ` on a lifted real vector. -/
theorem ofRealMat_mulVec [Fintype N] (A : Matrix M N ℝ) (v : N → ℝ) :
    ofRealMat A *ᵥ ofRealVec v = ofRealVec (A *ᵥ v) := by ext i; simp [Matrix.mulVec, dotProduct]
/-- Multiplication of lifted real matrices commutes with `ofRealMat`. -/
theorem ofRealMat_mul [Fintype N] (A : Matrix M N ℝ) (B : Matrix N P ℝ) :
    ofRealMat A * ofRealMat B = ofRealMat (A * B) := by ext i k; simp [Matrix.mul_apply]
/-- Inversion of a real square matrix commutes with `ofRealMat`. -/
theorem ofRealMat_inv [Fintype N] [DecidableEq N] (A : Matrix N N ℝ) :
    (ofRealMat A)⁻¹ = ofRealMat A⁻¹ := by
  have hdet : (A.map Complex.ofReal).det = (A.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom A).symm
  have hadj : (A.map Complex.ofReal).adjugate = A.adjugate.map Complex.ofReal :=
    (RingHom.map_adjugate Complex.ofRealHom A).symm
  rw [ofRealMat_def, Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv',
    hdet, hadj]; ext i j; simp
end Embeddings

section HelmholtzOp
variable {N : Type*} [DecidableEq N]
/-- Discrete acoustic Helmholtz operator `H(L, ω, m) = L + ω² • diag(m)` over `ℂ`. -/
def helmholtzOp (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) : Matrix N N ℂ :=
  L + ((ω ^ 2 : ℝ) : ℂ) • Matrix.diagonal (ofRealVec m)
theorem helmholtzOp_def (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) :
    helmholtzOp L ω m = L + ((ω ^ 2 : ℝ) : ℂ) • Matrix.diagonal (ofRealVec m) := by rfl
@[simp, grind =] theorem helmholtzOp_apply (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) (i j : N) :
    helmholtzOp L ω m i j = L i j + if i = j then ((ω ^ 2 : ℝ) : ℂ) * (m i : ℂ) else 0 := by
  by_cases hij : i = j <;> simp [helmholtzOp_def, hij]
@[simp] theorem helmholtzOp_zero_freq (L : Matrix N N ℂ) (m : N → ℝ) :
    helmholtzOp L 0 m = L := by simp [helmholtzOp_def]
/-- Hadamard-product form: `helmholtzOp L ω m *ᵥ u = L *ᵥ u + ω² • (ofRealVec m * u)`. -/
theorem helmholtzOp_mulVec [Fintype N] (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) (u : N → ℂ) :
    helmholtzOp L ω m *ᵥ u = L *ᵥ u + ((ω ^ 2 : ℝ) : ℂ) • (ofRealVec m * u) := by
  ext i; simp only [helmholtzOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, Matrix.mulVec_diagonal, Pi.mul_apply, ofRealVec_apply]
/-- Additive perturbation of the squared-slowness model `m₁ + m₂` in `helmholtzOp`. -/
theorem helmholtzOp_add_model (L : Matrix N N ℂ) (ω : ℝ) (m₁ m₂ : N → ℝ) :
    helmholtzOp L ω (m₁ + m₂) =
      helmholtzOp L ω m₁ + ((ω ^ 2 : ℝ) : ℂ) • Matrix.diagonal (ofRealVec m₂) := by
  ext i j; by_cases hij : i = j <;> simp [hij, mul_add, add_assoc]
/-- Real-operator form of `helmholtzOp`. -/
theorem helmholtzOp_ofRealMat (L : Matrix N N ℝ) (ω : ℝ) (m : N → ℝ) :
    helmholtzOp (ofRealMat L) ω m = ofRealMat (L + (ω ^ 2) • Matrix.diagonal m) := by
  ext i j; by_cases hij : i = j <;> simp [hij]
end HelmholtzOp

/-! ### 2. Weighted Hermitian Quadratic Norms and Complex Entrywise ℓ₁ Norm -/

section WeightedNorms
variable {M N : Type*} [Fintype M]

/-- Weighted Hermitian quadratic form `Re (vᴴ * W * v)` for `v : M → ℂ`. -/
def weightedVecNormSq (W : Matrix M M ℂ) (v : M → ℂ) : ℝ := Complex.re (star v ⬝ᵥ (W *ᵥ v))
theorem weightedVecNormSq_def (W : Matrix M M ℂ) (v : M → ℂ) :
    weightedVecNormSq W v = Complex.re (star v ⬝ᵥ (W *ᵥ v)) := by rfl
@[simp, grind =] theorem weightedVecNormSq_zero (W : Matrix M M ℂ) :
    weightedVecNormSq W 0 = 0 := by simp [weightedVecNormSq_def]
@[simp, grind =] theorem weightedVecNormSq_neg (W : Matrix M M ℂ) (v : M → ℂ) :
    weightedVecNormSq W (-v) = weightedVecNormSq W v := by
  rw [weightedVecNormSq_def, star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl
@[simp, grind =] theorem weightedVecNormSq_smul (W : Matrix M M ℂ) (c : ℂ) (v : M → ℂ) :
    weightedVecNormSq W (c • v) = ‖c‖ ^ 2 * weightedVecNormSq W v := by
  rw [weightedVecNormSq_def, weightedVecNormSq_def, star_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, re_ofReal_mul]
/-- Real scalar homogeneity of `weightedVecNormSq`. -/
theorem weightedVecNormSq_real_smul (W : Matrix M M ℂ) (t : ℝ) (v : M → ℂ) :
    weightedVecNormSq W (t • v) = t ^ 2 * weightedVecNormSq W v := by
  have h : t • v = (t : ℂ) • v := by ext i; simp [Complex.real_smul]
  rw [h, weightedVecNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
/-- Unweighted vector squared norm `weightedVecNormSq 1 v = ∑ i, ‖v i‖ ^ 2`. -/
theorem weightedVecNormSq_one [DecidableEq M] (v : M → ℂ) :
    weightedVecNormSq (1 : Matrix M M ℂ) v = ∑ i : M, ‖v i‖ ^ 2 := by
  rw [weightedVecNormSq_def, Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
/-- Nonnegativity of `weightedVecNormSq W` when `W` is positive semidefinite. -/
theorem weightedVecNormSq_nonneg {W : Matrix M M ℂ} (hW : W.PosSemidef) (v : M → ℂ) :
    0 ≤ weightedVecNormSq W v := hW.re_dotProduct_nonneg v
/-- Strict positivity of `weightedVecNormSq W v` when `W` is positive definite and `v ≠ 0`. -/
theorem weightedVecNormSq_pos {W : Matrix M M ℂ} (hW : W.PosDef) {v : M → ℂ} (hv : v ≠ 0) :
    0 < weightedVecNormSq W v := hW.re_dotProduct_pos hv
/-- Definiteness of `weightedVecNormSq W` when `W` is positive definite. -/
theorem weightedVecNormSq_eq_zero_iff {W : Matrix M M ℂ} (hW : W.PosDef) (v : M → ℂ) :
    weightedVecNormSq W v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by by_contra hne; exact (weightedVecNormSq_pos hW hne).ne' h,
   fun hv ↦ hv ▸ weightedVecNormSq_zero W⟩
private lemma re_star_dotProduct_mulVec_comm {W : Matrix M M ℂ} (hW : W.IsHermitian)
    (u v : M → ℂ) : Complex.re (star v ⬝ᵥ (W *ᵥ u)) = Complex.re (star u ⬝ᵥ (W *ᵥ v)) := by
  have h := congrArg Complex.re (hW.star_dotProduct_mulVec_comm u v); simpa using h.symm
/-- Hermitian expansion of `weightedVecNormSq W (u + v)`. -/
theorem weightedVecNormSq_add_eq {W : Matrix M M ℂ} (hW : W.IsHermitian) (u v : M → ℂ) :
    weightedVecNormSq W (u + v) =
      weightedVecNormSq W u + 2 * Complex.re (star u ⬝ᵥ (W *ᵥ v)) + weightedVecNormSq W v := by
  rw [weightedVecNormSq_def, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    add_dotProduct, Complex.add_re, Complex.add_re, Complex.add_re,
    re_star_dotProduct_mulVec_comm hW u v]; simp only [weightedVecNormSq_def]; ring
/-- Hermitian polarization expansion of `weightedVecNormSq W (u - v)`. -/
theorem weightedVecNormSq_sub_eq {W : Matrix M M ℂ} (hW : W.IsHermitian) (u v : M → ℂ) :
    weightedVecNormSq W (u - v) =
      weightedVecNormSq W u - 2 * Complex.re (star u ⬝ᵥ (W *ᵥ v)) + weightedVecNormSq W v := by
  rw [sub_eq_add_neg, weightedVecNormSq_add_eq hW, weightedVecNormSq_neg, Matrix.mulVec_neg,
    dotProduct_neg, Complex.neg_re]; ring
variable [Fintype N]
/-- Weighted Hermitian matrix norm squared `Re (trace (Aᴴ * W * A))`. -/
def weightedMatNormSq (W : Matrix M M ℂ) (A : Matrix M N ℂ) : ℝ := Complex.re ((Aᴴ * W * A).trace)
theorem weightedMatNormSq_def (W : Matrix M M ℂ) (A : Matrix M N ℂ) :
    weightedMatNormSq W A = Complex.re ((Aᴴ * W * A).trace) := by rfl
@[simp, grind =] theorem weightedMatNormSq_zero (W : Matrix M M ℂ) :
    weightedMatNormSq W (0 : Matrix M N ℂ) = 0 := by simp [weightedMatNormSq_def]
@[simp, grind =] theorem weightedMatNormSq_neg (W : Matrix M M ℂ) (A : Matrix M N ℂ) :
    weightedMatNormSq W (-A) = weightedMatNormSq W A := by simp [weightedMatNormSq_def]
@[simp, grind =] theorem weightedMatNormSq_smul (W : Matrix M M ℂ) (c : ℂ) (A : Matrix M N ℂ) :
    weightedMatNormSq W (c • A) = ‖c‖ ^ 2 * weightedMatNormSq W A := by
  rw [weightedMatNormSq_def, weightedMatNormSq_def, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    re_ofReal_mul]
/-- Column-sum decomposition: `weightedMatNormSq W A = ∑ j, weightedVecNormSq W (A.col j)`. -/
theorem weightedMatNormSq_eq_sum_cols (W : Matrix M M ℂ) (A : Matrix M N ℂ) :
    weightedMatNormSq W A = ∑ j : N, weightedVecNormSq W (A.col j) := by
  rw [weightedMatNormSq_def, Matrix.trace, Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, weightedVecNormSq_def]; congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Matrix.col_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
/-- Unweighted matrix squared norm `weightedMatNormSq 1 A = ∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem weightedMatNormSq_one [DecidableEq M] (A : Matrix M N ℂ) :
    weightedMatNormSq (1 : Matrix M M ℂ) A = ∑ i : M, ∑ j : N, ‖A i j‖ ^ 2 := by
  rw [weightedMatNormSq_eq_sum_cols]; simp_rw [weightedVecNormSq_one, Matrix.col_apply]
  exact Finset.sum_comm
open scoped Matrix.Norms.Frobenius in
/-- Under the Frobenius norm, `weightedMatNormSq 1 A = ‖A‖ ^ 2`. -/
theorem weightedMatNormSq_one_eq_frobenius [DecidableEq M] (A : Matrix M N ℂ) :
    weightedMatNormSq (1 : Matrix M M ℂ) A = ‖A‖ ^ 2 := by
  rw [weightedMatNormSq_one, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]; simp
/-- Nonnegativity of `weightedMatNormSq W` when `W` is positive semidefinite. -/
theorem weightedMatNormSq_nonneg {W : Matrix M M ℂ} (hW : W.PosSemidef) (A : Matrix M N ℂ) :
    0 ≤ weightedMatNormSq W A := by
  rw [weightedMatNormSq_eq_sum_cols]
  exact Finset.sum_nonneg fun j _ ↦ weightedVecNormSq_nonneg hW (A.col j)
/-- Strict positivity of `weightedMatNormSq W A` when `W` is positive definite and `A ≠ 0`. -/
theorem weightedMatNormSq_pos {W : Matrix M M ℂ} (hW : W.PosDef) {A : Matrix M N ℂ} (hA : A ≠ 0) :
    0 < weightedMatNormSq W A := by
  rw [weightedMatNormSq_eq_sum_cols]
  have hcol : ∃ j, A.col j ≠ 0 := by
    by_contra h; push Not at h; exact hA (Matrix.ext fun i j ↦ congrFun (h j) i)
  obtain ⟨j, hj⟩ := hcol
  exact Finset.sum_pos' (fun k _ ↦ weightedVecNormSq_nonneg hW.posSemidef (A.col k))
    ⟨j, Finset.mem_univ j, weightedVecNormSq_pos hW hj⟩
/-- Definiteness of `weightedMatNormSq W` when `W` is positive definite. -/
theorem weightedMatNormSq_eq_zero_iff {W : Matrix M M ℂ} (hW : W.PosDef) (A : Matrix M N ℂ) :
    weightedMatNormSq W A = 0 ↔ A = 0 :=
  ⟨fun h ↦ by by_contra hne; exact (weightedMatNormSq_pos hW hne).ne' h,
   fun hA ↦ hA ▸ weightedMatNormSq_zero W⟩
private lemma re_trace_conjTranspose_mul_mul_comm {W : Matrix M M ℂ} (hW : W.IsHermitian)
    (A B : Matrix M N ℂ) : Complex.re ((Bᴴ * W * A).trace) = Complex.re ((Aᴴ * W * B).trace) := by
  have h : (Bᴴ * W * A)ᴴ = Aᴴ * W * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hW.eq, Matrix.mul_assoc]
  rw [← h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
/-- Hermitian expansion of `weightedMatNormSq W (A + B)`. -/
theorem weightedMatNormSq_add_eq {W : Matrix M M ℂ} (hW : W.IsHermitian) (A B : Matrix M N ℂ) :
    weightedMatNormSq W (A + B) =
      weightedMatNormSq W A + 2 * Complex.re ((Aᴴ * W * B).trace) + weightedMatNormSq W B := by
  rw [weightedMatNormSq_def, show (A + B)ᴴ * W * (A + B) = Aᴴ * W * A + Aᴴ * W * B + Bᴴ * W * A +
    Bᴴ * W * B from by simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]; abel, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
    Complex.add_re, Complex.add_re, re_trace_conjTranspose_mul_mul_comm hW A B]
  simp only [weightedMatNormSq_def]; ring
/-- Hermitian polarization expansion of `weightedMatNormSq W (A - B)`. -/
theorem weightedMatNormSq_sub_eq {W : Matrix M M ℂ} (hW : W.IsHermitian) (A B : Matrix M N ℂ) :
    weightedMatNormSq W (A - B) =
      weightedMatNormSq W A - 2 * Complex.re ((Aᴴ * W * B).trace) + weightedMatNormSq W B := by
  rw [sub_eq_add_neg, weightedMatNormSq_add_eq hW, weightedMatNormSq_neg, Matrix.mul_neg,
    Matrix.trace_neg, Complex.neg_re]; ring
/-- Real scalar-perturbation expansion `weightedMatNormSq W (A + t • B)` for `t : ℝ`. -/
theorem weightedMatNormSq_add_real_smul {W : Matrix M M ℂ} (hW : W.IsHermitian)
    (t : ℝ) (A B : Matrix M N ℂ) : weightedMatNormSq W (A + t • B) = weightedMatNormSq W A +
      2 * t * Complex.re ((Aᴴ * W * B).trace) + t ^ 2 * weightedMatNormSq W B := by
  have h : t • B = (t : ℂ) • B := by ext i j; simp [Complex.real_smul]
  rw [h, weightedMatNormSq_add_eq hW, weightedMatNormSq_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
end WeightedNorms

section ComplexL1Norm
variable {M N : Type*} [Fintype M] [Fintype N]
/-- Entrywise $\ell_1$ norm `∑ i, ∑ j, ‖A i j‖` on complex matrices via `Matrix.entryL1Norm`. -/
def complexEntryL1Norm (A : Matrix M N ℂ) : ℝ := (A.map norm).entryL1Norm
theorem complexEntryL1Norm_def (A : Matrix M N ℂ) :
    complexEntryL1Norm A = (A.map norm).entryL1Norm := by rfl
/-- Explicit double-sum expansion of `complexEntryL1Norm`. -/
theorem complexEntryL1Norm_eq_sum (A : Matrix M N ℂ) :
    complexEntryL1Norm A = ∑ i : M, ∑ j : N, ‖A i j‖ := by
  rw [complexEntryL1Norm_def, Matrix.entryL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
theorem complexEntryL1Norm_nonneg (A : Matrix M N ℂ) : 0 ≤ complexEntryL1Norm A :=
  Matrix.entryL1Norm_nonneg _
@[simp, grind =] theorem complexEntryL1Norm_zero : complexEntryL1Norm (0 : Matrix M N ℂ) = 0 := by
  simp [complexEntryL1Norm_eq_sum]
@[simp, grind =] theorem complexEntryL1Norm_eq_zero_iff (A : Matrix M N ℂ) :
    complexEntryL1Norm A = 0 ↔ A = 0 := by
  rw [complexEntryL1Norm_def, Matrix.entryL1Norm_eq_zero_iff]; simp [← Matrix.ext_iff]
/-- Each entry norm is bounded by `complexEntryL1Norm`. -/
theorem norm_apply_le_complexEntryL1Norm (A : Matrix M N ℂ) (i : M) (j : N) :
    ‖A i j‖ ≤ complexEntryL1Norm A := by
  rw [complexEntryL1Norm_eq_sum]
  exact (Finset.single_le_sum (f := fun k : N ↦ ‖A i k‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r : M ↦ ∑ k : N, ‖A r k‖)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
/-- Continuity of `complexEntryL1Norm` on `Matrix M N ℂ`. -/
theorem continuous_complexEntryL1Norm : Continuous (complexEntryL1Norm : Matrix M N ℂ → ℝ) :=
  Matrix.continuous_entryL1Norm.comp (continuous_matrix fun i j ↦
    continuous_norm.comp (continuous_id.matrix_elem i j))
/-- Coercivity of `complexEntryL1Norm` along `Filter.cocompact (Matrix M N ℂ)`. -/
theorem tendsto_complexEntryL1Norm_cocompact : Filter.Tendsto
    (complexEntryL1Norm : Matrix M N ℂ → ℝ) (Filter.cocompact (Matrix M N ℂ)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  refine Filter.mem_of_superset
    ((isCompact_closedBall (0 : ℂ) (max B 0)).matrix.compl_mem_cocompact) fun A hA ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_matrix, Metric.mem_closedBall, dist_zero_right,
    not_forall, not_le] at hA
  obtain ⟨i, j, hij⟩ := hA
  exact (le_max_left B 0).trans (hij.le.trans (norm_apply_le_complexEntryL1Norm A i j))
end ComplexL1Norm

/-! ### 3. Forward State, Data Expectation, and Repaired Sensitivity Jacobian -/

section ForwardAndData
variable {N M Ω : Type*}

/-- Forward Helmholtz state `u(m, ω, src) = H(L, ω, m)⁻¹ *ᵥ src`. -/
def fwiState [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) (src : N → ℂ) : N → ℂ := (helmholtzOp L ω m)⁻¹ *ᵥ src
theorem fwiState_def [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) (src : N → ℂ) :
    fwiState L ω m src = (helmholtzOp L ω m)⁻¹ *ᵥ src := by rfl
/-- When `helmholtzOp L ω m` is invertible, `fwiState` solves the forward PDE. -/
theorem helmholtzOp_mulVec_fwiState [Fintype N] [DecidableEq N]
    {L : Matrix N N ℂ} {ω : ℝ} {m : N → ℝ} (src : N → ℂ) (hunit : IsUnit (helmholtzOp L ω m)) :
    helmholtzOp L ω m *ᵥ fwiState L ω m src = src := by
  rw [fwiState_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
/-- Uniqueness of the forward PDE solution when `helmholtzOp L ω m` is invertible. -/
theorem fwiState_eq_of_helmholtzOp_mulVec [Fintype N] [DecidableEq N]
    {L : Matrix N N ℂ} {ω : ℝ} {m : N → ℝ} {u src : N → ℂ}
    (hunit : IsUnit (helmholtzOp L ω m)) (hfwd : helmholtzOp L ω m *ᵥ u = src) :
    u = fwiState L ω m src := by
  rw [fwiState_def, ← hfwd, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
/-- Real-coefficient reduction of `fwiState`. -/
theorem fwiState_ofReal [Fintype N] [DecidableEq N]
    (L₀ : Matrix N N ℝ) (ω : ℝ) (m : N → ℝ) (src₀ : N → ℝ) :
    fwiState (ofRealMat L₀) ω m (ofRealVec src₀) =
      ofRealVec ((L₀ + (ω ^ 2) • Matrix.diagonal m)⁻¹ *ᵥ src₀) := by
  rw [fwiState_def, helmholtzOp_ofRealMat, ofRealMat_inv, ofRealMat_mulVec]
/-- Expectation of noisy receiver observations `dObs = Pᵀ *ᵥ uTrue + ε` under zero-mean
integrable noise on a probability space. -/
theorem integral_dObs_eq [Fintype N] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Matrix N M ℝ) (uTrue : N → ℂ) (dObs ε : Ω → M → ℂ)
    (hd : ∀ ωVar, dObs ωVar = (ofRealMat P)ᵀ *ᵥ uTrue + ε ωVar)
    (hεInt : ∀ i, Integrable (fun ωVar ↦ ε ωVar i) μ) (hεZero : ∀ i, ∫ ωVar, ε ωVar i ∂μ = 0) :
    ∀ i, ∫ ωVar, dObs ωVar i ∂μ = ((ofRealMat P)ᵀ *ᵥ uTrue) i := by
  intro i
  rw [show (fun ωVar ↦ dObs ωVar i) = fun ωVar ↦ ((ofRealMat P)ᵀ *ᵥ uTrue) i + ε ωVar i from
      funext fun ωVar ↦ by simp [hd ωVar], integral_add (integrable_const _) (hεInt i),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hεZero i,
    add_zero]
/-- Expectation of noisy observations generated by `helmholtzOp L ω mTrue *ᵥ uTrue = q`. -/
theorem integral_dObs_eq_fwiState [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Matrix N N ℂ} {ω : ℝ} {mTrue : N → ℝ}
    {uTrue q : N → ℂ} (P : Matrix N M ℝ) (dObs ε : Ω → M → ℂ)
    (hunit : IsUnit (helmholtzOp L ω mTrue)) (hfwd : helmholtzOp L ω mTrue *ᵥ uTrue = q)
    (hd : ∀ ωVar, dObs ωVar = (ofRealMat P)ᵀ *ᵥ uTrue + ε ωVar)
    (hεInt : ∀ i, Integrable (fun ωVar ↦ ε ωVar i) μ) (hεZero : ∀ i, ∫ ωVar, ε ωVar i ∂μ = 0) :
    ∀ i, ∫ ωVar, dObs ωVar i ∂μ = ((ofRealMat P)ᵀ *ᵥ fwiState L ω mTrue q) i := by
  rw [← fwiState_eq_of_helmholtzOp_mulVec hunit hfwd]
  exact integral_dObs_eq P uTrue dObs ε hd hεInt hεZero
/-- Repaired FWI sensitivity Jacobian `J(m, ω, src) = -ω² H(m, ω)⁻¹ diag(H(m, ω)⁻¹ src)`. -/
def fwiJacobian [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) (src : N → ℂ) : Matrix N N ℂ :=
  -(((ω ^ 2 : ℝ) : ℂ) • ((helmholtzOp L ω m)⁻¹ * Matrix.diagonal (fwiState L ω m src)))
theorem fwiJacobian_def [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) (src : N → ℂ) : fwiJacobian L ω m src =
      -(((ω ^ 2 : ℝ) : ℂ) • ((helmholtzOp L ω m)⁻¹ * Matrix.diagonal (fwiState L ω m src))) := by
        rfl
@[simp] theorem fwiJacobian_zero_freq [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ) (m : N → ℝ) (src : N → ℂ) : fwiJacobian L 0 m src = 0 := by
  simp [fwiJacobian_def]
@[simp] theorem fwiJacobian_zero_src [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ) (ω : ℝ) (m : N → ℝ) : fwiJacobian L ω m 0 = 0 := by
  simp [fwiJacobian_def, fwiState_def]
/-- Real-coefficient reduction of `fwiJacobian`. -/
theorem fwiJacobian_ofReal [Fintype N] [DecidableEq N]
    (L₀ : Matrix N N ℝ) (ω : ℝ) (m : N → ℝ) (src₀ : N → ℝ) :
    fwiJacobian (ofRealMat L₀) ω m (ofRealVec src₀) =
      ofRealMat (-((ω ^ 2) • ((L₀ + (ω ^ 2) • Matrix.diagonal m)⁻¹ *
        Matrix.diagonal ((L₀ + (ω ^ 2) • Matrix.diagonal m)⁻¹ *ᵥ src₀)))) := by
  rw [fwiJacobian_def, helmholtzOp_ofRealMat, ofRealMat_inv, fwiState_ofReal]
  ext i j; by_cases hij : i = j <;> simp [hij]

end ForwardAndData

/-! ### 4. Fréchet Sensitivity Calculus, Gradient, Gauss–Newton Hessian, and Armijo Descent -/

section ContinuousLinearMaps
variable {M N : Type*}
/-- Continuous `ℝ`-linear map `δm ↦ A *ᵥ ofRealVec δm` for a complex matrix `A`. -/
def mulVecOfRealCLM [Fintype N] (A : Matrix M N ℂ) : (N → ℝ) →L[ℝ] (M → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δm ↦ A *ᵥ ofRealVec δm
      map_add' := fun x y ↦ by rw [ofRealVec_add, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        rw [ofRealVec_smul, RingHom.id_apply]; ext i
        simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_left_comm] }
theorem mulVecOfRealCLM_def [Fintype N] (A : Matrix M N ℂ) :
    mulVecOfRealCLM A = LinearMap.toContinuousLinearMap
      { toFun := fun δm ↦ A *ᵥ ofRealVec δm
        map_add' := fun x y ↦ by rw [ofRealVec_add, Matrix.mulVec_add]
        map_smul' := fun c x ↦ by
          rw [ofRealVec_smul, RingHom.id_apply]; ext i
          simp [Matrix.mulVec, dotProduct, Complex.real_smul,
            Finset.mul_sum, mul_left_comm] } := by rfl
@[simp, grind =] theorem mulVecOfRealCLM_apply [Fintype N] (A : Matrix M N ℂ) (δm : N → ℝ) :
    mulVecOfRealCLM A δm = A *ᵥ ofRealVec δm := by rfl
/-- Continuous `ℝ`-linear functional `δm ↦ g ⬝ᵥ δm` on `N → ℝ`. -/
def dotProductCLM [Fintype N] (g : N → ℝ) : (N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δm ↦ g ⬝ᵥ δm
      map_add' := fun x y ↦ dotProduct_add g x y
      map_smul' := fun c x ↦ dotProduct_smul c g x }
theorem dotProductCLM_def [Fintype N] (g : N → ℝ) :
    dotProductCLM g = LinearMap.toContinuousLinearMap
      { toFun := fun δm ↦ g ⬝ᵥ δm
        map_add' := fun x y ↦ dotProduct_add g x y
        map_smul' := fun c x ↦ dotProduct_smul c g x } := by rfl
@[simp, grind =] theorem dotProductCLM_apply [Fintype N] (g δm : N → ℝ) :
    dotProductCLM g δm = g ⬝ᵥ δm := by rfl
@[simp] theorem dotProductCLM_add [Fintype N] (g₁ g₂ : N → ℝ) :
    dotProductCLM (g₁ + g₂) = dotProductCLM g₁ + dotProductCLM g₂ := by
  ext δm; simp [add_dotProduct]
@[simp] theorem dotProductCLM_sum {ι : Type*} [Fintype N] (s : Finset ι) (g : ι → N → ℝ) :
    dotProductCLM (∑ i ∈ s, g i) = ∑ i ∈ s, dotProductCLM (g i) := by
  ext δm; simp [sum_dotProduct]
@[simp] theorem dotProductCLM_smul [Fintype N] (c : ℝ) (g : N → ℝ) :
    dotProductCLM (c • g) = c • dotProductCLM g := by ext δm; simp [smul_dotProduct]
end ContinuousLinearMaps

section Calculus
open scoped Matrix.Norms.Frobenius
-- Local Frobenius topology instance aligning `Matrix` topology with `frobeniusNormedRing`.
private local instance (priority := 2000) instFrobeniusTopCalculus {m n α : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n)
    (α := α)).toUniformSpace.toTopologicalSpace
private lemma matrix_inv_eq_ringInverse {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix r r ℂ) : M⁻¹ = Ring.inverse M := by
  by_cases h : IsUnit M
  · obtain ⟨u, rfl⟩ := h; rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv u.mul_inv
  · rw [Ring.inverse_non_unit _ h, Matrix.inv_def]
    have hdet : M.det = 0 := by
      by_contra hne; exact h ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne))
    rw [hdet, Ring.inverse_zero, zero_smul]
private def helmholtzStepCLM {N : Type*} [Fintype N] [DecidableEq N] (ω : ℝ) :
    (N → ℝ) →L[ℝ] Matrix N N ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δm ↦ ((ω ^ 2 : ℝ) : ℂ) • Matrix.diagonal (ofRealVec δm)
      map_add' := fun x y ↦ by ext i j; by_cases hij : i = j <;> simp [hij, mul_add]
      map_smul' := fun c x ↦ by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]; ring }
private def mulVecRightCLM {N : Type*} [Fintype N] (src : N → ℂ) : Matrix N N ℂ →L[ℝ] (N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ src
      map_add' := fun A B ↦ Matrix.add_mulVec A B src
      map_smul' := fun c A ↦ by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
          Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; ring }

/-- Exact Fréchet derivative of `m' ↦ fwiState L ω m' src` at an invertible model `m`: its
directional action on `δm` is `fwiJacobian L ω m src *ᵥ ofRealVec δm`. -/
theorem hasFDerivAt_fwiState {N : Type*} [Fintype N] [DecidableEq N]
    (L : Matrix N N ℂ) (ω : ℝ) (src : N → ℂ) {m : N → ℝ} (hunit : IsUnit (helmholtzOp L ω m)) :
    HasFDerivAt (fun m' ↦ fwiState L ω m' src) (mulVecOfRealCLM (fwiJacobian L ω m src)) m := by
  have hH : HasFDerivAt (helmholtzOp L ω) (helmholtzStepCLM ω) m :=
    ((helmholtzStepCLM ω).hasFDerivAt (x := m)).const_add L
  have hinv : HasFDerivAt (fun M : Matrix N N ℂ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix N N ℂ)
        (helmholtzOp L ω m)⁻¹ (helmholtzOp L ω m)⁻¹) (helmholtzOp L ω m) := by
    rw [show (fun M : Matrix N N ℂ ↦ M⁻¹) = Ring.inverse from funext matrix_inv_eq_ringInverse]
    obtain ⟨u, hu⟩ := hunit
    rw [← (show (↑u⁻¹ : Matrix N N ℂ) = (helmholtzOp L ω m)⁻¹ from by
      rw [← hu]; exact (Matrix.inv_eq_right_inv u.mul_inv).symm), ← hu]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcomp := ((mulVecRightCLM src).hasFDerivAt.comp (helmholtzOp L ω m) hinv).comp m hH
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δm ↦ ?_)
  change (-( (helmholtzOp L ω m)⁻¹ * (((ω ^ 2 : ℝ) : ℂ) • Matrix.diagonal (ofRealVec δm)) *
    (helmholtzOp L ω m)⁻¹ )) *ᵥ src = fwiJacobian L ω m src *ᵥ ofRealVec δm
  have hdiag (a b : N → ℂ) : Matrix.diagonal a *ᵥ b = a * b := by
    ext i; simp [Matrix.mulVec_diagonal]
  have hmul : ofRealVec δm * ((helmholtzOp L ω m)⁻¹ *ᵥ src) =
      fwiState L ω m src * ofRealVec δm := mul_comm _ _
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    hdiag, hmul, ← hdiag (fwiState L ω m src) (ofRealVec δm), Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, fwiJacobian_def, Matrix.neg_mulVec, Matrix.smul_mulVec]

private def dotStarReBilin {M : Type*} [Fintype M] (W : Matrix M M ℂ) :
    (M → ℂ) →L[ℝ] (M → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap
        { toFun := fun b ↦ Complex.re (star a ⬝ᵥ (W *ᵥ b))
          map_add' := fun _ _ ↦ by rw [Matrix.mulVec_add, dotProduct_add, Complex.add_re]
          map_smul' := fun c b ↦ by
            have h : c • b = (c : ℂ) • b := funext fun _ ↦ by simp [Complex.real_smul]
            rw [h, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, re_ofReal_mul]; rfl }
      map_add' := fun a₁ a₂ ↦ ContinuousLinearMap.ext fun b ↦ by
        change Complex.re (star (a₁ + a₂) ⬝ᵥ (W *ᵥ b)) =
          Complex.re (star a₁ ⬝ᵥ (W *ᵥ b)) + Complex.re (star a₂ ⬝ᵥ (W *ᵥ b))
        rw [star_add, add_dotProduct, Complex.add_re]
      map_smul' := fun c a ↦ ContinuousLinearMap.ext fun b ↦ by
        have h : c • a = (c : ℂ) • a := funext fun _ ↦ by simp [Complex.real_smul]
        change Complex.re (star (c • a) ⬝ᵥ (W *ᵥ b)) = c * Complex.re (star a ⬝ᵥ (W *ᵥ b))
        rw [h, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
          re_ofReal_mul] }

private lemma hasFDerivAt_weightedVecNormSq {M : Type*} [Fintype M] {W : Matrix M M ℂ}
    (hW : W.IsHermitian) (v : M → ℂ) :
    HasFDerivAt (weightedVecNormSq W) ((2 : ℝ) • dotStarReBilin W v) v := by
  refine ((dotStarReBilin W).hasFDerivAt_of_bilinear
    (hasFDerivAt_id v) (hasFDerivAt_id v)).congr_fderiv (ContinuousLinearMap.ext fun δv ↦ ?_)
  change Complex.re (star v ⬝ᵥ (W *ᵥ δv)) + Complex.re (star δv ⬝ᵥ (W *ᵥ v)) =
    2 * Complex.re (star v ⬝ᵥ (W *ᵥ δv))
  rw [re_star_dotProduct_mulVec_comm hW v δv]; ring
end Calculus

section MisfitAndGradients
variable {N M S F : Type*} [Fintype N] [DecidableEq N] [Fintype M]

/-- Single `(s, j)` weighted least-squares misfit `‖(ofRealMat P)ᵀ *ᵥ u - dObs‖_W²`. -/
def fwiMisfitTerm (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (W : Matrix M M ℂ)
    (src : N → ℂ) (dObs : M → ℂ) (m : N → ℝ) : ℝ :=
  weightedVecNormSq W ((ofRealMat P)ᵀ *ᵥ fwiState L ω m src - dObs)
theorem fwiMisfitTerm_def (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (W : Matrix M M ℂ)
    (src : N → ℂ) (dObs : M → ℂ) (m : N → ℝ) : fwiMisfitTerm L ω P W src dObs m =
      weightedVecNormSq W ((ofRealMat P)ᵀ *ᵥ fwiState L ω m src - dObs) := by rfl
/-- Total weighted FWI data misfit summed over frequencies `j : F` and sources `s : S`. -/
def fwiMisfit [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q z : S → N → ℂ) (dObs : S → F → M → ℂ) (m : N → ℝ) : ℝ :=
  ∑ j : F, ∑ s : S, fwiMisfitTerm L (ω j) (P s) (W s j) (q s + z s) (dObs s j) m
theorem fwiMisfit_def [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q z : S → N → ℂ) (dObs : S → F → M → ℂ) (m : N → ℝ) :
    fwiMisfit L ω P W q z dObs m =
      ∑ j : F, ∑ s : S, fwiMisfitTerm L (ω j) (P s) (W s j) (q s + z s) (dObs s j) m := by rfl
/-- Exact Euclidean gradient of a single weighted misfit term:
`2 * Re (((fwiJacobian L ω m src)ᴴ * ofRealMat P * W) *ᵥ ((ofRealMat P)ᵀ *ᵥ u - dObs))`. -/
def fwiMisfitTermGrad (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (W : Matrix M M ℂ)
    (src : N → ℂ) (dObs : M → ℂ) (m : N → ℝ) : N → ℝ :=
  fun i ↦ 2 * Complex.re ((((fwiJacobian L ω m src)ᴴ * ofRealMat P * W) *ᵥ
    ((ofRealMat P)ᵀ *ᵥ fwiState L ω m src - dObs)) i)
theorem fwiMisfitTermGrad_def (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (W : Matrix M M ℂ)
    (src : N → ℂ) (dObs : M → ℂ) (m : N → ℝ) : fwiMisfitTermGrad L ω P W src dObs m = fun i ↦
      2 * Complex.re ((((fwiJacobian L ω m src)ᴴ * ofRealMat P * W) *ᵥ
        ((ofRealMat P)ᵀ *ᵥ fwiState L ω m src - dObs)) i) := by rfl
@[grind =] theorem fwiMisfitTermGrad_apply (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ)
    (W : Matrix M M ℂ) (src : N → ℂ) (dObs : M → ℂ) (m : N → ℝ) (i : N) :
    fwiMisfitTermGrad L ω P W src dObs m i = 2 * Complex.re ((((fwiJacobian L ω m src)ᴴ *
      ofRealMat P * W) *ᵥ ((ofRealMat P)ᵀ *ᵥ fwiState L ω m src - dObs)) i) := by rfl
/-- Exact real Euclidean gradient of the total FWI data misfit `fwiMisfit`. -/
def fwiMisfitGrad [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q z : S → N → ℂ)
    (dObs : S → F → M → ℂ) (m : N → ℝ) : N → ℝ :=
  ∑ j : F, ∑ s : S, fwiMisfitTermGrad L (ω j) (P s) (W s j) (q s + z s) (dObs s j) m
theorem fwiMisfitGrad_def [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q z : S → N → ℂ)
    (dObs : S → F → M → ℂ) (m : N → ℝ) : fwiMisfitGrad L ω P W q z dObs m =
      ∑ j : F, ∑ s : S, fwiMisfitTermGrad L (ω j) (P s) (W s j) (q s + z s) (dObs s j) m := by rfl
@[simp, grind =] theorem fwiMisfitGrad_apply [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q z : S → N → ℂ)
    (dObs : S → F → M → ℂ) (m : N → ℝ) (i : N) : fwiMisfitGrad L ω P W q z dObs m i =
      ∑ j : F, ∑ s : S, fwiMisfitTermGrad L (ω j) (P s) (W s j) (q s + z s) (dObs s j) m i := by
  simp [fwiMisfitGrad_def]

omit [DecidableEq N] in
private lemma re_star_dotProduct_mulVec_ofReal
    {A : Matrix M N ℂ} {W : Matrix M M ℂ} (hW : W.IsHermitian) (r : M → ℂ) (δm : N → ℝ) :
    Complex.re (star r ⬝ᵥ (W *ᵥ (A *ᵥ ofRealVec δm))) =
      (fun i ↦ Complex.re (((Aᴴ * W) *ᵥ r) i)) ⬝ᵥ δm := by
  have h1 : star r ⬝ᵥ (W *ᵥ (A *ᵥ ofRealVec δm)) = star ((Aᴴ * W) *ᵥ r) ⬝ᵥ ofRealVec δm := by
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hW.eq] :
        (Aᴴ * W)ᴴ = W * A), Matrix.star_mulVec]
  rw [h1, dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, ofRealVec_apply, Complex.star_def, mul_comm, re_ofReal_mul, Complex.conj_re,
    mul_comm]

/-- Exact chain-rule Fréchet derivative of a single weighted FWI misfit term. -/
theorem hasFDerivAt_fwiMisfitTerm (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ)
    {W : Matrix M M ℂ} (hW : W.IsHermitian) (src : N → ℂ) (dObs : M → ℂ) {m : N → ℝ}
    (hunit : IsUnit (helmholtzOp L ω m)) :
    HasFDerivAt (fwiMisfitTerm L ω P W src dObs)
      (dotProductCLM (fwiMisfitTermGrad L ω P W src dObs m)) m := by
  let ptCLM : (N → ℂ) →L[ℝ] (M → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (ofRealMat P)ᵀ *ᵥ u, map_add' := fun x y ↦ Matrix.mulVec_add _ x y
      map_smul' := fun c x ↦ by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring }
  have hres : HasFDerivAt (fun m' ↦ (ofRealMat P)ᵀ *ᵥ fwiState L ω m' src - dObs)
      (ptCLM.comp (mulVecOfRealCLM (fwiJacobian L ω m src))) m :=
    (ptCLM.hasFDerivAt.comp m (hasFDerivAt_fwiState L ω src hunit)).sub_const dObs
  refine ((hasFDerivAt_weightedVecNormSq hW
    ((ofRealMat P)ᵀ *ᵥ fwiState L ω m src - dObs)).comp m hres).congr_fderiv
    (ContinuousLinearMap.ext fun δm ↦ ?_)
  set r := (ofRealMat P)ᵀ *ᵥ fwiState L ω m src - dObs; set J := fwiJacobian L ω m src
  change 2 * Complex.re (star r ⬝ᵥ (W *ᵥ ((ofRealMat P)ᵀ *ᵥ (J *ᵥ ofRealVec δm)))) =
    fwiMisfitTermGrad L ω P W src dObs m ⬝ᵥ δm
  rw [congrArg (W *ᵥ ·) (Matrix.mulVec_mulVec _ _ _), re_star_dotProduct_mulVec_ofReal hW r δm,
    show ((ofRealMat P)ᵀ * J)ᴴ * W = Jᴴ * ofRealMat P * W from by
      rw [Matrix.conjTranspose_mul,
        show ((ofRealMat P)ᵀ)ᴴ = ofRealMat P from by ext a b; simp [Matrix.conjTranspose_apply]]]
  dsimp only [r, J]; simp [fwiMisfitTermGrad_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- Exact chain-rule Fréchet derivative of the full FWI misfit functional `fwiMisfit`. -/
theorem hasFDerivAt_fwiMisfit [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).IsHermitian)
    (q z : S → N → ℂ) (dObs : S → F → M → ℂ) {m : N → ℝ}
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) :
    HasFDerivAt (fwiMisfit L ω P W q z dObs)
      (dotProductCLM (fwiMisfitGrad L ω P W q z dObs m)) m := by
  rw [show fwiMisfit L ω P W q z dObs =
      fun m' ↦ ∑ j : F, ∑ s : S, fwiMisfitTerm L (ω j) (P s) (W s j) (q s + z s) (dObs s j) m'
      from funext fun _ ↦ fwiMisfit_def _ _ _ _ _ _ _ _, fwiMisfitGrad_def, dotProductCLM_sum]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_; rw [dotProductCLM_sum]
  exact HasFDerivAt.fun_sum fun s _ ↦
    hasFDerivAt_fwiMisfitTerm L (ω j) (P s) (hW s j) (q s + z s) (dObs s j) (hunit j)

/-- Unit-covariance real-model specialization relating `fwiMisfitGrad` to literal `eq:gradpi`
(which omits the overall factor `2`, weights, and Hermitian conjugation). -/
theorem fwiMisfitGrad_unitCov_ofReal [DecidableEq M] [Fintype S] [Fintype F]
    (L₀ : Matrix N N ℝ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (q₀ z₀ : S → N → ℝ) (d₀ : S → F → M → ℝ) (m : N → ℝ) :
    fwiMisfitGrad (ofRealMat L₀) ω P (fun _ _ ↦ 1) (fun s ↦ ofRealVec (q₀ s))
      (fun s ↦ ofRealVec (z₀ s)) (fun s j ↦ ofRealVec (d₀ s j)) m =
      (2 : ℝ) • ∑ j : F, ∑ s : S,
        (-((ω j ^ 2) • ((L₀ + (ω j ^ 2) • Matrix.diagonal m)⁻¹ *
          Matrix.diagonal ((L₀ + (ω j ^ 2) • Matrix.diagonal m)⁻¹ *ᵥ (q₀ s + z₀ s)))))ᵀ *ᵥ
          (P s *ᵥ ((P s)ᵀ *ᵥ ((L₀ + (ω j ^ 2) • Matrix.diagonal m)⁻¹ *ᵥ (q₀ s + z₀ s)) -
            d₀ s j)) := by
  ext i; simp only [fwiMisfitGrad_apply, fwiMisfitTermGrad_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← ofRealVec_add, fwiJacobian_ofReal, fwiState_ofReal, conjTranspose_ofRealMat,
    Matrix.mul_one, ofRealMat_transpose, ofRealMat_mulVec, ← ofRealVec_sub,
    ofRealMat_mul, ofRealMat_mulVec, ofRealVec_apply, Complex.ofReal_re, ← Matrix.mulVec_mulVec]

/-- Linearized FWI data misfit (``) obtained by substituting
`u_{sj}(m) + J_{sj}(m) δm` into `fwiMisfit`. -/
def fwiLinearizedMisfit [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q z : S → N → ℂ)
    (dObs : S → F → M → ℂ) (m δm : N → ℝ) : ℝ :=
  ∑ j : F, ∑ s : S, weightedVecNormSq (W s j)
    ((ofRealMat (P s))ᵀ *ᵥ
      (fwiState L (ω j) m (q s + z s) + fwiJacobian L (ω j) m (q s + z s) *ᵥ ofRealVec δm) -
      dObs s j)

theorem fwiLinearizedMisfit_def [Fintype S] [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q z : S → N → ℂ)
    (dObs : S → F → M → ℂ) (m δm : N → ℝ) :
    fwiLinearizedMisfit L ω P W q z dObs m δm =
      ∑ j : F, ∑ s : S, weightedVecNormSq (W s j)
        ((ofRealMat (P s))ᵀ *ᵥ
          (fwiState L (ω j) m (q s + z s) +
            fwiJacobian L (ω j) m (q s + z s) *ᵥ ofRealVec δm) -
          dObs s j) := by
  rfl

end MisfitAndGradients

section GaussNewtonAndArmijo
variable {N M S F : Type*} [Fintype N] [Fintype M]
omit [Fintype N] [Fintype M] in
private lemma conjTranspose_transpose_ofRealMat (P : Matrix N M ℝ) :
    ((ofRealMat P)ᵀ)ᴴ = ofRealMat P := by ext i j; simp [Matrix.conjTranspose_apply]
private lemma conjTranspose_ofRealMat_mul_eq (P : Matrix N M ℝ) (W : Matrix M M ℂ)
    (J : Matrix N N ℂ) :
    Jᴴ * ofRealMat P * W * (ofRealMat P)ᵀ * J =
      ((ofRealMat P)ᵀ * J)ᴴ * W * ((ofRealMat P)ᵀ * J) := by
  rw [Matrix.conjTranspose_mul, conjTranspose_transpose_ofRealMat, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]
private lemma re_conjTranspose_ofRealMat_mul_swap (P : Matrix N M ℝ) {W : Matrix M M ℂ}
    (hW : W.IsHermitian) (J : Matrix N N ℂ) (a b : N) :
    Complex.re ((Jᴴ * ofRealMat P * W * (ofRealMat P)ᵀ * J) b a) =
      Complex.re ((Jᴴ * ofRealMat P * W * (ofRealMat P)ᵀ * J) a b) := by
  have hHerm : (Jᴴ * ofRealMat P * W * (ofRealMat P)ᵀ * J).IsHermitian := by
    rw [conjTranspose_ofRealMat_mul_eq]; exact Matrix.isHermitian_conjTranspose_mul_mul _ hW
  simpa [Matrix.conjTranspose_apply] using congrArg Complex.re (congrFun (congrFun hHerm.eq a) b)
private lemma quadForm_conjTranspose_mul_ofReal {W : Matrix M M ℂ} (B : Matrix M N ℂ) (x : N → ℝ) :
    x ⬝ᵥ (((Bᴴ * W * B).map Complex.re) *ᵥ x) = weightedVecNormSq W (B *ᵥ ofRealVec x) := by
  rw [weightedVecNormSq_def]
  have h1 : star (B *ᵥ ofRealVec x) ⬝ᵥ (W *ᵥ (B *ᵥ ofRealVec x)) =
      star (ofRealVec x) ⬝ᵥ ((Bᴴ * W * B) *ᵥ ofRealVec x) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, star_ofRealVec]; simp only [dotProduct, Matrix.mulVec, Complex.re_sum, ofRealVec_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [re_ofReal_mul, mul_comm ((Bᴴ * W * B) a b) _, re_ofReal_mul]; ring
private lemma quadForm_conjTranspose_ofRealMat_mul (P : Matrix N M ℝ) (W : Matrix M M ℂ)
    (J : Matrix N N ℂ) (x : N → ℝ) :
    x ⬝ᵥ (((Jᴴ * ofRealMat P * W * (ofRealMat P)ᵀ * J).map Complex.re) *ᵥ x) =
      weightedVecNormSq W ((ofRealMat P)ᵀ *ᵥ (J *ᵥ ofRealVec x)) := by
  rw [conjTranspose_ofRealMat_mul_eq, quadForm_conjTranspose_mul_ofReal, Matrix.mulVec_mulVec]

/-- Gauss–Newton Hessian
`H = 2 • ∑_{s, j} Re (J_{sj}ᴴ * P_s * W_{sj} * P_sᵀ * J_{sj}) + α • HR`. -/
def fwiGaussNewtonHessian [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ)
    (q z : S → N → ℂ) (α : ℝ) (HR : Matrix N N ℝ) (m : N → ℝ) : Matrix N N ℝ :=
  (2 : ℝ) • (∑ j : F, ∑ s : S, ((fwiJacobian L (ω j) m (q s + z s))ᴴ * ofRealMat (P s) * W s j *
    (ofRealMat (P s))ᵀ * fwiJacobian L (ω j) m (q s + z s)).map Complex.re) + α • HR
theorem fwiGaussNewtonHessian_def [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ)
    (q z : S → N → ℂ) (α : ℝ) (HR : Matrix N N ℝ) (m : N → ℝ) :
    fwiGaussNewtonHessian L ω P W q z α HR m = (2 : ℝ) • (∑ j : F, ∑ s : S,
      ((fwiJacobian L (ω j) m (q s + z s))ᴴ * ofRealMat (P s) * W s j *
        (ofRealMat (P s))ᵀ * fwiJacobian L (ω j) m (q s + z s)).map Complex.re) +
        α • HR := by
  rfl
@[simp, grind =] theorem fwiGaussNewtonHessian_apply [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ)
    (q z : S → N → ℂ) (α : ℝ) (HR : Matrix N N ℝ) (m : N → ℝ) (a b : N) :
    fwiGaussNewtonHessian L ω P W q z α HR m a b = 2 * (∑ j : F, ∑ s : S, Complex.re
      (((fwiJacobian L (ω j) m (q s + z s))ᴴ * ofRealMat (P s) * W s j *
        (ofRealMat (P s))ᵀ * fwiJacobian L (ω j) m (q s + z s)) a b)) + α * HR a b := by
  simp [fwiGaussNewtonHessian_def, Matrix.sum_apply, smul_eq_mul]

/-- Symmetry of the Gauss–Newton Hessian when each `W s j` is Hermitian and `HR` is symmetric. -/
theorem fwiGaussNewtonHessian_isSymm [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).IsHermitian)
    (q z : S → N → ℂ) (α : ℝ) {HR : Matrix N N ℝ} (hHR : HR.IsSymm) (m : N → ℝ) :
    (fwiGaussNewtonHessian L ω P W q z α HR m).IsSymm := by
  ext a b; have hHR_ab : HR b a = HR a b := congrFun (congrFun hHR.eq a) b
  rw [Matrix.transpose_apply, fwiGaussNewtonHessian_apply, fwiGaussNewtonHessian_apply, hHR_ab]
  refine congrArg (fun t ↦ 2 * t + α * HR a b) (Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun s _ ↦
      re_conjTranspose_ofRealMat_mul_swap (P s) (hW s j) (fwiJacobian L (ω j) m (q s + z s)) a b)

/-- Quadratic form identity for `fwiGaussNewtonHessian`. -/
theorem fwiGaussNewtonHessian_quadForm [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ)
    (q z : S → N → ℂ) (α : ℝ) (HR : Matrix N N ℝ) (m x : N → ℝ) :
    x ⬝ᵥ (fwiGaussNewtonHessian L ω P W q z α HR m *ᵥ x) =
      2 * (∑ j : F, ∑ s : S, weightedVecNormSq (W s j)
        ((ofRealMat (P s))ᵀ *ᵥ (fwiJacobian L (ω j) m (q s + z s) *ᵥ ofRealVec x))) +
        α * (x ⬝ᵥ (HR *ᵥ x)) := by
  rw [fwiGaussNewtonHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  refine congrArg (fun t ↦ 2 * t + α * (x ⬝ᵥ (HR *ᵥ x))) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun s _ ↦
    quadForm_conjTranspose_ofRealMat_mul (P s) (W s j) (fwiJacobian L (ω j) m (q s + z s)) x

private lemma fwiGaussNewtonHessian_isHermitian [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ) {W : S → F → Matrix M M ℂ}
    (hW : ∀ s j, (W s j).IsHermitian) (q z : S → N → ℂ) (α : ℝ) {HR : Matrix N N ℝ}
    (hHR : HR.IsHermitian) (m : N → ℝ) : (fwiGaussNewtonHessian L ω P W q z α HR m).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (fwiGaussNewtonHessian_isSymm L ω P hW q z α
    (Matrix.isHermitian_iff_isSymm.mp hHR) m)

/-- Positive semidefiniteness of `fwiGaussNewtonHessian` under PSD weights, PSD `HR`,
and `0 ≤ α`. -/
theorem fwiGaussNewtonHessian_posSemidef [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (q z : S → N → ℂ)
    {α : ℝ} (hα : 0 ≤ α) {HR : Matrix N N ℝ} (hHR : HR.PosSemidef) (m : N → ℝ) :
    (fwiGaussNewtonHessian L ω P W q z α HR m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (fwiGaussNewtonHessian_isHermitian L ω P
    (fun s j ↦ (hW s j).isHermitian) q z α hHR.isHermitian m) fun x ↦ ?_
  rw [star_trivial, fwiGaussNewtonHessian_quadForm]
  exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun s _ ↦ weightedVecNormSq_nonneg (hW s j) _))
    (mul_nonneg hα (by simpa only [star_trivial] using hHR.dotProduct_mulVec_nonneg x))

/-- Positive definiteness of `fwiGaussNewtonHessian` under PSD weights, PD `HR`, and `0 < α`. -/
theorem fwiGaussNewtonHessian_posDef [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (q z : S → N → ℂ)
    {α : ℝ} (hα : 0 < α) {HR : Matrix N N ℝ} (hHR : HR.PosDef) (m : N → ℝ) :
    (fwiGaussNewtonHessian L ω P W q z α HR m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (fwiGaussNewtonHessian_isHermitian L ω P
    (fun s j ↦ (hW s j).isHermitian) q z α hHR.isHermitian m) fun x hx ↦ ?_
  rw [star_trivial, fwiGaussNewtonHessian_quadForm]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun s _ ↦ weightedVecNormSq_nonneg (hW s j) _))
    (mul_pos hα (by simpa only [star_trivial] using hHR.dotProduct_mulVec_pos hx))

/-- Unit-covariance real-model specialization relating `fwiGaussNewtonHessian` to
``. -/
theorem fwiGaussNewtonHessian_eq_unitCov_ofReal [DecidableEq N] [DecidableEq M]
    [Fintype S] [Fintype F] (L₀ : Matrix N N ℝ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (q₀ z₀ : S → N → ℝ) (α : ℝ) (HR : Matrix N N ℝ) (m : N → ℝ) :
    fwiGaussNewtonHessian (ofRealMat L₀) ω P (fun _ _ ↦ 1) (fun s ↦ ofRealVec (q₀ s))
      (fun s ↦ ofRealVec (z₀ s)) α HR m =
      (2 : ℝ) • (∑ j : F, ∑ s : S,
        let J := -((ω j ^ 2) • ((L₀ + (ω j ^ 2) • Matrix.diagonal m)⁻¹ *
          Matrix.diagonal ((L₀ + (ω j ^ 2) • Matrix.diagonal m)⁻¹ *ᵥ (q₀ s + z₀ s))))
        Jᵀ * P s * (P s)ᵀ * J) + α • HR := by
  ext a b; simp only [fwiGaussNewtonHessian_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← ofRealVec_add, fwiJacobian_ofReal, conjTranspose_ofRealMat, ofRealMat_mul,
    Matrix.mul_one, ofRealMat_transpose, ofRealMat_mul, ofRealMat_mul, ofRealMat_apply,
    Complex.ofReal_re]

/-- Exact quadratic expansion of `fwiLinearizedMisfit` around `m`: the linear term is
`fwiMisfitGrad ⬝ᵥ δm` and the quadratic term is `(1 / 2) * (δm ⬝ᵥ (H_0 *ᵥ δm))` with `α = 0`. -/
theorem fwiLinearizedMisfit_eq [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).IsHermitian)
    (q z : S → N → ℂ) (dObs : S → F → M → ℂ) (m δm : N → ℝ) :
    fwiLinearizedMisfit L ω P W q z dObs m δm =
      fwiMisfit L ω P W q z dObs m + fwiMisfitGrad L ω P W q z dObs m ⬝ᵥ δm +
        (1 / 2 : ℝ) * (δm ⬝ᵥ (fwiGaussNewtonHessian L ω P W q z 0 0 m *ᵥ δm)) := by
  have hQuad : (1 / 2 : ℝ) * (δm ⬝ᵥ (fwiGaussNewtonHessian L ω P W q z 0 0 m *ᵥ δm)) =
      ∑ j : F, ∑ s : S, weightedVecNormSq (W s j)
        ((ofRealMat (P s))ᵀ *ᵥ (fwiJacobian L (ω j) m (q s + z s) *ᵥ ofRealVec δm)) := by
    rw [fwiGaussNewtonHessian_quadForm]; simp
  rw [fwiLinearizedMisfit_def, fwiMisfit_def, fwiMisfitGrad_def, hQuad, sum_dotProduct,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fwiMisfitTerm_def]
  set r := (ofRealMat (P s))ᵀ *ᵥ fwiState L (ω j) m (q s + z s) - dObs s j
  set J := fwiJacobian L (ω j) m (q s + z s)
  set v := (ofRealMat (P s))ᵀ *ᵥ (J *ᵥ ofRealVec δm)
  have hres : (ofRealMat (P s))ᵀ *ᵥ (fwiState L (ω j) m (q s + z s) + J *ᵥ ofRealVec δm) -
      dObs s j = r + v := by
    rw [Matrix.mulVec_add]; dsimp only [r, v]; abel
  have hcross : 2 * Complex.re (star r ⬝ᵥ (W s j *ᵥ v)) =
      fwiMisfitTermGrad L (ω j) (P s) (W s j) (q s + z s) (dObs s j) m ⬝ᵥ δm := by
    have hv : v = ((ofRealMat (P s))ᵀ * J) *ᵥ ofRealVec δm := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec]
    rw [hv, re_star_dotProduct_mulVec_ofReal (hW s j) r δm,
      show ((ofRealMat (P s))ᵀ * J)ᴴ * W s j = Jᴴ * ofRealMat (P s) * W s j from by
        rw [Matrix.conjTranspose_mul, conjTranspose_transpose_ofRealMat]]
    simp only [fwiMisfitTermGrad_apply, dotProduct, Finset.mul_sum, mul_assoc]; rfl
  rw [hres, weightedVecNormSq_add_eq (hW s j) r v, hcross]

/-- Quadratic-model identity combining `fwiLinearizedMisfit` with a quadratic regularizer
`α * ‖Op *ᵥ (m + δm - mRef)‖₂²`, showing that `fwiGaussNewtonHessian` with
`HR = 2 • (Opᵀ * Op)` matches the exact quadratic Hessian of the combined Gauss–Newton
subproblem. -/
theorem fwiLinearizedMisfit_add_quadReg_eq [DecidableEq N] [Fintype S] [Fintype F]
    {Q : Type*} [Fintype Q] (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).IsHermitian)
    (q z : S → N → ℂ) (dObs : S → F → M → ℂ) (Op : Matrix Q N ℝ)
    (m mRef δm : N → ℝ) (α : ℝ) :
    fwiLinearizedMisfit L ω P W q z dObs m δm +
        α * ((Op *ᵥ (m + δm - mRef)) ⬝ᵥ (Op *ᵥ (m + δm - mRef))) =
      (fwiMisfit L ω P W q z dObs m + α * ((Op *ᵥ (m - mRef)) ⬝ᵥ (Op *ᵥ (m - mRef)))) +
        (fwiMisfitGrad L ω P W q z dObs m +
          α • ((2 : ℝ) • (Opᵀ *ᵥ (Op *ᵥ (m - mRef))))) ⬝ᵥ δm +
        (1 / 2 : ℝ) *
          (δm ⬝ᵥ (fwiGaussNewtonHessian L ω P W q z α ((2 : ℝ) • (Opᵀ * Op)) m *ᵥ δm)) := by
  have hHess : δm ⬝ᵥ (fwiGaussNewtonHessian L ω P W q z α ((2 : ℝ) • (Opᵀ * Op)) m *ᵥ δm) =
      δm ⬝ᵥ (fwiGaussNewtonHessian L ω P W q z 0 0 m *ᵥ δm) +
        2 * α * ((Op *ᵥ δm) ⬝ᵥ (Op *ᵥ δm)) := by
    rw [fwiGaussNewtonHessian_quadForm, fwiGaussNewtonHessian_quadForm]
    simp only [zero_mul, add_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    ring
  have hRegVec : Op *ᵥ (m + δm - mRef) = Op *ᵥ (m - mRef) + Op *ᵥ δm := by
    rw [add_sub_right_comm, Matrix.mulVec_add]
  have hRegCross : (Op *ᵥ (m - mRef)) ⬝ᵥ (Op *ᵥ δm) = (Opᵀ *ᵥ (Op *ᵥ (m - mRef))) ⬝ᵥ δm := by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hRegExp : (Op *ᵥ (m + δm - mRef)) ⬝ᵥ (Op *ᵥ (m + δm - mRef)) =
      (Op *ᵥ (m - mRef)) ⬝ᵥ (Op *ᵥ (m - mRef)) +
        2 * ((Opᵀ *ᵥ (Op *ᵥ (m - mRef))) ⬝ᵥ δm) + (Op *ᵥ δm) ⬝ᵥ (Op *ᵥ δm) := by
    rw [hRegVec, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (Op *ᵥ δm) (Op *ᵥ (m - mRef)), hRegCross]; ring
  rw [fwiLinearizedMisfit_eq L ω P hW q z dObs m δm, hHess, hRegExp, add_dotProduct,
    smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- Strict descent `g ⬝ᵥ δm < 0` for any nonzero Gauss–Newton step solving `H *ᵥ δm = -g` with
positive-definite `H`. -/
theorem dotProduct_neg_of_posDef_mulVec {H : Matrix N N ℝ} (hH : H.PosDef)
    {g δm : N → ℝ} (hg : g ≠ 0) (hsol : H *ᵥ δm = -g) : g ⬝ᵥ δm < 0 := by
  have hδ : δm ≠ 0 := fun h0 ↦ hg (neg_eq_zero.mp (by
    rw [h0, Matrix.mulVec_zero] at hsol; exact hsol.symm))
  rw [show g = -(H *ᵥ δm) from by rw [hsol, neg_neg], neg_dotProduct, neg_lt_zero, dotProduct_comm]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hδ

omit [Fintype M] in
private lemma hasDerivAt_ray_comp {φ : (N → ℝ) → ℝ} {g δm m : N → ℝ}
    (hφ : HasFDerivAt φ (dotProductCLM g) m) :
    HasDerivAt (fun t : ℝ ↦ φ (m + t • δm)) (g ⬝ᵥ δm) 0 := by
  have hray : HasDerivAt (fun t : ℝ ↦ m + t • δm) δm 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δm).const_add m
  simpa [Function.comp_def, dotProductCLM_apply] using
    (by simpa using hφ : HasFDerivAt φ (dotProductCLM g) (m + (0 : ℝ) • δm)).comp_hasDerivAt 0 hray

/-- Armijo sufficient decrease along any descent direction `δm` (`g ⬝ᵥ δm < 0`) for a smooth
objective `φ` with Fréchet derivative `dotProductCLM g` at `m`. -/
theorem exists_armijo_of_hasFDerivAt {φ : (N → ℝ) → ℝ} {g δm m : N → ℝ} {c₁ : ℝ}
    (hφ : HasFDerivAt φ (dotProductCLM g) m) (hdesc : g ⬝ᵥ δm < 0) (hc₁ : c₁ < 1) :
    ∃ μ > 0, Optimization.SatisfiesArmijo (fun t ↦ φ (m + t • δm)) c₁ μ := by
  let ψ : ℝ → ℝ := fun t ↦ φ (m + t • δm)
  have hψ : HasDerivAt ψ (g ⬝ᵥ δm) 0 := hasDerivAt_ray_comp hφ
  let χ : ℝ → ℝ := fun t ↦ ψ t - (ψ 0 + c₁ * t * (g ⬝ᵥ δm))
  have hlin : HasDerivAt (fun t : ℝ ↦ ψ 0 + c₁ * t * (g ⬝ᵥ δm)) (c₁ * (g ⬝ᵥ δm)) 0 :=
    (funext fun t ↦ by ring : (fun t ↦ ψ 0 + c₁ * t * (g ⬝ᵥ δm)) =
      fun t ↦ ψ 0 + (c₁ * (g ⬝ᵥ δm)) * t) ▸
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c₁ * (g ⬝ᵥ δm))).const_add (ψ 0))
  have hχ : HasDerivAt χ ((1 - c₁) * (g ⬝ᵥ δm)) 0 :=
    (by ring : g ⬝ᵥ δm - c₁ * (g ⬝ᵥ δm) = (1 - c₁) * (g ⬝ᵥ δm)) ▸ hψ.fun_sub hlin
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * χ t < 0 := by
    simpa [show χ 0 = 0 from by simp [χ], zero_add, smul_eq_mul] using
      hχ.tendsto_slope_zero_right.eventually
        (gt_mem_nhds (mul_neg_of_pos_of_neg (sub_pos.mpr hc₁) hdesc))
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨δ, hδ, hsub⟩ := hev; refine ⟨δ / 2, half_pos hδ, ?_⟩
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hψ]; refine ⟨half_pos hδ, ?_⟩
  exact (sub_neg.mp ((mul_neg_iff.mp (hsub ⟨half_pos hδ, half_lt_self hδ⟩)).resolve_right fun h ↦ by
    linarith [inv_pos.mpr (half_pos hδ)]).2).le
/-- Armijo sufficient decrease and strict objective decrease for a Gauss–Newton step solving
`H *ᵥ δm = -g` with `H.PosDef` and `c₁ ∈ (0, 1)`. -/
theorem exists_armijo_of_gaussNewton {φ : (N → ℝ) → ℝ} {H : Matrix N N ℝ}
    (hH : H.PosDef) {g δm m : N → ℝ} {c₁ : ℝ} (hg : g ≠ 0) (hsol : H *ᵥ δm = -g)
    (hφ : HasFDerivAt φ (dotProductCLM g) m) (hc₁ : c₁ ∈ Set.Ioo 0 1) :
    ∃ μ > 0, Optimization.SatisfiesArmijo (fun t ↦ φ (m + t • δm)) c₁ μ ∧
      φ (m + μ • δm) < φ m := by
  have hdesc : g ⬝ᵥ δm < 0 := dotProduct_neg_of_posDef_mulVec hH hg hsol
  obtain ⟨μ, hμ, harm⟩ := exists_armijo_of_hasFDerivAt hφ hdesc hc₁.2
  exact ⟨μ, hμ, harm, by simpa using harm.lt_zero hc₁.1 (by rwa [(hasDerivAt_ray_comp hφ).deriv])⟩
/-- End-to-end FWI Gauss–Newton Armijo descent theorem for the regularized FWI objective
`φ(m') = fwiMisfit L ω P W q z dObs m' + α * R m'`. -/
theorem exists_armijo_fwi_gaussNewton [DecidableEq N] [Fintype S] [Fintype F]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ) {W : S → F → Matrix M M ℂ}
    (hW : ∀ s j, (W s j).PosSemidef) (q z : S → N → ℂ) (dObs : S → F → M → ℂ)
    {α : ℝ} (hα : 0 < α) {HR : Matrix N N ℝ} (hHR : HR.PosDef)
    {R : (N → ℝ) → ℝ} {gR δm m : N → ℝ} {c₁ : ℝ}
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) (hR : HasFDerivAt R (dotProductCLM gR) m)
    (hgradNe : fwiMisfitGrad L ω P W q z dObs m + α • gR ≠ 0)
    (hsol : fwiGaussNewtonHessian L ω P W q z α HR m *ᵥ δm =
      -(fwiMisfitGrad L ω P W q z dObs m + α • gR)) (hc₁ : c₁ ∈ Set.Ioo 0 1) :
    ∃ μ > 0, Optimization.SatisfiesArmijo
        (fun t ↦ fwiMisfit L ω P W q z dObs (m + t • δm) + α * R (m + t • δm)) c₁ μ ∧
      fwiMisfit L ω P W q z dObs (m + μ • δm) + α * R (m + μ • δm) <
        fwiMisfit L ω P W q z dObs m + α * R m := by
  have hTot : HasFDerivAt (fun m' ↦ fwiMisfit L ω P W q z dObs m' + α * R m')
      (dotProductCLM (fwiMisfitGrad L ω P W q z dObs m + α • gR)) m := by
    rw [dotProductCLM_add, dotProductCLM_smul]
    exact (hasFDerivAt_fwiMisfit L ω P (fun s j ↦ (hW s j).isHermitian) q z dObs hunit).add
      (hR.const_mul α)
  exact exists_armijo_of_gaussNewton (fwiGaussNewtonHessian_posDef L ω P hW q z hα hHR m)
    hgradNe hsol hTot hc₁
end GaussNewtonAndArmijo

/-! ### 5. Concrete Witnesses and Formalization-Note Counterexamples -/

section Witnesses

private lemma fin_two_laplacian_inv_one :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let m : Fin 2 → ℝ := fun _ ↦ 1
    IsUnit (helmholtzOp L 1 m) ∧
      (helmholtzOp L 1 m)⁻¹ = Matrix.of fun i j ↦ if i = j then (3 / 8 : ℂ) else (1 / 8 : ℂ) := by
  intro L m; let hInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (3 / 8 : ℂ) else (1 / 8 : ℂ)
  have hmul : helmholtzOp L 1 m * hInv = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [L, m, hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmul' : hInv * helmholtzOp L 1 m = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [L, m, hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨⟨⟨helmholtzOp L 1 m, hInv, hmul, hmul'⟩, rfl⟩, Matrix.inv_eq_right_inv hmul⟩

private lemma hasFDerivAt_half_dotProduct_self {N : Type*} [Fintype N] (m : N → ℝ) :
    HasFDerivAt (fun m' : N → ℝ ↦ (1 / 2 : ℝ) * (m' ⬝ᵥ m')) (dotProductCLM m) m := by
  let B : (N → ℝ) →L[ℝ] (N → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := dotProductCLM, map_add' := dotProductCLM_add, map_smul' := dotProductCLM_smul }
  refine ((B.hasFDerivAt_of_bilinear (hasFDerivAt_id m) (hasFDerivAt_id m)).const_mul
    (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun δm ↦ ?_)
  change (1 / 2 : ℝ) * (m ⬝ᵥ δm + δm ⬝ᵥ m) = m ⬝ᵥ δm; rw [dotProduct_comm δm m]; ring

/-- Concrete nontrivial (`Fin 2`) non-vacuity witness exhibiting an invertible Helmholtz operator
with non-diagonal discrete Laplacian `L`, a strictly `PosDef` Gauss–Newton Hessian, a nonzero FWI
regularized gradient, and a nonzero Gauss–Newton step with positive Armijo sufficient decrease and
strict objective decrease. -/
theorem helmholtz_gaussNewton_witness_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let P : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let W : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let q : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    let z : Fin 1 → Fin 2 → ℂ := 0
    let dObs : Fin 1 → Fin 1 → Fin 2 → ℂ := 0
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let α : ℝ := 1
    let HR : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : (Fin 2 → ℝ) → ℝ := fun m' ↦ (1 / 2 : ℝ) * (m' ⬝ᵥ m')
    IsUnit (helmholtzOp L (ω 0) m) ∧ (fwiGaussNewtonHessian L ω P W q z α HR m).PosDef ∧
      fwiMisfitGrad L ω P W q z dObs m + α • m ≠ 0 ∧
      ∃ δm μ : ℝ, δm ≠ 0 ∧ 0 < μ ∧
        fwiGaussNewtonHessian L ω P W q z α HR m *ᵥ (fun _ ↦ δm) =
          -(fwiMisfitGrad L ω P W q z dObs m + α • m) ∧
        Optimization.SatisfiesArmijo
          (fun t ↦ fwiMisfit L ω P W q z dObs (m + t • fun _ ↦ δm) +
            α * R (m + t • fun _ ↦ δm)) (1 / 2) μ ∧
        fwiMisfit L ω P W q z dObs (m + μ • fun _ ↦ δm) + α * R (m + μ • fun _ ↦ δm) <
          fwiMisfit L ω P W q z dObs m + α * R m := by
  intro L ω P W q z dObs m α HR R; obtain ⟨hunit, hinv⟩ := fin_two_laplacian_inv_one
  have hu : fwiState L 1 m (q 0 + z 0) = fun _ ↦ (1 / 2 : ℂ) := by
    ext i; rw [fwiState_def, hinv]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, q, z] <;> norm_num
  have hJ : fwiJacobian L 1 m (q 0 + z 0) =
      Matrix.of fun i j ↦ if i = j then (-3 / 16 : ℂ) else (-1 / 16 : ℂ) := by
    rw [fwiJacobian_def, hinv, hu]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hJ_conj : (fwiJacobian L 1 m (q 0 + z 0))ᴴ =
      Matrix.of fun i j ↦ if i = j then (-3 / 16 : ℂ) else (-1 / 16 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hJ, Matrix.conjTranspose_apply]
  have hg : fwiMisfitGrad L ω P W q z dObs m + α • m = fun _ ↦ (3 / 4 : ℝ) := by
    ext i; have h0 : fwiMisfitGrad L ω P W q z dObs m i = (-1 / 4 : ℝ) := by
      simp only [fwiMisfitGrad_apply, Fin.sum_univ_one, fwiMisfitTermGrad_apply, ω, P, W, dObs,
        Pi.zero_apply, sub_zero, ofRealMat_one, Matrix.transpose_one, Matrix.one_mulVec,
        Matrix.mul_one, hu, hJ_conj]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, α, m]; norm_num
  have hgNe : fwiMisfitGrad L ω P W q z dObs m + α • m ≠ 0 :=
    fun h0 ↦ by have h00 := congrFun h0 0; rw [hg] at h00; norm_num at h00
  have hH_mul_ones : fwiGaussNewtonHessian L ω P W q z α HR m *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) =
      fun _ ↦ (9 / 8 : ℝ) := by
    ext i; fin_cases i <;> simp [fwiGaussNewtonHessian_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ω, P, W, HR, hJ] <;> norm_num
  let δmScalar : ℝ := -(2 / 3 : ℝ)
  have hδmNe : δmScalar ≠ 0 := by norm_num [δmScalar]
  have hsol : fwiGaussNewtonHessian L ω P W q z α HR m *ᵥ (fun _ ↦ δmScalar) =
      -(fwiMisfitGrad L ω P W q z dObs m + α • m) := by
    rw [show (fun _ : Fin 2 ↦ δmScalar) = δmScalar • (fun _ : Fin 2 ↦ (1 : ℝ)) from by ext; simp,
      Matrix.mulVec_smul, hH_mul_ones, hg]; ext i; simp [δmScalar]; norm_num
  obtain ⟨μ, hμ, harm, hlt⟩ := exists_armijo_fwi_gaussNewton L ω P
    (fun _ _ ↦ Matrix.PosSemidef.one) q z dObs (by norm_num) Matrix.PosDef.one
    (fun _ ↦ hunit) (hasFDerivAt_half_dotProduct_self m) hgNe hsol
    (c₁ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  exact ⟨hunit, fwiGaussNewtonHessian_posDef L ω P (fun _ _ ↦ Matrix.PosSemidef.one)
    q z (by norm_num) Matrix.PosDef.one m, hgNe, δmScalar, μ, hδmNe, hμ, hsol, harm, hlt⟩

/-- Negative `Fin 2` witness: `helmholtzOp (-1) 1 (fun _ ↦ 1) = 0` is not invertible, and with
`α = 0` and zero sources the Gauss–Newton Hessian vanishes and is not positive definite. -/
theorem helmholtz_singular_and_hessian_not_posDef_fin_two :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let P : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let W : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    helmholtzOp (-1 : Matrix (Fin 2) (Fin 2) ℂ) 1 m = 0 ∧
      ¬ IsUnit (helmholtzOp (-1 : Matrix (Fin 2) (Fin 2) ℂ) 1 m) ∧
      ¬ (fwiGaussNewtonHessian (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 1 ↦ 1) P W 0 0 0
        (1 : Matrix (Fin 2) (Fin 2) ℝ) m).PosDef := by
  intro m P W
  have hzero : helmholtzOp (-1 : Matrix (Fin 2) (Fin 2) ℂ) 1 m = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, m]
  have hHzero : fwiGaussNewtonHessian (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 1 ↦ 1) P W 0 0 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) m = 0 := by ext a b; simp [fwiGaussNewtonHessian_apply]
  refine ⟨hzero, by rw [hzero]; simp, fun hPD ↦ ?_⟩
  rw [hHzero] at hPD; have hdiag := hPD.diag_pos (i := (0 : Fin 2)); simp at hdiag

/-- Concrete `Fin 1` (`1 × 1`) counterexample refuting literal `` (which omits
`q_s` and the frequency subscript `j`): when `L = 0`, `ω = 1`, `m = 1`, `q = 1`, `z = 0`, the
literal source formula evaluates to `0`, whereas exact `fwiJacobian L ω m (q + z)` equals
`-1 ≠ 0` and gives the true Fréchet derivative of `fwiState`. -/
theorem fwi_sens_literal_counterexample_fin_one :
    let L : Matrix (Fin 1) (Fin 1) ℂ := 0
    let ω : ℝ := 1
    let m : Fin 1 → ℝ := fun _ ↦ 1
    let q : Fin 1 → ℂ := fun _ ↦ 1
    let z : Fin 1 → ℂ := 0
    let literalSens : Matrix (Fin 1) (Fin 1) ℂ :=
      -(((ω ^ 2 : ℝ) : ℂ) • ((helmholtzOp L ω m)⁻¹ * Matrix.diagonal ((helmholtzOp L ω m)⁻¹ *ᵥ z)))
    literalSens = 0 ∧ fwiJacobian L ω m (q + z) = -(1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      fwiJacobian L ω m (q + z) ≠ 0 ∧
      HasFDerivAt (fun m' ↦ fwiState L ω m' (q + z))
        (mulVecOfRealCLM (-(1 : Matrix (Fin 1) (Fin 1) ℂ))) m := by
  intro L ω m q z literalSens
  have hH : helmholtzOp L ω m = 1 := by ext i j; fin_cases i; fin_cases j; simp [L, ω, m]
  have hunit : IsUnit (helmholtzOp L ω m) := by rw [hH]; exact isUnit_one
  have hJ : fwiJacobian L ω m (q + z) = -(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [fwiJacobian_def, fwiState_def, hH]; ext i j; fin_cases i; fin_cases j; simp [ω, q, z]
  refine ⟨by simp [literalSens, z], hJ, fun h0 ↦ ?_, ?_⟩
  · rw [hJ] at h0; have h00 := congrFun (congrFun h0 0) 0; simp at h00
  · simpa [hJ] using hasFDerivAt_fwiState L ω (q + z) hunit

/-- Concrete `Fin 1` (`1 × 1`) counterexample refuting literal `` (which omits
factor `2` on the misfit sum): for `Q(δm) = fwiLinearizedMisfit ... m δm + α ‖Op(m + δm - mRef)‖²`
with `HR = 2 • (Opᵀ * Op)`, `fwiGaussNewtonHessian = 4 • 1` solves `H *ᵥ δmOpt = -g` at the exact
minimizer `δmOpt = 1 / 2` (`Q δmOpt = 9 / 2`), whereas the factor-1 matrix `H_lit = 3 • 1` solves
`H_lit *ᵥ δmLit = -g` at `δmLit = 2 / 3`, giving `Q δmLit = 41 / 9 > 9 / 2` and
`¬ IsMinOn Q Set.univ δmLit`. -/
theorem fwi_hessian_literal_counterexample_fin_one :
    let L : Matrix (Fin 1) (Fin 1) ℂ := 0
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let P : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let W : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
    let q : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let z : Fin 1 → Fin 1 → ℂ := 0
    let dObs : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ ↦ -1
    let m : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ := 1
    let Op : Matrix (Fin 1) (Fin 1) ℝ := 1
    let mRef : Fin 1 → ℝ := 0
    let HR : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (Opᵀ * Op)
    let g : Fin 1 → ℝ :=
      fwiMisfitGrad L ω P W q z dObs m + α • ((2 : ℝ) • (Opᵀ *ᵥ (Op *ᵥ (m - mRef))))
    let Q : (Fin 1 → ℝ) → ℝ := fun δm ↦
      fwiLinearizedMisfit L ω P W q z dObs m δm +
        α * ((Op *ᵥ (m + δm - mRef)) ⬝ᵥ (Op *ᵥ (m + δm - mRef)))
    let H_lit : Matrix (Fin 1) (Fin 1) ℝ :=
      (∑ j : Fin 1, ∑ s : Fin 1, ((fwiJacobian L (ω j) m (q s + z s))ᴴ * ofRealMat (P s) *
        W s j * (ofRealMat (P s))ᵀ * fwiJacobian L (ω j) m (q s + z s)).map Complex.re) +
        α • HR
    let δmOpt : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let δmLit : Fin 1 → ℝ := fun _ ↦ 2 / 3
    fwiGaussNewtonHessian L ω P W q z α HR m = (4 : ℝ) • 1 ∧
      fwiGaussNewtonHessian L ω P W q z α HR m *ᵥ δmOpt = -g ∧
      IsMinOn Q Set.univ δmOpt ∧ Q δmOpt = 9 / 2 ∧
      H_lit = (3 : ℝ) • 1 ∧ H_lit *ᵥ δmLit = -g ∧
      Q δmLit = 41 / 9 ∧ (9 / 2 : ℝ) < Q δmLit ∧ ¬ IsMinOn Q Set.univ δmLit := by
  intro L ω P W q z dObs m α Op mRef HR g Q H_lit δmOpt δmLit
  have hH : helmholtzOp L (ω 0) m = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [L, ω, m]
  have hu : fwiState L (ω 0) m (q 0 + z 0) = fun _ ↦ (1 : ℂ) := by
    rw [fwiState_def, hH]; ext i; fin_cases i; simp [q, z]
  have hJ : fwiJacobian L (ω 0) m (q 0 + z 0) = -(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [fwiJacobian_def, hH, hu]; ext i j; fin_cases i; fin_cases j; simp [ω]
  have hGN : fwiGaussNewtonHessian L ω P W q z α HR m = (4 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [fwiGaussNewtonHessian_apply, hJ, ω, P, W, HR, Op]; norm_num
  have hLit : H_lit = (3 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [H_lit, hJ, ω, P, W, HR, Op]; norm_num
  have hg : g = fun _ ↦ (-2 : ℝ) := by
    ext i; fin_cases i
    simp [g, fwiMisfitGrad_apply, fwiMisfitTermGrad_apply, hu, hJ, ω, P, W, dObs, α, Op, m,
      mRef, Matrix.mulVec, dotProduct]
    norm_num
  have hsolOpt : fwiGaussNewtonHessian L ω P W q z α HR m *ᵥ δmOpt = -g := by
    rw [hGN, hg]; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, δmOpt]; norm_num
  have hsolLit : H_lit *ᵥ δmLit = -g := by
    rw [hLit, hg]; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, δmLit]; norm_num
  have hQ (δm : Fin 1 → ℝ) : Q δm = 2 * (δm 0) ^ 2 - 2 * (δm 0) + 5 := by
    dsimp only [Q]
    rw [fwiLinearizedMisfit_def, Fin.sum_univ_one, Fin.sum_univ_one, weightedVecNormSq_one]
    have hnorm : ‖((ofRealMat (P 0))ᵀ *ᵥ (fwiState L (ω 0) m (q 0 + z 0) +
        fwiJacobian L (ω 0) m (q 0 + z 0) *ᵥ ofRealVec δm) - dObs 0 0) 0‖ ^ 2 =
        (2 - δm 0) ^ 2 := by
      rw [hu, hJ]
      simp only [P, ofRealMat_one, Matrix.transpose_one, Matrix.one_mulVec, Matrix.neg_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, ofRealVec_apply, dObs]
      have hc : (1 : ℂ) + -(δm 0 : ℂ) - (-1 : ℂ) = ((2 - δm 0 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Fin.sum_univ_one, hnorm, Op, Matrix.one_mulVec, dotProduct, α, m, mRef,
      sub_zero, Pi.add_apply]
    ring
  have hQ_opt : Q δmOpt = 9 / 2 := by rw [hQ]; norm_num [δmOpt]
  have hQ_lit : Q δmLit = 41 / 9 := by rw [hQ]; norm_num [δmLit]
  have hMinOpt : IsMinOn Q Set.univ δmOpt := by
    intro δm _; change Q δmOpt ≤ Q δm; rw [hQ_opt, hQ]
    have hsq : 0 ≤ 2 * (δm 0 - 1 / 2) ^ 2 := by positivity
    linarith
  have hNotMinLit : ¬ IsMinOn Q Set.univ δmLit := by
    intro hmin
    have hle : Q δmLit ≤ Q δmOpt := hmin (Set.mem_univ δmOpt)
    rw [hQ_opt, hQ_lit] at hle
    norm_num at hle
  refine ⟨hGN, hsolOpt, hMinOpt, hQ_opt, hLit, hsolLit, hQ_lit, ?_, hNotMinLit⟩
  rw [hQ_lit]; norm_num

end Witnesses
end
end Papers.arxiv_2102_06014

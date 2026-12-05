module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2106_08119.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Inverse Square-Root Determinant `detInvSqrt` and Gaussian Characteristic Integral

This module defines the principal-branch inverse square-root determinant
$\det^{-1/2}(I - i S)$ (`Papers.arxiv_2106_08119.detInvSqrt`) and proves its Gaussian
characteristic-function integral representation, eigenvalue-product formulas, norm bounds, and
continuity under standard Lean axioms for Alexander Barvinok and Mark Rudelson, *When a system of
real quadratic equations has a solution*, `arXiv:2106.08119v2`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2106_08119.detInvSqrt`,
  `Papers.arxiv_2106_08119.detInvSqrt_of_isHermitian`,
  `Papers.arxiv_2106_08119.detInvSqrt_of_isSymm`: principal-branch inverse square-root
  determinant.
- `Papers.arxiv_2106_08119.integrable_cexp_quadEval_sub_half_norm_sq`,
  `Papers.arxiv_2106_08119.detInvSqrt_eq_gaussian_integral`: Gaussian integral representation.
- `Papers.arxiv_2106_08119.detInvSqrt_eq_prod_of_eigenvectors`,
  `Papers.arxiv_2106_08119.norm_detInvSqrt_eq_prod_of_eigenvectors`,
  `Papers.arxiv_2106_08119.detInvSqrt_smul_of_isHermitian`,
  `Papers.arxiv_2106_08119.detInvSqrt_smul_of_isSymm`,
  `Papers.arxiv_2106_08119.norm_detInvSqrt_smul_of_isHermitian`,
  `Papers.arxiv_2106_08119.norm_detInvSqrt_smul_of_isSymm`,
  `Papers.arxiv_2106_08119.detInvSqrt_zero`,
  `Papers.arxiv_2106_08119.norm_detInvSqrt_of_isHermitian`,
  `Papers.arxiv_2106_08119.norm_detInvSqrt_of_isSymm`,
  `Papers.arxiv_2106_08119.detInvSqrt_ne_zero_of_isSymm`,
  `Papers.arxiv_2106_08119.norm_detInvSqrt_le_one`: spectral product and modulus formulas.
- `Papers.arxiv_2106_08119.continuous_detInvSqrt_comp`,
  `Papers.arxiv_2106_08119.continuous_detInvSqrt_matrixCombo`: continuity via dominated
  convergence of the Gaussian integral.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`):
- `` & `` (L264–270, L397–417, ``):
  `detInvSqrt`, `detInvSqrt_eq_gaussian_integral`, `detInvSqrt_eq_prod_of_eigenvectors`,
  `detInvSqrt_smul_of_isSymm`, `norm_detInvSqrt_smul_of_isSymm`,
  `continuous_detInvSqrt_matrixCombo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Matrix MeasureTheory
open scoped InnerProductSpace

/-- Principal-branch inverse square-root determinant
$\det^{-1/2}(I - i S) = \prod_{j=1}^n (1 - i \lambda_j(S))^{-1/2}$ of a symmetric `n × n` real
matrix `S` (defaulting to `0` if `S` is not Hermitian). -/
noncomputable def detInvSqrt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  if hS : S.IsHermitian then
    ∏ j : Fin n, ((1 : ℂ) - Complex.I * (hS.eigenvalues j : ℂ)) ^ (-(1 / 2 : ℂ))
  else 0

/-- Definitional formula for `detInvSqrt`. -/
theorem detInvSqrt_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    detInvSqrt S = if hS : S.IsHermitian then
      ∏ j : Fin n, ((1 : ℂ) - Complex.I * (hS.eigenvalues j : ℂ)) ^ (-(1 / 2 : ℂ)) else 0 := by rfl

/-- Eigenvalue-product formula for `detInvSqrt S` when `hS : S.IsHermitian`. -/
theorem detInvSqrt_of_isHermitian {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    detInvSqrt S =
      ∏ j : Fin n, ((1 : ℂ) - Complex.I * (hS.eigenvalues j : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  rw [detInvSqrt_def]
  exact dite_eq_left_of_eq_true (eq_true hS)

/-- Eigenvalue-product formula for `detInvSqrt S` when `hS : S.IsSymm`. -/
theorem detInvSqrt_of_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    detInvSqrt S = ∏ j : Fin n,
      ((1 : ℂ) - Complex.I * ((isHermitian_iff_isSymm.mpr hS).eigenvalues j : ℂ)) ^
        (-(1 / 2 : ℂ)) :=
  detInvSqrt_of_isHermitian (isHermitian_iff_isSymm.mpr hS)

private lemma norm_one_sub_I_mul_cpow_neg_half (r : ℝ) :
    ‖((1 : ℂ) - Complex.I * (r : ℂ)) ^ (-(1 / 2 : ℂ))‖ = (1 + r ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hexp : (-(1 / 2 : ℂ)) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have hz : (1 : ℂ) - Complex.I * (r : ℂ) = ⟨1, -r⟩ := by apply Complex.ext <;> simp
  have hnorm : ‖(1 : ℂ) - Complex.I * (r : ℂ)‖ = (1 + r ^ 2) ^ (1 / 2 : ℝ) := by
    rw [hz, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_rpow]; ring_nf
  rw [hexp, Complex.norm_cpow_real, hnorm, ← Real.rpow_mul (by positivity : 0 ≤ 1 + r ^ 2)]
  norm_num

private lemma gaussian_integral_one_sub_I_mul (r : ℝ) :
    ∫ y : ℝ, Complex.exp (-(((1 : ℂ) - Complex.I * (r : ℂ)) / 2) * (y : ℂ) ^ 2) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((1 : ℂ) - Complex.I * (r : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  set z : ℂ := (1 : ℂ) - Complex.I * (r : ℂ)
  have hz_re : 0 < z.re := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro h0
    have h0re : z.re = 0 := by simp [h0]
    linarith
  have hb_re : 0 < (z / 2).re := by simp only [Complex.div_ofNat_re]; linarith
  rw [integral_gaussian_complex hb_re]
  have hdiv : (Real.pi : ℂ) / (z / 2) = ((2 * Real.pi : ℝ) : ℂ) * z⁻¹ := by
    push_cast; field_simp [hz_ne]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  have hz_inv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz_ne
  have hz_arg_le : z.arg ≤ Real.pi / 2 := Complex.arg_le_pi_div_two_iff.mpr (.inl hz_re.le)
  have hz_arg_ne : z.arg ≠ Real.pi := by linarith [Real.pi_pos]
  rw [hdiv, Complex.cpow_def_of_ne_zero (mul_ne_zero h2pi_ne hz_inv_ne),
    Complex.log_ofReal_mul h2pi_pos hz_inv_ne, Complex.ofReal_log h2pi_pos.le,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero h2pi_ne,
    ← Complex.cpow_def_of_ne_zero hz_inv_ne, Complex.inv_cpow z (1 / 2 : ℂ) hz_arg_ne,
    ← Complex.cpow_neg]

private lemma integrable_exp_neg_half_norm_sq {n : ℕ} :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2 / 2))) volume := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin n → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin n → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
  rw [← hmp.integrable_comp_emb hemb]
  have hfun : ((fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2 / 2))) ∘
      @WithLp.toLp 2 (Fin n → ℝ)) =
      fun y : Fin n → ℝ ↦ ∏ j : Fin n, Real.exp (-(1 / 2 : ℝ) * y j ^ 2) := by
    ext y
    simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      ← Real.exp_sum, Finset.sum_div]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)

private lemma norm_cexp_quadEval_sub_half_norm_sq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Complex.exp ((Complex.I / 2) * (quadEval S x : ℂ) - ((‖x‖ ^ 2 / 2 : ℝ) : ℂ))‖ =
      Real.exp (-(‖x‖ ^ 2 / 2)) := by
  rw [Complex.norm_exp]; congr 1; rw [Complex.sub_re, Complex.ofReal_re]
  have him : ((Complex.I / 2) * (quadEval S x : ℂ)).re = 0 := by simp [Complex.mul_re]
  linarith

/-- For every `n × n` real matrix `S`, `x ↦ exp ((I / 2) * quadEval S x - ‖x‖ ^ 2 / 2)` is Bochner
integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_cexp_quadEval_sub_half_norm_sq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((Complex.I / 2) * (quadEval S x : ℂ) - ((‖x‖ ^ 2 / 2 : ℝ) : ℂ))) volume := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((Complex.I / 2) * (quadEval S x : ℂ) - ((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp <|
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_quadEval S))).sub
        (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).div_const 2))
  exact integrable_exp_neg_half_norm_sq.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_cexp_quadEval_sub_half_norm_sq S x).le)

private lemma gaussian_integral_eq_prod_of_eigenvectors {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    (heig : ∀ j, S.toEuclideanLin (e j) = μ j • e j) :
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp ((Complex.I / 2) * (quadEval S x : ℂ) - ((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) =
      ∏ j : Fin n, ((1 : ℂ) - Complex.I * (μ j : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  let me : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans e.measurableEquiv.symm
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.trans
      e.measurePreserving_measurableEquiv.symm
  rw [← hmp.integral_comp']
  have hme_apply : ∀ y : Fin n → ℝ, me y = ∑ j : Fin n, y j • e j := fun y ↦
    (e.sum_repr_symm (WithLp.toLp 2 y)).symm
  have hnorm_me : ∀ y : Fin n → ℝ, ‖me y‖ ^ 2 = ∑ j : Fin n, y j ^ 2 := fun y ↦ by
    change ‖e.repr.symm (WithLp.toLp 2 y)‖ ^ 2 = ∑ j : Fin n, y j ^ 2
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hquad_me : ∀ y : Fin n → ℝ, quadEval S (me y) = ∑ j : Fin n, μ j * y j ^ 2 := fun y ↦ by
    rw [hme_apply, quadEval_def, map_sum]
    have hlin : ∑ j : Fin n, S.toEuclideanLin (y j • e j) = ∑ j : Fin n, (y j * μ j) • e j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, heig j, smul_smul]
    rw [hlin, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    calc ∑ k : Fin n, ⟪(y j * μ j) • e j, y k • e k⟫_ℝ
      _ = ∑ k : Fin n, (y j * μ j) * (y k * (if j = k then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [real_inner_smul_left, real_inner_smul_right,
              orthonormal_iff_ite.mp e.orthonormal j k]
      _ = (y j * μ j) * y j := by simp
      _ = μ j * y j ^ 2 := by ring
  have hintegrand : ∀ y : Fin n → ℝ,
      Complex.exp ((Complex.I / 2) * (quadEval S (me y) : ℂ) - ((‖me y‖ ^ 2 / 2 : ℝ) : ℂ)) =
        ∏ j : Fin n,
          Complex.exp (-(((1 : ℂ) - Complex.I * (μ j : ℂ)) / 2) * (y j : ℂ) ^ 2) := fun y ↦ by
    rw [hquad_me y, hnorm_me y, ← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hintegrand]
  rw [integral_fintype_prod_volume_eq_prod
    (fun j (t : ℝ) ↦ Complex.exp (-(((1 : ℂ) - Complex.I * (μ j : ℂ)) / 2) * (t : ℂ) ^ 2))]
  simp_rw [gaussian_integral_one_sub_I_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← mul_assoc]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow : ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
      (((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ n = 1 := by
    rw [← Complex.cpow_mul_nat, ← Complex.cpow_add _ _ h2pi_ne]
    have hexp0 : -(n : ℂ) / 2 + 1 / 2 * (n : ℂ) = 0 := by ring
    rw [hexp0, Complex.cpow_zero]
  rw [hpow, one_mul]

/-- Gaussian characteristic-function integral representation of `detInvSqrt S` for any symmetric
`n × n` real matrix `S`:
$$\det^{-1/2}(I - i S) = (2 \pi)^{-n/2} \int_{\mathbb{R}^n}
  \exp\left(\frac{i}{2} \langle S x, x \rangle - \frac{\lVert x \rVert^2}{2}\right) dx.$$ -/
theorem detInvSqrt_eq_gaussian_integral {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) :
    detInvSqrt S = ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp ((Complex.I / 2) * (quadEval S x : ℂ) - ((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  let hH : S.IsHermitian := isHermitian_iff_isSymm.mpr hS
  rw [detInvSqrt_of_isHermitian hH]
  refine (gaussian_integral_eq_prod_of_eigenvectors hH.eigenvectorBasis hH.eigenvalues ?_).symm
  intro j
  apply WithLp.ofLp_injective 2
  simpa only [toLpLin_apply, WithLp.ofLp_smul] using hH.mulVec_eigenvectorBasis j

/-- Basis-independent eigenvalue product formula for `detInvSqrt S` along any orthonormal
eigenvector basis `(e, μ)` of `S.toEuclideanLin`. -/
theorem detInvSqrt_eq_prod_of_eigenvectors {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : Fin n → ℝ) (heig : ∀ j, S.toEuclideanLin (e j) = μ j • e j) :
    detInvSqrt S = ∏ j : Fin n, ((1 : ℂ) - Complex.I * (μ j : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  rw [detInvSqrt_eq_gaussian_integral hS, gaussian_integral_eq_prod_of_eigenvectors e μ heig]

/-- Basis-independent norm formula `‖detInvSqrt S‖ = ∏ j, (1 + μ j ^ 2) ^ (-1/4)` along any
orthonormal eigenvector basis `(e, μ)` of `S.toEuclideanLin`. -/
theorem norm_detInvSqrt_eq_prod_of_eigenvectors {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : Fin n → ℝ) (heig : ∀ j, S.toEuclideanLin (e j) = μ j • e j) :
    ‖detInvSqrt S‖ = ∏ j : Fin n, (1 + μ j ^ 2) ^ (-(1 / 4 : ℝ)) := by
  rw [detInvSqrt_eq_prod_of_eigenvectors hS e μ heig, norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ norm_one_sub_I_mul_cpow_neg_half (μ j)

/-- Eigenvalue product formula for `detInvSqrt (τ • S)` when `hS : S.IsHermitian`. -/
theorem detInvSqrt_smul_of_isHermitian {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (τ : ℝ) :
    detInvSqrt (τ • S) = ∏ j : Fin n,
      ((1 : ℂ) - Complex.I * ((τ * hS.eigenvalues j : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) := by
  refine detInvSqrt_eq_prod_of_eigenvectors (hS.isSymm.smul τ) hS.eigenvectorBasis
    (fun j ↦ τ * hS.eigenvalues j) fun j ↦ ?_
  apply WithLp.ofLp_injective 2
  rw [toLpLin_apply, smul_mulVec, hS.mulVec_eigenvectorBasis j, WithLp.ofLp_smul, smul_smul]

/-- Eigenvalue product formula for `detInvSqrt (τ • S)` when `hS : S.IsSymm`. -/
theorem detInvSqrt_smul_of_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (τ : ℝ) :
    detInvSqrt (τ • S) = ∏ j : Fin n,
      ((1 : ℂ) - Complex.I * ((τ * (isHermitian_iff_isSymm.mpr hS).eigenvalues j : ℝ) : ℂ)) ^
        (-(1 / 2 : ℂ)) :=
  detInvSqrt_smul_of_isHermitian (isHermitian_iff_isSymm.mpr hS) τ

/-- Norm of `detInvSqrt (τ • S)` in terms of the eigenvalues of `S` when `hS : S.IsHermitian`. -/
theorem norm_detInvSqrt_smul_of_isHermitian {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (τ : ℝ) :
    ‖detInvSqrt (τ • S)‖ =
      ∏ j : Fin n, (1 + hS.eigenvalues j ^ 2 * τ ^ 2) ^ (-(1 / 4 : ℝ)) := by
  rw [detInvSqrt_smul_of_isHermitian hS τ, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_one_sub_I_mul_cpow_neg_half]; congr 1; ring

/-- Norm of `detInvSqrt (τ • S)` in terms of the eigenvalues of `S` when `hS : S.IsSymm`. -/
theorem norm_detInvSqrt_smul_of_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (τ : ℝ) :
    ‖detInvSqrt (τ • S)‖ = ∏ j : Fin n,
      (1 + (isHermitian_iff_isSymm.mpr hS).eigenvalues j ^ 2 * τ ^ 2) ^ (-(1 / 4 : ℝ)) :=
  norm_detInvSqrt_smul_of_isHermitian (isHermitian_iff_isSymm.mpr hS) τ

/-- At `S = 0`, `detInvSqrt 0 = 1`. -/
@[simp, grind =] theorem detInvSqrt_zero {n : ℕ} :
    detInvSqrt (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa using detInvSqrt_smul_of_isSymm (isSymm_zero (n := Fin n) (α := ℝ)) 0

/-- Norm of `detInvSqrt S` in terms of the eigenvalues of `S` when `hS : S.IsHermitian`. -/
theorem norm_detInvSqrt_of_isHermitian {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) :
    ‖detInvSqrt S‖ = ∏ j : Fin n, (1 + hS.eigenvalues j ^ 2) ^ (-(1 / 4 : ℝ)) := by
  simpa using norm_detInvSqrt_smul_of_isHermitian hS 1

/-- Norm of `detInvSqrt S` in terms of the eigenvalues of `S` when `hS : S.IsSymm`. -/
theorem norm_detInvSqrt_of_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    ‖detInvSqrt S‖ =
      ∏ j : Fin n, (1 + (isHermitian_iff_isSymm.mpr hS).eigenvalues j ^ 2) ^ (-(1 / 4 : ℝ)) :=
  norm_detInvSqrt_of_isHermitian (isHermitian_iff_isSymm.mpr hS)

/-- For every symmetric matrix `S`, `0 < ‖detInvSqrt S‖`. -/
theorem norm_detInvSqrt_pos_of_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    0 < ‖detInvSqrt S‖ := by
  rw [norm_detInvSqrt_of_isSymm hS]
  exact Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _

/-- For every symmetric matrix `S`, `detInvSqrt S ≠ 0`. -/
theorem detInvSqrt_ne_zero_of_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    detInvSqrt S ≠ 0 := norm_pos_iff.mp (norm_detInvSqrt_pos_of_isSymm hS)

/-- Unconditional upper bound `‖detInvSqrt S‖ ≤ 1` for every `n × n` real matrix `S`. -/
theorem norm_detInvSqrt_le_one {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    ‖detInvSqrt S‖ ≤ 1 := by
  by_cases hS : S.IsHermitian
  · rw [norm_detInvSqrt_of_isHermitian hS]
    exact (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨by positivity,
        (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg (hS.eigenvalues j)])
          (by norm_num)).trans_eq (Real.one_rpow _)⟩).2
  · rw [detInvSqrt_def, dite_eq_right_of_eq_false (eq_false hS), norm_zero]
    exact zero_le_one

/-- Continuity of `x ↦ detInvSqrt (g x)` along any continuous family `g` of symmetric matrices on a
first-countable topological space `X`. -/
theorem continuous_detInvSqrt_comp {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {n : ℕ} {g : X → Matrix (Fin n) (Fin n) ℝ} (hg : Continuous g) (hSymm : ∀ x, (g x).IsSymm) :
    Continuous fun x ↦ detInvSqrt (g x) := by
  have heq : (fun t : X ↦ detInvSqrt (g t)) = fun t : X ↦
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp ((Complex.I / 2) * (quadEval (g t) x : ℂ) - ((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) :=
    funext fun t ↦ detInvSqrt_eq_gaussian_integral (hSymm t)
  rw [heq]
  refine continuous_const.mul <|
    MeasureTheory.continuous_of_dominated ?_ ?_ integrable_exp_neg_half_norm_sq ?_
  · exact fun t ↦ (integrable_cexp_quadEval_sub_half_norm_sq (g t)).aestronglyMeasurable
  · exact fun t ↦ Filter.Eventually.of_forall
      fun x ↦ (norm_cexp_quadEval_sub_half_norm_sq (g t) x).le
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hquad_cont : Continuous fun t : X ↦ quadEval (g t) x := by
      have hdot : (fun t : X ↦ quadEval (g t) x) =
          fun t : X ↦ ∑ i : Fin n, x.ofLp i * ∑ j : Fin n, g t i j * x.ofLp j := by
        ext t; exact quadEval_eq_dotProduct_mulVec (g t) x
      rw [hdot]; fun_prop
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp hquad_cont)).sub continuous_const)

/-- For any `m`-tuple `A` of symmetric `n × n` real matrices,
`t ↦ detInvSqrt (matrixCombo A t)` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_detInvSqrt_matrixCombo {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) :
    Continuous fun t : EuclideanSpace ℝ (Fin m) ↦ detInvSqrt (matrixCombo A t) :=
  continuous_detInvSqrt_comp (continuous_matrixCombo A) (isSymm_matrixCombo hA)

end Papers.arxiv_2106_08119

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Adamska, Łukasz Bielak, Joanna
   Janczura, Agnieszka Wyłomańska, "On the distribution of the product of two continuous random
   variables with an application to electricity market transactions. Finite and
   infinite-variance case", arXiv:2111.13487v1, https://arxiv.org/abs/2111.13487. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Distributions.MultivariateAsymmetricLaplace
public import PaperLib.Probability.Kernel.BivariateDensity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2111_13487.GeneralProduct
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.MultivariateLogNormal.Basic
public import TauCeti.Probability.Distributions.MultivariateLogNormal.PDF

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.MultivariateLogNormal.Moments
import TauCeti.Probability.Moments.Covariance

/-!
# Products of Finite-Variance Random Variables: Bivariate Gaussian and Log-Normal

This module formalizes Section 2 (§2.1 Gaussian distribution and §2.1.1 Log-normal distribution) of
Adamska–Bielak–Janczura–Wyłomańska (`arXiv:2111.13487`) under standard Lean axioms.

## Main declarations

* Bivariate Gaussian carrier, density, marginals, independence, and `ρ = ±1` boundary:
  `bivMean`, `bivGaussCov`, `bivGaussPDFReal`, `bivGaussCov_posDef`, `bivGaussCov_posSemidef`,
  `multivariateGaussianPDFReal_bivGauss`, `hasBivariatePDF_of_hasLaw_bivGauss`,
  `hasLaw_fst_of_hasLaw_bivGauss`, `hasLaw_snd_of_hasLaw_bivGauss`,
  `indepFun_of_hasLaw_bivGauss_iff`, `bivGaussPDFReal_zero_corr`,
  `hasLaw_div_mul_chiSquared_of_linear`, `hasLaw_sq_chiSquared_of_stdGaussian`,
  `ae_eq_mul_of_hasLaw_bivGauss_one`, `ae_eq_neg_mul_of_hasLaw_bivGauss_neg_one`.
* Centered bivariate Gaussian product density and variance-gamma / GAL identification:
  `gaussProductPDFReal`, `rohatgiProductPDF_bivGauss_zero`,
  `map_mul_eq_withDensity_bivGauss_zero`, `hasPDF_mul_bivGauss_zero`,
  `pdf_mul_bivGauss_zero_ae_eq`, `varianceGammaPDFReal`,
  `gaussProductPDFReal_eq_varianceGammaPDFReal`,
  `gaussProductPDFReal_eq_genAsymmetricLaplacePDFReal`.
* General bivariate Gaussian product moments (Craig formulas):
  `integral_mul_bivGauss`, `variance_mul_bivGauss`, `integral_mul_bivGauss_zero_ne_zero`,
  `integral_mul_bivGauss_zero_corr`, `variance_mul_bivGauss_eq_prod_iff`.
* Bivariate log-normal representation, covariance, density, independence, and product closure:
  `bivLogNormalPDFReal`, `hasLaw_exp_bivGauss`, `hasLaw_fst_of_hasLaw_bivLogNormal`,
  `hasLaw_snd_of_hasLaw_bivLogNormal`, `covariance_bivLogNormal`,
  `multivariateLogNormalPDFReal_bivLogNormal`, `hasBivariatePDF_of_hasLaw_bivLogNormal`,
  `indepFun_of_hasLaw_bivLogNormal_iff`, `bivLogNormalPDFReal_zero_corr`,
  `hasLaw_mul_bivLogNormal`, `hasPDF_mul_bivLogNormal`, `pdf_mul_bivLogNormal_ae_eq`,
  `logNormalProductPDFReal_eq`.

## Source correspondence

* `main.tex` (`arXiv:2111.13487`), Section 2:
  - §2.1 Eq. (4) (`main.tex:268-276`): bivariate Gaussian carrier,
    density, zero-correlation independence, factorization, and `ρ = ±1` chi-squared remark.
  - §2.1 Eq. (5) and variance-gamma remark (`main.tex:278-291`): centered product
    density via `K_0` and `VG(1, ρ σX σY, σX σY √(1 - ρ²), 0)` / 1D GAL identification.
  - §2.1 Craig moments (Eqs. (6)–(7), `main.tex:296-305`): product mean, variance, and parameter
    corollaries.
  - §2.1.1 Eqs. (8), (9), (11), and product law/density (Eq. (12), `main.tex:317-362`):
    bivariate log-normal representation, covariance (Eq. (10)), PDF, independence,
    product log-normality (all `|ρ| ≤ 1`), and explicit density.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_13487

/-! ### 1. Bivariate Gaussian Carrier, Density, Marginals, Independence, and `ρ = ±1` -/

/-- Bivariate mean vector `(μX, μY)` in `EuclideanSpace ℝ (Fin 2)`. -/
def bivMean (μX μY : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μX, μY]

/-- Definitional unfolding of `bivMean`. -/
theorem bivMean_def (μX μY : ℝ) : bivMean μX μY = WithLp.toLp 2 ![μX, μY] := by rfl

/-- First coordinate of `bivMean μX μY`. -/
@[simp]
theorem bivMean_zero (μX μY : ℝ) : bivMean μX μY 0 = μX := by rfl

/-- Second coordinate of `bivMean μX μY`. -/
@[simp]
theorem bivMean_one (μX μY : ℝ) : bivMean μX μY 1 = μY := by rfl

/-- Bivariate Gaussian covariance matrix with standard deviations `σX, σY` and correlation `ρ`. -/
def bivGaussCov (σX σY ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σX ^ 2, ρ * σX * σY; ρ * σX * σY, σY ^ 2]

/-- Definitional unfolding of `bivGaussCov`. -/
theorem bivGaussCov_def (σX σY ρ : ℝ) :
    bivGaussCov σX σY ρ = !![σX ^ 2, ρ * σX * σY; ρ * σX * σY, σY ^ 2] := by rfl

/-- `(0, 0)` entry of `bivGaussCov`. -/
@[simp]
theorem bivGaussCov_zero_zero (σX σY ρ : ℝ) : bivGaussCov σX σY ρ 0 0 = σX ^ 2 := by rfl

/-- `(0, 1)` entry of `bivGaussCov`. -/
@[simp]
theorem bivGaussCov_zero_one (σX σY ρ : ℝ) : bivGaussCov σX σY ρ 0 1 = ρ * σX * σY := by rfl

/-- `(1, 0)` entry of `bivGaussCov`. -/
@[simp]
theorem bivGaussCov_one_zero (σX σY ρ : ℝ) : bivGaussCov σX σY ρ 1 0 = ρ * σX * σY := by rfl

/-- `(1, 1)` entry of `bivGaussCov`. -/
@[simp]
theorem bivGaussCov_one_one (σX σY ρ : ℝ) : bivGaussCov σX σY ρ 1 1 = σY ^ 2 := by rfl

/-- Determinant of the bivariate Gaussian covariance matrix. -/
theorem bivGaussCov_det (σX σY ρ : ℝ) :
    (bivGaussCov σX σY ρ).det = σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2) := by
  simp only [bivGaussCov_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Symmetry (`IsHermitian`) of the bivariate Gaussian covariance matrix. -/
theorem bivGaussCov_isHermitian (σX σY ρ : ℝ) : (bivGaussCov σX σY ρ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bivGaussCov_def]

private lemma bivGaussCov_quadForm (σX σY ρ : ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (bivGaussCov σX σY ρ *ᵥ x) =
      (σX * x 0 + ρ * σY * x 1) ^ 2 + (1 - ρ ^ 2) * (σY * x 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, bivGaussCov_zero_zero,
    bivGaussCov_zero_one, bivGaussCov_one_zero, bivGaussCov_one_one]
  ring

/-- The bivariate Gaussian covariance matrix is positive semidefinite whenever `|ρ| ≤ 1`. -/
theorem bivGaussCov_posSemidef (σX σY : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivGaussCov σX σY ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨bivGaussCov_isHermitian σX σY ρ, fun x ↦ ?_⟩
  rw [bivGaussCov_quadForm]
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hρ2 (sq_nonneg _))

/-- The bivariate Gaussian covariance matrix is positive definite for `0 < σX`, `0 < σY`, and
`|ρ| < 1`. -/
theorem bivGaussCov_posDef {σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) :
    (bivGaussCov σX σY ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨bivGaussCov_isHermitian σX σY ρ, fun x hx ↦ ?_⟩
  rw [bivGaussCov_quadForm]
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx1]
    linarith [sq_pos_of_ne_zero (mul_ne_zero hσX.ne' hx0)]
  · linarith [sq_nonneg (σX * x 0 + ρ * σY * x 1),
      mul_pos hρ2 (sq_pos_of_ne_zero (mul_ne_zero hσY.ne' hx1))]

private lemma bivGaussCov_inv {σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) :
    (bivGaussCov σX σY ρ)⁻¹ =
      (1 - ρ ^ 2)⁻¹ • !![(σX ^ 2)⁻¹, -ρ / (σX * σY); -ρ / (σX * σY), (σY ^ 2)⁻¹] := by
  have hρ2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bivGaussCov_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hσX.ne', hσY.ne', hρ2] <;> ring

/-- Real-valued probability density function of the bivariate Gaussian distribution with means
`μX, μY`, standard deviations `σX, σY`, and correlation `ρ`. -/
def bivGaussPDFReal (μX μY σX σY ρ x y : ℝ) : ℝ :=
  Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
    ((x - μX) ^ 2 / σX ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
      (y - μY) ^ 2 / σY ^ 2)) /
    (2 * Real.pi * σX * σY * √(1 - ρ ^ 2))

/-- Definitional unfolding of `bivGaussPDFReal`. -/
theorem bivGaussPDFReal_def (μX μY σX σY ρ x y : ℝ) :
    bivGaussPDFReal μX μY σX σY ρ x y =
      Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
        ((x - μX) ^ 2 / σX ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
          (y - μY) ^ 2 / σY ^ 2)) /
        (2 * Real.pi * σX * σY * √(1 - ρ ^ 2)) := by rfl

/-- Strict positivity of `bivGaussPDFReal` for `0 < σX`, `0 < σY`, `|ρ| < 1`. -/
theorem bivGaussPDFReal_pos (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (x y : ℝ) :
    0 < bivGaussPDFReal μX μY σX σY ρ x y := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  rw [bivGaussPDFReal_def]
  exact div_pos (Real.exp_pos _) (by positivity)

/-- Nonnegativity of `bivGaussPDFReal` for `0 < σX`, `0 < σY`, `|ρ| < 1`. -/
theorem bivGaussPDFReal_nonneg (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (x y : ℝ) :
    0 ≤ bivGaussPDFReal μX μY σX σY ρ x y :=
  (bivGaussPDFReal_pos μX μY hσX hσY hρ x y).le

/-- Exact agreement between `TauCeti.Probability.multivariateGaussianPDFReal` and
`bivGaussPDFReal` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem multivariateGaussianPDFReal_bivGauss (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (x y : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (bivMean μX μY) (bivGaussCov σX σY ρ)
        (WithLp.toLp 2 ![x, y]) =
      bivGaussPDFReal μX μY σX σY ρ x y := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, bivGaussPDFReal_def]
  dsimp only
  have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [show -(Fintype.card (Fin 2) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hdet : (bivGaussCov σX σY ρ).det ^ (-(1 : ℝ) / 2) = (σX * σY * √(1 - ρ ^ 2))⁻¹ := by
    rw [bivGaussCov_det, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      show σX ^ 2 * σY ^ 2 * (1 - ρ ^ 2) = (σX * σY) ^ 2 * (1 - ρ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hσX hσY).le]
  have hquad :
      ⟪WithLp.toLp 2 ![x, y] - bivMean μX μY,
          (bivGaussCov σX σY ρ)⁻¹.toEuclideanLin (WithLp.toLp 2 ![x, y] - bivMean μX μY)⟫ =
        (1 - ρ ^ 2)⁻¹ *
          ((x - μX) ^ 2 / σX ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
            (y - μY) ^ 2 / σY ^ 2) := by
    rw [bivGaussCov_inv hσX hσY hρ]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, bivMean_zero, bivMean_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hσX.ne', hσY.ne', hρ2.ne']
    ring
  rw [hpi, hdet, hquad]
  have hexp :
      -((1 - ρ ^ 2)⁻¹ *
          ((x - μX) ^ 2 / σX ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
            (y - μY) ^ 2 / σY ^ 2)) / 2 =
        -(1 / (2 * (1 - ρ ^ 2))) *
          ((x - μX) ^ 2 / σX ^ 2 - 2 * ρ * ((x - μX) / σX) * ((y - μY) / σY) +
            (y - μY) ^ 2 / σY ^ 2) := by
    field_simp [hρ2.ne']
  rw [hexp, div_eq_mul_inv]
  ring

/-- A bivariate Gaussian random vector with `0 < σX`, `0 < σY`, `|ρ| < 1` admits the bivariate
Lebesgue density `bivGaussPDFReal μX μY σX σY ρ`. -/
theorem hasBivariatePDF_of_hasLaw_bivGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hV_meas : Measurable V)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasBivariatePDF (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P (bivGaussPDFReal μX μY σX σY ρ) := by
  have hdens : multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ) =
      volume.withDensity fun w ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
        (bivMean μX μY) (bivGaussCov σX σY ρ) w) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (bivGaussCov_posDef hσX hσY hρ),
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hb := hasBivariatePDF_of_hasLaw_euclidean hV_meas
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _)
    ⟨hV.aemeasurable, hV.map_eq.trans hdens⟩
  have hfun : (fun x y : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal
      (bivMean μX μY) (bivGaussCov σX σY ρ) (WithLp.toLp 2 ![x, y])) =
      bivGaussPDFReal μX μY σX σY ρ := by
    ext x y; exact multivariateGaussianPDFReal_bivGauss μX μY hσX hσY hρ x y
  rwa [hfun] at hb

private lemma hasLaw_eval_bivGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P)
    (q : EuclideanSpace ℝ (Fin 2)) (m' v' : ℝ) (hv' : 0 ≤ v')
    (hm : ⟪q, bivMean μX μY⟫ = m') (hv : ⟪q, (bivGaussCov σX σY ρ).toEuclideanLin q⟫ = v') :
    HasLaw (fun ω ↦ ⟪q, V ω⟫) (gaussianReal m' (NNReal.mk v' hv')) P := by
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian (bivMean μX μY) q
    (bivGaussCov_posSemidef σX σY hρ)
  have hnn : v'.toNNReal = NNReal.mk v' hv' := by ext; exact Real.coe_toNNReal v' hv'
  rw [hm, hv, hnn] at hmap
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, w⟫) :=
    (continuous_const.inner continuous_id).measurable
  refine ⟨hmeas.comp_aemeasurable hV.aemeasurable, ?_⟩
  rw [show (fun ω ↦ ⟪q, V ω⟫) = (fun w ↦ ⟪q, w⟫) ∘ V from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hV.aemeasurable, hV.map_eq, hmap]

/-- First marginal of a bivariate Gaussian vector is Gaussian with mean `μX` and variance `σX²`. -/
theorem hasLaw_fst_of_hasLaw_bivGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasLaw (fun ω ↦ V ω 0) (gaussianReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P := by
  have h := hasLaw_eval_bivGauss hρ hV (WithLp.toLp 2 ![1, 0]) μX (σX ^ 2) (sq_nonneg σX)
    (by simp [PiLp.inner_apply, Fin.sum_univ_two])
    (by simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  exact h.congr (Eventually.of_forall fun ω ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])

/-- Second marginal of a bivariate Gaussian vector is Gaussian with mean `μY` and variance `σY²`. -/
theorem hasLaw_snd_of_hasLaw_bivGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasLaw (fun ω ↦ V ω 1) (gaussianReal μY (NNReal.mk (σY ^ 2) (sq_nonneg σY))) P := by
  have h := hasLaw_eval_bivGauss hρ hV (WithLp.toLp 2 ![0, 1]) μY (σY ^ 2) (sq_nonneg σY)
    (by simp [PiLp.inner_apply, Fin.sum_univ_two])
    (by simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  exact h.congr (Eventually.of_forall fun ω ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])

/-- For a bivariate Gaussian vector with positive standard deviations, independence of the two
coordinates is equivalent to zero correlation `ρ = 0`. -/
theorem indepFun_of_hasLaw_bivGauss_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    IndepFun (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P ↔ ρ = 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let B : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
  have hiff := TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    (bivGaussCov_posSemidef σX σY hρ) hV A B
  let e : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ w 0
  let eInv : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 ![r]
  have he_meas : Measurable e := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have heInv_meas : Measurable eInv :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_id)
  have hA_eval : ∀ w : EuclideanSpace ℝ (Fin 2), e (A.toEuclideanLin w) = w 0 := fun w ↦ by
    simp [e, A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hB_eval : ∀ w : EuclideanSpace ℝ (Fin 2), e (B.toEuclideanLin w) = w 1 := fun w ↦ by
    simp [e, B, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hA_inv : ∀ w : EuclideanSpace ℝ (Fin 2), eInv (w 0) = A.toEuclideanLin w := fun w ↦ by
    ext i; fin_cases i; simp [eInv, A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hB_inv : ∀ w : EuclideanSpace ℝ (Fin 2), eInv (w 1) = B.toEuclideanLin w := fun w ↦ by
    ext i; fin_cases i; simp [eInv, B, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hind_eq : IndepFun (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P ↔
      IndepFun (fun ω ↦ A.toEuclideanLin (V ω)) (fun ω ↦ B.toEuclideanLin (V ω)) P :=
    ⟨fun h ↦ by simpa only [Function.comp_def, hA_inv, hB_inv] using h.comp heInv_meas heInv_meas,
     fun h ↦ by simpa only [Function.comp_def, hA_eval, hB_eval] using h.comp he_meas he_meas⟩
  have hmat : A * bivGaussCov σX σY ρ * Bᵀ = 0 ↔ ρ = 0 := by
    constructor
    · intro h0
      have h00 : (A * bivGaussCov σX σY ρ * Bᵀ) 0 0 = 0 := by rw [h0]; rfl
      simp only [A, B, bivGaussCov_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h00
      have hprod : ρ * σX * σY = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hσY.ne')).resolve_right hσX.ne'
    · intro hρ0
      ext i j; fin_cases i; fin_cases j
      simp [A, B, bivGaussCov_def, hρ0, Matrix.mul_apply, Fin.sum_univ_two]
  exact hind_eq.trans (hiff.trans hmat)

/-- At `ρ = 0`, the bivariate Gaussian density factors into the product of the two marginal
univariate Gaussian densities. -/
theorem bivGaussPDFReal_zero_corr (μX μY : ℝ) {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (x y : ℝ) :
    bivGaussPDFReal μX μY σX σY 0 x y =
      gaussianPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)) x *
        gaussianPDFReal μY (NNReal.mk (σY ^ 2) (sq_nonneg σY)) y := by
  rw [bivGaussPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_mk, sq, zero_mul, sub_zero, Real.sqrt_one, mul_one, mul_zero]
  have hsqrtX : √(2 * Real.pi * (σX * σX)) = √(2 * Real.pi) * σX := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self hσX.le]
  have hsqrtY : √(2 * Real.pi * (σY * σY)) = √(2 * Real.pi) * σY := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self hσY.le]
  rw [hsqrtX, hsqrtY]
  have hdenom :
      (√(2 * Real.pi) * σX)⁻¹ * (√(2 * Real.pi) * σY)⁻¹ = (2 * Real.pi * σX * σY)⁻¹ := by
    rw [← mul_inv]
    congr 1
    calc
      √(2 * Real.pi) * σX * (√(2 * Real.pi) * σY)
          = (√(2 * Real.pi) * √(2 * Real.pi)) * σX * σY := by ring
      _ = 2 * Real.pi * σX * σY := by rw [Real.mul_self_sqrt (by positivity)]
  have hexp :
      -(1 / 2) * ((x - μX) * (x - μX) / (σX * σX) + (y - μY) * (y - μY) / (σY * σY)) =
        -((x - μX) * (x - μX)) / (2 * (σX * σX)) +
          -((y - μY) * (y - μY)) / (2 * (σY * σY)) := by
    field_simp [hσX.ne', hσY.ne']; ring
  rw [hexp, Real.exp_add, div_eq_mul_inv, ← hdenom]
  ring

/-- Boundary case `Y = a * X` (`a ≠ 0`): if `X ~ N(0, σX²)` (`0 < σX`), then the rescaled product
`(X * Y) / (a * σX²)` has the chi-squared distribution with one degree of freedom. -/
theorem hasLaw_div_mul_chiSquared_of_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {σX a : ℝ} (hσX : 0 < σX) (ha : a ≠ 0)
    (hX : HasLaw X (gaussianReal 0 (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P)
    (hY : Y =ᵐ[P] fun ω ↦ a * X ω) :
    HasLaw (fun ω ↦ (X ω * Y ω) / (a * σX ^ 2)) (TauCeti.Probability.chiSquaredMeasure 1) P := by
  have hstd : HasLaw (fun ω ↦ σX⁻¹ * X ω) (gaussianReal 0 1) P := by
    have hmap := TauCeti.Probability.gaussianReal_map_const_add_const_mul
      0 (NNReal.mk (σX ^ 2) (sq_nonneg σX)) 0 σX⁻¹
    have hv : NNReal.mk (σX⁻¹ ^ 2) (sq_nonneg σX⁻¹) * NNReal.mk (σX ^ 2) (sq_nonneg σX) = 1 := by
      ext; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]; field_simp [hσX.ne']
    rw [mul_zero, add_zero, hv] at hmap
    refine ⟨(measurable_const_mul σX⁻¹).comp_aemeasurable hX.aemeasurable, ?_⟩
    have hlin : Measurable (fun x : ℝ ↦ 0 + σX⁻¹ * x) := by fun_prop
    rw [show (fun ω ↦ σX⁻¹ * X ω) = (fun x ↦ 0 + σX⁻¹ * x) ∘ X by ext ω; simp,
      ← AEMeasurable.map_map_of_aemeasurable hlin.aemeasurable hX.aemeasurable,
      hX.map_eq, hmap]
  have hsq : HasLaw (fun ω ↦ (σX⁻¹ * X ω) ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    refine ⟨(continuous_pow 2).measurable.comp_aemeasurable hstd.aemeasurable, ?_⟩
    rw [show (fun ω ↦ (σX⁻¹ * X ω) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ σX⁻¹ * X ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable
        (continuous_pow 2).measurable.aemeasurable hstd.aemeasurable,
      hstd.map_eq, TauCeti.Probability.gaussianReal_map_sq]
  refine hsq.congr ?_
  filter_upwards [hY] with ω hω
  rw [hω]
  field_simp [hσX.ne', ha]

/-- Standard specialization: if `X ~ N(0, 1)`, then `X * X` has law `chiSquaredMeasure 1`. -/
theorem hasLaw_sq_chiSquared_of_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ X ω * X ω) (TauCeti.Probability.chiSquaredMeasure 1) P := by
  have h1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; norm_num
  have h := hasLaw_div_mul_chiSquared_of_linear (a := 1) zero_lt_one one_ne_zero
    (h1.symm ▸ hX) (Eventually.of_forall fun ω ↦ by ring)
  simpa only [one_pow, mul_one, div_one] using h

private lemma ae_eq_linear_of_hasLaw_bivGauss_boundary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY s : ℝ}
    (hσX : 0 < σX) (hs : s = 1 ∨ s = -1)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY s)) P) :
    (fun ω ↦ V ω 1) =ᵐ[P] fun ω ↦ (s * (σY / σX)) * V ω 0 := by
  have hρ : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(s * (σY / σX)), 1]
  have hq_var : ⟪q, (bivGaussCov σX σY s).toEuclideanLin q⟫ = 0 := by
    simp only [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, bivGaussCov_zero_zero, bivGaussCov_zero_one,
      bivGaussCov_one_zero, bivGaussCov_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hcalc :
        (σX ^ 2 * -(s * (σY / σX)) + s * σX * σY * 1) * -(s * (σY / σX)) +
          (s * σX * σY * -(s * (σY / σX)) + σY ^ 2 * 1) * 1 =
        (1 - s ^ 2) * σY ^ 2 := by
      field_simp [hσX.ne']; ring
    rw [hcalc, hs2]; ring
  have hlaw := hasLaw_eval_bivGauss hρ hV q 0 0 le_rfl
    (by simp [q, PiLp.inner_apply, Fin.sum_univ_two]) hq_var
  have hdirac : P.map (fun ω ↦ ⟪q, V ω⟫) = Measure.dirac 0 := by
    simpa only [show NNReal.mk 0 le_rfl = 0 from rfl, gaussianReal_zero_var] using hlaw.map_eq
  have hm : (P.map (fun ω ↦ ⟪q, V ω⟫)) {0}ᶜ = 0 := by
    rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]; simp
  rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl] at hm
  have hae : ∀ᵐ ω ∂P, ⟪q, V ω⟫ = 0 := ae_iff.mpr hm
  filter_upwards [hae] with ω hω
  simp only [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hω
  linarith

/-- Degenerate boundary `ρ = 1`: a centered bivariate Gaussian vector satisfies
`V ω 1 = (σY / σX) * V ω 0` almost surely. -/
theorem ae_eq_mul_of_hasLaw_bivGauss_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY : ℝ} (hσX : 0 < σX)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY 1)) P) :
    (fun ω ↦ V ω 1) =ᵐ[P] fun ω ↦ (σY / σX) * V ω 0 := by
  simpa only [one_mul] using ae_eq_linear_of_hasLaw_bivGauss_boundary hσX (Or.inl rfl) hV

/-- Degenerate boundary `ρ = -1`: a centered bivariate Gaussian vector satisfies
`V ω 1 = -(σY / σX) * V ω 0` almost surely. -/
theorem ae_eq_neg_mul_of_hasLaw_bivGauss_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY : ℝ} (hσX : 0 < σX)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY (-1))) P) :
    (fun ω ↦ V ω 1) =ᵐ[P] fun ω ↦ -(σY / σX) * V ω 0 := by
  simpa only [neg_one_mul] using ae_eq_linear_of_hasLaw_bivGauss_boundary hσX (Or.inr rfl) hV

/-! ### 2. Product of Central Bivariate Gaussian and Variance-Gamma Identification -/

/-- Real-valued probability density function of the product `Z = X * Y` of a centered bivariate
Gaussian vector `(X, Y)` with standard deviations `σX, σY` and correlation `ρ`. -/
def gaussProductPDFReal (σX σY ρ z : ℝ) : ℝ :=
  (Real.pi * σX * σY * √(1 - ρ ^ 2))⁻¹ *
    Real.exp (ρ * z / (σX * σY * (1 - ρ ^ 2))) *
    Real.besselK 0 (|z| / (σX * σY * (1 - ρ ^ 2)))

/-- Definitional unfolding of `gaussProductPDFReal`. -/
theorem gaussProductPDFReal_def (σX σY ρ z : ℝ) :
    gaussProductPDFReal σX σY ρ z =
      (Real.pi * σX * σY * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (ρ * z / (σX * σY * (1 - ρ ^ 2))) *
        Real.besselK 0 (|z| / (σX * σY * (1 - ρ ^ 2))) := by rfl

/-- Nonnegativity of `gaussProductPDFReal` for `0 < σX`, `0 < σY`, `|ρ| < 1`. -/
theorem gaussProductPDFReal_nonneg {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (z : ℝ) :
    0 ≤ gaussProductPDFReal σX σY ρ z := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  rw [gaussProductPDFReal_def]
  have hbK : 0 ≤ Real.besselK 0 (|z| / (σX * σY * (1 - ρ ^ 2))) := by
    by_cases hz : z = 0
    · simp only [hz, abs_zero, zero_div, Real.besselK_def]
      rw [integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos 0 le_rfl)]
    · exact (Real.besselK_pos 0 (div_pos (abs_pos.mpr hz) (by positivity))).le
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.exp_pos _).le) hbK

/-- Measurability of `gaussProductPDFReal σX σY ρ`. -/
theorem measurable_gaussProductPDFReal (σX σY ρ : ℝ) :
    Measurable (gaussProductPDFReal σX σY ρ) := by
  have hbK_meas : Measurable (Real.besselK 0) := by
    rw [funext (Real.besselK_def 0)]
    exact (show Continuous fun q : ℝ × ℝ ↦
        Real.exp (-q.1 * Real.cosh q.2) * Real.cosh (0 * q.2) by fun_prop)
      |>.stronglyMeasurable.integral_prod_right.measurable
  rw [funext (gaussProductPDFReal_def σX σY ρ)]
  exact (measurable_const.mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_id).div_const _))).mul
    (hbK_meas.comp (continuous_abs.measurable.div_const _))

/-- Evaluation of the Rohatgi product integral for a centered bivariate Gaussian density:
for `0 < σX`, `0 < σY`, `|ρ| < 1`, and `z ≠ 0`, `rohatgiProductPDF` reduces via the
Basset–Macdonald representation to `gaussProductPDFReal`. -/
theorem rohatgiProductPDF_bivGauss_zero {σX σY ρ z : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hz : z ≠ 0) :
    rohatgiProductPDF (bivGaussPDFReal 0 0 σX σY ρ) z = gaussProductPDFReal σX σY ρ z := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  set c : ℝ := |z| / (σX * σY * (1 - ρ ^ 2)) with hc_def
  set a : ℝ := σY / (|z| * σX) with ha_def
  set C : ℝ := (2 * Real.pi * σX * σY * √(1 - ρ ^ 2))⁻¹ *
      Real.exp (ρ * z / (σX * σY * (1 - ρ ^ 2))) with hC_def
  have hc : 0 < c := by positivity
  have ha : 0 < a := by positivity
  let g : ℝ → ℝ := fun x ↦ |x|⁻¹ * Real.exp (-(c / 2) * (a * x ^ 2 + (a * x ^ 2)⁻¹))
  let h : ℝ → ℝ := fun u ↦ u ^ ((0 : ℝ) - 1) * Real.exp (-(c / 2) * (u + u⁻¹))
  let φ : ℝ → ℝ := fun x ↦ a * x ^ 2
  have hslice : ∀ x : ℝ, x ≠ 0 →
      |x|⁻¹ * bivGaussPDFReal 0 0 σX σY ρ x (z / x) = C * g x := by
    intro x hx
    rw [bivGaussPDFReal_def, hC_def]
    have harg :
        -(1 / (2 * (1 - ρ ^ 2))) *
          ((x - 0) ^ 2 / σX ^ 2 - 2 * ρ * ((x - 0) / σX) * ((z / x - 0) / σY) +
            (z / x - 0) ^ 2 / σY ^ 2) =
          ρ * z / (σX * σY * (1 - ρ ^ 2)) + (-(c / 2) * (a * x ^ 2 + (a * x ^ 2)⁻¹)) := by
      rw [hc_def, ha_def]
      field_simp [hσX.ne', hσY.ne', hρ2.ne', hx, hz_pos.ne']
      nlinarith [sq_abs z]
    rw [harg, Real.exp_add, div_eq_mul_inv]; dsimp only [g]; ring
  have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * a * x) (Ioi 0) x := fun x _ ↦
    (((hasDerivAt_pow 2 x).const_mul a).congr_deriv (by ring)).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ ha.ne' hxy
    nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, φ]
    refine ⟨by rintro ⟨x, hx, rfl⟩; positivity, fun hu ↦ ⟨√(u / a), Real.sqrt_pos.mpr
      (div_pos hu ha), by rw [Real.sq_sqrt (div_pos hu ha).le]; field_simp [ha.ne']⟩⟩
  have h_pull_eq : ∀ x ∈ Ioi (0 : ℝ), |2 * a * x| • h (φ x) = 2 * g x := by
    intro x hx
    have hx' : 0 < x := hx
    simp only [h, g, φ, smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * a * x),
      abs_of_pos hx', zero_sub, Real.rpow_neg_one]
    field_simp [ha.ne', hx'.ne']
  have h_basset_int : IntegrableOn h (Ioi (0 : ℝ)) := Real.integrableOn_bassetMacdonald 0 hc
  have h_pull_int : IntegrableOn (fun x ↦ |2 * a * x| • h (φ x)) (Ioi (0 : ℝ)) := by
    rw [← hφ_img] at h_basset_int
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj h).mp h_basset_int
  have hg_Ioi_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    have h2 : IntegrableOn (fun x ↦ (2 : ℝ)⁻¹ * (2 * g x)) (Ioi (0 : ℝ)) :=
      (h_pull_int.congr_fun h_pull_eq measurableSet_Ioi).const_mul (2 : ℝ)⁻¹
    exact h2.congr_fun (fun x _ ↦ by ring) measurableSet_Ioi
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hg_Iic_int : IntegrableOn g (Iic (0 : ℝ)) := by
    have hcomp := (hmp.integrableOn_comp_preimage measurableEmbedding_neg (s := Ioi 0)).mpr
      hg_Ioi_int
    rw [hpre] at hcomp
    exact (hcomp.congr_fun (fun x _ ↦ by simp [g]) measurableSet_Iio).congr_set_ae
      Iio_ae_eq_Iic.symm
  have h_Ioi_val : 2 * ∫ x in Ioi (0 : ℝ), g x = 2 * Real.besselK 0 c := by
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj h
    rw [hφ_img, setIntegral_congr_fun measurableSet_Ioi h_pull_eq, integral_const_mul] at hchg
    dsimp only [h] at hchg
    linarith [Real.besselK_eq_basset_integral 0 hc]
  have h_Iio_val : ∫ x in Iio (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g x := by
    have hcomp := hmp.setIntegral_preimage_emb measurableEmbedding_neg g (Ioi (0 : ℝ))
    rw [hpre] at hcomp
    exact (setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by simp [g]).trans hcomp
  have hg_tot : ∫ x : ℝ, g x = 2 * Real.besselK 0 c := by
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hg_Iic_int hg_Ioi_int
    rw [← setIntegral_congr_set Iio_ae_eq_Iic, h_Iio_val] at hsplit
    linarith
  rw [rohatgiProductPDF_def]
  have hae : (fun x : ℝ ↦ |x|⁻¹ * bivGaussPDFReal 0 0 σX σY ρ x (z / x)) =ᵐ[volume]
      fun x : ℝ ↦ C * g x := by
    filter_upwards [volume.ae_ne 0] with x hx; exact hslice x hx
  rw [integral_congr_ae hae, integral_const_mul, hg_tot, hC_def, gaussProductPDFReal_def, hc_def]
  field_simp [Real.pi_ne_zero, hσX.ne', hσY.ne', (Real.sqrt_pos.mpr hρ2).ne']

/-- Law of the product `V ω 0 * V ω 1` of a centered bivariate Gaussian vector as a density
measure with respect to Lebesgue measure. -/
theorem map_mul_eq_withDensity_bivGauss_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hV_meas : Measurable V)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P) :
    P.map (fun ω ↦ V ω 0 * V ω 1) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (gaussProductPDFReal σX σY ρ z)) := by
  rw [HasBivariatePDF.map_mul_eq_withDensity (hasBivariatePDF_of_hasLaw_bivGauss hσX hσY hρ
    hV_meas hV)]
  refine withDensity_congr_ae ?_
  filter_upwards [volume.ae_ne 0] with z hz
  rw [rohatgiProductPDF_bivGauss_zero hσX hσY hρ hz]

/-- The product of coordinates of a centered bivariate Gaussian vector admits a Lebesgue density. -/
theorem hasPDF_mul_bivGauss_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hV_meas : Measurable V)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P) :
    HasPDF (fun ω ↦ V ω 0 * V ω 1) P volume :=
  HasBivariatePDF.hasPDF_mul (hasBivariatePDF_of_hasLaw_bivGauss hσX hσY hρ hV_meas hV)

/-- Almost-everywhere identification of `MeasureTheory.pdf (V · 0 * V · 1) P` with
`gaussProductPDFReal σX σY ρ`. -/
theorem pdf_mul_bivGauss_zero_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hV_meas : Measurable V)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P) :
    pdf (fun ω ↦ V ω 0 * V ω 1) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (gaussProductPDFReal σX σY ρ z) := by
  have hb := hasBivariatePDF_of_hasLaw_bivGauss hσX hσY hρ hV_meas hV
  filter_upwards [HasBivariatePDF.pdf_mul_ae_eq hb, volume.ae_ne 0] with z hz_pdf hz0
  rw [hz_pdf, rohatgiProductPDF_bivGauss_zero hσX hσY hρ hz0]

/-- Real-valued probability density function of the variance-gamma distribution
`VG(r, θ, σt, μt)` (Gaunt parameterization). -/
def varianceGammaPDFReal (r θ σt μt v : ℝ) : ℝ :=
  Real.exp (θ / σt ^ 2 * (v - μt)) / (σt * √Real.pi * Real.Gamma (r / 2)) *
    (|v - μt| / (2 * √(θ ^ 2 + σt ^ 2))) ^ ((r - 1) / 2) *
    Real.besselK ((r - 1) / 2) (√(θ ^ 2 + σt ^ 2) / σt ^ 2 * |v - μt|)

/-- Definitional unfolding of `varianceGammaPDFReal`. -/
theorem varianceGammaPDFReal_def (r θ σt μt v : ℝ) :
    varianceGammaPDFReal r θ σt μt v =
      Real.exp (θ / σt ^ 2 * (v - μt)) / (σt * √Real.pi * Real.Gamma (r / 2)) *
        (|v - μt| / (2 * √(θ ^ 2 + σt ^ 2))) ^ ((r - 1) / 2) *
        Real.besselK ((r - 1) / 2) (√(θ ^ 2 + σt ^ 2) / σt ^ 2 * |v - μt|) := by rfl

/-- Identification of the centered bivariate Gaussian product density as the variance-gamma
density `VG(1, ρ σX σY, σX σY √(1 - ρ²), 0)`. -/
theorem gaussProductPDFReal_eq_varianceGammaPDFReal {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (z : ℝ) :
    gaussProductPDFReal σX σY ρ z =
      varianceGammaPDFReal 1 (ρ * σX * σY) (σX * σY * √(1 - ρ ^ 2)) 0 z := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  rw [gaussProductPDFReal_def, varianceGammaPDFReal_def]
  have hsq : (σX * σY * √(1 - ρ ^ 2)) ^ 2 = (σX * σY) ^ 2 * (1 - ρ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hρ2.le]
  have hsqrt_sum : √((ρ * σX * σY) ^ 2 + (σX * σY * √(1 - ρ ^ 2)) ^ 2) = σX * σY := by
    rw [hsq, show (ρ * σX * σY) ^ 2 + (σX * σY) ^ 2 * (1 - ρ ^ 2) = (σX * σY) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hσX hσY).le]
  rw [hsqrt_sum, hsq, sub_zero, sub_self, zero_div, Real.rpow_zero, mul_one]
  have hexp_arg : ρ * σX * σY / ((σX * σY) ^ 2 * (1 - ρ ^ 2)) * z =
      ρ * z / (σX * σY * (1 - ρ ^ 2)) := by field_simp [hσX.ne', hσY.ne', hρ2.ne']
  have hb_arg : σX * σY / ((σX * σY) ^ 2 * (1 - ρ ^ 2)) * |z| =
      |z| / (σX * σY * (1 - ρ ^ 2)) := by field_simp [hσX.ne', hσY.ne', hρ2.ne']
  have hdenom : σX * σY * √(1 - ρ ^ 2) * √Real.pi * Real.Gamma (1 / 2) =
      Real.pi * σX * σY * √(1 - ρ ^ 2) := by
    rw [Real.Gamma_one_half_eq]
    calc
      σX * σY * √(1 - ρ ^ 2) * √Real.pi * √Real.pi
          = (√Real.pi * √Real.pi) * σX * σY * √(1 - ρ ^ 2) := by ring
      _ = Real.pi * σX * σY * √(1 - ρ ^ 2) := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  rw [hexp_arg, hb_arg, hdenom, div_eq_mul_inv]
  ring

/-- Identification of the centered bivariate Gaussian product density with the 1-dimensional
generalized asymmetric Laplace density (`lam = 1/2`). -/
theorem gaussProductPDFReal_eq_genAsymmetricLaplacePDFReal {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (z : ℝ) :
    gaussProductPDFReal σX σY ρ z =
      ProbabilityTheory.multivariateGenAsymmetricLaplacePDFReal
        (WithLp.toLp 2 ![2 * ρ * σX * σY]) !![2 * (σX * σY) ^ 2 * (1 - ρ ^ 2)]
        (1 / 2) (WithLp.toLp 2 ![z]) := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  set s : ℝ := 2 * (σX * σY) ^ 2 * (1 - ρ ^ 2) with hs_def
  have hs : 0 < s := by positivity
  have hS : (!![s] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    exact (mul_pos (sq_pos_of_ne_zero hx0) hs).trans_eq (by ring)
  have hS_inv : (!![s] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![s⁻¹] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hs.ne'])
  rw [ProbabilityTheory.multivariateGenAsymmetricLaplacePDFReal_of_posDef _ hS (by norm_num)]
  dsimp only
  rw [gaussProductPDFReal_def, hS_inv]
  have hdot_xμ : (WithLp.toLp 2 ![z]).ofLp ⬝ᵥ !![s⁻¹] *ᵥ (WithLp.toLp 2 ![2 * ρ * σX * σY]).ofLp =
      ρ * z / (σX * σY * (1 - ρ ^ 2)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, hs_def]
    field_simp [hσX.ne', hσY.ne', hρ2.ne']
  have hqx : (WithLp.toLp 2 ![z]).ofLp ⬝ᵥ !![s⁻¹] *ᵥ (WithLp.toLp 2 ![z]).ofLp = z ^ 2 / s := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]; ring
  have hqμ : (WithLp.toLp 2 ![2 * ρ * σX * σY]).ofLp ⬝ᵥ !![s⁻¹] *ᵥ
      (WithLp.toLp 2 ![2 * ρ * σX * σY]).ofLp = (2 * ρ * σX * σY) ^ 2 / s := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]; ring
  rw [show (Fintype.card (Fin 1) : ℝ) = 1 by norm_num,
    show (!![s] : Matrix (Fin 1) (Fin 1) ℝ).det = s by simp,
    hdot_xμ, hqx, hqμ, show (1 / 2 : ℝ) / 2 - 1 / 4 = 0 by norm_num,
    show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]
  have hb_arg : √((2 + (2 * ρ * σX * σY) ^ 2 / s) * (z ^ 2 / s)) =
      |z| / (σX * σY * (1 - ρ ^ 2)) := by
    have hinside : (2 + (2 * ρ * σX * σY) ^ 2 / s) * (z ^ 2 / s) =
        (|z| / (σX * σY * (1 - ρ ^ 2))) ^ 2 := by
      rw [hs_def, div_pow, sq_abs]; field_simp [hσX.ne', hσY.ne', hρ2.ne']; ring
    rw [hinside, Real.sqrt_sq (by positivity)]
  have hdenom : (2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.Gamma (1 / 2) * s ^ ((1 : ℝ) / 2) =
      2 * Real.pi * σX * σY * √(1 - ρ ^ 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq, hs_def,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (mul_pos hσX hσY).le]
    calc
      √2 * √Real.pi * √Real.pi * (√2 * (σX * σY) * √(1 - ρ ^ 2))
          = (√2 * √2) * (√Real.pi * √Real.pi) * σX * σY * √(1 - ρ ^ 2) := by ring
      _ = 2 * Real.pi * σX * σY * √(1 - ρ ^ 2) := by
        rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt Real.pi_pos.le]
  rw [hb_arg, hdenom]
  field_simp [Real.pi_ne_zero, hσX.ne', hσY.ne', (Real.sqrt_pos.mpr hρ2).ne']

/-! ### 3. General Bivariate Gaussian Product Moments (Craig Formulas) -/

private lemma integrable_bivGauss_sub_pow (m : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) ^ a * (x 1 - m 1) ^ b)
      (multivariateGaussian m S) := by
  simpa [Fin.prod_univ_two] using
    TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian m m S ![a, b]

private lemma memLp_two_eval_bivGauss (m : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2 (multivariateGaussian m S) := by
  have hsq :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i ^ 2) (multivariateGaussian m S) := by
    have h0 := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian m 0 S
      (fun j ↦ if j = i then 2 else 0)
    refine h0.congr (Eventually.of_forall fun x ↦ ?_)
    fin_cases i <;> simp
  exact (memLp_two_iff_integrable_sq
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).aestronglyMeasurable).mpr hsq

private lemma integral_bivGauss_sub_odd (m : EuclideanSpace ℝ (Fin 2))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (a b : ℕ) (hodd : Odd (a + b)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (x 0 - m 0) ^ a * (x 1 - m 1) ^ b ∂multivariateGaussian m S =
      0 := by
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (2 : ℝ) • m + (-1 : ℝ) • z
  have hT_meas : Measurable T := by fun_prop
  have hmap : (multivariateGaussian m S).map T = multivariateGaussian m S := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian m hS ((2 : ℝ) • m) (-1)
    rw [show (2 : ℝ) • m + (-1 : ℝ) • m = m by ext i; simp; ring,
      show (-1 : ℝ) ^ 2 • S = S by norm_num] at h
    exact h
  have hneg : ∀ z : EuclideanSpace ℝ (Fin 2),
      (T z 0 - m 0) ^ a * (T z 1 - m 1) ^ b = -((z 0 - m 0) ^ a * (z 1 - m 1) ^ b) := by
    intro z
    rw [show T z 0 - m 0 = (-1 : ℝ) * (z 0 - m 0) by simp [T]; ring,
      show T z 1 - m 1 = (-1 : ℝ) * (z 1 - m 1) by simp [T]; ring, mul_pow, mul_pow]
    calc
      (-1 : ℝ) ^ a * (z 0 - m 0) ^ a * ((-1 : ℝ) ^ b * (z 1 - m 1) ^ b)
          = (-1 : ℝ) ^ (a + b) * ((z 0 - m 0) ^ a * (z 1 - m 1) ^ b) := by rw [pow_add]; ring
      _ = -((z 0 - m 0) ^ a * (z 1 - m 1) ^ b) := by rw [hodd.neg_one_pow]; ring
  have hmeas_map :
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) ^ a * (x 1 - m 1) ^ b)
        ((multivariateGaussian m S).map T) := by
    rw [hmap]
    exact (integrable_bivGauss_sub_pow m S a b).aestronglyMeasurable
  have hI :
      ∫ x, (x 0 - m 0) ^ a * (x 1 - m 1) ^ b ∂multivariateGaussian m S =
        -(∫ x, (x 0 - m 0) ^ a * (x 1 - m 1) ^ b ∂multivariateGaussian m S) := by
    conv_lhs => rw [← hmap]
    rw [integral_map hT_meas.aemeasurable hmeas_map]
    simp_rw [hneg]
    rw [integral_neg]
  linarith

private lemma integral_bivGauss_sub_mul_sub (m : EuclideanSpace ℝ (Fin 2))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (x i - m i) * (x j - m j) ∂multivariateGaussian m S =
      S i j := by
  let μ := multivariateGaussian m S
  have hi : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i - m i) 2 μ :=
    (memLp_two_eval_bivGauss m S i).sub (memLp_const (m i))
  have hj : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j - m j) 2 μ :=
    (memLp_two_eval_bivGauss m S j).sub (memLp_const (m j))
  have hmean : ∀ k : Fin 2, ∫ x, (x k - m k) ∂μ = 0 := fun k ↦ by
    rw [integral_sub ((memLp_two_eval_bivGauss m S k).integrable one_le_two) (integrable_const _),
      TauCeti.Probability.integral_eval_multivariateGaussian, integral_const, probReal_univ,
      one_smul, sub_self]
  have hcov : cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x i - m i,
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x j - m j; μ] = S i j := by
    rw [covariance_sub_const_left ((memLp_two_eval_bivGauss m S i).integrable one_le_two),
      covariance_sub_const_right ((memLp_two_eval_bivGauss m S j).integrable one_le_two),
      ← TauCeti.covMatrix_apply, TauCeti.Probability.covMatrix_multivariateGaussian m hS]
  rw [← hcov, covariance_eq_sub hi hj]
  change (∫ x, (x i - m i) * (x j - m j) ∂μ) =
    (∫ x, (x i - m i) * (x j - m j) ∂μ) - (∫ x, (x i - m i) ∂μ) * (∫ x, (x j - m j) ∂μ)
  rw [hmean i, hmean j]
  ring

/-- Expectation of the product of coordinates of a general bivariate Gaussian vector
(`E[X * Y] = μX * μY + ρ * σX * σY`). -/
theorem integral_mul_bivGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    ∫ ω, V ω 0 * V ω 1 ∂P = μX * μY + ρ * σX * σY := by
  let m := bivMean μX μY
  let S := bivGaussCov σX σY ρ
  let μ := multivariateGaussian m S
  have hS : S.PosSemidef := bivGaussCov_posSemidef σX σY hρ
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hcomp : (∫ ω, V ω 0 * V ω 1 ∂P) = ∫ x, x 0 * x 1 ∂μ :=
    hV.integral_comp hcont.aestronglyMeasurable
  have hcov : cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0,
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1; μ] = ρ * σX * σY := by
    rw [← TauCeti.covMatrix_apply, TauCeti.Probability.covMatrix_multivariateGaussian m hS]
    rfl
  rw [covariance_eq_sub (memLp_two_eval_bivGauss m S 0) (memLp_two_eval_bivGauss m S 1)] at hcov
  change (∫ x, x 0 * x 1 ∂μ) - (∫ x, x 0 ∂μ) * (∫ x, x 1 ∂μ) = ρ * σX * σY at hcov
  have h0 : ∫ x, x 0 ∂μ = μX := TauCeti.Probability.integral_eval_multivariateGaussian m S 0
  have h1 : ∫ x, x 1 ∂μ = μY := TauCeti.Probability.integral_eval_multivariateGaussian m S 1
  rw [h0, h1] at hcov
  linarith

/-- Variance of the product of coordinates of a general bivariate Gaussian vector
(`Var(X * Y) = σX² μY² + σY² μX² + σX² σY² + 2 ρ μX μY σX σY + ρ² σX² σY²`). -/
theorem variance_mul_bivGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    Var[fun ω ↦ V ω 0 * V ω 1; P] =
      σX ^ 2 * μY ^ 2 + σY ^ 2 * μX ^ 2 + σX ^ 2 * σY ^ 2 +
        2 * ρ * μX * μY * σX * σY + ρ ^ 2 * σX ^ 2 * σY ^ 2 := by
  let m := bivMean μX μY
  let S := bivGaussCov σX σY ρ
  let μ := multivariateGaussian m S
  have hS : S.PosSemidef := bivGaussCov_posSemidef σX σY hρ
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hvar_map : Var[fun ω ↦ V ω 0 * V ω 1; P] = Var[fun x ↦ x 0 * x 1; μ] := by
    rw [show μ = P.map V from hV.map_eq.symm,
      variance_map hcont.measurable.aemeasurable hV.aemeasurable]; rfl
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (x 0 - m 0) * (x 1 - m 1) + μY * (x 0 - m 0) + μX * (x 1 - m 1)
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - m 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - m 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub continuous_const
    exact ((h0.mul h1).add (continuous_const.mul h0)).add (continuous_const.mul h1)
  rw [hvar_map, show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) = fun x ↦ g x + μX * μY by
      ext x; simp only [g, m, bivMean_zero, bivMean_one]; ring,
    variance_add_const hg_cont.aestronglyMeasurable]
  have h22 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2) μ :=
    integrable_bivGauss_sub_pow m S 2 2
  have h20 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) ^ 2) μ := by
    simpa only [pow_zero, mul_one] using integrable_bivGauss_sub_pow m S 2 0
  have h02 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 - m 1) ^ 2) μ := by
    simpa only [pow_zero, one_mul] using integrable_bivGauss_sub_pow m S 0 2
  have h21 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) ^ 2 * (x 1 - m 1)) μ := by
    simpa only [pow_one] using integrable_bivGauss_sub_pow m S 2 1
  have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) * (x 1 - m 1) ^ 2) μ := by
    simpa only [pow_one] using integrable_bivGauss_sub_pow m S 1 2
  have h11 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) * (x 1 - m 1)) μ := by
    simpa only [pow_one] using integrable_bivGauss_sub_pow m S 1 1
  have h10 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0)) μ := by
    simpa only [pow_one, pow_zero, mul_one] using integrable_bivGauss_sub_pow m S 1 0
  have h01 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 - m 1)) μ := by
    simpa only [pow_one, pow_zero, one_mul] using integrable_bivGauss_sub_pow m S 0 1
  have hg2_expand : ∀ x : EuclideanSpace ℝ (Fin 2),
      g x ^ 2 = (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2 + μY ^ 2 * (x 0 - m 0) ^ 2 +
        μX ^ 2 * (x 1 - m 1) ^ 2 + (2 * μY) * ((x 0 - m 0) ^ 2 * (x 1 - m 1)) +
        (2 * μX) * ((x 0 - m 0) * (x 1 - m 1) ^ 2) + (2 * μX * μY) * ((x 0 - m 0) * (x 1 - m 1)) :=
    fun x ↦ by dsimp only [g]; ring
  have hg_a : Integrable (fun x ↦ (x 0 - m 0) * (x 1 - m 1) + μY * (x 0 - m 0)) μ :=
    h11.add (h10.const_mul μY)
  have hs1 : Integrable (fun x ↦ (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2 +
      μY ^ 2 * (x 0 - m 0) ^ 2) μ := h22.add (h20.const_mul _)
  have hs2 : Integrable (fun x ↦ (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2 +
      μY ^ 2 * (x 0 - m 0) ^ 2 + μX ^ 2 * (x 1 - m 1) ^ 2) μ := hs1.add (h02.const_mul _)
  have hs3 : Integrable (fun x ↦ (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2 +
      μY ^ 2 * (x 0 - m 0) ^ 2 + μX ^ 2 * (x 1 - m 1) ^ 2 +
      (2 * μY) * ((x 0 - m 0) ^ 2 * (x 1 - m 1))) μ := hs2.add (h21.const_mul _)
  have hs4 : Integrable (fun x ↦ (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2 +
      μY ^ 2 * (x 0 - m 0) ^ 2 + μX ^ 2 * (x 1 - m 1) ^ 2 +
      (2 * μY) * ((x 0 - m 0) ^ 2 * (x 1 - m 1)) +
      (2 * μX) * ((x 0 - m 0) * (x 1 - m 1) ^ 2)) μ := hs3.add (h12.const_mul _)
  have hg2_int : Integrable (fun x ↦ g x ^ 2) μ := by
    simp_rw [hg2_expand]; exact hs4.add (h11.const_mul _)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mpr hg2_int)]
  change (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 = _
  have hint_g : ∫ x, g x ∂μ = ρ * σX * σY := by
    dsimp only [g]
    rw [integral_add hg_a (h01.const_mul μX), integral_add h11 (h10.const_mul μY),
      integral_const_mul, integral_const_mul, integral_bivGauss_sub_mul_sub m hS 0 1,
      show ∫ x, (x 0 - m 0) ∂μ = 0 by
        simpa only [pow_one, pow_zero, mul_one] using integral_bivGauss_sub_odd m hS 1 0 ⟨0, rfl⟩,
      show ∫ x, (x 1 - m 1) ∂μ = 0 by
        simpa only [pow_one, pow_zero, one_mul] using integral_bivGauss_sub_odd m hS 0 1 ⟨0, rfl⟩]
    simp only [S, bivGaussCov_zero_one]; ring
  have hint_22 : ∫ x, (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2 ∂μ =
      σX ^ 2 * σY ^ 2 + 2 * ρ ^ 2 * σX ^ 2 * σY ^ 2 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - m 0) ^ 2 * (x 1 - m 1) ^ 2) =
        fun x ↦ (x 0 - m 0) * (x 0 - m 0) * (x 1 - m 1) * (x 1 - m 1) by ext x; ring,
      TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian m hS 0 0 1 1]
    simp only [S, bivGaussCov_zero_zero, bivGaussCov_zero_one, bivGaussCov_one_one]; ring
  have hint_g2 : ∫ x, g x ^ 2 ∂μ =
      (σX ^ 2 * σY ^ 2 + 2 * ρ ^ 2 * σX ^ 2 * σY ^ 2) +
        μY ^ 2 * σX ^ 2 + μX ^ 2 * σY ^ 2 + 2 * μX * μY * (ρ * σX * σY) := by
    simp_rw [hg2_expand]
    rw [integral_add hs4 (h11.const_mul _), integral_add hs3 (h12.const_mul _),
      integral_add hs2 (h21.const_mul _), integral_add hs1 (h02.const_mul _),
      integral_add h22 (h20.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hint_22,
      show ∫ x, (x 0 - m 0) ^ 2 ∂μ = σX ^ 2 by
        simpa only [sq, S, bivGaussCov_zero_zero] using integral_bivGauss_sub_mul_sub m hS 0 0,
      show ∫ x, (x 1 - m 1) ^ 2 ∂μ = σY ^ 2 by
        simpa only [sq, S, bivGaussCov_one_one] using integral_bivGauss_sub_mul_sub m hS 1 1,
      show ∫ x, (x 0 - m 0) ^ 2 * (x 1 - m 1) ∂μ = 0 by
        simpa only [pow_one] using integral_bivGauss_sub_odd m hS 2 1 ⟨1, rfl⟩,
      show ∫ x, (x 0 - m 0) * (x 1 - m 1) ^ 2 ∂μ = 0 by
        simpa only [pow_one] using integral_bivGauss_sub_odd m hS 1 2 ⟨1, rfl⟩,
      show ∫ x, (x 0 - m 0) * (x 1 - m 1) ∂μ = ρ * σX * σY by
        simpa only [S, bivGaussCov_zero_one] using integral_bivGauss_sub_mul_sub m hS 0 1]
    ring
  rw [hint_g2, hint_g]
  ring

/-- For centered bivariate Gaussian variables with `0 < σX`, `0 < σY`, and nonzero correlation
`ρ ≠ 0`, the product has strictly nonzero expectation. -/
theorem integral_mul_bivGauss_zero_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P) :
    ∫ ω, V ω 0 * V ω 1 ∂P ≠ 0 := by
  rw [integral_mul_bivGauss hρ hV]
  simp only [mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero hρ0 hσX.ne') hσY.ne'

/-- When `ρ = 0`, the expectation of the bivariate Gaussian product is `μX * μY`. -/
theorem integral_mul_bivGauss_zero_corr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY : ℝ}
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY 0)) P) :
    ∫ ω, V ω 0 * V ω 1 ∂P = μX * μY := by
  rw [integral_mul_bivGauss (by norm_num) hV]; ring

/-- The variance of the bivariate Gaussian product equals the product of the marginal variances
`σX² * σY²` if and only if both marginals are centered and uncorrelated (`μX = 0 ∧ μY = 0 ∧ ρ = 0`).
-/
theorem variance_mul_bivGauss_eq_prod_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    Var[fun ω ↦ V ω 0 * V ω 1; P] = σX ^ 2 * σY ^ 2 ↔ μX = 0 ∧ μY = 0 ∧ ρ = 0 := by
  rw [variance_mul_bivGauss hρ hV]
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  constructor
  · intro heq
    have hsum : (σX * μY + ρ * σY * μX) ^ 2 + (1 - ρ ^ 2) * (σY * μX) ^ 2 +
        (ρ * σX * σY) ^ 2 = 0 := by linarith
    have hρ_term : (ρ * σX * σY) ^ 2 = 0 := by
      linarith [sq_nonneg (σX * μY + ρ * σY * μX), mul_nonneg hρ2 (sq_nonneg (σY * μX)),
        sq_nonneg (ρ * σX * σY)]
    have hρ0 : ρ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hρ_term)).resolve_right
        hσY.ne')).resolve_right hσX.ne'
    subst hρ0
    have hμX0 : μX = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : (σY * μX) ^ 2 = 0))).resolve_left hσY.ne'
    subst hμX0
    have hμY0 : μY = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : (σX * μY) ^ 2 = 0))).resolve_left hσX.ne'
    exact ⟨rfl, hμY0, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; ring

/-- When `μX = μY = 0` and `ρ = 0`, the variance of the bivariate Gaussian product is
`σX ^ 2 * σY ^ 2`. -/
theorem variance_mul_bivGauss_zero_zero_corr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY : ℝ}
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY 0)) P) :
    Var[fun ω ↦ V ω 0 * V ω 1; P] = σX ^ 2 * σY ^ 2 := by
  rw [variance_mul_bivGauss (by norm_num) hV]; ring

/-! ### 4. Bivariate Log-Normal Distribution and Its Product -/

/-- Real-valued probability density function of the bivariate log-normal distribution with
underlying Gaussian parameters `μX, μY, σX, σY, ρ`, supported on `(0, ∞) × (0, ∞)`. -/
def bivLogNormalPDFReal (μX μY σX σY ρ x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
      ((Real.log x - μX) ^ 2 / σX ^ 2 -
        2 * ρ * ((Real.log x - μX) * (Real.log y - μY) / (σX * σY)) +
        (Real.log y - μY) ^ 2 / σY ^ 2)) /
      (2 * Real.pi * x * y * σX * σY * √(1 - ρ ^ 2))
  else 0

/-- Definitional unfolding of `bivLogNormalPDFReal`. -/
theorem bivLogNormalPDFReal_def (μX μY σX σY ρ x y : ℝ) :
    bivLogNormalPDFReal μX μY σX σY ρ x y =
      if 0 < x ∧ 0 < y then
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
          ((Real.log x - μX) ^ 2 / σX ^ 2 -
            2 * ρ * ((Real.log x - μX) * (Real.log y - μY) / (σX * σY)) +
            (Real.log y - μY) ^ 2 / σY ^ 2)) /
          (2 * Real.pi * x * y * σX * σY * √(1 - ρ ^ 2))
      else 0 := by rfl

/-- On the positive quadrant `0 < x ∧ 0 < y`, `bivLogNormalPDFReal` is the Jacobian-scaled
bivariate Gaussian density evaluated at `(log x, log y)`. -/
theorem bivLogNormalPDFReal_of_pos (μX μY σX σY ρ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bivLogNormalPDFReal μX μY σX σY ρ x y =
      bivGaussPDFReal μX μY σX σY ρ (Real.log x) (Real.log y) / (x * y) := by
  rw [bivLogNormalPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx, hy⟩).elim),
    bivGaussPDFReal_def, div_div]
  congr 1
  · congr 1; ring
  · ring

/-- Outside the positive quadrant, `bivLogNormalPDFReal` vanishes. -/
theorem bivLogNormalPDFReal_of_not_pos (μX μY σX σY ρ : ℝ) {x y : ℝ} (h : ¬ (0 < x ∧ 0 < y)) :
    bivLogNormalPDFReal μX μY σX σY ρ x y = 0 := by
  rw [bivLogNormalPDFReal_def, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]

/-- Exponential representation of the bivariate log-normal distribution: if `N` is bivariate
Gaussian, then `(exp (N · 0), exp (N · 1))` has law `multivariateLogNormalMeasure`. -/
theorem hasLaw_exp_bivGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hN : HasLaw N (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![Real.exp (N ω 0), Real.exp (N ω 1)])
      (TauCeti.Probability.multivariateLogNormalMeasure (bivMean μX μY)
        (bivGaussCov σX σY ρ)) P := by
  have h := TauCeti.Probability.hasLaw_exp_multivariateGaussian hN
  have hrew : (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ Real.exp (N ω i))) =
      fun ω ↦ WithLp.toLp 2 ![Real.exp (N ω 0), Real.exp (N ω 1)] := by
    ext ω i; fin_cases i <;> rfl
  rwa [hrew] at h

/-- First marginal of a bivariate log-normal vector has law `logNormalMeasure μX ⟨σX², _⟩`. -/
theorem hasLaw_fst_of_hasLaw_bivLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasLaw (fun ω ↦ V ω 0)
      (TauCeti.Probability.logNormalMeasure μX (NNReal.mk (σX ^ 2) (sq_nonneg σX))) P := by
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hnn : (σX ^ 2).toNNReal = NNReal.mk (σX ^ 2) (sq_nonneg σX) := by
    ext; exact Real.coe_toNNReal _ (sq_nonneg σX)
  refine ⟨hmeas.comp_aemeasurable hV.aemeasurable, ?_⟩
  rw [show (fun ω ↦ V ω 0) = (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ∘ V from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hV.aemeasurable, hV.map_eq,
    TauCeti.Probability.map_eval_multivariateLogNormalMeasure (bivMean μX μY)
      (bivGaussCov_posSemidef σX σY hρ) 0, bivMean_zero, bivGaussCov_zero_zero, hnn]

/-- Second marginal of a bivariate log-normal vector has law `logNormalMeasure μY ⟨σY², _⟩`. -/
theorem hasLaw_snd_of_hasLaw_bivLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasLaw (fun ω ↦ V ω 1)
      (TauCeti.Probability.logNormalMeasure μY (NNReal.mk (σY ^ 2) (sq_nonneg σY))) P := by
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hnn : (σY ^ 2).toNNReal = NNReal.mk (σY ^ 2) (sq_nonneg σY) := by
    ext; exact Real.coe_toNNReal _ (sq_nonneg σY)
  refine ⟨hmeas.comp_aemeasurable hV.aemeasurable, ?_⟩
  rw [show (fun ω ↦ V ω 1) = (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ∘ V from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hV.aemeasurable, hV.map_eq,
    TauCeti.Probability.map_eval_multivariateLogNormalMeasure (bivMean μX μY)
      (bivGaussCov_posSemidef σX σY hρ) 1, bivMean_one, bivGaussCov_one_one, hnn]

/-- Covariance between coordinates of a bivariate log-normal vector:
`cov(X, Y) = exp (μX + μY + (σX² + σY²) / 2) * (exp (ρ * σX * σY) - 1)`. -/
theorem covariance_bivLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    cov[fun ω ↦ V ω 0, fun ω ↦ V ω 1; P] =
      Real.exp (μX + μY + (σX ^ 2 + σY ^ 2) / 2) * (Real.exp (ρ * σX * σY) - 1) := by
  have hm0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.aemeasurable
    (μ := TauCeti.Probability.multivariateLogNormalMeasure (bivMean μX μY) (bivGaussCov σX σY ρ))
  have hm1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.aemeasurable
    (μ := TauCeti.Probability.multivariateLogNormalMeasure (bivMean μX μY) (bivGaussCov σX σY ρ))
  change cov[(fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ∘ V,
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ∘ V; P] = _
  rw [hV.covariance_comp hm0 hm1,
    TauCeti.Probability.covariance_eval_multivariateLogNormalMeasure (bivMean μX μY)
      (bivGaussCov_posSemidef σX σY hρ) 0 1,
    bivMean_zero, bivMean_one, bivGaussCov_zero_zero, bivGaussCov_one_one, bivGaussCov_zero_one]

/-- Exact agreement between `TauCeti.Probability.multivariateLogNormalPDFReal` and
`bivLogNormalPDFReal` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem multivariateLogNormalPDFReal_bivLogNormal (μX μY : ℝ) {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (x y : ℝ) :
    TauCeti.Probability.multivariateLogNormalPDFReal (bivMean μX μY) (bivGaussCov σX σY ρ)
        (WithLp.toLp 2 ![x, y]) =
      bivLogNormalPDFReal μX μY σX σY ρ x y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · have hall : ∀ i : Fin 2, 0 < (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) i := by
      intro i; fin_cases i
      · exact hxy.1
      · exact hxy.2
    rw [TauCeti.Probability.multivariateLogNormalPDFReal_of_pos _ _ hall,
      bivLogNormalPDFReal_of_pos μX μY σX σY ρ hxy.1 hxy.2,
      show (WithLp.toLp 2 fun i : Fin 2 ↦
        Real.log ((WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) i)) =
        WithLp.toLp 2 ![Real.log x, Real.log y] by ext i; fin_cases i <;> rfl,
      show (∏ i : Fin 2, (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) i) = x * y by
        simp [Fin.prod_univ_two],
      multivariateGaussianPDFReal_bivGauss μX μY hσX hσY hρ]
  · rw [TauCeti.Probability.multivariateLogNormalPDFReal_of_not_pos _ _ (fun h ↦ hxy ⟨h 0, h 1⟩),
      bivLogNormalPDFReal_of_not_pos μX μY σX σY ρ hxy]

/-- A bivariate log-normal random vector with `0 < σX`, `0 < σY`, `|ρ| < 1` admits the bivariate
Lebesgue density `bivLogNormalPDFReal μX μY σX σY ρ`. -/
theorem hasBivariatePDF_of_hasLaw_bivLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hV_meas : Measurable V)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasBivariatePDF (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P (bivLogNormalPDFReal μX μY σX σY ρ) := by
  have hdens : TauCeti.Probability.multivariateLogNormalMeasure (bivMean μX μY)
      (bivGaussCov σX σY ρ) = volume.withDensity fun w ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateLogNormalPDFReal
          (bivMean μX μY) (bivGaussCov σX σY ρ) w) := by
    rw [TauCeti.Probability.multivariateLogNormalMeasure_eq_withDensity (bivMean μX μY)
      (bivGaussCov_posDef hσX hσY hρ)]
    exact withDensity_congr_ae (Eventually.of_forall fun w ↦
      TauCeti.Probability.multivariateLogNormalPDF_def _ _ _)
  have hb := hasBivariatePDF_of_hasLaw_euclidean hV_meas
    (TauCeti.Probability.measurable_multivariateLogNormalPDFReal _ _)
    (TauCeti.Probability.multivariateLogNormalPDFReal_nonneg _ _)
    ⟨hV.aemeasurable, hV.map_eq.trans hdens⟩
  have hfun : (fun x y : ℝ ↦ TauCeti.Probability.multivariateLogNormalPDFReal
      (bivMean μX μY) (bivGaussCov σX σY ρ) (WithLp.toLp 2 ![x, y])) =
      bivLogNormalPDFReal μX μY σX σY ρ := by
    ext x y; exact multivariateLogNormalPDFReal_bivLogNormal μX μY hσX hσY hρ x y
  rwa [hfun] at hb

/-- For a bivariate log-normal vector with positive standard deviations, independence of the two
coordinates is equivalent to zero correlation `ρ = 0`. -/
theorem indepFun_of_hasLaw_bivLogNormal_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    IndepFun (fun ω ↦ V ω 0) (fun ω ↦ V ω 1) P ↔ ρ = 0 := by
  let logVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 (fun i ↦ Real.log (w i))
  have hlogVec_meas : Measurable logVec :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        Real.measurable_log.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable)
  have hN : HasLaw (logVec ∘ V)
      (multivariateGaussian (bivMean μX μY) (bivGaussCov σX σY ρ)) P := by
    refine ⟨hlogVec_meas.comp_aemeasurable hV.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hlogVec_meas.aemeasurable hV.aemeasurable,
      hV.map_eq, TauCeti.Probability.map_log_multivariateLogNormalMeasure]
  have hae_pos : ∀ᵐ ω ∂P, ∀ i : Fin 2, 0 < V ω i := by
    have hpos := TauCeti.Probability.ae_pos_multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)
    rw [← hV.map_eq] at hpos
    exact ae_of_ae_map hV.aemeasurable hpos
  constructor
  · intro hind
    exact (indepFun_of_hasLaw_bivGauss_iff hσX hσY hρ hN).mp
      (hind.comp Real.measurable_log Real.measurable_log)
  · intro hρ0
    have hexp_ind := ((indepFun_of_hasLaw_bivGauss_iff hσX hσY hρ hN).mpr hρ0).comp
      Real.continuous_exp.measurable Real.continuous_exp.measurable
    exact hexp_ind.congr
      (hae_pos.mono fun ω hω ↦ Real.exp_log (hω 0))
      (hae_pos.mono fun ω hω ↦ Real.exp_log (hω 1))

/-- At `ρ = 0`, the bivariate log-normal density factors into the product of the two marginal
univariate log-normal densities. -/
theorem bivLogNormalPDFReal_zero_corr (μX μY : ℝ) {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (x y : ℝ) :
    bivLogNormalPDFReal μX μY σX σY 0 x y =
      TauCeti.Probability.logNormalPDFReal μX (NNReal.mk (σX ^ 2) (sq_nonneg σX)) x *
        TauCeti.Probability.logNormalPDFReal μY (NNReal.mk (σY ^ 2) (sq_nonneg σY)) y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rw [bivLogNormalPDFReal_of_pos μX μY σX σY 0 hxy.1 hxy.2,
      bivGaussPDFReal_zero_corr μX μY hσX hσY,
      TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal hxy.1,
      TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal hxy.2]
    field_simp [hxy.1.ne', hxy.2.ne']
  · rw [bivLogNormalPDFReal_of_not_pos μX μY σX σY 0 hxy]
    rcases not_and_or.mp hxy with hx | hy
    · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
    · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos (not_lt.mp hy), mul_zero]

/-- Nonnegativity of the product log-variance `σX² + σY² + 2 ρ σX σY` for all `|ρ| ≤ 1`. -/
theorem bivLogNormalProdVar_nonneg (σX σY : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    0 ≤ σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY := by
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  rw [show σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY =
    (σX + ρ * σY) ^ 2 + (1 - ρ ^ 2) * σY ^ 2 by ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hρ2 (sq_nonneg _))

/-- Strict positivity of the product log-variance `σX² + σY² + 2 ρ σX σY` for `0 < σY` and
`|ρ| < 1`. -/
theorem bivLogNormalProdVar_pos (σX : ℝ) {σY ρ : ℝ} (hσY : 0 < σY) (hρ : |ρ| < 1) :
    0 < σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  rw [show σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY =
    (σX + ρ * σY) ^ 2 + (1 - ρ ^ 2) * σY ^ 2 by ring]
  linarith [sq_nonneg (σX + ρ * σY), mul_pos hρ2 (sq_pos_of_pos hσY)]

/-- Closure of bivariate log-normal distributions under coordinatewise products (valid for all
`|ρ| ≤ 1`, including the degenerate boundary cases `ρ = ±1`): `V ω 0 * V ω 1` has law
`logNormalMeasure (μX + μY) ⟨σX² + σY² + 2 ρ σX σY, _⟩`. -/
theorem hasLaw_mul_bivLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasLaw (fun ω ↦ V ω 0 * V ω 1)
      (TauCeti.Probability.logNormalMeasure (μX + μY)
        (NNReal.mk (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY)
          (bivLogNormalProdVar_nonneg σX σY hρ))) P := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hmap := TauCeti.Probability.map_prod_rpow_multivariateLogNormalMeasure
    (bivMean μX μY) q (bivGaussCov_posSemidef σX σY hρ)
  have hq_var : ⟪q, (bivGaussCov σX σY ρ).toEuclideanLin q⟫ =
      σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY := by
    simp only [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, bivGaussCov_zero_zero, bivGaussCov_zero_one,
      bivGaussCov_one_zero, bivGaussCov_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hnn : (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY).toNNReal =
      NNReal.mk (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY) (bivLogNormalProdVar_nonneg σX σY hρ) := by
    ext; exact Real.coe_toNNReal _ (bivLogNormalProdVar_nonneg σX σY hρ)
  rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, (w i) ^ (q i)) = fun w ↦ w 0 * w 1 by
      ext w; simp [q, Fin.prod_univ_two],
    show ⟪q, bivMean μX μY⟫ = μX + μY by simp [q, PiLp.inner_apply, Fin.sum_univ_two],
    hq_var, hnn] at hmap
  have hmul_meas : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  refine ⟨hmul_meas.comp_aemeasurable hV.aemeasurable, ?_⟩
  rw [show (fun ω ↦ V ω 0 * V ω 1) = (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 1) ∘ V from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmul_meas.aemeasurable hV.aemeasurable, hV.map_eq, hmap]

/-- For `0 < σY` and `|ρ| < 1`, the product of coordinates of a bivariate log-normal vector
admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_mul_bivLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσY : 0 < σY) (hρ : |ρ| < 1)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    HasPDF (fun ω ↦ V ω 0 * V ω 1) P volume := by
  have hv_ne : NNReal.mk (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY)
      (bivLogNormalProdVar_nonneg σX σY hρ.le) ≠ 0 := fun h0 ↦
    (bivLogNormalProdVar_pos σX hσY hρ).ne' (congrArg NNReal.toReal h0)
  exact TauCeti.Probability.hasPDF_of_hasLaw_logNormalMeasure hv_ne
    (hasLaw_mul_bivLogNormal hρ.le hV)

/-- Almost-everywhere identification of `MeasureTheory.pdf (V · 0 * V · 1) P` for a bivariate
log-normal vector with the univariate log-normal density `logNormalPDF`. -/
theorem pdf_mul_bivLogNormal_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {μX μY σX σY ρ : ℝ}
    (hσY : 0 < σY) (hρ : |ρ| < 1)
    (hV : HasLaw V (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX μY) (bivGaussCov σX σY ρ)) P) :
    pdf (fun ω ↦ V ω 0 * V ω 1) P volume =ᵐ[volume]
      TauCeti.Probability.logNormalPDF (μX + μY)
        (NNReal.mk (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY)
          (bivLogNormalProdVar_nonneg σX σY hρ.le)) := by
  have hv_ne : NNReal.mk (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY)
      (bivLogNormalProdVar_nonneg σX σY hρ.le) ≠ 0 := fun h0 ↦
    (bivLogNormalProdVar_pos σX hσY hρ).ne' (congrArg NNReal.toReal h0)
  exact TauCeti.Probability.pdf_eq_logNormalPDF_of_hasLaw_logNormalMeasure hv_ne
    (hasLaw_mul_bivLogNormal hρ.le hV)

/-- Explicit closed-form expression on `(0, ∞)` for the real-valued Lebesgue density of the
bivariate log-normal product. -/
theorem logNormalProductPDFReal_eq (μX μY σX σY : ℝ) {ρ z : ℝ} (hρ : |ρ| ≤ 1) (hz : 0 < z) :
    TauCeti.Probability.logNormalPDFReal (μX + μY)
        (NNReal.mk (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY)
          (bivLogNormalProdVar_nonneg σX σY hρ)) z =
      (√(2 * Real.pi * (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY)) * z)⁻¹ *
        Real.exp (-(1 / 2) *
          ((Real.log z - μX - μY) ^ 2 / (σX ^ 2 + σY ^ 2 + 2 * ρ * σX * σY))) := by
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hz]
  simp only [NNReal.coe_mk]
  congr 1
  · congr 1; ring
  · congr 1
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring

end Papers.arxiv_2111_13487

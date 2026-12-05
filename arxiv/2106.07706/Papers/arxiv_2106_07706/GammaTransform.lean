module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2106_07706.Defs

import PaperLib.Probability.Cdf.Basic
import PaperLib.Probability.Distributions.ChiSquaredLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Nonlinear Gamma-Gaussian Transformation Properties and Uncertain-Spectrum Expectations

Analytical, probabilistic, and asymptotic properties of the nonlinear Gamma-Gaussian quantile
transformation `h(b; α) = F_α⁻¹(F(b))` and entrywise moments of the random matrix field under
uncertain spectral parameters for Christian Soize, *Stochastic elliptic operators defined by
non-gaussian random fields with uncertain spectrum* (`arXiv:2106.07706v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.stdNormalCdf_eq_integral`,
  `Papers.arxiv_2106_07706.gammaCdf_eq_integral`, `Papers.arxiv_2106_07706.gammaTransform_pos`,
  `Papers.arxiv_2106_07706.gammaTransform_le_two_mul_add_sq`: integral representations,
  positivity, monotonicity, continuity, and quadratic bound `h(b; α) ≤ 2α + b²` for `α > 3`.
* `Papers.arxiv_2106_07706.hasLaw_gammaTransform_gaussian`,
  `Papers.arxiv_2106_07706.integral_gammaTransform_gaussian`,
  `Papers.arxiv_2106_07706.integral_gammaTransform_of_isGaussian_normalized`: unit-rate Gamma
  law and exact mean `α` under normalized Gaussian inputs.
* `Papers.arxiv_2106_07706.exists_nonGaussian_normalized_integral_gammaTransform_eq`,
  `Papers.arxiv_2106_07706.exists_nonGaussian_normalized_integral_gammaTransform_ne`,
  `Papers.arxiv_2106_07706.tendsto_integral_gammaTransform_div_atTop`: non-Gaussian moment
  counterexample, sharp existential non-equality, and universal `E{h(𝒢; α)} / α → 1` asymptotic.
* `Papers.arxiv_2106_07706.integral_perturbedGramMatrix_offDiag`,
  `Papers.arxiv_2106_07706.integral_perturbedGramMatrix_diag`,
  `Papers.arxiv_2106_07706.tendsto_integral_perturbedGramMatrix`: off-diagonal vanishing,
  diagonal expectation identity, and small-dispersion limit under random spectral parameters.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`): `\label{lemma:2}`, `\label{eq:eq14}` (lines
  454–499), and `\label{remark:1}` (lines 502–506);
  `Fin 6` is `0`-indexed so `m - 1` (`1 ≤ m ≤ 6`) corresponds to `(m.1 : ℝ)`.

## Formalization Notes

* In `arXiv:2106.07706v1`, `\label{lemma:2}`-(iii) (line 461) states without distributional
  restrictions that every non-Gaussian `𝒢` with `E{𝒢} = 0` and `E{𝒢²} = 1` satisfies
  `E{h(𝒢; α)} ≠ α`. Bounded perturbations of `gaussianReal 0 1` on `[-1, 1]` orthogonal to
  `(1, x, x², h(·; α))` yield non-Gaussian standardized laws with `E{h(𝒢; α)} = α`
  (`exists_nonGaussian_normalized_integral_gammaTransform_eq`). We prove this counterexample on
  `(ℝ, volume.restrict (Icc 0 1))`, the existential non-equality
  (`exists_nonGaussian_normalized_integral_gammaTransform_ne`), and the universal asymptotic
  `E{h(𝒢; α)} / α → 1` (`tendsto_integral_gammaTransform_div_atTop`). See
  `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Integral Representations, Monotonicity, and Quadratic Upper Bound -/

private lemma gaussianPDFReal_zero_one_eq (t : ℝ) :
    gaussianPDFReal 0 1 t = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  have hsqrt : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    simp only [NNReal.coe_one, mul_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div']
  dsimp only; rw [hsqrt]; simp

/-- Integral representation of the standard normal cumulative distribution function `F(b)`. -/
theorem stdNormalCdf_eq_integral (b : ℝ) :
    stdNormalCdf b = ∫ t in Iic b, (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) := by
  rw [stdNormalCdf_apply, TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero b,
    ← TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero b]
  exact setIntegral_congr_fun measurableSet_Iic fun t _ ↦ gaussianPDFReal_zero_one_eq t

/-- Integral representation of `F_α(γ)` for `α > 0` and `γ ≥ 0`. -/
theorem gammaCdf_eq_integral {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) :
    gammaCdf α γ = (Real.Gamma α)⁻¹ * ∫ t in Ioc 0 γ, t ^ (α - 1) * Real.exp (-t) := by
  have hα_nle : ¬ α ≤ 0 := not_le.mpr hα
  rw [gammaCdf_apply, TauCeti.regularizedGamma_eq_div, div_eq_inv_mul,
    TauCeti.lowerIncompleteGamma_eq_integral hγ, intervalIntegral.integral_of_le hγ]

/-- For every real `b`, the standard normal cumulative distribution value lies in `(0, 1)`. -/
theorem stdNormalCdf_mem_Ioo (b : ℝ) : stdNormalCdf b ∈ Ioo 0 1 := by
  rw [stdNormalCdf_apply]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero b,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero b⟩

/-- Positivity of `h(b; α)` for every `α > 0` and `b ∈ ℝ`. -/
theorem gammaTransform_pos {α : ℝ} (hα : 0 < α) (b : ℝ) : 0 < gammaTransform b α := by
  rw [gammaTransform_def]
  exact TauCeti.inverseRegularizedGamma_pos hα (stdNormalCdf_mem_Ioo b)

/-- Reciprocity identity `F_α(h(b; α)) = F(b)` for `α > 0` and `b ∈ ℝ`. -/
theorem gammaCdf_gammaTransform {α : ℝ} (hα : 0 < α) (b : ℝ) :
    gammaCdf α (gammaTransform b α) = stdNormalCdf b := by
  rw [gammaCdf_apply, gammaTransform_def]
  exact TauCeti.regularizedGamma_inverseRegularizedGamma hα (stdNormalCdf_mem_Ioo b)

/-- Order characterization `h(b; α) ≤ γ ↔ F(b) ≤ F_α(γ)` for `α > 0`. -/
theorem gammaTransform_le_iff {α : ℝ} (hα : 0 < α) (b γ : ℝ) :
    gammaTransform b α ≤ γ ↔ stdNormalCdf b ≤ gammaCdf α γ := by
  rw [gammaTransform_def, gammaCdf_apply]
  exact TauCeti.inverseRegularizedGamma_le_iff hα (stdNormalCdf_mem_Ioo b)

/-- Strict monotonicity of `b ↦ h(b; α)` on `ℝ` for `α > 0`. -/
theorem strictMono_gammaTransform {α : ℝ} (hα : 0 < α) :
    StrictMono fun b ↦ gammaTransform b α := fun b₁ b₂ hb ↦ by
  simp only [gammaTransform_def]
  exact TauCeti.strictMonoOn_inverseRegularizedGamma hα (stdNormalCdf_mem_Ioo b₁)
    (stdNormalCdf_mem_Ioo b₂) (by simpa only [stdNormalCdf_apply] using
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hb)

/-- Continuity of `b ↦ h(b; α)` on `ℝ` for `α > 0`. -/
theorem continuous_gammaTransform {α : ℝ} (hα : 0 < α) :
    Continuous fun b ↦ gammaTransform b α := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf : Continuous stdNormalCdf := by
    rw [funext stdNormalCdf_apply]; exact Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  rw [show (fun b ↦ gammaTransform b α) = TauCeti.inverseRegularizedGamma α ∘ stdNormalCdf by
    ext b; exact gammaTransform_def b α]
  exact (TauCeti.continuousOn_inverseRegularizedGamma hα).comp_continuous hcdf stdNormalCdf_mem_Ioo

/-- Measurability of `b ↦ h(b; α)` for any `α : ℝ`. -/
theorem measurable_gammaTransform_left (α : ℝ) : Measurable fun b ↦ gammaTransform b α := by
  rw [show (fun b ↦ gammaTransform b α) =
      fun b ↦ TauCeti.inverseRegularizedGamma α (cdf (gaussianReal 0 1) b) by
    ext b; exact gammaTransform_apply b α]
  exact TauCeti.measurable_inverseRegularizedGamma.comp
    (measurable_const.prodMk (cdf (gaussianReal 0 1)).mono.measurable)

/-- Cumulative distribution slack `J_α(b) = F_α(2α + b²) - F(b)` controlling `h(b; α) ≤ 2α + b²`. -/
def gammaSlack (α b : ℝ) : ℝ := gammaCdf α (2 * α + b ^ 2) - stdNormalCdf b

theorem gammaSlack_def (α : ℝ) :
    gammaSlack α = fun b ↦ gammaCdf α (2 * α + b ^ 2) - stdNormalCdf b := by
  unfold gammaSlack; rfl

@[simp] theorem gammaSlack_apply (α b : ℝ) :
    gammaSlack α b = gammaCdf α (2 * α + b ^ 2) - stdNormalCdf b := by
  unfold gammaSlack; rfl

/-- Zero-point cumulative distribution slack `P_α = F_α(2α) - 1 / 2`. -/
def gammaSlackZero (α : ℝ) : ℝ := gammaCdf α (2 * α) - 1 / 2

theorem gammaSlackZero_def : gammaSlackZero = fun α ↦ gammaCdf α (2 * α) - 1 / 2 := by
  unfold gammaSlackZero; rfl

@[simp] theorem gammaSlackZero_apply (α : ℝ) : gammaSlackZero α = gammaCdf α (2 * α) - 1 / 2 := by
  unfold gammaSlackZero; rfl

/-- Prefactor `a_α = 2 √(2π) e^{-2α} (2α)^{α - 1} / Γ(α)` appearing in the derivative of `J_α`. -/
def gammaSlackConst (α : ℝ) : ℝ :=
  2 * √(2 * Real.pi) * Real.exp (-2 * α) * (2 * α) ^ (α - 1) / Real.Gamma α

theorem gammaSlackConst_def : gammaSlackConst =
    fun α ↦ 2 * √(2 * Real.pi) * Real.exp (-2 * α) * (2 * α) ^ (α - 1) / Real.Gamma α := by
  unfold gammaSlackConst; rfl

@[simp] theorem gammaSlackConst_apply (α : ℝ) : gammaSlackConst α =
    2 * √(2 * Real.pi) * Real.exp (-2 * α) * (2 * α) ^ (α - 1) / Real.Gamma α := by
  unfold gammaSlackConst; rfl

private lemma stdNormalCdf_sub_half_eq_sign_integral (b : ℝ) :
    stdNormalCdf b - 1 / 2 = Real.sign b * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      ∫ t in (0 : ℝ)..|b|, Real.exp (-t ^ 2 / 2) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (cdf (gaussianReal 0 1))
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2)) x := fun x ↦ by
    rw [← gaussianPDFReal_zero_one_eq x]
    exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  have hint : ∀ r : ℝ, cdf (gaussianReal 0 1) r - 1 / 2 =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2) := fun r ↦ by
    have hcont : Continuous fun t : ℝ ↦
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv x) (hcont.intervalIntegrable 0 r)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hftc
    rw [← hftc, intervalIntegral.integral_const_mul]
  rw [stdNormalCdf_apply]
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg hb, abs_of_neg hb]
    have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-b)
    rw [neg_neg] at hsym; linarith [hint (-b)]
  · simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  · rw [Real.sign_of_pos hb, abs_of_pos hb, one_mul, hint b]

/-- Decomposition of `J_α(b)` into `P_α`, the incomplete Gamma increment on `[2α, 2α + b²]`, and
the signed Gaussian integral on `[0, |b|]`. -/
theorem gammaSlack_eq_split {α : ℝ} (hα : 0 < α) (b : ℝ) :
    gammaSlack α b = gammaSlackZero α +
      (Real.Gamma α)⁻¹ * (∫ t in (2 * α)..(2 * α + b ^ 2), t ^ (α - 1) * Real.exp (-t)) -
      Real.sign b * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        ∫ t in (0 : ℝ)..|b|, Real.exp (-t ^ 2 / 2) := by
  have hi1 := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < α - 1) 0 (2 * α)
  have hi2 := TauCeti.intervalIntegrable_rpow_mul_exp_neg
    (by linarith : -1 < α - 1) (2 * α) (2 * α + b ^ 2)
  have hgam : gammaCdf α (2 * α + b ^ 2) - gammaCdf α (2 * α) =
      (Real.Gamma α)⁻¹ * ∫ t in (2 * α)..(2 * α + b ^ 2), t ^ (α - 1) * Real.exp (-t) := by
    rw [gammaCdf_apply, gammaCdf_apply, TauCeti.regularizedGamma_eq_div,
      TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral (by positivity),
      TauCeti.lowerIncompleteGamma_eq_integral (by positivity),
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  rw [gammaSlack_apply, gammaSlackZero_apply]; linarith [stdNormalCdf_sub_half_eq_sign_integral b]

/-- Strict positivity `P_α = F_α(2α) - 1 / 2 > 0` for all `α > 3`. -/
theorem gammaSlackZero_pos {α : ℝ} (hα : 3 < α) : 0 < gammaSlackZero α := by
  have h2α : 0 < 2 * α := by linarith
  have htail := ProbabilityTheory.measureReal_chiSquaredMeasure_Ioi_le_exp h2α one_pos
  have hchi : (TauCeti.Probability.chiSquaredMeasure (2 * α)).real (Ioi ((1 + 1) * (2 * α))) =
      1 - gammaCdf α (2 * α) := by
    rw [show (1 + 1) * (2 * α) = 4 * α by ring,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure h2α, show 2 * α / 2 = α by ring,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure (by linarith : 0 < α)
        (by norm_num : (0 : ℝ) < 1 / 2) (4 * α), gammaCdf_apply]; congr 2; ring
  rw [hchi] at htail
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hexp_lt : -(2 * α) * (1 - Real.log (1 + 1)) / 2 < -Real.log 2 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num]; nlinarith
  have hexp_half : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have hlt_half : 1 - gammaCdf α (2 * α) < 1 / 2 :=
    lt_of_le_of_lt htail (hexp_half ▸ Real.exp_lt_exp.mpr hexp_lt)
  rw [gammaSlackZero_apply]; linarith

/-- Derivative formula for `J_α(b)` at every `b ∈ ℝ` when `α > 0`. -/
theorem hasDerivAt_gammaSlack {α b : ℝ} (hα : 0 < α) :
    HasDerivAt (gammaSlack α) ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-b ^ 2 / 2) *
      (gammaSlackConst α * b * (1 + b ^ 2 / (2 * α)) ^ (α - 1) * Real.exp (-b ^ 2 / 2) - 1)) b := by
  have h2α : 0 < 2 * α := by positivity
  have hquad : HasDerivAt (fun x : ℝ ↦ 2 * α + x ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_pow 2 b).const_add (2 * α)
  have hgam : HasDerivAt (fun x : ℝ ↦ gammaCdf α (2 * α + x ^ 2))
      (((2 * α + b ^ 2) ^ (α - 1) * Real.exp (-(2 * α + b ^ 2)) / Real.Gamma α) * (2 * b)) b := by
    rw [show (fun x : ℝ ↦ gammaCdf α (2 * α + x ^ 2)) =
        fun x : ℝ ↦ TauCeti.regularizedGamma α (2 * α + x ^ 2) by ext x; exact gammaCdf_apply α _]
    exact (TauCeti.hasDerivAt_regularizedGamma hα (by positivity)).comp b hquad
  have hnorm : HasDerivAt stdNormalCdf
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-b ^ 2 / 2)) b := by
    rw [funext stdNormalCdf_apply, ← gaussianPDFReal_zero_one_eq b]
    exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero b
  rw [gammaSlack_def]; convert hgam.sub hnorm using 1
  have hrpow : (2 * α + b ^ 2) ^ (α - 1) =
      (2 * α) ^ (α - 1) * (1 + b ^ 2 / (2 * α)) ^ (α - 1) := by
    rw [show 2 * α + b ^ 2 = (2 * α) * (1 + b ^ 2 / (2 * α)) by field_simp,
      Real.mul_rpow h2α.le (by positivity)]
  have hexp : Real.exp (-(2 * α + b ^ 2)) =
      Real.exp (-2 * α) * Real.exp (-b ^ 2 / 2) * Real.exp (-b ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpi : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * √(2 * Real.pi) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; norm_num
  rw [hrpow, hexp, gammaSlackConst_apply]
  calc
    (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-b ^ 2 / 2) *
        (2 * √(2 * Real.pi) * Real.exp (-2 * α) * (2 * α) ^ (α - 1) / Real.Gamma α * b *
          (1 + b ^ 2 / (2 * α)) ^ (α - 1) * Real.exp (-b ^ 2 / 2) - 1)
      = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * √(2 * Real.pi)) *
          ((2 * α) ^ (α - 1) * (1 + b ^ 2 / (2 * α)) ^ (α - 1) *
            (Real.exp (-2 * α) * Real.exp (-b ^ 2 / 2) * Real.exp (-b ^ 2 / 2)) /
            Real.Gamma α * (2 * b)) -
          (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-b ^ 2 / 2) := by ring
    _ = _ := by rw [hpi, one_mul]

private lemma gamma_lower_bound_of_gt_three {α : ℝ} (hα : 3 < α) :
    (α - 1 / 2) ^ (α - 1) * Real.exp (-α + 1 / 2) ≤ Real.Gamma α := by
  have hα0 : 0 < α := by linarith
  have ha : 0 < α - 1 / 2 := by linarith
  have hbound_R : ∀ R : ℝ, α - 1 / 2 ≤ R →
      (Real.exp (-(α - 1 / 2)) - Real.exp (-R)) * (α - 1 / 2) ^ (α - 1) ≤ Real.Gamma α := by
    intro R hR
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
      convert h1.exp.neg using 1; ring
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) ((continuous_exp.comp continuous_neg).intervalIntegrable (α - 1 / 2) R)
    rw [show -Real.exp (-R) - -Real.exp (-(α - 1 / 2)) =
      Real.exp (-(α - 1 / 2)) - Real.exp (-R) by ring] at hint_eq
    rw [← hint_eq, ← intervalIntegral.integral_mul_const]
    have hmono_int : ∫ t in (α - 1 / 2)..R, Real.exp (-t) * (α - 1 / 2) ^ (α - 1) ≤
        ∫ t in (α - 1 / 2)..R, t ^ (α - 1) * Real.exp (-t) := by
      apply intervalIntegral.integral_mono_on hR
        (((continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable _ _)
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < α - 1) (α - 1 / 2) R)
      intro t ht; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ha.le ht.1 (by linarith)) (Real.exp_nonneg _)
    have h0a : 0 ≤ ∫ t in (0 : ℝ)..(α - 1 / 2), t ^ (α - 1) * Real.exp (-t) :=
      intervalIntegral.integral_nonneg ha.le fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_nonneg _)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < α - 1) 0 (α - 1 / 2))
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < α - 1) (α - 1 / 2) R)
    have hle_low : ∫ t in (α - 1 / 2)..R, t ^ (α - 1) * Real.exp (-t) ≤
        TauCeti.lowerIncompleteGamma α R := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral (le_trans ha.le hR), ← hadj]; linarith
    exact le_trans hmono_int (le_trans hle_low (TauCeti.lowerIncompleteGamma_le_Gamma hα0 R))
  have htend : Tendsto
      (fun R : ℝ ↦ (Real.exp (-(α - 1 / 2)) - Real.exp (-R)) * (α - 1 / 2) ^ (α - 1))
      atTop (𝓝 ((α - 1 / 2) ^ (α - 1) * Real.exp (-α + 1 / 2))) := by
    rw [← show (Real.exp (-(α - 1 / 2)) - 0) * (α - 1 / 2) ^ (α - 1) =
        (α - 1 / 2) ^ (α - 1) * Real.exp (-α + 1 / 2) by rw [sub_zero, mul_comm]; congr 2; ring]
    exact (tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero).mul tendsto_const_nhds
  exact le_of_tendsto htend (eventually_ge_atTop (α - 1 / 2) |>.mono hbound_R)

private lemma gammaSlackConst_mul_sqrt_lt_one {α : ℝ} (hα : 3 < α) :
    gammaSlackConst α * √α * Real.exp (-(1 / 2 : ℝ)) < 1 := by
  have hα0 : 0 < α := by linarith
  have ha : 0 < α - 1 / 2 := by linarith
  have h2a1 : 0 < 2 * α - 1 := by linarith
  have hgam := gamma_lower_bound_of_gt_three hα
  have hrpow_ratio : α ^ (α - 1) / (α - 1 / 2) ^ (α - 1) ≤ Real.exp ((α - 1) / (2 * α - 1)) := by
    rw [← Real.div_rpow hα0.le ha.le, show α / (α - 1 / 2) = 1 / (2 * α - 1) + 1 by
      rw [div_add_one h2a1.ne', div_eq_div_iff ha.ne' h2a1.ne']; ring]
    refine le_trans (Real.rpow_le_rpow (by positivity)
      (Real.add_one_le_exp (1 / (2 * α - 1))) (by linarith)) (le_of_eq ?_)
    rw [← Real.exp_mul]; congr 1; ring
  have hratio : gammaSlackConst α * √α * Real.exp (-(1 / 2 : ℝ)) ≤
      √(2 * Real.pi) * Real.exp (α * Real.log 2 - α - 1 / 2 - 1 / (2 * (2 * α - 1))) * √α := by
    rw [gammaSlackConst_apply]
    have h2pow : 2 * (2 * α) ^ (α - 1) = Real.exp (α * Real.log 2) * α ^ (α - 1) := by
      rw [Real.mul_rpow zero_le_two hα0.le, ← mul_assoc,
        show (2 : ℝ) * 2 ^ (α - 1) = (2 : ℝ) ^ (1 : ℝ) * 2 ^ (α - 1) by simp,
        ← Real.rpow_add two_pos, add_sub_cancel, Real.rpow_def_of_pos two_pos,
        mul_comm (Real.log 2)]
    have hfrac : (α - 1) / (2 * α - 1) + 1 / (2 * (2 * α - 1)) = 1 / 2 := by
      have h4 : 2 * (2 * α - 1) ≠ 0 := by linarith
      rw [div_add_div _ _ h2a1.ne' h4, div_eq_div_iff (mul_ne_zero h2a1.ne' h4) two_ne_zero]; ring
    calc
      2 * √(2 * Real.pi) * Real.exp (-2 * α) * (2 * α) ^ (α - 1) / Real.Gamma α * √α *
          Real.exp (-(1 / 2 : ℝ))
        ≤ 2 * √(2 * Real.pi) * Real.exp (-2 * α) * (2 * α) ^ (α - 1) /
            ((α - 1 / 2) ^ (α - 1) * Real.exp (-α + 1 / 2)) * √α *
            Real.exp (-(1 / 2 : ℝ)) := by gcongr
      _ = √(2 * Real.pi) * Real.exp (α * Real.log 2) *
            (Real.exp (-2 * α) * Real.exp (-(1 / 2 : ℝ)) / Real.exp (-α + 1 / 2)) *
            (α ^ (α - 1) / (α - 1 / 2) ^ (α - 1)) * √α := by
          rw [show 2 * √(2 * Real.pi) * Real.exp (-2 * α) * (2 * α) ^ (α - 1) =
              √(2 * Real.pi) * Real.exp (-2 * α) * (2 * (2 * α) ^ (α - 1)) by ring, h2pow]
          field_simp
      _ ≤ √(2 * Real.pi) * Real.exp (α * Real.log 2) *
            (Real.exp (-2 * α) * Real.exp (-(1 / 2 : ℝ)) / Real.exp (-α + 1 / 2)) *
            Real.exp ((α - 1) / (2 * α - 1)) * √α := by gcongr
      _ = √(2 * Real.pi) *
            Real.exp (α * Real.log 2 - α - 1 / 2 - 1 / (2 * (2 * α - 1))) * √α := by
          rw [← Real.exp_add, ← Real.exp_sub, mul_assoc (√(2 * Real.pi)), ← Real.exp_add,
            mul_assoc (√(2 * Real.pi)), ← Real.exp_add]; congr 2; congr 1; linarith
  have hsqrt_le : √(α / 3) ≤ Real.exp ((α - 3) / 6) := by
    have hnn : 0 ≤ 1 + (α - 3) / 6 := by linarith
    refine le_trans ?_ (Real.add_one_le_exp ((α - 3) / 6))
    rw [add_comm, ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((α - 3) / 6)])
  have hexp_bound : Real.exp (α * Real.log 2 - α - 1 / 2 - 1 / (2 * (2 * α - 1))) * √α ≤
      Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) * √3 := by
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hslack : 1 / 14 ≤ (1 - Real.log 2 - 1 / 6) * (α - 3) + 1 / (2 * (2 * α - 1)) := by
      rcases le_total α (15 / 4) with hle | hge
      · linarith [div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < 2 * (2 * α - 1))
          (by linarith : 2 * (2 * α - 1) ≤ 14),
          mul_nonneg (by linarith : 0 ≤ 1 - Real.log 2 - 1 / 6) (by linarith : 0 ≤ α - 3)]
      · nlinarith [(by positivity : 0 ≤ 1 / (2 * (2 * α - 1)))]
    rw [show √α = √3 * √(α / 3) by
      rw [← Real.sqrt_mul (by norm_num), mul_div_cancel₀ _ (by norm_num)]]
    calc
      Real.exp (α * Real.log 2 - α - 1 / 2 - 1 / (2 * (2 * α - 1))) * (√3 * √(α / 3))
        ≤ Real.exp (α * Real.log 2 - α - 1 / 2 - 1 / (2 * (2 * α - 1))) *
            (√3 * Real.exp ((α - 3) / 6)) := by gcongr
      _ = Real.exp (α * Real.log 2 - α - 1 / 2 - 1 / (2 * (2 * α - 1)) + (α - 3) / 6) * √3 := by
          rw [mul_left_comm _ √3, ← Real.exp_add, mul_comm √3]
      _ ≤ Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) * √3 := by gcongr; linarith
  have hval : √(2 * Real.pi) * (Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) * √3) < 1 := by
    suffices hsq : (√(2 * Real.pi) * (Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) * √3)) ^ 2 <
        1 by
      nlinarith [(by positivity :
        0 ≤ √(2 * Real.pi) * (Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) * √3))]
    have hexp_sq : Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) ^ 2 =
        64 / (Real.exp 7 * Real.exp (1 / 7)) := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) =
          (6 : ℕ) * Real.log 2 - (7 + 1 / 7) by push_cast; ring,
        Real.exp_sub, Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_add]; norm_num
    have hp7 : (2.718 : ℝ) ^ 7 < Real.exp 7 := by
      rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
    have hp17 : (8 / 7 : ℝ) ≤ Real.exp (1 / 7) := by linarith [Real.add_one_le_exp (1 / 7 : ℝ)]
    calc
      (√(2 * Real.pi) * (Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) * √3)) ^ 2
        = √(2 * Real.pi) ^ 2 * √3 ^ 2 * Real.exp (3 * Real.log 2 - 3 - 1 / 2 - 1 / 14) ^ 2 := by
          ring
      _ = 384 * Real.pi / (Real.exp 7 * Real.exp (1 / 7)) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), hexp_sq]; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [Real.pi_lt_d2, Real.exp_pos 7]
  exact lt_of_le_of_lt (le_trans (by simpa only [mul_assoc] using hratio)
    (mul_le_mul_of_nonneg_left hexp_bound (by positivity))) hval

/-- Key exponential comparison `a_α b (1 + b² / (2α))^{α - 1} < e^{b² / 2}` for `α > 3`, `b > 0`. -/
theorem gammaSlackConst_mul_lt_exp {α b : ℝ} (hα : 3 < α) (hb : 0 < b) :
    gammaSlackConst α * b * (1 + b ^ 2 / (2 * α)) ^ (α - 1) < Real.exp (b ^ 2 / 2) := by
  have hα0 : 0 < α := by linarith
  have hconst_pos : 0 < gammaSlackConst α := by
    rw [gammaSlackConst_apply]; have := Real.Gamma_pos_of_pos hα0; positivity
  have h1 : (1 + b ^ 2 / (2 * α)) ^ (α - 1) ≤ Real.exp (b ^ 2 / 2 - b ^ 2 / (2 * α)) := by
    have hbase := Real.add_one_le_exp (b ^ 2 / (2 * α)); rw [add_comm] at hbase
    refine le_trans (Real.rpow_le_rpow (by positivity) hbase (by linarith)) (le_of_eq ?_)
    rw [← Real.exp_mul]; congr 1; field_simp
  have h2 : b * Real.exp (-b ^ 2 / (2 * α)) ≤ √α * Real.exp (-(1 / 2 : ℝ)) := by
    set u := b / √α
    have hb_eq : b = √α * u := by simp [u, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hα0).ne']
    have hu_sq : -b ^ 2 / (2 * α) = -u ^ 2 / 2 := by
      rw [hb_eq, mul_pow, Real.sq_sqrt hα0.le]; field_simp
    have hexp : u ≤ Real.exp (u ^ 2 / 2 - 1 / 2) :=
      le_trans (by nlinarith [sq_nonneg (u - 1)]) (Real.add_one_le_exp (u ^ 2 / 2 - 1 / 2))
    have hu_exp : u * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      refine le_trans (mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)) (le_of_eq ?_)
      rw [← Real.exp_add]; congr 1; ring
    rw [hu_sq, hb_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hu_exp (Real.sqrt_nonneg α)
  have hprod : gammaSlackConst α * b * (1 + b ^ 2 / (2 * α)) ^ (α - 1) * Real.exp (-b ^ 2 / 2) <
      1 := calc
    gammaSlackConst α * b * (1 + b ^ 2 / (2 * α)) ^ (α - 1) * Real.exp (-b ^ 2 / 2)
      ≤ gammaSlackConst α * b * Real.exp (b ^ 2 / 2 - b ^ 2 / (2 * α)) *
          Real.exp (-b ^ 2 / 2) := by gcongr
    _ = gammaSlackConst α * (b * Real.exp (-b ^ 2 / (2 * α))) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 2; congr 1; ring
    _ ≤ gammaSlackConst α * √α * Real.exp (-(1 / 2 : ℝ)) := by rw [mul_assoc]; gcongr
    _ < 1 := gammaSlackConst_mul_sqrt_lt_one hα
  have hexp_c : Real.exp (-b ^ 2 / 2) * Real.exp (b ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -b ^ 2 / 2 + b ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_right hprod (Real.exp_pos (b ^ 2 / 2))
  rwa [mul_assoc _ (Real.exp (-b ^ 2 / 2)), hexp_c, mul_one, one_mul] at hmul

/-- Strict negativity `J_α'(b) < 0` on `(0, +∞)` for `α > 3`. -/
theorem deriv_gammaSlack_neg {α b : ℝ} (hα : 3 < α) (hb : 0 < b) :
    deriv (gammaSlack α) b < 0 := by
  rw [(hasDerivAt_gammaSlack (by linarith : 0 < α)).deriv]
  have hmul :=
    mul_lt_mul_of_pos_right (gammaSlackConst_mul_lt_exp hα hb) (Real.exp_pos (-b ^ 2 / 2))
  rw [← Real.exp_add, show b ^ 2 / 2 + -b ^ 2 / 2 = 0 by ring, Real.exp_zero] at hmul
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Limit `lim_{b → +∞} J_α(b) = 0` for every `α > 0`. -/
theorem tendsto_gammaSlack_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (gammaSlack α) atTop (𝓝 0) := by
  have hquad : Tendsto (fun b : ℝ ↦ 2 * α + b ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop (2 * α) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hgam : Tendsto (fun b : ℝ ↦ gammaCdf α (2 * α + b ^ 2)) atTop (𝓝 1) := by
    rw [show (fun b : ℝ ↦ gammaCdf α (2 * α + b ^ 2)) =
        (TauCeti.regularizedGamma α) ∘ (fun b : ℝ ↦ 2 * α + b ^ 2) by
      ext b; exact gammaCdf_apply α _]
    exact (TauCeti.tendsto_regularizedGamma_atTop hα).comp hquad
  have hnorm : Tendsto stdNormalCdf atTop (𝓝 1) := by
    rw [funext stdNormalCdf_apply]
    exact (ProbabilityTheory.isCdf_cdf (gaussianReal 0 1)).tendsto_atTop
  rw [gammaSlack_def, ← sub_self (1 : ℝ)]; exact hgam.sub hnorm

/-- Strict positivity `J_α(b) = F_α(2α + b²) - F(b) > 0` for all `α > 3` and `b ∈ ℝ`. -/
theorem gammaSlack_pos {α : ℝ} (hα : 3 < α) (b : ℝ) : 0 < gammaSlack α b := by
  have hα0 : 0 < α := by linarith
  rcases le_or_gt b 0 with hb | hb
  · rw [gammaSlack_eq_split hα0 b]
    have hint_gam : 0 ≤ (Real.Gamma α)⁻¹ *
        ∫ t in (2 * α)..(2 * α + b ^ 2), t ^ (α - 1) * Real.exp (-t) :=
      mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα0).le)
        (intervalIntegral.integral_nonneg (by nlinarith [sq_nonneg b]) fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) ht.1) _) (Real.exp_nonneg _))
    have hsign : Real.sign b ≤ 0 := by
      rcases lt_or_eq_of_le hb with hlt | rfl
      · rw [Real.sign_of_neg hlt]; norm_num
      · simp
    have hint_norm : Real.sign b * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        (∫ t in (0 : ℝ)..|b|, Real.exp (-t ^ 2 / 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hsign (by positivity))
        (intervalIntegral.integral_nonneg (abs_nonneg b) fun _ _ ↦ Real.exp_nonneg _)
    linarith [gammaSlackZero_pos hα]
  · have hanti : StrictAntiOn (gammaSlack α) (Ici b) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici b)
        (fun x _ ↦ (hasDerivAt_gammaSlack hα0).continuousAt.continuousWithinAt) fun x hx ↦ ?_
      rw [interior_Ici] at hx; exact deriv_gammaSlack_neg hα (lt_trans hb hx)
    have hlt_step : gammaSlack α (b + 1) < gammaSlack α b :=
      hanti (by simp : b ∈ Ici b) (by simp : b + 1 ∈ Ici b) (by linarith)
    refine lt_of_le_of_lt (le_of_tendsto (tendsto_gammaSlack_atTop hα0) ?_) hlt_step
    filter_upwards [eventually_ge_atTop (b + 1)] with x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_rfl
    · exact (hanti (by simp : b + 1 ∈ Ici b) (show x ∈ Ici b by simp; linarith) hlt).le

/-- Quadratic upper bound `h(b; α) ≤ 2α + b²` for all `α > 3` and `b ∈ ℝ`. -/
theorem gammaTransform_le_two_mul_add_sq {α : ℝ} (hα : 3 < α) (b : ℝ) :
    gammaTransform b α ≤ 2 * α + b ^ 2 := by
  rw [gammaTransform_le_iff (by linarith : 0 < α)]
  linarith [gammaSlack_pos hα b, gammaSlack_apply α b]

/-! ### 2. Unit-Rate Gamma Law and Exact Mean for Normalized Gaussian Inputs -/

/-- Under `𝒩 ~ N(0, 1)`, `h(𝒩; α)` has the unit-rate Gamma law `gammaMeasure α 1` for `α > 0`. -/
theorem hasLaw_gammaTransform_gaussian {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {N : Θ → ℝ} {α : ℝ} (hN : HasLaw N (gaussianReal 0 1) P) (hα : 0 < α) :
    HasLaw (fun ω ↦ gammaTransform (N ω) α) (gammaMeasure α 1) P := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα zero_lt_one
  refine (HasLaw.mk (measurable_gammaTransform_left α).aemeasurable ?_).fun_comp hN
  have hfun : (fun b ↦ gammaTransform b α) =
      (gammaMeasure α 1).quantile ∘ cdf (gaussianReal 0 1) := by
    ext b; rw [Function.comp_apply, gammaTransform_apply,
      TauCeti.Probability.quantile_gammaMeasure hα zero_lt_one, div_one]
  rw [hfun, ← Measure.map_map (Measure.measurable_quantile _) (cdf _).mono.measurable,
    Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1),
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.map_quantile_volume_Ioo (gammaMeasure α 1)]

/-- For `𝒩 ~ N(0, 1)` and `α > 0`, `E{h(𝒩; α)} = α`. -/
theorem integral_gammaTransform_gaussian {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {N : Θ → ℝ} {α : ℝ} (hN : HasLaw N (gaussianReal 0 1) P) (hα : 0 < α) :
    ∫ ω, gammaTransform (N ω) α ∂P = α := by
  rw [(hasLaw_gammaTransform_gaussian hN hα).integral_eq]
  simpa using TauCeti.Probability.integral_id_gammaMeasure hα zero_lt_one

/-- Any real Gaussian random variable with mean `0` and second moment `1` has law `N(0, 1)`. -/
theorem hasLaw_gaussianReal_zero_one_of_normalized {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {N : Θ → ℝ} (hGauss : ∃ (m : ℝ) (v : ℝ≥0), HasLaw N (gaussianReal m v) P)
    (hMean : ∫ ω, N ω ∂P = 0) (hSq : ∫ ω, (N ω) ^ 2 ∂P = 1) :
    HasLaw N (gaussianReal 0 1) P := by
  rcases hGauss with ⟨m, v, hlaw⟩
  have hm : m = 0 := by
    have hi := hlaw.integral_eq; rw [integral_id_gaussianReal, hMean] at hi; exact hi.symm
  subst hm
  have hvar : Var[id; gaussianReal 0 v] = ∫ x, x ^ 2 ∂gaussianReal 0 v := by
    rw [variance_eq_integral aemeasurable_id]; simp [integral_id_gaussianReal]
  have hsq_map : ∫ ω, (N ω) ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 v :=
    hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
  rw [variance_id_gaussianReal, ← hsq_map, hSq] at hvar
  have hv : v = 1 := NNReal.eq hvar
  subst hv; exact hlaw

/-- If `𝒩` is Gaussian with `E{𝒩} = 0` and `E{𝒩²} = 1`, then `E{h(𝒩; α)} = α` for `α > 0`. -/
theorem integral_gammaTransform_of_isGaussian_normalized {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {N : Θ → ℝ} (hGauss : ∃ (m : ℝ) (v : ℝ≥0), HasLaw N (gaussianReal m v) P)
    (hMean : ∫ ω, N ω ∂P = 0) (hSq : ∫ ω, (N ω) ^ 2 ∂P = 1) {α : ℝ} (hα : 0 < α) :
    ∫ ω, gammaTransform (N ω) α ∂P = α :=
  integral_gammaTransform_gaussian
    (hasLaw_gaussianReal_zero_one_of_normalized hGauss hMean hSq) hα

/-! ### 3. Non-Gaussian Expectation Analysis and Large-Shape Asymptotics -/

/-- Lebesgue measure restricted to `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private lemma setIntegral_pos_of_pos_on_open {U : Set ℝ} {R : ℝ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Icc (-R) R) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x ∈ U, 0 ≤ g x) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (hgx₀ : 0 < g x₀) :
    0 < ∫ x in U, g x := by
  let V : Set ℝ := U ∩ {x : ℝ | g x₀ / 2 < g x}
  have hV_open : IsOpen V := hU_open.inter (isOpen_lt continuous_const hg_cont)
  have hV_sub : V ⊆ U := inter_subset_left
  have hU_fin : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono hU_sub) (by simp [Real.volume_Icc])
  have hV_fin : volume V < ⊤ := lt_of_le_of_lt (measure_mono hV_sub) hU_fin
  have hV_pos : 0 < volume.real V :=
    ENNReal.toReal_pos (hV_open.measure_pos volume ⟨x₀, hx₀, half_lt_self hgx₀⟩).ne' hV_fin.ne
  have hg_intU : IntegrableOn g U := hg_cont.integrableOn_Icc.mono_set hU_sub
  have hle_V : ∫ _x in V, g x₀ / 2 ≤ ∫ x in V, g x :=
    setIntegral_mono_on (integrableOn_const (hs := hV_fin.ne)) (hg_intU.mono_set hV_sub)
      hV_open.measurableSet fun _ hx ↦ hx.2.le
  have hle_U : ∫ x in V, g x ≤ ∫ x in U, g x :=
    setIntegral_mono_set hg_intU (ae_restrict_of_forall_mem hU_open.measurableSet hg_nn)
      (Eventually.of_forall hV_sub)
  rw [setIntegral_const, smul_eq_mul] at hle_V
  exact lt_of_lt_of_le (mul_pos hV_pos (half_pos hgx₀)) (le_trans hle_V hle_U)

private lemma exists_nonGaussian_quantile_of_orthogonal {α R : ℝ} (hα : 0 < α) (hR : 1 ≤ R)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (h0 : ∫ x in Icc (-R) R, ψ x = 0)
    (h1 : ∫ x in Icc (-R) R, x * ψ x = 0)
    (h2 : ∫ x in Icc (-R) R, x ^ 2 * ψ x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-R) R) (hψx₀ : 0 < ψ x₀) :
    ∃ (G : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      MemLp G 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (¬ ∃ (m : ℝ) (v : ℝ≥0), HasLaw G (gaussianReal m v) (volume.restrict (Icc (0 : ℝ) 1))) ∧
      (∫ ω, G ω ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0) ∧
      (∫ ω, (G ω) ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1) ∧
      ∫ ω, gammaTransform (G ω) α ∂(volume.restrict (Icc (0 : ℝ) 1)) =
        α + ε * ∫ x in Icc (-R) R, gammaTransform x α * ψ x := by
  obtain ⟨xM, _, hxM_max⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hψ_cont.norm.continuousOn
  set M := |ψ xM| + 1
  have hM_pos : 0 < M := by positivity
  have hψ_bdd : ∀ x ∈ Icc (-R) R, |ψ x| ≤ M := fun x hx ↦ by
    have hle : ‖ψ x‖ ≤ ‖ψ xM‖ := hxM_max hx
    simp only [Real.norm_eq_abs] at hle; linarith
  set cmin := gaussianPDFReal 0 1 R
  have hcmin_pos : 0 < cmin := gaussianPDFReal_pos 0 1 R one_ne_zero
  have hcmin_le : ∀ x ∈ Icc (-R) R, cmin ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    dsimp only [cmin]; rw [gaussianPDFReal_zero_one_eq x, gaussianPDFReal_zero_one_eq R]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
    linarith
  set ε := cmin / (2 * M)
  have hε_pos : 0 < ε := by positivity
  let ind : ℝ → ℝ := (Icc (-R) R).indicator (fun x ↦ ε * ψ x)
  let q : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x + ind x
  have hq_meas : Measurable q :=
    (measurable_gaussianPDFReal 0 1).add
      ((measurable_const.mul hψ_cont.measurable).indicator measurableSet_Icc)
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · simp only [q, ind, indicator_of_mem hx]
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (ψ x), hψ_bdd x hx] : -M ≤ ψ x) hε_pos.le
      have hεM : ε * (-M) = -cmin / 2 := by simp [ε]; field_simp
      linarith [hcmin_le x hx]
    · simp only [q, ind, indicator_of_notMem hx, add_zero]
      exact gaussianPDFReal_nonneg 0 1 x
  have hind_eq : ∀ f : ℝ → ℝ,
      (fun x ↦ ind x * f x) = (Icc (-R) R).indicator (fun x ↦ ε * (f x * ψ x)) := fun f ↦ by
    ext x; by_cases hx : x ∈ Icc (-R) R <;> simp [ind, hx]; ring
  have hind_int : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun x ↦ ind x * f x) := fun f hf ↦ by
    rw [hind_eq f, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.mul (hf.mul hψ_cont)).integrableOn_Icc
  have hind_integral : ∀ f : ℝ → ℝ,
      ∫ x, ind x * f x = ε * ∫ x in Icc (-R) R, f x * ψ x := fun f ↦ by
    rw [hind_eq f, integral_indicator measurableSet_Icc, integral_const_mul]
  have hq_int : Integrable q := by
    have hi1 := hind_int (fun _ ↦ 1) continuous_const
    simp only [mul_one] at hi1
    exact (integrable_gaussianPDFReal 0 1).fun_add hi1
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hi1 := hind_int (fun _ ↦ 1) continuous_const
    simp only [mul_one] at hi1
    rw [show μ univ = ∫⁻ x, ENNReal.ofReal (q x) by simp [μ],
      ← ofReal_integral_eq_lintegral_ofReal hq_int (Eventually.of_forall hq_nonneg),
      show ∫ x, q x = (∫ x, gaussianPDFReal 0 1 x) + ∫ x, ind x * 1 by
        simp only [q, mul_one]; exact integral_add (integrable_gaussianPDFReal 0 1) hi1,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, hind_integral (fun _ ↦ 1)]
    simp [h0]
  have hμ_moment : ∀ f : ℝ → ℝ, Continuous f → Integrable f (gaussianReal 0 1) →
      Integrable f μ ∧
        ∫ x, f x ∂μ = (∫ x, f x ∂gaussianReal 0 1) + ε * ∫ x in Icc (-R) R, f x * ψ x := by
    intro f hf hf_gauss
    have hf_gpdf : Integrable (fun x ↦ gaussianPDFReal 0 1 x * f x) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hf_gauss
      have hiff := (integrable_withDensity_iff_integrable_smul'
        (μ := volume) (f := gaussianPDF 0 1) (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top) (g := f)).mp hf_gauss
      simpa [toReal_gaussianPDF, smul_eq_mul] using hiff
    have hf_q : Integrable (fun x ↦ q x * f x) := by
      have heq : (fun x ↦ q x * f x) = fun x ↦ gaussianPDFReal 0 1 x * f x + ind x * f x := by
        ext x; simp [q, add_mul]
      rw [heq]; exact hf_gpdf.fun_add (hind_int f hf)
    have hf_μ : Integrable f μ := by
      refine (integrable_withDensity_iff_integrable_smul'
        (f := fun x ↦ ENNReal.ofReal (q x)) hq_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g := f)).mpr ?_
      simpa [ENNReal.toReal_ofReal (hq_nonneg _), smul_eq_mul] using hf_q
    refine ⟨hf_μ, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hto : (fun x ↦ (ENNReal.ofReal (q x)).toReal • f x) =
        fun x ↦ gaussianPDFReal 0 1 x * f x + ind x * f x := by
      ext x; simp [ENNReal.toReal_ofReal (hq_nonneg x), q, add_mul]
    have hg_int := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := f) one_ne_zero
    simp only [smul_eq_mul] at hg_int
    rw [hto, integral_add hf_gpdf (hind_int f hf), ← hg_int, hind_integral f]
  obtain ⟨_, hid_eq⟩ := hμ_moment (fun x ↦ x) continuous_id
    ((memLp_id_gaussianReal 2).integrable one_le_two)
  rw [integral_id_gaussianReal] at hid_eq
  have hmean_μ : ∫ x, x ∂μ = 0 := by simpa [h1] using hid_eq
  obtain ⟨hsq_int, hsq_eq⟩ := hμ_moment (fun x ↦ x ^ 2) (continuous_pow 2)
    (memLp_id_gaussianReal 2).integrable_sq
  have hgauss_sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa [integral_id_gaussianReal] using hv
  have hsq_μ : ∫ x, x ^ 2 ∂μ = 1 := by simpa [hgauss_sq, h2] using hsq_eq
  have : IsProbabilityMeasure (gammaMeasure α 1) :=
    isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have hgam_gauss_int : Integrable (fun x ↦ gammaTransform x α) (gaussianReal 0 1) :=
    (hasLaw_gammaTransform_gaussian (HasLaw.id (μ := gaussianReal 0 1)) hα).integrable
      ((TauCeti.Probability.memLp_id_gammaMeasure hα zero_lt_one).integrable one_le_two)
  obtain ⟨_, hgam_eq⟩ := hμ_moment (fun x ↦ gammaTransform x α)
    (continuous_gammaTransform hα) hgam_gauss_int
  have hg_val : ∫ x, gammaTransform x α ∂gaussianReal 0 1 = α :=
    integral_gammaTransform_gaussian (HasLaw.id (μ := gaussianReal 0 1)) hα
  rw [hg_val] at hgam_eq
  set P := volume.restrict (Icc (0 : ℝ) 1)
  let G : ℝ → ℝ := μ.quantile
  have hG_law : HasLaw G μ P := by
    refine ⟨(Measure.measurable_quantile μ).aemeasurable, ?_⟩
    rw [show P = volume.restrict (Ioo (0 : ℝ) 1) from
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm]
    exact Measure.map_quantile_volume_Ioo μ
  have hG_lp : MemLp G 2 P :=
    hG_law.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq_int)
  have hG_mean : ∫ ω, G ω ∂P = 0 := by rw [hG_law.integral_eq, hmean_μ]
  have hG_sq : ∫ ω, (G ω) ^ 2 ∂P = 1 := by
    simpa only [Function.comp_apply, hsq_μ] using
      hG_law.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
  have hG_gam : ∫ ω, gammaTransform (G ω) α ∂P =
      α + ε * ∫ x in Icc (-R) R, gammaTransform x α * ψ x := by
    simpa only [Function.comp_apply, hgam_eq] using
      hG_law.integral_comp (f := fun x ↦ gammaTransform x α)
        (continuous_gammaTransform hα).aestronglyMeasurable
  have hG_nonGauss : ¬ ∃ (m : ℝ) (v : ℝ≥0), HasLaw G (gaussianReal m v) P := by
    intro hGauss
    have h01 := hasLaw_gaussianReal_zero_one_of_normalized hGauss hG_mean hG_sq
    have hμ_eq : μ = gaussianReal 0 1 := by rw [← hG_law.map_eq, h01.map_eq]
    let U : Set ℝ := Ioo (-R) R ∩ {x : ℝ | 0 < ψ x}
    have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hψ_cont)
    have hU_sub : U ⊆ Icc (-R) R := fun x hx ↦ Ioo_subset_Icc_self hx.1
    have hμU : μ.real U = ∫ x in U, q x := by
      simp only [Measure.real, μ, withDensity_apply _ hU_open.measurableSet]
      rw [← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
        (ae_restrict_of_ae (Eventually.of_forall hq_nonneg)),
        ENNReal.toReal_ofReal (integral_nonneg hq_nonneg)]
    have hgU : (gaussianReal 0 1).real U = ∫ x in U, gaussianPDFReal 0 1 x := by
      simp only [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero U]
      exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))
    have hdiff_zero : μ.real U - (gaussianReal 0 1).real U = 0 := by rw [hμ_eq, sub_self]
    rw [hμU, hgU, ← integral_sub hq_int.integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn] at hdiff_zero
    have heq_on : ∀ x ∈ U, q x - gaussianPDFReal 0 1 x = ε * ψ x := fun x hx ↦ by
      simp [q, ind, indicator_of_mem (hU_sub hx)]
    rw [setIntegral_congr_fun hU_open.measurableSet heq_on] at hdiff_zero
    have hpos_int := setIntegral_pos_of_pos_on_open (g := fun x ↦ ε * ψ x) hU_open hU_sub
      (continuous_const.mul hψ_cont) (fun x hx ↦ mul_nonneg hε_pos.le hx.2.le)
      ⟨hx₀, hψx₀⟩ (mul_pos hε_pos hψx₀)
    exact hpos_int.ne' hdiff_zero
  exact ⟨G, ε, hε_pos, hG_lp, hG_nonGauss, hG_mean, hG_sq, hG_gam⟩

/-- Counterexample on `(ℝ, volume.restrict (Icc 0 1))`: for every `α > 0` (in particular every
`α > 3`), there exists a second-order non-Gaussian random variable `𝒢` with `E{𝒢} = 0` and
`E{𝒢²} = 1` whose transformed expectation nevertheless satisfies `E{h(𝒢; α)} = α`. -/
theorem exists_nonGaussian_normalized_integral_gammaTransform_eq {α : ℝ} (hα : 0 < α) :
    let P := volume.restrict (Icc (0 : ℝ) 1)
    ∃ G : ℝ → ℝ, MemLp G 2 P ∧
      (¬ ∃ (m : ℝ) (v : ℝ≥0), HasLaw G (gaussianReal m v) P) ∧
      (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
      ∫ ω, gammaTransform (G ω) α ∂P = α := by
  let poly : (Fin 5 → ℝ) → ℝ → ℝ := fun c x ↦ ∑ k : Fin 5, c k * x ^ (k : ℕ)
  have hpoly_cont : ∀ c, Continuous (poly c) := fun _ ↦ by fun_prop
  have hlin_int : ∀ g : ℝ → ℝ, Continuous g →
      ∃ L : (Fin 5 → ℝ) →ₗ[ℝ] ℝ, ∀ c, L c = ∫ x in Icc (-1 : ℝ) 1, g x * poly c x := by
    intro g hg
    refine ⟨{
      toFun := fun c ↦ ∫ x in Icc (-1 : ℝ) 1, g x * poly c x
      map_add' := fun c₁ c₂ ↦ by
        have heq : (fun x ↦ g x * poly (c₁ + c₂) x) =
            fun x ↦ g x * poly c₁ x + g x * poly c₂ x := by
          ext x; simp [poly, add_mul, Finset.sum_add_distrib, mul_add]
        rw [heq]
        exact integral_add (hg.mul (hpoly_cont c₁)).integrableOn_Icc
          (hg.mul (hpoly_cont c₂)).integrableOn_Icc
      map_smul' := fun r c ↦ by
        have heq : (fun x ↦ g x * poly (r • c) x) = fun x ↦ r * (g x * poly c x) := by
          ext x; simp [poly, mul_assoc, Finset.mul_sum, mul_left_comm]
        simp [heq, integral_const_mul] }, fun _ ↦ rfl⟩
  obtain ⟨L0, hL0⟩ := hlin_int (fun _ ↦ 1) continuous_const
  obtain ⟨L1, hL1⟩ := hlin_int id continuous_id
  obtain ⟨L2, hL2⟩ := hlin_int (fun x ↦ x ^ 2) (continuous_pow 2)
  obtain ⟨L3, hL3⟩ := hlin_int (fun x ↦ gammaTransform x α) (continuous_gammaTransform hα)
  let T : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi ![L0, L1, L2, L3]
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    have hle := Submodule.finrank_le (LinearMap.range T)
    rw [hbot] at hrn
    simp at hrn hle
    omega
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hnot_all_zero : ∃ x₀ ∈ Ioo (-1 : ℝ) 1, poly c₀ x₀ ≠ 0 := by
    by_contra! hall; apply hc₀_ne
    have z0 := hall 0 (by norm_num); have z1 := hall (1 / 2) (by norm_num)
    have z2 := hall (-1 / 2) (by norm_num); have z3 := hall (1 / 4) (by norm_num)
    have z4 := hall (-1 / 4) (by norm_num)
    simp only [poly, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl] at z0 z1 z2 z3 z4
    norm_num at z0 z1 z2 z3 z4
    ext k; fin_cases k <;> simp <;> linarith
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hnot_all_zero
  set c := if 0 < poly c₀ x₀ then c₀ else -c₀
  have hc_ker : c ∈ LinearMap.ker T := by
    by_cases h : 0 < poly c₀ x₀ <;> simp [c, h, hc₀_mem, Submodule.neg_mem _ hc₀_mem]
  have hc_pos : 0 < poly c x₀ := by
    by_cases h : 0 < poly c₀ x₀
    · simp [c, h]
    · have hlt : poly c₀ x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hx₀_ne
      simp [c, h, poly, neg_mul, Finset.sum_neg_distrib]; linarith
  rw [LinearMap.mem_ker] at hc_ker
  have hk0 : L0 c = 0 := congrFun hc_ker 0
  have hk1 : L1 c = 0 := congrFun hc_ker 1
  have hk2 : L2 c = 0 := congrFun hc_ker 2
  have hk3 : L3 c = 0 := congrFun hc_ker 3
  rw [hL0] at hk0; rw [hL1] at hk1; rw [hL2] at hk2; rw [hL3] at hk3
  simp only [one_mul, id_eq] at hk0 hk1
  obtain ⟨G, ε, _, hGlp, hGng, hGm, hGsq, hGgam⟩ :=
    exists_nonGaussian_quantile_of_orthogonal hα le_rfl (hpoly_cont c) hk0 hk1 hk2 hx₀ hc_pos
  exact ⟨G, hGlp, hGng, hGm, hGsq, by rw [hGgam, hk3, mul_zero, add_zero]⟩

/-- Sharp existential form on `(ℝ, volume.restrict (Icc 0 1))`: for every `α > 0`, there exists a
second-order non-Gaussian random variable `𝒢` with `E{𝒢} = 0` and `E{𝒢²} = 1` such that
`E{h(𝒢; α)} ≠ α`. -/
theorem exists_nonGaussian_normalized_integral_gammaTransform_ne {α : ℝ} (hα : 0 < α) :
    let P := volume.restrict (Icc (0 : ℝ) 1)
    ∃ G : ℝ → ℝ, MemLp G 2 P ∧
      (¬ ∃ (m : ℝ) (v : ℝ≥0), HasLaw G (gaussianReal m v) P) ∧
      (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
      ∫ ω, gammaTransform (G ω) α ∂P ≠ α := by
  have hnot_quad : ∀ q₀ q₁ q₂ : ℝ, ∃ x : ℝ, gammaTransform x α ≠ q₀ + q₁ * x + q₂ * x ^ 2 := by
    intro q₀ q₁ q₂; by_contra! hq
    have hm := strictMono_gammaTransform hα
    have hp := gammaTransform_pos hα
    rcases lt_trichotomy q₂ 0 with hq₂ | rfl | hq₂
    · set x := max 1 ((|q₀| + |q₁| + 1) / (-q₂))
      have hx1 : 1 ≤ x := le_max_left _ _
      have hmul : |q₀| + |q₁| + 1 ≤ x * (-q₂) := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
      have hq1 : q₁ * x ≤ |q₁| * x := mul_le_mul_of_nonneg_right (le_abs_self q₁) (by linarith)
      nlinarith [le_abs_self q₀, abs_nonneg q₀, abs_nonneg q₁, hp x, hq x]
    · have h01 : gammaTransform 0 α < gammaTransform 1 α := hm zero_lt_one
      rw [hq 0, hq 1] at h01
      have hq₁ : 0 < q₁ := by linarith
      set x := -((|q₀| + 1) / q₁)
      have hx : q₁ * x = -(|q₀| + 1) := by dsimp [x]; field_simp
      linarith [le_abs_self q₀, hp x, hq x]
    · set x := -max 1 ((|q₁| + 1) / q₂)
      have hmono : gammaTransform (x - 1) α < gammaTransform x α := hm (by linarith)
      rw [hq (x - 1), hq x] at hmono
      have hxb : (|q₁| + 1) / q₂ ≤ -x := by simp [x]
      have hmul : |q₁| + 1 ≤ -(x * q₂) := by simpa [neg_mul] using (div_le_iff₀ hq₂).mp hxb
      have hlin_m : (q₀ + q₁ * x + q₂ * x ^ 2) - (q₀ + q₁ * (x - 1) + q₂ * (x - 1) ^ 2) =
          q₁ + 2 * (x * q₂) - q₂ := by ring
      linarith [le_abs_self q₁, abs_nonneg q₁]
  set h0 := gammaTransform 0 α
  set h1 := gammaTransform 1 α
  set hm1 := gammaTransform (-1) α
  obtain ⟨xStar, hxStar⟩ := hnot_quad h0 ((h1 - hm1) / 2) ((h1 + hm1 - 2 * h0) / 2)
  set R := |xStar| + 2
  have hR1 : 1 ≤ R := by linarith [abs_nonneg xStar]
  let f : ℝ → ℝ := fun x ↦ gammaTransform x α
  have hf_cont : Continuous f := continuous_gammaTransform hα
  let combo : (Fin 4 → ℝ) → ℝ → ℝ := fun d x ↦ d 0 + d 1 * x + d 2 * x ^ 2 + d 3 * f x
  have hcombo_cont : ∀ d, Continuous (combo d) := fun _ ↦ by fun_prop
  have hlin : ∀ g : ℝ → ℝ, Continuous g →
      ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, ∀ d, L d = ∫ x in Icc (-R) R, g x * combo d x := by
    intro g hg
    refine ⟨{
      toFun := fun d ↦ ∫ x in Icc (-R) R, g x * combo d x
      map_add' := fun d₁ d₂ ↦ by
        have heq : (fun x ↦ g x * combo (d₁ + d₂) x) =
            fun x ↦ g x * combo d₁ x + g x * combo d₂ x := by ext x; simp [combo]; ring
        rw [heq]
        exact integral_add (hg.mul (hcombo_cont d₁)).integrableOn_Icc
          (hg.mul (hcombo_cont d₂)).integrableOn_Icc
      map_smul' := fun r d ↦ by
        have heq : (fun x ↦ g x * combo (r • d) x) = fun x ↦ r * (g x * combo d x) := by
          ext x; simp [combo]; ring
        simp [heq, integral_const_mul] }, fun _ ↦ rfl⟩
  obtain ⟨M0, hM0⟩ := hlin (fun _ ↦ 1) continuous_const
  obtain ⟨M1, hM1⟩ := hlin id continuous_id
  obtain ⟨M2, hM2⟩ := hlin (fun x ↦ x ^ 2) (continuous_pow 2)
  let S : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![M0, M1, M2]
  have hker_ne : LinearMap.ker S ≠ ⊥ := by
    intro hbot
    have hrn := LinearMap.finrank_range_add_finrank_ker S
    have hle := Submodule.finrank_le (LinearMap.range S)
    rw [hbot] at hrn
    simp at hrn hle
    omega
  obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hex_ne : ∃ x₀ ∈ Ioo (-R) R, combo d₀ x₀ ≠ 0 := by
    by_contra! hall
    have z0 := hall 0 ⟨by linarith [abs_nonneg xStar], by linarith [abs_nonneg xStar]⟩
    have z1 := hall 1 ⟨by linarith [abs_nonneg xStar], by linarith [abs_nonneg xStar]⟩
    have zm1 := hall (-1) ⟨by linarith [abs_nonneg xStar], by linarith [abs_nonneg xStar]⟩
    have zx := hall xStar ⟨by linarith [neg_abs_le xStar], by linarith [le_abs_self xStar]⟩
    simp only [combo, f] at z0 z1 zm1 zx
    by_cases hd3 : d₀ 3 = 0
    · apply hd₀_ne; ext k; fin_cases k <;> simp [hd3] at z0 z1 zm1 ⊢ <;> linarith
    · have eq0 : d₀ 0 = -d₀ 3 * h0 := by dsimp [h0]; linarith
      have eq1 : d₀ 1 = -d₀ 3 * ((h1 - hm1) / 2) := by dsimp [h1, hm1]; linarith
      have eq2 : d₀ 2 = -d₀ 3 * ((h1 + hm1 - 2 * h0) / 2) := by dsimp [h0, h1, hm1]; linarith
      rw [eq0, eq1, eq2] at zx
      have hmul0 : d₀ 3 * (gammaTransform xStar α -
          (h0 + (h1 - hm1) / 2 * xStar + (h1 + hm1 - 2 * h0) / 2 * xStar ^ 2)) = 0 := by
        linarith
      exact hxStar (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hd3))
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex_ne
  set d := if 0 < combo d₀ x₀ then d₀ else -d₀
  have hd_ker : d ∈ LinearMap.ker S := by
    by_cases h : 0 < combo d₀ x₀ <;> simp [d, h, hd₀_mem, Submodule.neg_mem _ hd₀_mem]
  have hd_pos : 0 < combo d x₀ := by
    by_cases h : 0 < combo d₀ x₀
    · simp [d, h]
    · have hlt : combo d₀ x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hx₀_ne
      simp [d, h, combo]; linarith
  rw [LinearMap.mem_ker] at hd_ker
  have mk0 : M0 d = 0 := congrFun hd_ker 0
  have mk1 : M1 d = 0 := congrFun hd_ker 1
  have mk2 : M2 d = 0 := congrFun hd_ker 2
  rw [hM0] at mk0; rw [hM1] at mk1; rw [hM2] at mk2
  simp only [one_mul, id_eq] at mk0 mk1
  obtain ⟨G, ε, hε_pos, hGlp, hGng, hGm, hGsq, hGgam⟩ :=
    exists_nonGaussian_quantile_of_orthogonal hα hR1 (hcombo_cont d) mk0 mk1 mk2 hx₀ hd_pos
  refine ⟨G, hGlp, hGng, hGm, hGsq, ?_⟩
  have hsq_id : ∫ x in Icc (-R) R, (combo d x) ^ 2 =
      d 3 * ∫ x in Icc (-R) R, gammaTransform x α * combo d x := by
    let p0 : ℝ → ℝ := fun x ↦ d 0 * combo d x
    let p1 : ℝ → ℝ := fun x ↦ d 1 * (x * combo d x)
    let p2 : ℝ → ℝ := fun x ↦ d 2 * (x ^ 2 * combo d x)
    let p3 : ℝ → ℝ := fun x ↦ d 3 * (gammaTransform x α * combo d x)
    have hp0 : IntegrableOn p0 (Icc (-R) R) :=
      (continuous_const.mul (hcombo_cont d)).integrableOn_Icc
    have hp1 : IntegrableOn p1 (Icc (-R) R) :=
      (continuous_const.mul (continuous_id.mul (hcombo_cont d))).integrableOn_Icc
    have hp2 : IntegrableOn p2 (Icc (-R) R) :=
      (continuous_const.mul ((continuous_pow 2).mul (hcombo_cont d))).integrableOn_Icc
    have hp3 : IntegrableOn p3 (Icc (-R) R) :=
      (continuous_const.mul (hf_cont.mul (hcombo_cont d))).integrableOn_Icc
    have heq : (fun x ↦ (combo d x) ^ 2) = fun x ↦ ((p0 x + p1 x) + p2 x) + p3 x := by
      ext x; simp only [p0, p1, p2, p3, combo, f]; ring
    rw [heq, integral_add ((hp0.fun_add hp1).fun_add hp2) hp3,
      integral_add (hp0.fun_add hp1) hp2, integral_add hp0 hp1]
    simp only [p0, p1, p2, p3, integral_const_mul, mk0, mk1, mk2, mul_zero, add_zero, zero_add]
  have hsq_pos : 0 < ∫ x in Icc (-R) R, (combo d x) ^ 2 := by
    have hIoo_le : ∫ x in Ioo (-R) R, (combo d x) ^ 2 ≤ ∫ x in Icc (-R) R, (combo d x) ^ 2 :=
      setIntegral_mono_set ((hcombo_cont d).pow 2).integrableOn_Icc
        (Eventually.of_forall fun x ↦ sq_nonneg _) (Eventually.of_forall Ioo_subset_Icc_self)
    exact lt_of_lt_of_le (setIntegral_pos_of_pos_on_open isOpen_Ioo Ioo_subset_Icc_self
      ((hcombo_cont d).pow 2) (fun x _ ↦ sq_nonneg _) hx₀ (sq_pos_of_pos hd_pos)) hIoo_le
  rw [hGgam]
  intro heq_α
  have hint_zero : ∫ x in Icc (-R) R, gammaTransform x α * combo d x = 0 := by
    have hmul0 : ε * ∫ x in Icc (-R) R, gammaTransform x α * combo d x = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hε_pos.ne'
  rw [hint_zero, mul_zero] at hsq_id
  exact hsq_pos.ne' hsq_id

/-- Standardized incomplete Gamma cumulative distribution converges pointwise to `F(y)` as
`α → +∞`. -/
theorem tendsto_gammaCdf_standardized (y : ℝ) :
    Tendsto (fun α : ℝ ↦ gammaCdf α (α + y * √α)) atTop (𝓝 (stdNormalCdf y)) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  let k : ℕ → ℝ := fun n ↦ max 1 (2 * u n)
  have hk_pos : ∀ n, 0 < k n := fun n ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_top : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right 1 (2 * u n)) (Tendsto.const_mul_atTop two_pos hu)
  have hclt := ProbabilityTheory.tendsto_chiSquaredMeasure_standardized hk_pos hk_top
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hfront : ((gaussianReal 0 1).toProbabilityMeasure : Measure ℝ) (frontier (Iic y)) = 0 := by
    rw [Measure.coe_toProbabilityMeasure, frontier_Iic]; exact measure_singleton y
  have hmeas := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt hfront
  have hreal : Tendsto (fun n ↦ (((TauCeti.Probability.chiSquaredMeasure (k n)).map
      (fun x : ℝ ↦ (x - k n) / √(2 * k n))).real (Iic y))) atTop (𝓝 (stdNormalCdf y)) := by
    have hcoe := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas
    simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, Measure.real,
      stdNormalCdf_apply, ProbabilityTheory.cdf_eq_real] using hcoe
  refine hreal.congr' ?_
  filter_upwards [hu.eventually_ge_atTop 1] with n hn
  have hkn : k n = 2 * u n := max_eq_right (by linarith)
  have h2k : 0 < √(2 * k n) := Real.sqrt_pos.mpr (by positivity)
  have hmeas_aff : Measurable (fun x : ℝ ↦ (x - k n) / √(2 * k n)) := by fun_prop
  simp only [Measure.real, Measure.map_apply hmeas_aff measurableSet_Iic]
  have hpre : (fun x : ℝ ↦ (x - k n) / √(2 * k n)) ⁻¹' Iic y = Iic (k n + y * √(2 * k n)) := by
    ext x; simp only [mem_preimage, mem_Iic, div_le_iff₀ h2k]; constructor <;> intro h <;> linarith
  have h4 : √(2 * (2 * u n)) = 2 * √(u n) := by
    rw [show 2 * (2 * u n) = (2 : ℝ) ^ 2 * u n by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (2 * u n)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by linarith)
  rw [hpre, hkn, h4, show ((TauCeti.Probability.chiSquaredMeasure (2 * u n))
      (Iic (2 * u n + y * (2 * √(u n))))).toReal =
      cdf (TauCeti.Probability.chiSquaredMeasure (2 * u n)) (2 * (u n + y * √(u n))) by
      rw [ProbabilityTheory.cdf_eq_real, Measure.real]; congr 3; ring,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq (by linarith), Function.comp_apply, gammaCdf_apply]
  congr 1 <;> ring

/-- Standardized quantile convergence `(h(b; α) - α) / √α → b` as `α → +∞` for every `b ∈ ℝ`. -/
theorem tendsto_gammaTransform_sub_div_sqrt_atTop (b : ℝ) :
    Tendsto (fun α : ℝ ↦ (gammaTransform b α - α) / √α) atTop (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt1 : stdNormalCdf (b - ε / 2) < stdNormalCdf b := by
    simpa only [stdNormalCdf_apply] using
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith : b - ε / 2 < b)
  have hlt2 : stdNormalCdf b < stdNormalCdf (b + ε / 2) := by
    simpa only [stdNormalCdf_apply] using
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith : b < b + ε / 2)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_gammaCdf_standardized (b - ε / 2)).eventually (gt_mem_nhds hlt1),
    (tendsto_gammaCdf_standardized (b + ε / 2)).eventually (lt_mem_nhds hlt2)] with α hα h1 h2
  rw [← gammaCdf_gammaTransform hα b, gammaCdf_apply, gammaCdf_apply] at h1 h2
  have hlo : α + (b - ε / 2) * √α < gammaTransform b α := by
    by_contra! hle; exact not_le_of_gt h1 (TauCeti.regularizedGamma_monotone α hle)
  have hhi : gammaTransform b α < α + (b + ε / 2) * √α := by
    by_contra! hle; exact not_le_of_gt h2 (TauCeti.regularizedGamma_monotone α hle)
  have hsqrt : 0 < √α := Real.sqrt_pos.mpr hα
  rw [Real.dist_eq, abs_lt]
  have hdiv1 : b - ε / 2 < (gammaTransform b α - α) / √α :=
    (lt_div_iff₀ hsqrt).mpr (by linarith)
  have hdiv2 : (gammaTransform b α - α) / √α < b + ε / 2 :=
    (div_lt_iff₀ hsqrt).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Pointwise asymptotic `h(b; α) / α → 1` as `α → +∞` for every `b ∈ ℝ`. -/
theorem tendsto_gammaTransform_div_atTop (b : ℝ) :
    Tendsto (fun α : ℝ ↦ gammaTransform b α / α) atTop (𝓝 1) := by
  have hsqrt_inv : Tendsto (fun α : ℝ ↦ (√α)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hlim : Tendsto (fun α : ℝ ↦ 1 + ((gammaTransform b α - α) / √α) * (√α)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_gammaTransform_sub_div_sqrt_atTop b).mul hsqrt_inv)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  rw [inv_eq_one_div, div_mul_div_comm, mul_one, Real.mul_self_sqrt hα.le]
  field_simp; ring

/-- Universal asymptotic `E{h(𝒢; α)} / α → 1` as `α → +∞` for any second-order random variable
`𝒢 ∈ L²(P)` on a probability space. -/
theorem tendsto_integral_gammaTransform_div_atTop {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsProbabilityMeasure P] {G : Θ → ℝ} (hG : MemLp G 2 P) :
    Tendsto (fun α : ℝ ↦ (∫ ω, gammaTransform (G ω) α ∂P) / α) atTop (𝓝 1) := by
  rw [show (fun α : ℝ ↦ (∫ ω, gammaTransform (G ω) α ∂P) / α) =
      fun α : ℝ ↦ ∫ ω, gammaTransform (G ω) α / α ∂P by ext α; exact (integral_div α _).symm,
    show (1 : ℝ) = ∫ _ : Θ, (1 : ℝ) ∂P by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 2 + (G ω) ^ 2) ?_ ?_
    ((integrable_const 2).add hG.integrable_sq) ?_
  · exact Eventually.of_forall fun α ↦
      (((measurable_gammaTransform_left α).div_const α).comp_aemeasurable
        hG.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with α hα
    refine Eventually.of_forall fun ω ↦ ?_
    have hα0 : 0 < α := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (gammaTransform_pos hα0 (G ω)) hα0)]
    have hle := gammaTransform_le_two_mul_add_sq (by linarith : 3 < α) (G ω)
    have hdiv : gammaTransform (G ω) α / α ≤ 2 + (G ω) ^ 2 / α :=
      (div_le_iff₀ hα0).mpr (by calc
        gammaTransform (G ω) α ≤ 2 * α + (G ω) ^ 2 := hle
        _ = (2 + (G ω) ^ 2 / α) * α := by field_simp)
    linarith [div_le_self (sq_nonneg (G ω)) (by linarith : 1 ≤ α)]
  · exact Eventually.of_forall fun ω ↦ tendsto_gammaTransform_div_atTop (G ω)

/-! ### 4. Entrywise Expectations Under Uncertain Spectral Parameters -/

private theorem three_lt_alphaShape {δc : ℝ} (hδ0 : 0 < δc) (hδ1 : δc < √(7 / 11)) (m : Fin 6) :
    3 < alphaShape δc m := by
  have hsq : δc ^ 2 < 7 / 11 := by
    rw [← Real.sqrt_lt_sqrt_iff (sq_nonneg δc), Real.sqrt_sq hδ0.le]; exact hδ1
  rw [alphaShape_apply, sigmaC_apply, div_pow, Real.sq_sqrt (by norm_num)]
  have hm : (m.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ m.2
  have hinv : 11 / 2 < 1 / (2 * (δc ^ 2 / 7)) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  linarith

private lemma memLp_upperFactorMatrix_entry {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {δc : ℝ} (hδ0 : 0 < δc) (hδ1 : δc < √(7 / 11))
    {g : TauCeti.upperTriangle 6 → Θ → ℝ} (hg : ∀ ij, MemLp (g ij) 2 P) (k m : Fin 6) :
    MemLp (fun ω ↦ upperFactorMatrix δc (fun ij ↦ g ij ω) k m) 2 P := by
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · simp only [upperFactorMatrix_of_lt δc _ hkm]
    exact (hg ⟨(k, m), hkm.le⟩).const_mul (sigmaC δc)
  · simp only [upperFactorMatrix_diag]
    apply MemLp.const_mul _ (sigmaC δc)
    have hα3 := three_lt_alphaShape hδ0 hδ1 k
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ √(2 * gammaTransform (g ⟨(k, k), le_rfl⟩ ω) (alphaShape δc k))) P :=
      ((Real.continuous_sqrt.measurable.comp
        (measurable_const.mul (measurable_gammaTransform_left _))).comp_aemeasurable
        (hg ⟨(k, k), le_rfl⟩).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    have hdom : Integrable (fun ω ↦ 4 * alphaShape δc k + 2 * (g ⟨(k, k), le_rfl⟩ ω) ^ 2) P :=
      (integrable_const _).add ((hg ⟨(k, k), le_rfl⟩).integrable_sq.const_mul 2)
    refine hdom.mono' (hmeas.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    have hpos := gammaTransform_pos (by linarith : 0 < alphaShape δc k) (g ⟨(k, k), le_rfl⟩ ω)
    have hbd := gammaTransform_le_two_mul_add_sq hα3 (g ⟨(k, k), le_rfl⟩ ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (by positivity)]
    linarith
  · simp only [upperFactorMatrix_of_gt δc _ hmk]; exact memLp_const 0

private theorem integral_gramMatrixField_diag {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {δc : ℝ} (hδ0 : 0 < δc) (hδ1 : δc < √(7 / 11))
    {g : TauCeti.upperTriangle 6 → Θ → ℝ} (hg : ∀ ij, MemLp (g ij) 2 P)
    (hSq : ∀ ij, ∫ ω, (g ij ω) ^ 2 ∂P = 1) (m : Fin 6) :
    ∫ ω, gramMatrixField δc (fun ij ↦ g ij ω) m m ∂P =
      2 * sigmaC δc ^ 2 *
        (∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P) +
        sigmaC δc ^ 2 * (m.1 : ℝ) := by
  have hint_term : ∀ k : Fin 6,
      Integrable (fun ω ↦ (upperFactorMatrix δc (fun ij ↦ g ij ω) k m) ^ 2) P := fun k ↦
    (memLp_upperFactorMatrix_entry hδ0 hδ1 hg k m).integrable_sq
  have hexpand : ∀ ω, gramMatrixField δc (fun ij ↦ g ij ω) m m =
      ∑ k : Fin 6, (upperFactorMatrix δc (fun ij ↦ g ij ω) k m) ^ 2 := fun ω ↦ by
    simp [gramMatrixField_def, Matrix.mul_apply, sq]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun k _ ↦ hint_term k]
  have hterm : ∀ k : Fin 6, ∫ ω, (upperFactorMatrix δc (fun ij ↦ g ij ω) k m) ^ 2 ∂P =
      if k < m then sigmaC δc ^ 2 else if k = m then
        2 * sigmaC δc ^ 2 * ∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P
      else 0 := fun k ↦ by
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · simp only [hkm, ↓reduceIte, upperFactorMatrix_of_lt δc _ hkm, mul_pow]
      rw [integral_const_mul, hSq ⟨(k, m), hkm.le⟩, mul_one]
    · simp only [lt_irrefl, ↓reduceIte, upperFactorMatrix_diag]
      have hsq_eq : (fun ω ↦ (sigmaC δc *
          √(2 * gammaTransform (g ⟨(k, k), le_rfl⟩ ω) (alphaShape δc k))) ^ 2) =
          fun ω ↦ 2 * sigmaC δc ^ 2 *
            gammaTransform (g ⟨(k, k), le_rfl⟩ ω) (alphaShape δc k) := by
        ext ω
        have hp := gammaTransform_pos
          (lt_trans (by norm_num) (three_lt_alphaShape hδ0 hδ1 k)) (g ⟨(k, k), le_rfl⟩ ω)
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsq_eq, integral_const_mul]
    · simp [not_lt.mpr hmk.le, hmk.ne', upperFactorMatrix_of_gt δc _ hmk]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < m)]
  have hlt_sum : ∑ k ∈ Finset.univ.filter (· < m),
      (if k < m then sigmaC δc ^ 2 else if k = m then
        2 * sigmaC δc ^ 2 * ∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P
      else 0) = sigmaC δc ^ 2 * (m.1 : ℝ) := by
    have hcongr : ∑ k ∈ Finset.univ.filter (· < m),
        (if k < m then sigmaC δc ^ 2 else if k = m then
          2 * sigmaC δc ^ 2 * ∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P
        else 0) = ∑ _k ∈ Finset.Iio m, sigmaC δc ^ 2 := by
      refine Finset.sum_congr (by ext k; simp) fun k hk ↦ ?_
      rw [Finset.mem_Iio] at hk; simp [hk]
    rw [hcongr, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_comm]
  have hge_sum : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k < m),
      (if k < m then sigmaC δc ^ 2 else if k = m then
        2 * sigmaC δc ^ 2 * ∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P
      else 0) =
      2 * sigmaC δc ^ 2 * ∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P := by
    have h1 : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k < m),
        (if k < m then sigmaC δc ^ 2 else if k = m then
          2 * sigmaC δc ^ 2 * ∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P
        else 0) = ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k < m),
          if k = m then 2 * sigmaC δc ^ 2 *
            ∫ ω, gammaTransform (g ⟨(m, m), le_rfl⟩ ω) (alphaShape δc m) ∂P else 0 :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_right_iff.mpr fun hlt ↦
        absurd hlt (Finset.mem_filter.mp hk).2
    rw [h1, Finset.sum_ite_eq']
    exact ite_eq_left_iff.mpr fun hnot ↦
      absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ m, lt_irrefl m⟩) hnot
  rw [hlt_sum, hge_sum, add_comm]

private theorem integral_gramMatrixField_offDiag {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {δc : ℝ} (hδ0 : 0 < δc) (hδ1 : δc < √(7 / 11))
    {g : TauCeti.upperTriangle 6 → Θ → ℝ} (hIndep : iIndepFun g P)
    (hg : ∀ ij, MemLp (g ij) 2 P) (hMean : ∀ ij, ∫ ω, g ij ω ∂P = 0)
    {m n : Fin 6} (hmn : m ≠ n) :
    ∫ ω, gramMatrixField δc (fun ij ↦ g ij ω) m n ∂P = 0 := by
  have hint_prod : ∀ k : Fin 6, Integrable (fun ω ↦
      upperFactorMatrix δc (fun ij ↦ g ij ω) k m *
        upperFactorMatrix δc (fun ij ↦ g ij ω) k n) P := fun k ↦
    (memLp_upperFactorMatrix_entry hδ0 hδ1 hg k m).integrable_mul
      (memLp_upperFactorMatrix_entry hδ0 hδ1 hg k n)
  simp_rw [show ∀ ω, gramMatrixField δc (fun ij ↦ g ij ω) m n =
      ∑ k : Fin 6, upperFactorMatrix δc (fun ij ↦ g ij ω) k m *
        upperFactorMatrix δc (fun ij ↦ g ij ω) k n from fun ω ↦ by
    simp [gramMatrixField_def, Matrix.mul_apply]]
  rw [integral_finsetSum _ fun k _ ↦ hint_prod k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hzero_pair : ∀ (p q : Fin 6) (hkp : k ≤ p) (hkq : k ≤ q), p < q →
      ∫ ω, upperFactorMatrix δc (fun ij ↦ g ij ω) k p *
        upperFactorMatrix δc (fun ij ↦ g ij ω) k q ∂P = 0 := by
    intro p q hkp hkq hpq
    have hkq_lt : k < q := lt_of_le_of_lt hkp hpq
    have hij_ne : (⟨(k, p), hkp⟩ : TauCeti.upperTriangle 6) ≠ ⟨(k, q), hkq⟩ := fun heq ↦
      hpq.ne (congrArg (fun x : TauCeti.upperTriangle 6 ↦ x.1.2) heq)
    have hind_pq := hIndep.indepFun hij_ne
    rcases eq_or_lt_of_le hkp with rfl | hkp_lt
    · simp only [upperFactorMatrix_diag, upperFactorMatrix_of_lt δc _ hkq_lt]
      let φ : ℝ → ℝ := fun b ↦ sigmaC δc * √(2 * gammaTransform b (alphaShape δc k))
      let ψ : ℝ → ℝ := fun b ↦ sigmaC δc * b
      have hφm : Measurable φ :=
        measurable_const.mul (Real.continuous_sqrt.measurable.comp
          (measurable_const.mul (measurable_gammaTransform_left _)))
      have hψm : Measurable ψ := measurable_const.mul measurable_id
      change ∫ ω, (φ ∘ g ⟨(k, k), hkp⟩) ω * (ψ ∘ g ⟨(k, q), hkq⟩) ω ∂P = 0
      rw [(hind_pq.comp hφm hψm).integral_fun_mul_eq_mul_integral
        (hφm.comp_aemeasurable (hg _).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        (hψm.comp_aemeasurable (hg _).aestronglyMeasurable.aemeasurable).aestronglyMeasurable]
      simp [ψ, integral_const_mul, hMean]
    · simp only [upperFactorMatrix_of_lt δc _ hkp_lt, upperFactorMatrix_of_lt δc _ hkq_lt]
      have heq_mul : (fun ω ↦ (sigmaC δc * g ⟨(k, p), hkp⟩ ω) *
          (sigmaC δc * g ⟨(k, q), hkq⟩ ω)) =
          fun ω ↦ sigmaC δc ^ 2 * (g ⟨(k, p), hkp⟩ ω * g ⟨(k, q), hkq⟩ ω) := by ext ω; ring
      rw [heq_mul, integral_const_mul,
        hind_pq.integral_fun_mul_eq_mul_integral (hg _).aestronglyMeasurable
          (hg _).aestronglyMeasurable, hMean, zero_mul, mul_zero]
  by_cases hkm : k ≤ m
  · by_cases hkn : k ≤ n
    · rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact hzero_pair m n hkm hkn hlt
      · simpa only [mul_comm] using hzero_pair n m hkn hkm hgt
    · simp [upperFactorMatrix_of_gt δc _ (not_le.mp hkn)]
  · simp [upperFactorMatrix_of_gt δc _ (not_le.mp hkm)]

/-- Under a random spectral parameter distributed according to `P_S`, each coordinate
`(s, ξ) ↦ G_{ij}(x; s)(ξ)` remains second-order (`MemLp · 2`), centered (`E = 0`), and unit-variance
(`E[·²] = 1`) on the product space `P_S.prod P_Ξ`. -/
theorem memLp_and_normalized_perturbedCoord {𝒮 Ξ : Type*} [MeasurableSpace 𝒮] [MeasurableSpace Ξ]
    {P_S : Measure 𝒮} {P_Ξ : Measure Ξ} [IsProbabilityMeasure P_S] [IsProbabilityMeasure P_Ξ]
    {G : TauCeti.upperTriangle 6 → Space3 → 𝒮 → Ξ → ℝ} {x : Space3}
    (hMeas : ∀ ij, Measurable fun p : 𝒮 × Ξ ↦ G ij x p.1 p.2)
    (hLp : ∀ ij s, MemLp (G ij x s) 2 P_Ξ)
    (hMean : ∀ ij s, ∫ ξ, G ij x s ξ ∂P_Ξ = 0)
    (hSq : ∀ ij s, ∫ ξ, (G ij x s ξ) ^ 2 ∂P_Ξ = 1) (ij : TauCeti.upperTriangle 6) :
    MemLp (fun p : 𝒮 × Ξ ↦ G ij x p.1 p.2) 2 (P_S.prod P_Ξ) ∧
      (∫ p, G ij x p.1 p.2 ∂(P_S.prod P_Ξ) = 0) ∧
      (∫ p, (G ij x p.1 p.2) ^ 2 ∂(P_S.prod P_Ξ) = 1) := by
  have hmeas_sq : Measurable fun p : 𝒮 × Ξ ↦ ENNReal.ofReal ((G ij x p.1 p.2) ^ 2) :=
    ((hMeas ij).pow_const 2).ennreal_ofReal
  have hlint : ∫⁻ p, ENNReal.ofReal ((G ij x p.1 p.2) ^ 2) ∂(P_S.prod P_Ξ) = 1 := by
    rw [lintegral_prod _ hmeas_sq.aemeasurable]
    have hinner : ∀ s : 𝒮, ∫⁻ ξ, ENNReal.ofReal ((G ij x s ξ) ^ 2) ∂P_Ξ = 1 := fun s ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hLp ij s).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _), hSq ij s, ENNReal.ofReal_one]
    simp [hinner]
  have hint_sq : Integrable (fun p : 𝒮 × Ξ ↦ (G ij x p.1 p.2) ^ 2) (P_S.prod P_Ξ) := by
    refine ⟨((hMeas ij).pow_const 2).aestronglyMeasurable, ?_⟩
    simp [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _), hlint]
  have hmemLp : MemLp (fun p : 𝒮 × Ξ ↦ G ij x p.1 p.2) 2 (P_S.prod P_Ξ) :=
    (memLp_two_iff_integrable_sq (hMeas ij).aestronglyMeasurable).mpr hint_sq
  refine ⟨hmemLp, ?_, ?_⟩
  · rw [integral_prod _ (hmemLp.integrable one_le_two)]; simp [hMean ij]
  · rw [integral_prod _ hint_sq]; simp [hSq ij]

/-- Off-diagonal expectation vanishes (`E{[C̃(x)]_{mn}} = 0` for `m ≠ n`) under random spectral
parameters `S ~ P_S`. -/
theorem integral_perturbedGramMatrix_offDiag {𝒮 Ξ : Type*} [MeasurableSpace 𝒮]
    [MeasurableSpace Ξ] {P_S : Measure 𝒮} {P_Ξ : Measure Ξ} [IsProbabilityMeasure P_S]
    [IsProbabilityMeasure P_Ξ] {δc : ℝ} (hδ0 : 0 < δc) (hδ1 : δc < √(7 / 11))
    {G : TauCeti.upperTriangle 6 → Space3 → 𝒮 → Ξ → ℝ} {x : Space3}
    (hMeas : ∀ ij, Measurable fun p : 𝒮 × Ξ ↦ G ij x p.1 p.2)
    (hIndep : ∀ s, iIndepFun (fun ij ↦ G ij x s) P_Ξ)
    (hLp : ∀ ij s, MemLp (G ij x s) 2 P_Ξ)
    (hMean : ∀ ij s, ∫ ξ, G ij x s ξ ∂P_Ξ = 0)
    (hSq : ∀ ij s, ∫ ξ, (G ij x s ξ) ^ 2 ∂P_Ξ = 1) {m n : Fin 6} (hmn : m ≠ n) :
    ∫ p, gramMatrixField δc (fun ij ↦ G ij x p.1 p.2) m n ∂(P_S.prod P_Ξ) = 0 := by
  have hg_prod : ∀ ij, MemLp (fun p : 𝒮 × Ξ ↦ G ij x p.1 p.2) 2 (P_S.prod P_Ξ) :=
    fun ij ↦ (memLp_and_normalized_perturbedCoord hMeas hLp hMean hSq ij).1
  have hint_entry : Integrable (fun p : 𝒮 × Ξ ↦
      gramMatrixField δc (fun ij ↦ G ij x p.1 p.2) m n) (P_S.prod P_Ξ) := by
    rw [show (fun p : 𝒮 × Ξ ↦ gramMatrixField δc (fun ij ↦ G ij x p.1 p.2) m n) =
        fun p ↦ ∑ k : Fin 6, upperFactorMatrix δc (fun ij ↦ G ij x p.1 p.2) k m *
          upperFactorMatrix δc (fun ij ↦ G ij x p.1 p.2) k n by
      ext p; simp [gramMatrixField_def, Matrix.mul_apply]]
    exact integrable_finsetSum _ fun k _ ↦
      (memLp_upperFactorMatrix_entry hδ0 hδ1 hg_prod k m).integrable_mul
        (memLp_upperFactorMatrix_entry hδ0 hδ1 hg_prod k n)
  rw [integral_prod _ hint_entry]
  simp [fun s ↦ integral_gramMatrixField_offDiag hδ0 hδ1 (hIndep s) (fun ij ↦ hLp ij s)
    (fun ij ↦ hMean ij s) hmn]

/-- Diagonal expectation identity `E{[C̃(x)]_{mm}} = 2 σ_c² E{h(G_{mm}(x; S); α_m)} + σ_c² m`
under random spectral parameters `S ~ P_S`. -/
theorem integral_perturbedGramMatrix_diag {𝒮 Ξ : Type*} [MeasurableSpace 𝒮]
    [MeasurableSpace Ξ] {P_S : Measure 𝒮} {P_Ξ : Measure Ξ} [IsProbabilityMeasure P_S]
    [IsProbabilityMeasure P_Ξ] {δc : ℝ} (hδ0 : 0 < δc) (hδ1 : δc < √(7 / 11))
    {G : TauCeti.upperTriangle 6 → Space3 → 𝒮 → Ξ → ℝ} {x : Space3}
    (hMeas : ∀ ij, Measurable fun p : 𝒮 × Ξ ↦ G ij x p.1 p.2)
    (hLp : ∀ ij s, MemLp (G ij x s) 2 P_Ξ)
    (hMean : ∀ ij s, ∫ ξ, G ij x s ξ ∂P_Ξ = 0)
    (hSq : ∀ ij s, ∫ ξ, (G ij x s ξ) ^ 2 ∂P_Ξ = 1) (m : Fin 6) :
    ∫ p, gramMatrixField δc (fun ij ↦ G ij x p.1 p.2) m m ∂(P_S.prod P_Ξ) =
      2 * sigmaC δc ^ 2 *
        (∫ p, gammaTransform (G ⟨(m, m), le_rfl⟩ x p.1 p.2) (alphaShape δc m) ∂(P_S.prod P_Ξ)) +
        sigmaC δc ^ 2 * (m.1 : ℝ) :=
  integral_gramMatrixField_diag hδ0 hδ1
    (fun ij ↦ (memLp_and_normalized_perturbedCoord hMeas hLp hMean hSq ij).1)
    (fun ij ↦ (memLp_and_normalized_perturbedCoord hMeas hLp hMean hSq ij).2.2) m

/-- Small-dispersion asymptotic (`δ_c → 0⁺`, equivalently `α_m → +∞`): for every `(m, n)`, the
entrywise expectation `E{[C̃(x)]_{mn}}` under random spectral parameters converges to
`[I₆]_{mn}`. -/
theorem tendsto_integral_perturbedGramMatrix {𝒮 Ξ : Type*} [MeasurableSpace 𝒮]
    [MeasurableSpace Ξ] {P_S : Measure 𝒮} {P_Ξ : Measure Ξ} [IsProbabilityMeasure P_S]
    [IsProbabilityMeasure P_Ξ] {G : TauCeti.upperTriangle 6 → Space3 → 𝒮 → Ξ → ℝ} {x : Space3}
    (hMeas : ∀ ij, Measurable fun p : 𝒮 × Ξ ↦ G ij x p.1 p.2)
    (hIndep : ∀ s, iIndepFun (fun ij ↦ G ij x s) P_Ξ)
    (hLp : ∀ ij s, MemLp (G ij x s) 2 P_Ξ)
    (hMean : ∀ ij s, ∫ ξ, G ij x s ξ ∂P_Ξ = 0)
    (hSq : ∀ ij s, ∫ ξ, (G ij x s ξ) ^ 2 ∂P_Ξ = 1) (m n : Fin 6) :
    Tendsto (fun δc : ℝ ↦ ∫ p, gramMatrixField δc (fun ij ↦ G ij x p.1 p.2) m n ∂(P_S.prod P_Ξ))
      (𝓝[>] 0) (𝓝 ((1 : Matrix (Fin 6) (Fin 6) ℝ) m n)) := by
  have hev_win : ∀ᶠ δc in 𝓝[>] (0 : ℝ), 0 < δc ∧ δc < √(7 / 11) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds (by positivity : (0 : ℝ) < √(7 / 11))] with δc hlt hgt
    exact ⟨hgt, hlt⟩
  by_cases hmn : m = n
  · subst hmn
    simp only [Matrix.one_apply_eq]
    have hsigma_zero : Tendsto (fun δc : ℝ ↦ sigmaC δc ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun δc : ℝ ↦ sigmaC δc ^ 2 := by
        rw [show (fun δc : ℝ ↦ sigmaC δc ^ 2) = fun δc : ℝ ↦ (δc / √7) ^ 2 by
          ext δc; rw [sigmaC_apply]]
        fun_prop
      simpa [sigmaC_apply] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsigma_pos : ∀ᶠ δc in 𝓝[>] (0 : ℝ), 0 < 2 * sigmaC δc ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with δc (hδ : 0 < δc)
      rw [sigmaC_apply]; positivity
    have halpha_top : Tendsto (fun δc : ℝ ↦ alphaShape δc m) (𝓝[>] 0) atTop := by
      rw [show (fun δc : ℝ ↦ alphaShape δc m) =
          fun δc : ℝ ↦ (2 * sigmaC δc ^ 2)⁻¹ + (-((m.1 : ℝ) / 2)) by
        ext δc; rw [alphaShape_apply, one_div, sub_eq_add_neg]]
      have h2s : Tendsto (fun δc : ℝ ↦ 2 * sigmaC δc ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using hsigma_zero.const_mul 2) hsigma_pos
      exact tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (-((m.1 : ℝ) / 2))
        (tendsto_inv_nhdsGT_zero.comp h2s)
    have hGmm_lp := (memLp_and_normalized_perturbedCoord (P_S := P_S) (P_Ξ := P_Ξ)
      hMeas hLp hMean hSq ⟨(m, m), le_rfl⟩).1
    have hratio := (tendsto_integral_gammaTransform_div_atTop hGmm_lp).comp halpha_top
    have hcomb : Tendsto (fun δc : ℝ ↦
        (1 - sigmaC δc ^ 2 * (m.1 : ℝ)) *
          ((∫ p, gammaTransform (G ⟨(m, m), le_rfl⟩ x p.1 p.2) (alphaShape δc m)
            ∂(P_S.prod P_Ξ)) / alphaShape δc m) +
          sigmaC δc ^ 2 * (m.1 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun δc : ℝ ↦ 1 - sigmaC δc ^ 2 * (m.1 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hsigma_zero.mul_const (m.1 : ℝ))
      have h2 : Tendsto (fun δc : ℝ ↦ sigmaC δc ^ 2 * (m.1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsigma_zero.mul_const (m.1 : ℝ)
      simpa using (h1.mul hratio).add h2
    refine hcomb.congr' ?_
    filter_upwards [hev_win] with δc ⟨hδ0, hδ1⟩
    rw [integral_perturbedGramMatrix_diag hδ0 hδ1 hMeas hLp hMean hSq m]
    have hα_ne : alphaShape δc m ≠ 0 := (lt_trans (by norm_num) (three_lt_alphaShape hδ0 hδ1 m)).ne'
    have hs_ne : sigmaC δc ≠ 0 := by rw [sigmaC_apply]; positivity
    have hprod_id : 1 - sigmaC δc ^ 2 * (m.1 : ℝ) = 2 * sigmaC δc ^ 2 * alphaShape δc m := by
      rw [alphaShape_apply]; field_simp
    rw [hprod_id, mul_assoc (2 * sigmaC δc ^ 2), mul_div_cancel₀ _ hα_ne]
  · simp only [Matrix.one_apply_ne hmn]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_win] with δc ⟨hδ0, hδ1⟩
    exact (integral_perturbedGramMatrix_offDiag hδ0 hδ1 hMeas hIndep hLp hMean hSq hmn).symm

end Papers.arxiv_2106_07706

end

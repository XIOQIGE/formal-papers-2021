module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian He, Shifeng Huo, and Tianhui Yang,
   "An adaptive mixture-population Monte Carlo method for likelihood-free inference",
   arXiv:2112.00420 (v1), https://arxiv.org/abs/2112.00420v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Likelihood-Free Bayesian Inference, ABC Bandwidth Convergence, and State-Space Models

This module formalizes the mathematical formulation of likelihood-free Bayesian posterior inference
from Sections 1–2 of Zhijian He, Shifeng Huo, and Tianhui Yang,
*"An adaptive mixture-population Monte Carlo method for likelihood-free inference"*
(arXiv:2112.00420v1). It covers:

1. **Kullback–Leibler divergence asymmetry**: explicit non-symmetric Gaussian density witness
   for `InformationTheory.densityKLDiv` bridged to `InformationTheory.klDiv`.
2. **Bayesian posterior density and unbiased intractable-likelihood representation**: marginal
   evidence `Papers.arxiv_2112_00420.marginalEvidence`, normalized posterior density
   `Papers.arxiv_2112_00420.bayesPosteriorDensity`, model-based intractable likelihood
   `intractableLikelihood`, measure-theoretic `withDensity` expectation bridge,
   and signed estimator decomposition (`Papers.arxiv_2112_00420.estimatorPosPart`,
   `Papers.arxiv_2112_00420.estimatorNegPart`).
3. **Approximate Bayesian Computation (ABC)**: kernel likelihood estimator
   `abcKernelEstimator`, ABC likelihood `abcLikelihood`,
   ABC posterior `abcPosteriorDensity`, $d$-dimensional rescaled Euclidean kernel
   `abcScaledKernel`, $h \to 0^+$ bandwidth convergence to the summary-statistic
   posterior, Fisher–Neyman sufficiency collapse to the exact posterior, and a concrete bivariate
   Gaussian witness separating summary and exact posteriors for a non-sufficient statistic.
4. **State-space Markov models**: trajectory prior density `ssmLatentDensity`,
   observation conditional density `Papers.arxiv_2112_00420.ssmObsConditionalDensity`, marginal
   likelihood `ssmMarginalLikelihood`, matching the general unbiased estimator
   form, together with inductive proof of product-measure integrability and unit total mass of the
   latent Markov trajectory density.

## Main declarations

- `Papers.arxiv_2112_00420.exists_densityKLDiv_ne_symm`
- `Papers.arxiv_2112_00420.marginalEvidence`, `Papers.arxiv_2112_00420.bayesPosteriorDensity`,
  `Papers.arxiv_2112_00420.integral_bayesPosteriorDensity_eq_one`,
  `Papers.arxiv_2112_00420.isProbabilityMeasure_withDensity_bayesPosteriorDensity`
- `Papers.arxiv_2112_00420.intractableLikelihood`,
  `Papers.arxiv_2112_00420.intractableLikelihood_eq_integral_withDensity`,
  `Papers.arxiv_2112_00420.estimatorPosPart`, `Papers.arxiv_2112_00420.estimatorNegPart`,
  `Papers.arxiv_2112_00420.intractableLikelihood_eq_pos_sub_neg`
- `Papers.arxiv_2112_00420.abcKernelEstimator`, `Papers.arxiv_2112_00420.abcLikelihood`,
  `Papers.arxiv_2112_00420.abcPosteriorDensity`, `Papers.arxiv_2112_00420.abcScaledKernel`,
  `Papers.arxiv_2112_00420.integral_abcScaledKernel_eq_one`,
  `Papers.arxiv_2112_00420.tendsto_abcScaledKernel_integral_nhdsGT_zero`,
  `Papers.arxiv_2112_00420.tendsto_abcSummaryPosterior_nhdsGT_zero`,
  `Papers.arxiv_2112_00420.tendsto_abcPosterior_nhdsGT_zero`,
  `Papers.arxiv_2112_00420.bayesPosteriorDensity_eq_of_sufficient_factorization`,
  `Papers.arxiv_2112_00420.tendsto_abcPosterior_nhdsGT_zero_of_sufficient`,
  `Papers.arxiv_2112_00420.exists_summary_posterior_ne_exact_posterior`
- `Papers.arxiv_2112_00420.ssmLatentDensity`, `Papers.arxiv_2112_00420.ssmObsConditionalDensity`,
  `Papers.arxiv_2112_00420.ssmMarginalLikelihood`,
  `Papers.arxiv_2112_00420.ssmMarginalLikelihood_eq_intractableLikelihood`,
  `Papers.arxiv_2112_00420.integral_ssmLatentDensity_eq_one`

## Source correspondence

- `MPMC-IL-arXiv.tex`, Section 1 (Introduction):
  - KL asymmetry: `Papers.arxiv_2112_00420.exists_densityKLDiv_ne_symm`.
- `MPMC-IL-arXiv.tex`, Section 2:
  - Eq. (1): `Papers.arxiv_2112_00420.marginalEvidence`,
    `Papers.arxiv_2112_00420.bayesPosteriorDensity`,
    `Papers.arxiv_2112_00420.integral_bayesPosteriorDensity_eq_one`,
    `Papers.arxiv_2112_00420.isProbabilityMeasure_withDensity_bayesPosteriorDensity`.
  - Example 2.1, Eq. (3), and Section 3.1 ABC estimator:
    `Papers.arxiv_2112_00420.abcKernelEstimator`, `Papers.arxiv_2112_00420.abcLikelihood`,
    `Papers.arxiv_2112_00420.abcPosteriorDensity`, `Papers.arxiv_2112_00420.abcScaledKernel`,
    `Papers.arxiv_2112_00420.integral_abcScaledKernel_eq_one`,
    `Papers.arxiv_2112_00420.tendsto_abcScaledKernel_integral_nhdsGT_zero`,
    `Papers.arxiv_2112_00420.tendsto_abcSummaryPosterior_nhdsGT_zero`,
    `Papers.arxiv_2112_00420.tendsto_abcPosterior_nhdsGT_zero`,
    `Papers.arxiv_2112_00420.bayesPosteriorDensity_eq_of_sufficient_factorization`,
    `Papers.arxiv_2112_00420.tendsto_abcPosterior_nhdsGT_zero_of_sufficient`,
    `Papers.arxiv_2112_00420.exists_summary_posterior_ne_exact_posterior`.
  - Example 2.2 (Eq. (4)): `Papers.arxiv_2112_00420.ssmLatentDensity`,
    `ssmObsConditionalDensity`, `ssmMarginalLikelihood`,
    `Papers.arxiv_2112_00420.ssmMarginalLikelihood_eq_intractableLikelihood`,
    `Papers.arxiv_2112_00420.integral_ssmLatentDensity_eq_one`.
  - Eq. (5) and Section 3.1 signed decomposition:
    `Papers.arxiv_2112_00420.intractableLikelihood`,
    `Papers.arxiv_2112_00420.intractableLikelihood_eq_integral_withDensity`,
    `Papers.arxiv_2112_00420.estimatorPosPart`, `Papers.arxiv_2112_00420.estimatorNegPart`,
    `Papers.arxiv_2112_00420.intractableLikelihood_eq_pos_sub_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2112_00420

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Real Topology BigOperators

/-! ### 1. KL divergence asymmetry -/

section KLAsymmetry

private lemma log_gaussianPDFReal_div_eq {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal 0 v₁ x / gaussianPDFReal 0 v₂ x) =
      2⁻¹ * Real.log ((v₂ : ℝ) / v₁) - x ^ 2 / (2 * v₁) + x ^ 2 / (2 * v₂) := by
  have hv₁' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have h1 : 0 < gaussianPDFReal 0 v₁ x := gaussianPDFReal_pos 0 v₁ x hv₁
  have h2 : 0 < gaussianPDFReal 0 v₂ x := gaussianPDFReal_pos 0 v₂ x hv₂
  rw [Real.log_div h1.ne' h2.ne', gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hv₁'.ne', Real.log_mul (by positivity) hv₂'.ne',
    Real.log_div hv₂'.ne' hv₁'.ne']
  ring

private lemma integrable_gaussianPDFReal_mul_log_div {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Integrable (fun x ↦ gaussianPDFReal 0 v₁ x *
      Real.log (gaussianPDFReal 0 v₁ x / gaussianPDFReal 0 v₂ x)) volume := by
  have hL2 : MemLp id 2 (gaussianReal 0 v₁) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v₁) := hL2.integrable_sq
  have hlog : Integrable (fun x : ℝ ↦ Real.log (gaussianPDFReal 0 v₁ x / gaussianPDFReal 0 v₂ x))
      (gaussianReal 0 v₁) := by
    simp_rw [log_gaussianPDFReal_div_eq hv₁ hv₂]
    exact (((integrable_const _).sub (hsq.div_const _)).add (hsq.div_const _))
  rw [gaussianReal_of_var_ne_zero 0 hv₁, gaussianPDF_def] at hlog
  exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_gaussianPDFReal 0 v₁).aemeasurable
    (ae_of_all _ (gaussianPDFReal_nonneg 0 v₁))).mp hlog

private lemma densityKLDiv_gaussianPDFReal_eq_toReal_klDiv {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    InformationTheory.densityKLDiv volume (gaussianPDFReal 0 v₁) (gaussianPDFReal 0 v₂) =
      (InformationTheory.klDiv (gaussianReal 0 v₁) (gaussianReal 0 v₂)).toReal := by
  have hprob₁ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v₁ x)) := by
    rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 hv₁]
    infer_instance
  have hprob₂ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v₂ x)) := by
    rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 hv₂]
    infer_instance
  have hbridge := InformationTheory.toReal_klDiv_withDensity_eq_densityKLDiv
    (measurable_gaussianPDFReal 0 v₁) (measurable_gaussianPDFReal 0 v₂)
    (gaussianPDFReal_nonneg 0 v₁) (fun x ↦ gaussianPDFReal_pos 0 v₂ x hv₂)
    (integrable_gaussianPDFReal_mul_log_div hv₁ hv₂)
  rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 hv₁] at hbridge
  rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 hv₂] at hbridge
  exact hbridge.symm

/-- Existence of two strictly positive measurable Lebesgue probability densities on `ℝ` with
integrable log-likelihood ratios and asymmetric Kullback–Leibler divergences
`InformationTheory.densityKLDiv volume q₁ q₂ ≠ InformationTheory.densityKLDiv volume q₂ q₁`. -/
theorem exists_densityKLDiv_ne_symm :
    ∃ (q₁ q₂ : ℝ → ℝ),
      Measurable q₁ ∧ Measurable q₂ ∧
      (∀ x, 0 < q₁ x) ∧ (∀ x, 0 < q₂ x) ∧
      (∫ x, q₁ x = 1) ∧ (∫ x, q₂ x = 1) ∧
      Integrable (fun x ↦ q₁ x * Real.log (q₁ x / q₂ x)) volume ∧
      Integrable (fun x ↦ q₂ x * Real.log (q₂ x / q₁ x)) volume ∧
      InformationTheory.densityKLDiv volume q₁ q₂ ≠
        InformationTheory.densityKLDiv volume q₂ q₁ := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hv4 : (4 : ℝ≥0) ≠ 0 := by norm_num
  refine ⟨gaussianPDFReal 0 1, gaussianPDFReal 0 4,
    measurable_gaussianPDFReal 0 1, measurable_gaussianPDFReal 0 4,
    fun x ↦ gaussianPDFReal_pos 0 1 x hv1, fun x ↦ gaussianPDFReal_pos 0 4 x hv4,
    integral_gaussianPDFReal_eq_one 0 hv1, integral_gaussianPDFReal_eq_one 0 hv4,
    integrable_gaussianPDFReal_mul_log_div hv1 hv4,
    integrable_gaussianPDFReal_mul_log_div hv4 hv1, ?_⟩
  rw [densityKLDiv_gaussianPDFReal_eq_toReal_klDiv hv1 hv4,
    densityKLDiv_gaussianPDFReal_eq_toReal_klDiv hv4 hv1,
    InformationTheory.toReal_klDiv_gaussianReal 0 0 hv1 hv4,
    InformationTheory.toReal_klDiv_gaussianReal 0 0 hv4 hv1]
  have hlog4 : Real.log ((4 : ℝ) / 1) = 2 * Real.log 2 := by
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog_inv : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, ← div_one (4 : ℝ), hlog4]
  simp only [NNReal.coe_one, NNReal.coe_ofNat, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [hlog4, hlog_inv]
  intro heq
  have hlt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  linarith

end KLAsymmetry

/-! ### 2. Bayesian posterior density and model-based unbiased likelihood -/

section PosteriorAndLikelihood

/-- Marginal likelihood (evidence) `∫ θ, prior θ * lik θ ∂ν` of a Bayesian model. -/
noncomputable def marginalEvidence {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) (prior lik : Θ → ℝ) : ℝ :=
  ∫ θ, prior θ * lik θ ∂ν

/-- Definitional unfolding of `ProbabilityTheory.marginalEvidence`. -/
theorem marginalEvidence_def {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) (prior lik : Θ → ℝ) :
    marginalEvidence ν prior lik = ∫ θ, prior θ * lik θ ∂ν := rfl

/-- Nonnegativity of `ProbabilityTheory.marginalEvidence` for nonnegative prior and likelihood. -/
theorem marginalEvidence_nonneg {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ) :
    0 ≤ marginalEvidence ν prior lik := by
  rw [marginalEvidence_def]
  exact integral_nonneg fun θ ↦ mul_nonneg (hprior θ) (hlik θ)

/-- Normalized Bayesian posterior density `prior θ * lik θ / marginalEvidence ν prior lik`. -/
noncomputable def bayesPosteriorDensity {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) (prior lik : Θ → ℝ) (θ : Θ) : ℝ :=
  prior θ * lik θ / marginalEvidence ν prior lik

/-- Definitional unfolding of `ProbabilityTheory.bayesPosteriorDensity`. -/
theorem bayesPosteriorDensity_def {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) (prior lik : Θ → ℝ) :
    bayesPosteriorDensity ν prior lik =
      fun θ ↦ prior θ * lik θ / marginalEvidence ν prior lik := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bayesPosteriorDensity`. -/
@[simp, grind =]
theorem bayesPosteriorDensity_apply {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) (prior lik : Θ → ℝ) (θ : Θ) :
    bayesPosteriorDensity ν prior lik θ =
      prior θ * lik θ / marginalEvidence ν prior lik := rfl

/-- Nonnegativity of `ProbabilityTheory.bayesPosteriorDensity` for nonnegative prior and
likelihood. -/
theorem bayesPosteriorDensity_nonneg {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ) (θ : Θ) :
    0 ≤ bayesPosteriorDensity ν prior lik θ :=
  div_nonneg (mul_nonneg (hprior θ) (hlik θ)) (marginalEvidence_nonneg hprior hlik)

/-- Strict positivity of `ProbabilityTheory.bayesPosteriorDensity` when the prior, likelihood, and
marginal evidence are all strictly positive. -/
theorem bayesPosteriorDensity_pos {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ} {θ : Θ}
    (hprior : 0 < prior θ) (hlik : 0 < lik θ) (hev : 0 < marginalEvidence ν prior lik) :
    0 < bayesPosteriorDensity ν prior lik θ :=
  div_pos (mul_pos hprior hlik) hev

/-- Measurability of `ProbabilityTheory.bayesPosteriorDensity` from measurable prior and
likelihood. -/
theorem measurable_bayesPosteriorDensity {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ}
    (hprior : Measurable prior) (hlik : Measurable lik) :
    Measurable (bayesPosteriorDensity ν prior lik) :=
  (hprior.mul hlik).div_const _

/-- Integrability of `ProbabilityTheory.bayesPosteriorDensity` when the unnormalized product
`prior * lik` is `ν`-integrable. -/
theorem integrable_bayesPosteriorDensity {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ}
    (hint : Integrable (fun θ ↦ prior θ * lik θ) ν) :
    Integrable (bayesPosteriorDensity ν prior lik) ν :=
  hint.div_const (marginalEvidence ν prior lik)

/-- The Bayesian posterior density integrates to `1` when the unnormalized product is integrable
and the marginal evidence is nonzero. -/
theorem integral_bayesPosteriorDensity_eq_one {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ}
    (hint : Integrable (fun θ ↦ prior θ * lik θ) ν)
    (hev : marginalEvidence ν prior lik ≠ 0) :
    ∫ θ, bayesPosteriorDensity ν prior lik θ ∂ν = 1 := by
  have heq : bayesPosteriorDensity ν prior lik =
      fun θ ↦ (ContinuousLinearMap.mul ℝ ℝ (marginalEvidence ν prior lik)⁻¹)
        (prior θ * lik θ) := by
    ext θ
    rw [bayesPosteriorDensity_apply, ContinuousLinearMap.mul_apply', div_eq_inv_mul]
  rw [heq, ContinuousLinearMap.integral_comp_comm _ hint, ContinuousLinearMap.mul_apply',
    ← marginalEvidence_def, inv_mul_cancel₀ hev]

/-- The Bayesian posterior density induces a probability measure via `Measure.withDensity` when
the prior and likelihood are nonnegative, their product is integrable, and the evidence is
strictly positive. -/
theorem isProbabilityMeasure_withDensity_bayesPosteriorDensity {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ}
    (hprior : ∀ θ, 0 ≤ prior θ) (hlik : ∀ θ, 0 ≤ lik θ)
    (hint : Integrable (fun θ ↦ prior θ * lik θ) ν)
    (hev : 0 < marginalEvidence ν prior lik) :
    IsProbabilityMeasure
      (ν.withDensity fun θ ↦ ENNReal.ofReal (bayesPosteriorDensity ν prior lik θ)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_bayesPosteriorDensity hint)
      (ae_of_all _ (bayesPosteriorDensity_nonneg hprior hlik)),
    integral_bayesPosteriorDensity_eq_one hint hev.ne', ENNReal.ofReal_one]

/-- Positive scalar rescaling of the likelihood leaves `ProbabilityTheory.bayesPosteriorDensity`
unchanged when the unnormalized product is integrable. -/
theorem bayesPosteriorDensity_const_mul_lik {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior lik : Θ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hint : Integrable (fun θ ↦ prior θ * lik θ) ν) :
    bayesPosteriorDensity ν prior (fun θ ↦ c * lik θ) = bayesPosteriorDensity ν prior lik := by
  ext θ
  have hmul : (fun θ' ↦ prior θ' * (c * lik θ')) =
      fun θ' ↦ (ContinuousLinearMap.mul ℝ ℝ c) (prior θ' * lik θ') := by
    ext θ'
    rw [ContinuousLinearMap.mul_apply']
    ring
  rw [bayesPosteriorDensity_apply, bayesPosteriorDensity_apply, marginalEvidence_def,
    marginalEvidence_def, hmul, ContinuousLinearMap.integral_comp_comm _ hint,
    ContinuousLinearMap.mul_apply']
  calc
    prior θ * (c * lik θ) / (c * ∫ θ', prior θ' * lik θ' ∂ν)
        = (c * (prior θ * lik θ)) / (c * ∫ θ', prior θ' * lik θ' ∂ν) := by ring
    _ = prior θ * lik θ / ∫ θ', prior θ' * lik θ' ∂ν := mul_div_mul_left _ _ hc

/-- Model-based intractable likelihood `∫ x, Ψ x yobs θ * condPdf θ x ∂μX`, representing
$\mathbb{E}_{X \sim p(\cdot \mid \theta)}[\Psi(X; y_{\mathrm{obs}}, \theta)]$. -/
noncomputable def intractableLikelihood {Θ X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (condPdf : Θ → X → ℝ) (Ψ : X → Y → Θ → ℝ)
    (yobs : Y) (θ : Θ) : ℝ :=
  ∫ x, Ψ x yobs θ * condPdf θ x ∂μX

/-- Definitional unfolding of `ProbabilityTheory.intractableLikelihood`. -/
theorem intractableLikelihood_def {Θ X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (condPdf : Θ → X → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y) :
    intractableLikelihood μX condPdf Ψ yobs =
      fun θ ↦ ∫ x, Ψ x yobs θ * condPdf θ x ∂μX := rfl

/-- Pointwise evaluation of `ProbabilityTheory.intractableLikelihood`. -/
@[simp, grind =]
theorem intractableLikelihood_apply {Θ X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (condPdf : Θ → X → ℝ) (Ψ : X → Y → Θ → ℝ) (yobs : Y) (θ : Θ) :
    intractableLikelihood μX condPdf Ψ yobs θ = ∫ x, Ψ x yobs θ * condPdf θ x ∂μX := rfl

/-- Nonnegativity of `ProbabilityTheory.intractableLikelihood` when both estimator and model
density are nonnegative. -/
theorem intractableLikelihood_nonneg {Θ X Y : Type*} [MeasurableSpace X]
    {μX : Measure X} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y} {θ : Θ}
    (hΨ : ∀ x, 0 ≤ Ψ x yobs θ) (hcond : ∀ x, 0 ≤ condPdf θ x) :
    0 ≤ intractableLikelihood μX condPdf Ψ yobs θ := by
  rw [intractableLikelihood_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (hΨ x) (hcond x)

/-- Bridge expressing `ProbabilityTheory.intractableLikelihood` as the expectation of `Ψ` under
the density measure `μX.withDensity (ENNReal.ofReal ∘ condPdf θ)`. -/
theorem intractableLikelihood_eq_integral_withDensity {Θ X Y : Type*} [MeasurableSpace X]
    {μX : Measure X} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y} {θ : Θ}
    (hm : Measurable (condPdf θ)) (hnn : ∀ x, 0 ≤ condPdf θ x) :
    ∫ x, Ψ x yobs θ ∂(μX.withDensity fun x ↦ ENNReal.ofReal (condPdf θ x)) =
      intractableLikelihood μX condPdf Ψ yobs θ := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hm.aemeasurable (ae_of_all _ hnn),
    intractableLikelihood_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Positive part `max (Ψ x yobs θ) 0` of a signed likelihood estimator. -/
def estimatorPosPart {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) (x : X) (yobs : Y) (θ : Θ) : ℝ :=
  max (Ψ x yobs θ) 0

/-- Definitional unfolding of `ProbabilityTheory.estimatorPosPart`. -/
theorem estimatorPosPart_def {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) :
    estimatorPosPart Ψ = fun x yobs θ ↦ max (Ψ x yobs θ) 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.estimatorPosPart`. -/
@[simp, grind =]
theorem estimatorPosPart_apply {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) (x : X) (yobs : Y) (θ : Θ) :
    estimatorPosPart Ψ x yobs θ = max (Ψ x yobs θ) 0 := rfl

/-- Nonnegativity of `ProbabilityTheory.estimatorPosPart`. -/
theorem estimatorPosPart_nonneg {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) (x : X) (yobs : Y) (θ : Θ) :
    0 ≤ estimatorPosPart Ψ x yobs θ :=
  le_max_right _ _

/-- Negative part `max (-Ψ x yobs θ) 0` of a signed likelihood estimator. -/
def estimatorNegPart {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) (x : X) (yobs : Y) (θ : Θ) : ℝ :=
  max (-Ψ x yobs θ) 0

/-- Definitional unfolding of `ProbabilityTheory.estimatorNegPart`. -/
theorem estimatorNegPart_def {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) :
    estimatorNegPart Ψ = fun x yobs θ ↦ max (-Ψ x yobs θ) 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.estimatorNegPart`. -/
@[simp, grind =]
theorem estimatorNegPart_apply {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) (x : X) (yobs : Y) (θ : Θ) :
    estimatorNegPart Ψ x yobs θ = max (-Ψ x yobs θ) 0 := rfl

/-- Nonnegativity of `ProbabilityTheory.estimatorNegPart`. -/
theorem estimatorNegPart_nonneg {Θ X Y : Type*} (Ψ : X → Y → Θ → ℝ) (x : X) (yobs : Y) (θ : Θ) :
    0 ≤ estimatorNegPart Ψ x yobs θ :=
  le_max_right _ _

/-- Pointwise signed decomposition `Ψ⁺ - Ψ⁻ = Ψ`. -/
theorem estimatorPosPart_sub_estimatorNegPart {Θ X Y : Type*}
    (Ψ : X → Y → Θ → ℝ) (x : X) (yobs : Y) (θ : Θ) :
    estimatorPosPart Ψ x yobs θ - estimatorNegPart Ψ x yobs θ = Ψ x yobs θ := by
  rw [estimatorPosPart_apply, estimatorNegPart_apply]
  rcases le_total 0 (Ψ x yobs θ) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Zero estimator yields zero `ProbabilityTheory.intractableLikelihood`. -/
theorem intractableLikelihood_zero {Θ X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (condPdf : Θ → X → ℝ) (yobs : Y) (θ : Θ) :
    intractableLikelihood μX condPdf (fun _ _ _ ↦ 0) yobs θ = 0 := by
  simp [intractableLikelihood_apply]

/-- Scalar homogeneity of `ProbabilityTheory.intractableLikelihood` in the estimator `Ψ`. -/
theorem intractableLikelihood_const_mul {Θ X Y : Type*} [MeasurableSpace X]
    {μX : Measure X} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y} {θ : Θ}
    (c : ℝ) (hint : Integrable (fun x ↦ Ψ x yobs θ * condPdf θ x) μX) :
    intractableLikelihood μX condPdf (fun x y t ↦ c * Ψ x y t) yobs θ =
      c * intractableLikelihood μX condPdf Ψ yobs θ := by
  have heq : (fun x ↦ (c * Ψ x yobs θ) * condPdf θ x) =
      fun x ↦ (ContinuousLinearMap.mul ℝ ℝ c) (Ψ x yobs θ * condPdf θ x) := by
    ext x
    rw [ContinuousLinearMap.mul_apply']
    ring
  rw [intractableLikelihood_apply, intractableLikelihood_apply, heq,
    ContinuousLinearMap.integral_comp_comm _ hint, ContinuousLinearMap.mul_apply']

/-- Negation of `ProbabilityTheory.intractableLikelihood` in the estimator `Ψ`. -/
theorem intractableLikelihood_neg {Θ X Y : Type*} [MeasurableSpace X]
    {μX : Measure X} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y} {θ : Θ} :
    intractableLikelihood μX condPdf (fun x y t ↦ -Ψ x y t) yobs θ =
      -intractableLikelihood μX condPdf Ψ yobs θ := by
  simp_rw [intractableLikelihood_apply, neg_mul, integral_neg]

/-- Additivity of `ProbabilityTheory.intractableLikelihood` in the estimator `Ψ`. -/
theorem intractableLikelihood_add {Θ X Y : Type*} [MeasurableSpace X]
    {μX : Measure X} {condPdf : Θ → X → ℝ} {Ψ₁ Ψ₂ : X → Y → Θ → ℝ} {yobs : Y} {θ : Θ}
    (h₁ : Integrable (fun x ↦ Ψ₁ x yobs θ * condPdf θ x) μX)
    (h₂ : Integrable (fun x ↦ Ψ₂ x yobs θ * condPdf θ x) μX) :
    intractableLikelihood μX condPdf (fun x y t ↦ Ψ₁ x y t + Ψ₂ x y t) yobs θ =
      intractableLikelihood μX condPdf Ψ₁ yobs θ +
        intractableLikelihood μX condPdf Ψ₂ yobs θ := by
  simp_rw [intractableLikelihood_apply, add_mul]
  exact integral_add h₁ h₂

/-- Subtractivity of `ProbabilityTheory.intractableLikelihood` in the estimator `Ψ`. -/
theorem intractableLikelihood_sub {Θ X Y : Type*} [MeasurableSpace X]
    {μX : Measure X} {condPdf : Θ → X → ℝ} {Ψ₁ Ψ₂ : X → Y → Θ → ℝ} {yobs : Y} {θ : Θ}
    (h₁ : Integrable (fun x ↦ Ψ₁ x yobs θ * condPdf θ x) μX)
    (h₂ : Integrable (fun x ↦ Ψ₂ x yobs θ * condPdf θ x) μX) :
    intractableLikelihood μX condPdf (fun x y t ↦ Ψ₁ x y t - Ψ₂ x y t) yobs θ =
      intractableLikelihood μX condPdf Ψ₁ yobs θ -
        intractableLikelihood μX condPdf Ψ₂ yobs θ := by
  simp_rw [intractableLikelihood_apply, sub_mul]
  exact integral_sub h₁ h₂

/-- Signed decomposition of `ProbabilityTheory.intractableLikelihood` into the difference of the
likelihoods associated with `ProbabilityTheory.estimatorPosPart` and
`ProbabilityTheory.estimatorNegPart`. -/
theorem intractableLikelihood_eq_pos_sub_neg {Θ X Y : Type*} [MeasurableSpace X]
    {μX : Measure X} {condPdf : Θ → X → ℝ} {Ψ : X → Y → Θ → ℝ} {yobs : Y} {θ : Θ}
    (hcond : ∀ x, 0 ≤ condPdf θ x)
    (hint : Integrable (fun x ↦ Ψ x yobs θ * condPdf θ x) μX) :
    intractableLikelihood μX condPdf Ψ yobs θ =
      intractableLikelihood μX condPdf (estimatorPosPart Ψ) yobs θ -
        intractableLikelihood μX condPdf (estimatorNegPart Ψ) yobs θ := by
  have hpos_eq : (fun x ↦ estimatorPosPart Ψ x yobs θ * condPdf θ x) =
      fun x ↦ max (Ψ x yobs θ * condPdf θ x) 0 := by
    ext x
    rw [estimatorPosPart_apply, max_mul_of_nonneg _ _ (hcond x), zero_mul]
  have hneg_eq : (fun x ↦ estimatorNegPart Ψ x yobs θ * condPdf θ x) =
      fun x ↦ max (-(Ψ x yobs θ * condPdf θ x)) 0 := by
    ext x
    rw [estimatorNegPart_apply, max_mul_of_nonneg _ _ (hcond x), zero_mul, neg_mul]
  have hpos_int : Integrable (fun x ↦ estimatorPosPart Ψ x yobs θ * condPdf θ x) μX := by
    rw [hpos_eq]
    refine hint.norm.mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hint.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hneg_int : Integrable (fun x ↦ estimatorNegPart Ψ x yobs θ * condPdf θ x) μX := by
    rw [hneg_eq]
    refine hint.norm.mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        hint.neg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsub := intractableLikelihood_sub hpos_int hneg_int
  have hfun : (fun x y t ↦ estimatorPosPart Ψ x y t - estimatorNegPart Ψ x y t) = Ψ := by
    ext x y t
    exact estimatorPosPart_sub_estimatorNegPart Ψ x y t
  rwa [hfun] at hsub

end PosteriorAndLikelihood

/-! ### 3. Approximate Bayesian Computation (ABC) -/

section ABC

/-- Unbiased ABC kernel likelihood estimator `K (S yobs) (S y)` independent of `θ`. -/
def abcKernelEstimator {Θ Y E : Type*} (K : E → E → ℝ) (S : Y → E) (y yobs : Y) : Θ → ℝ :=
  fun _ ↦ K (S yobs) (S y)

/-- Definitional unfolding of `ProbabilityTheory.abcKernelEstimator`. -/
theorem abcKernelEstimator_def {Θ Y E : Type*} (K : E → E → ℝ) (S : Y → E) (y yobs : Y) :
    abcKernelEstimator (Θ := Θ) K S y yobs = fun _ ↦ K (S yobs) (S y) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.abcKernelEstimator`. -/
@[simp, grind =]
theorem abcKernelEstimator_apply {Θ Y E : Type*} (K : E → E → ℝ) (S : Y → E) (y yobs : Y)
    (θ : Θ) :
    abcKernelEstimator K S y yobs θ = K (S yobs) (S y) := rfl

/-- ABC approximate likelihood `∫ y, K (S yobs) (S y) * modelPdf θ y ∂μY`. -/
noncomputable def abcLikelihood {Θ Y E : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (modelPdf : Θ → Y → ℝ) (K : E → E → ℝ) (S : Y → E)
    (yobs : Y) (θ : Θ) : ℝ :=
  ∫ y, K (S yobs) (S y) * modelPdf θ y ∂μY

/-- Definitional unfolding of `ProbabilityTheory.abcLikelihood`. -/
theorem abcLikelihood_def {Θ Y E : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (modelPdf : Θ → Y → ℝ) (K : E → E → ℝ) (S : Y → E) (yobs : Y) :
    abcLikelihood μY modelPdf K S yobs =
      fun θ ↦ ∫ y, K (S yobs) (S y) * modelPdf θ y ∂μY := rfl

/-- Pointwise evaluation of `ProbabilityTheory.abcLikelihood`. -/
@[simp, grind =]
theorem abcLikelihood_apply {Θ Y E : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (modelPdf : Θ → Y → ℝ) (K : E → E → ℝ) (S : Y → E)
    (yobs : Y) (θ : Θ) :
    abcLikelihood μY modelPdf K S yobs θ = ∫ y, K (S yobs) (S y) * modelPdf θ y ∂μY := rfl

/-- `ProbabilityTheory.abcLikelihood` is an instance of
`ProbabilityTheory.intractableLikelihood` with `ProbabilityTheory.abcKernelEstimator`. -/
theorem abcLikelihood_eq_intractableLikelihood {Θ Y E : Type*} [MeasurableSpace Y]
    (μY : Measure Y) (modelPdf : Θ → Y → ℝ) (K : E → E → ℝ) (S : Y → E)
    (yobs : Y) (θ : Θ) :
    abcLikelihood μY modelPdf K S yobs θ =
      intractableLikelihood μY modelPdf (abcKernelEstimator K S) yobs θ := rfl

/-- Nonnegativity of `ProbabilityTheory.abcLikelihood` for nonnegative kernel and model density. -/
theorem abcLikelihood_nonneg {Θ Y E : Type*} [MeasurableSpace Y]
    {μY : Measure Y} {modelPdf : Θ → Y → ℝ} {K : E → E → ℝ} {S : Y → E}
    {yobs : Y} {θ : Θ}
    (hK : ∀ e, 0 ≤ K (S yobs) e) (hmodel : ∀ y, 0 ≤ modelPdf θ y) :
    0 ≤ abcLikelihood μY modelPdf K S yobs θ := by
  rw [abcLikelihood_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (hK (S y)) (hmodel y)

/-- ABC approximate posterior density formed from prior `prior` and ABC likelihood
`ProbabilityTheory.abcLikelihood`. -/
noncomputable def abcPosteriorDensity {Θ Y E : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (ν : Measure Θ) (μY : Measure Y) (prior : Θ → ℝ) (modelPdf : Θ → Y → ℝ)
    (K : E → E → ℝ) (S : Y → E) (yobs : Y) (θ : Θ) : ℝ :=
  bayesPosteriorDensity ν prior (abcLikelihood μY modelPdf K S yobs) θ

/-- Definitional unfolding of `ProbabilityTheory.abcPosteriorDensity`. -/
theorem abcPosteriorDensity_def {Θ Y E : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (ν : Measure Θ) (μY : Measure Y) (prior : Θ → ℝ) (modelPdf : Θ → Y → ℝ)
    (K : E → E → ℝ) (S : Y → E) (yobs : Y) :
    abcPosteriorDensity ν μY prior modelPdf K S yobs =
      bayesPosteriorDensity ν prior (abcLikelihood μY modelPdf K S yobs) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.abcPosteriorDensity`. -/
@[simp, grind =]
theorem abcPosteriorDensity_apply {Θ Y E : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (ν : Measure Θ) (μY : Measure Y) (prior : Θ → ℝ) (modelPdf : Θ → Y → ℝ)
    (K : E → E → ℝ) (S : Y → E) (yobs : Y) (θ : Θ) :
    abcPosteriorDensity ν μY prior modelPdf K S yobs θ =
      bayesPosteriorDensity ν prior (abcLikelihood μY modelPdf K S yobs) θ := rfl

/-- Nonnegativity of `ProbabilityTheory.abcPosteriorDensity`. -/
theorem abcPosteriorDensity_nonneg {Θ Y E : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {ν : Measure Θ} {μY : Measure Y} {prior : Θ → ℝ} {modelPdf : Θ → Y → ℝ}
    {K : E → E → ℝ} {S : Y → E} {yobs : Y}
    (hprior : ∀ θ, 0 ≤ prior θ) (hK : ∀ e, 0 ≤ K (S yobs) e)
    (hmodel : ∀ θ y, 0 ≤ modelPdf θ y) (θ : Θ) :
    0 ≤ abcPosteriorDensity ν μY prior modelPdf K S yobs θ :=
  bayesPosteriorDensity_nonneg hprior (fun θ' ↦ abcLikelihood_nonneg hK (hmodel θ')) θ

/-- The ABC posterior density integrates to `1` when the ABC unnormalized posterior is integrable
and the ABC marginal evidence is nonzero. -/
theorem integral_abcPosteriorDensity_eq_one {Θ Y E : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {ν : Measure Θ} {μY : Measure Y} {prior : Θ → ℝ} {modelPdf : Θ → Y → ℝ}
    {K : E → E → ℝ} {S : Y → E} {yobs : Y}
    (hint : Integrable (fun θ ↦ prior θ * abcLikelihood μY modelPdf K S yobs θ) ν)
    (hev : marginalEvidence ν prior (abcLikelihood μY modelPdf K S yobs) ≠ 0) :
    ∫ θ, abcPosteriorDensity ν μY prior modelPdf K S yobs θ ∂ν = 1 :=
  integral_bayesPosteriorDensity_eq_one hint hev

/-- The ABC posterior density defines a probability measure via `Measure.withDensity` when
the prior, kernel, and model density are nonnegative, the unnormalized ABC posterior is integrable,
and the ABC marginal evidence is strictly positive. -/
theorem isProbabilityMeasure_withDensity_abcPosteriorDensity {Θ Y E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Y] {ν : Measure Θ} {μY : Measure Y} {prior : Θ → ℝ}
    {modelPdf : Θ → Y → ℝ} {K : E → E → ℝ} {S : Y → E} {yobs : Y}
    (hprior : ∀ θ, 0 ≤ prior θ) (hK : ∀ e, 0 ≤ K (S yobs) e)
    (hmodel : ∀ θ y, 0 ≤ modelPdf θ y)
    (hint : Integrable (fun θ ↦ prior θ * abcLikelihood μY modelPdf K S yobs θ) ν)
    (hev : 0 < marginalEvidence ν prior (abcLikelihood μY modelPdf K S yobs)) :
    IsProbabilityMeasure (ν.withDensity fun θ ↦
      ENNReal.ofReal (abcPosteriorDensity ν μY prior modelPdf K S yobs θ)) :=
  isProbabilityMeasure_withDensity_bayesPosteriorDensity hprior
    (fun θ' ↦ abcLikelihood_nonneg hK (hmodel θ')) hint hev

/-- Bandwidth-rescaled $d$-dimensional Euclidean kernel `(h ^ d)⁻¹ * K (h⁻¹ • (sStar - s))`. -/
noncomputable def abcScaledKernel {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (sStar s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (h ^ d)⁻¹ * K (h⁻¹ • (sStar - s))

/-- Definitional unfolding of `ProbabilityTheory.abcScaledKernel`. -/
theorem abcScaledKernel_def {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    abcScaledKernel K h = fun sStar s ↦ (h ^ d)⁻¹ * K (h⁻¹ • (sStar - s)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.abcScaledKernel`. -/
@[simp, grind =]
theorem abcScaledKernel_apply {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (sStar s : EuclideanSpace ℝ (Fin d)) :
    abcScaledKernel K h sStar s = (h ^ d)⁻¹ * K (h⁻¹ • (sStar - s)) := rfl

/-- Nonnegativity of `ProbabilityTheory.abcScaledKernel` for positive bandwidth `h > 0` and
nonnegative base kernel `K ≥ 0`. -/
theorem abcScaledKernel_nonneg {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ}
    (hh : 0 < h) (hK : ∀ u, 0 ≤ K u) (sStar s : EuclideanSpace ℝ (Fin d)) :
    0 ≤ abcScaledKernel K h sStar s :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)) (hK _)

private lemma integral_abcScaledKernel_mul_eq {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : 0 < h) (sStar : EuclideanSpace ℝ (Fin d))
    (pS : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ s, abcScaledKernel K h sStar s * pS s = ∫ u, K u * pS (sStar - h • u) := by
  have hhd : h ^ d ≠ 0 := pow_ne_zero d hh.ne'
  have hleft :
      ∫ s, K (h⁻¹ • (sStar - s)) * pS s =
        ∫ u, K (h⁻¹ • u) * pS (sStar - u) := by
    have heq := integral_sub_left_eq_self (fun u ↦ K (h⁻¹ • u) * pS (sStar - u))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) sStar
    simpa [sub_sub_cancel] using heq
  have hscale :
      ∫ u, K (h⁻¹ • u) * pS (sStar - u) =
        h ^ d * ∫ v, K v * pS (sStar - h • v) := by
    have hsm := Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun v ↦ K v * pS (sStar - h • v)) hh.le
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, smul_inv_smul₀ hh.ne'] at hsm
    exact hsm
  simp only [abcScaledKernel_apply, mul_assoc, integral_const_mul]
  rw [hleft, hscale, ← mul_assoc, inv_mul_cancel₀ hhd, one_mul]

private lemma aestronglyMeasurable_comp_sub_smul {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume)
    (sStar : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    AEStronglyMeasurable (fun u ↦ f (sStar - h • u)) volume := by
  have hqmp₁ : QuasiMeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ sStar - v)
      volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      sStar).quasiMeasurePreserving
  have hqmp₂ : QuasiMeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ h • u)
      volume volume := by
    refine ⟨(measurable_const_smul h).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hh]
    exact Measure.smul_absolutelyContinuous
  exact (hf.comp_quasiMeasurePreserving hqmp₁).comp_quasiMeasurePreserving hqmp₂

private lemma aestronglyMeasurable_abcScaledKernel {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : AEStronglyMeasurable K volume)
    {h : ℝ} (hh : h ≠ 0) (sStar : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (abcScaledKernel K h sStar) volume := by
  have hqmp₁ : QuasiMeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • u)
      volume volume := by
    refine ⟨(measurable_const_smul h⁻¹).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hh)]
    exact Measure.smul_absolutelyContinuous
  have hqmp₂ : QuasiMeasurePreserving (fun s : EuclideanSpace ℝ (Fin d) ↦ sStar - s)
      volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      sStar).quasiMeasurePreserving
  have hcomp : AEStronglyMeasurable (fun s ↦ K (h⁻¹ • (sStar - s))) volume :=
    (hK.comp_quasiMeasurePreserving hqmp₁).comp_quasiMeasurePreserving hqmp₂
  simpa [abcScaledKernel_def] using hcomp.const_mul (h ^ d)⁻¹

/-- Normalization of `ProbabilityTheory.abcScaledKernel`: for `h > 0` and an integrable unit-mass
kernel `K` on `EuclideanSpace ℝ (Fin d)`, `∫ s, abcScaledKernel K h sStar s = 1`. -/
theorem integral_abcScaledKernel_eq_one {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ}
    (hh : 0 < h) (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1)
    (sStar : EuclideanSpace ℝ (Fin d)) :
    ∫ s, abcScaledKernel K h sStar s = 1 := by
  have hK_trans : Integrable (fun s ↦ K (h⁻¹ • (sStar - s))) volume :=
    (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      sStar).integrable_comp_of_integrable (hK_int.comp_smul (inv_ne_zero hh.ne'))
  have heq : ∫ s, abcScaledKernel K h sStar s = (h ^ d)⁻¹ * ∫ s, K (h⁻¹ • (sStar - s)) := by
    simp_rw [abcScaledKernel_apply]
    have hmul := (ContinuousLinearMap.mul ℝ ℝ (h ^ d)⁻¹).integral_comp_comm hK_trans
    simpa [ContinuousLinearMap.mul_apply'] using hmul
  rw [heq]
  have h1 := integral_abcScaledKernel_mul_eq K hh sStar (fun _ ↦ 1)
  simp only [mul_one, abcScaledKernel_apply, integral_const_mul] at h1
  rw [h1, hK_one]

/-- Kernel smoothing convergence as bandwidth `h → 0⁺`: if `K` is integrable with unit integral
and `pS` is a.e. strongly measurable, globally bounded, and continuous at `sStar`, then
`∫ s, abcScaledKernel K h sStar s * pS s` tends to `pS sStar` as `h → 0⁺`. -/
theorem tendsto_abcScaledKernel_integral_nhdsGT_zero {d : ℕ}
    {K pS : EuclideanSpace ℝ (Fin d) → ℝ} {sStar : EuclideanSpace ℝ (Fin d)}
    (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1)
    (hpS_meas : AEStronglyMeasurable pS volume) (hpS_bdd : ∃ M : ℝ, ∀ s, ‖pS s‖ ≤ M)
    (hpS_cont : ContinuousAt pS sStar) :
    Tendsto (fun h : ℝ ↦ ∫ s, abcScaledKernel K h sStar s * pS s)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (pS sStar)) := by
  obtain ⟨M, hM⟩ := hpS_bdd
  have h_eq : (fun h : ℝ ↦ ∫ s, abcScaledKernel K h sStar s * pS s) =ᶠ[𝓝[>] (0 : ℝ)]
      fun h ↦ ∫ u, K u * pS (sStar - h • u) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact integral_abcScaledKernel_mul_eq K hh sStar pS
  refine Tendsto.congr' h_eq.symm ?_
  have hlim_eq : pS sStar = ∫ u, K u * pS sStar := by
    rw [integral_mul_const, hK_one, one_mul]
  rw [hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖K u‖ * M) ?_ ?_
    (hK_int.norm.mul_const M) ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact hK_int.aestronglyMeasurable.mul (aestronglyMeasurable_comp_sub_smul hpS_meas sStar hh.ne')
  · filter_upwards [self_mem_nhdsWithin] with h _
    refine ae_of_all _ fun u ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · refine ae_of_all _ fun u ↦ ?_
    have hsub : Tendsto (fun h : ℝ ↦ sStar - h • u) (𝓝[>] (0 : ℝ)) (𝓝 sStar) := by
      have h0 : sStar - (0 : ℝ) • u = sStar := by simp
      have ht : Tendsto (fun h : ℝ ↦ sStar - h • u) (𝓝 (0 : ℝ)) (𝓝 (sStar - (0 : ℝ) • u)) :=
        tendsto_const_nhds.sub (tendsto_id.smul tendsto_const_nhds)
      rw [h0] at ht
      exact tendsto_nhdsWithin_of_tendsto_nhds ht
    exact tendsto_const_nhds.mul (hpS_cont.tendsto.comp hsub)

/-- Convergence of the ABC posterior density with summary-statistic density `pS` to the exact
summary-statistic posterior `bayesPosteriorDensity ν prior (fun θ' ↦ pS θ' (S yobs)) θ` as the
bandwidth `h → 0⁺`. -/
theorem tendsto_abcSummaryPosterior_nhdsGT_zero {Θ Y : Type*} [MeasurableSpace Θ] {d : ℕ}
    {ν : Measure Θ} {prior : Θ → ℝ} {pS : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (S : Y → EuclideanSpace ℝ (Fin d)) (yobs : Y) (θ : Θ)
    (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1)
    (hprior_meas : Measurable prior) (hpS_meas : Measurable (Function.uncurry pS))
    (hpS_cont : ∀ θ', ContinuousAt (pS θ') (S yobs))
    (hpS_bdd : ∃ B : Θ → ℝ, (∀ θ' s, ‖pS θ' s‖ ≤ B θ') ∧
      Integrable (fun θ' ↦ ‖prior θ'‖ * B θ') ν)
    (hev : 0 < marginalEvidence ν prior (fun θ' ↦ pS θ' (S yobs))) :
    Tendsto (fun h : ℝ ↦ abcPosteriorDensity ν volume prior pS (abcScaledKernel K h) id (S yobs) θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (bayesPosteriorDensity ν prior (fun θ' ↦ pS θ' (S yobs)) θ)) := by
  obtain ⟨B, hB_le, hB_int⟩ := hpS_bdd
  have hpS_meas_theta : ∀ θ', Measurable (pS θ') := fun θ' ↦
    hpS_meas.comp (measurable_const.prodMk measurable_id)
  have hnum : Tendsto
      (fun h : ℝ ↦ prior θ * abcLikelihood volume pS (abcScaledKernel K h) id (S yobs) θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (prior θ * pS θ (S yobs))) := by
    refine tendsto_const_nhds.mul ?_
    simpa only [abcLikelihood_apply, id_eq] using tendsto_abcScaledKernel_integral_nhdsGT_zero
      hK_int hK_one (hpS_meas_theta θ).aestronglyMeasurable ⟨B θ, hB_le θ⟩ (hpS_cont θ)
  have hden : Tendsto
      (fun h : ℝ ↦ marginalEvidence ν prior (abcLikelihood volume pS (abcScaledKernel K h) id
        (S yobs)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (marginalEvidence ν prior (fun θ' ↦ pS θ' (S yobs)))) := by
    simp only [marginalEvidence_def, abcLikelihood_apply, id_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun θ' ↦ (∫ u, ‖K u‖) * (‖prior θ'‖ * B θ')) ?_ ?_ (hB_int.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hK_prod : AEStronglyMeasurable
          (fun z : Θ × EuclideanSpace ℝ (Fin d) ↦ abcScaledKernel K h (S yobs) z.2)
          (ν.prod volume) :=
        (aestronglyMeasurable_abcScaledKernel hK_int.aestronglyMeasurable hh.ne'
          (S yobs)).comp_snd
      have hpS_prod : AEStronglyMeasurable
          (fun z : Θ × EuclideanSpace ℝ (Fin d) ↦ pS z.1 z.2) (ν.prod volume) :=
        hpS_meas.aestronglyMeasurable
      exact hprior_meas.aestronglyMeasurable.mul (hK_prod.mul hpS_prod).integral_prod_right'
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      refine ae_of_all _ fun θ' ↦ ?_
      rw [integral_abcScaledKernel_mul_eq K hh (S yobs) (pS θ'), norm_mul]
      have hint_u : Integrable (fun u ↦ K u * pS θ' (S yobs - h • u)) volume := by
        refine (hK_int.norm.mul_const (B θ')).mono'
          (hK_int.aestronglyMeasurable.mul
            (aestronglyMeasurable_comp_sub_smul (hpS_meas_theta θ').aestronglyMeasurable
              (S yobs) hh.ne'))
          (ae_of_all _ fun u ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB_le θ' _) (norm_nonneg _)
      have hle_int : ‖∫ u, K u * pS θ' (S yobs - h • u)‖ ≤ (∫ u, ‖K u‖) * B θ' := by
        calc
          ‖∫ u, K u * pS θ' (S yobs - h • u)‖
              ≤ ∫ u, ‖K u * pS θ' (S yobs - h • u)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ u, ‖K u‖ * B θ' := by
            refine integral_mono hint_u.norm (hK_int.norm.mul_const (B θ')) fun u ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hB_le θ' _) (norm_nonneg _)
          _ = (∫ u, ‖K u‖) * B θ' := integral_mul_const _ _
      calc
        ‖prior θ'‖ * ‖∫ u, K u * pS θ' (S yobs - h • u)‖
            ≤ ‖prior θ'‖ * ((∫ u, ‖K u‖) * B θ') :=
          mul_le_mul_of_nonneg_left hle_int (norm_nonneg _)
        _ = (∫ u, ‖K u‖) * (‖prior θ'‖ * B θ') := by ring
    · refine ae_of_all _ fun θ' ↦ tendsto_const_nhds.mul ?_
      exact tendsto_abcScaledKernel_integral_nhdsGT_zero hK_int hK_one
        (hpS_meas_theta θ').aestronglyMeasurable ⟨B θ', hB_le θ'⟩ (hpS_cont θ')
  have hdiv : Tendsto
      (fun h : ℝ ↦ prior θ * abcLikelihood volume pS (abcScaledKernel K h) id (S yobs) θ /
        marginalEvidence ν prior (abcLikelihood volume pS (abcScaledKernel K h) id (S yobs)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (prior θ * pS θ (S yobs) / marginalEvidence ν prior (fun θ' ↦ pS θ' (S yobs)))) :=
    hnum.div hden hev.ne'
  simpa only [abcPosteriorDensity_apply, bayesPosteriorDensity_apply] using hdiv

/-- Pushforward bridge equating the data-space ABC likelihood to the summary-space ABC
likelihood when `S` pushes the model density `modelPdf θ` onto the summary density `pS θ`. -/
theorem abcLikelihood_eq_summary_of_map_eq {Θ Y : Type*} [MeasurableSpace Y] {d : ℕ}
    {μY : Measure Y} {modelPdf : Θ → Y → ℝ} {pS : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Y → EuclideanSpace ℝ (Fin d)} {yobs : Y} {θ : Θ}
    (hS : Measurable S) (hmodel_meas : Measurable (modelPdf θ)) (hmodel_nn : ∀ y, 0 ≤ modelPdf θ y)
    (hpS_meas : Measurable (pS θ)) (hpS_nn : ∀ s, 0 ≤ pS θ s)
    (hK_meas : AEStronglyMeasurable (K (S yobs)) volume)
    (hmap : (μY.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ y)).map S =
      volume.withDensity fun s ↦ ENNReal.ofReal (pS θ s)) :
    abcLikelihood μY modelPdf K S yobs θ = abcLikelihood volume pS K id (S yobs) θ := by
  rw [abcLikelihood_apply, abcLikelihood_apply]
  have h1 : ∫ y, K (S yobs) (S y) * modelPdf θ y ∂μY =
      ∫ y, K (S yobs) (S y) ∂(μY.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ y)) := by
    rw [TauCeti.Probability.integral_withDensity_ofReal hmodel_meas.aemeasurable
      (ae_of_all _ hmodel_nn)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
  have hK_sum : AEStronglyMeasurable (K (S yobs))
      ((μY.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ y)).map S) := by
    rw [hmap]
    exact hK_meas.mono_ac (withDensity_absolutelyContinuous _ _)
  have h2 : ∫ y, K (S yobs) (S y) ∂(μY.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ y)) =
      ∫ s, K (S yobs) s ∂((μY.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ y)).map S) :=
    (integral_map hS.aemeasurable hK_sum).symm
  have h3 : ∫ s, K (S yobs) s ∂(volume.withDensity fun s ↦ ENNReal.ofReal (pS θ s)) =
      ∫ s, K (id (S yobs)) (id s) * pS θ s ∂volume := by
    rw [TauCeti.Probability.integral_withDensity_ofReal hpS_meas.aemeasurable (ae_of_all _ hpS_nn)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [id_eq, smul_eq_mul, mul_comm]
  rw [h1, h2, hmap, h3]

/-- Under pushforward consistency of the summary density `pS`, the data-space ABC posterior
density converges as `h → 0⁺` to the summary-statistic posterior
`bayesPosteriorDensity ν prior (fun θ' ↦ pS θ' (S yobs)) θ`. -/
theorem tendsto_abcPosterior_nhdsGT_zero {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {d : ℕ} {ν : Measure Θ} {μY : Measure Y} {prior : Θ → ℝ} {modelPdf : Θ → Y → ℝ}
    {pS : Θ → EuclideanSpace ℝ (Fin d) → ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (S : Y → EuclideanSpace ℝ (Fin d)) (yobs : Y) (θ : Θ)
    (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1)
    (hS : Measurable S) (hprior_meas : Measurable prior)
    (hmodel_meas : ∀ θ', Measurable (modelPdf θ')) (hmodel_nn : ∀ θ' y, 0 ≤ modelPdf θ' y)
    (hpS_meas : Measurable (Function.uncurry pS)) (hpS_nn : ∀ θ' s, 0 ≤ pS θ' s)
    (hmap : ∀ θ', (μY.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ' y)).map S =
      volume.withDensity fun s ↦ ENNReal.ofReal (pS θ' s))
    (hpS_cont : ∀ θ', ContinuousAt (pS θ') (S yobs))
    (hpS_bdd : ∃ B : Θ → ℝ, (∀ θ' s, ‖pS θ' s‖ ≤ B θ') ∧
      Integrable (fun θ' ↦ ‖prior θ'‖ * B θ') ν)
    (hev : 0 < marginalEvidence ν prior (fun θ' ↦ pS θ' (S yobs))) :
    Tendsto (fun h : ℝ ↦ abcPosteriorDensity ν μY prior modelPdf (abcScaledKernel K h) S yobs θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (bayesPosteriorDensity ν prior (fun θ' ↦ pS θ' (S yobs)) θ)) := by
  have hpS_meas_theta : ∀ θ', Measurable (pS θ') := fun θ' ↦
    hpS_meas.comp (measurable_const.prodMk measurable_id)
  have hcongr : (fun h : ℝ ↦ abcPosteriorDensity ν μY prior modelPdf (abcScaledKernel K h) S yobs θ)
      =ᶠ[𝓝[>] (0 : ℝ)]
      fun h : ℝ ↦ abcPosteriorDensity ν volume prior pS (abcScaledKernel K h) id (S yobs) θ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hlik_eq : abcLikelihood μY modelPdf (abcScaledKernel K h) S yobs =
        abcLikelihood volume pS (abcScaledKernel K h) id (S yobs) := by
      ext θ'
      exact abcLikelihood_eq_summary_of_map_eq hS (hmodel_meas θ') (hmodel_nn θ')
        (hpS_meas_theta θ') (hpS_nn θ')
        (aestronglyMeasurable_abcScaledKernel hK_int.aestronglyMeasurable hh.ne' (S yobs))
        (hmap θ')
    simp only [abcPosteriorDensity_apply, hlik_eq]
  refine (tendsto_abcSummaryPosterior_nhdsGT_zero S yobs θ hK_int hK_one
    hprior_meas hpS_meas hpS_cont hpS_bdd hev).congr' hcongr.symm

/-- **Fisher–Neyman sufficiency identity**: when both `modelPdf θ yobs` and `pS θ (S yobs)` factor
through a common parameter-dependent factor `g θ (S yobs)` up to strictly positive data-only
factors `c yobs` and `w (S yobs)`, the summary-statistic posterior coincides with the exact
posterior. -/
theorem bayesPosteriorDensity_eq_of_sufficient_factorization {Θ Y E : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {prior : Θ → ℝ} {modelPdf : Θ → Y → ℝ} {pS : Θ → E → ℝ}
    {S : Y → E} {yobs : Y} {c : Y → ℝ} {w : E → ℝ} {g : Θ → E → ℝ}
    (hc : 0 < c yobs) (hw : 0 < w (S yobs))
    (hmodel : ∀ θ, modelPdf θ yobs = c yobs * g θ (S yobs))
    (hpS : ∀ θ, pS θ (S yobs) = w (S yobs) * g θ (S yobs))
    (hint : Integrable (fun θ ↦ prior θ * g θ (S yobs)) ν)
    (hev : 0 < marginalEvidence ν prior (fun θ ↦ g θ (S yobs))) :
    bayesPosteriorDensity ν prior (fun θ ↦ pS θ (S yobs)) =
      bayesPosteriorDensity ν prior (fun θ ↦ modelPdf θ yobs) := by
  ext θ
  have hm_w : (fun θ' ↦ prior θ' * pS θ' (S yobs)) =
      fun θ' ↦ (ContinuousLinearMap.mul ℝ ℝ (w (S yobs))) (prior θ' * g θ' (S yobs)) := by
    ext θ'
    rw [hpS θ', ContinuousLinearMap.mul_apply']
    ring
  have hm_c : (fun θ' ↦ prior θ' * modelPdf θ' yobs) =
      fun θ' ↦ (ContinuousLinearMap.mul ℝ ℝ (c yobs)) (prior θ' * g θ' (S yobs)) := by
    ext θ'
    rw [hmodel θ', ContinuousLinearMap.mul_apply']
    ring
  rw [bayesPosteriorDensity_apply, bayesPosteriorDensity_apply, hpS θ, hmodel θ,
    marginalEvidence_def, marginalEvidence_def, hm_w, hm_c,
    ContinuousLinearMap.integral_comp_comm _ hint,
    ContinuousLinearMap.integral_comp_comm _ hint,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', ← marginalEvidence_def]
  have hev_ne : marginalEvidence ν prior (fun θ' ↦ g θ' (S yobs)) ≠ 0 := hev.ne'
  field_simp [hc.ne', hw.ne', hev_ne]

/-- Under Fisher–Neyman sufficiency factorization, the summary-space ABC posterior density
converges as `h → 0⁺` to the exact Bayesian posterior `bayesPosteriorDensity ν prior
(fun θ' ↦ modelPdf θ' yobs) θ`. -/
theorem tendsto_abcSummaryPosterior_nhdsGT_zero_of_sufficient {Θ Y : Type*} [MeasurableSpace Θ]
    {d : ℕ} {ν : Measure Θ} {prior : Θ → ℝ} {modelPdf : Θ → Y → ℝ}
    {pS : Θ → EuclideanSpace ℝ (Fin d) → ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (S : Y → EuclideanSpace ℝ (Fin d)) (yobs : Y) (θ : Θ)
    {c : Y → ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ} {g : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1)
    (hprior_meas : Measurable prior) (hpS_meas : Measurable (Function.uncurry pS))
    (hpS_cont : ∀ θ', ContinuousAt (pS θ') (S yobs))
    (hpS_bdd : ∃ B : Θ → ℝ, (∀ θ' s, ‖pS θ' s‖ ≤ B θ') ∧
      Integrable (fun θ' ↦ ‖prior θ'‖ * B θ') ν)
    (hc : 0 < c yobs) (hw : 0 < w (S yobs))
    (hmodel : ∀ θ', modelPdf θ' yobs = c yobs * g θ' (S yobs))
    (hpS_fac : ∀ θ', pS θ' (S yobs) = w (S yobs) * g θ' (S yobs))
    (hint_g : Integrable (fun θ' ↦ prior θ' * g θ' (S yobs)) ν)
    (hev_g : 0 < marginalEvidence ν prior (fun θ' ↦ g θ' (S yobs))) :
    Tendsto (fun h : ℝ ↦ abcPosteriorDensity ν volume prior pS (abcScaledKernel K h) id (S yobs) θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (bayesPosteriorDensity ν prior (fun θ' ↦ modelPdf θ' yobs) θ)) := by
  have hev_pS : 0 < marginalEvidence ν prior (fun θ' ↦ pS θ' (S yobs)) := by
    have hmul : (fun θ' ↦ prior θ' * pS θ' (S yobs)) =
        fun θ' ↦ (ContinuousLinearMap.mul ℝ ℝ (w (S yobs))) (prior θ' * g θ' (S yobs)) := by
      ext θ'
      rw [hpS_fac θ', ContinuousLinearMap.mul_apply']
      ring
    rw [marginalEvidence_def, hmul, ContinuousLinearMap.integral_comp_comm _ hint_g,
      ContinuousLinearMap.mul_apply', ← marginalEvidence_def]
    exact mul_pos hw hev_g
  have ht := tendsto_abcSummaryPosterior_nhdsGT_zero S yobs θ hK_int hK_one hprior_meas hpS_meas
    hpS_cont hpS_bdd hev_pS
  have heq := bayesPosteriorDensity_eq_of_sufficient_factorization (ν := ν) (prior := prior)
    hc hw hmodel hpS_fac hint_g hev_g
  simpa only [heq] using ht

/-- Under Fisher–Neyman sufficiency factorization and pushforward consistency of `pS`, the
data-space ABC posterior density converges as `h → 0⁺` to the exact Bayesian posterior. -/
theorem tendsto_abcPosterior_nhdsGT_zero_of_sufficient {Θ Y : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Y] {d : ℕ} {ν : Measure Θ} {μY : Measure Y} {prior : Θ → ℝ}
    {modelPdf : Θ → Y → ℝ} {pS : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (S : Y → EuclideanSpace ℝ (Fin d)) (yobs : Y) (θ : Θ)
    {c : Y → ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ} {g : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_int : Integrable K volume) (hK_one : ∫ u, K u = 1)
    (hS : Measurable S) (hprior_meas : Measurable prior)
    (hmodel_meas : ∀ θ', Measurable (modelPdf θ')) (hmodel_nn : ∀ θ' y, 0 ≤ modelPdf θ' y)
    (hpS_meas : Measurable (Function.uncurry pS)) (hpS_nn : ∀ θ' s, 0 ≤ pS θ' s)
    (hmap : ∀ θ', (μY.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ' y)).map S =
      volume.withDensity fun s ↦ ENNReal.ofReal (pS θ' s))
    (hpS_cont : ∀ θ', ContinuousAt (pS θ') (S yobs))
    (hpS_bdd : ∃ B : Θ → ℝ, (∀ θ' s, ‖pS θ' s‖ ≤ B θ') ∧
      Integrable (fun θ' ↦ ‖prior θ'‖ * B θ') ν)
    (hc : 0 < c yobs) (hw : 0 < w (S yobs))
    (hmodel : ∀ θ', modelPdf θ' yobs = c yobs * g θ' (S yobs))
    (hpS_fac : ∀ θ', pS θ' (S yobs) = w (S yobs) * g θ' (S yobs))
    (hint_g : Integrable (fun θ' ↦ prior θ' * g θ' (S yobs)) ν)
    (hev_g : 0 < marginalEvidence ν prior (fun θ' ↦ g θ' (S yobs))) :
    Tendsto (fun h : ℝ ↦ abcPosteriorDensity ν μY prior modelPdf (abcScaledKernel K h) S yobs θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (bayesPosteriorDensity ν prior (fun θ' ↦ modelPdf θ' yobs) θ)) := by
  have hpS_meas_theta : ∀ θ', Measurable (pS θ') := fun θ' ↦
    hpS_meas.comp (measurable_const.prodMk measurable_id)
  have hcongr : (fun h : ℝ ↦ abcPosteriorDensity ν μY prior modelPdf (abcScaledKernel K h) S yobs θ)
      =ᶠ[𝓝[>] (0 : ℝ)]
      fun h : ℝ ↦ abcPosteriorDensity ν volume prior pS (abcScaledKernel K h) id (S yobs) θ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hlik_eq : abcLikelihood μY modelPdf (abcScaledKernel K h) S yobs =
        abcLikelihood volume pS (abcScaledKernel K h) id (S yobs) := by
      ext θ'
      exact abcLikelihood_eq_summary_of_map_eq hS (hmodel_meas θ') (hmodel_nn θ')
        (hpS_meas_theta θ') (hpS_nn θ')
        (aestronglyMeasurable_abcScaledKernel hK_int.aestronglyMeasurable hh.ne' (S yobs))
        (hmap θ')
    simp only [abcPosteriorDensity_apply, hlik_eq]
  refine (tendsto_abcSummaryPosterior_nhdsGT_zero_of_sufficient S yobs θ hK_int hK_one
    hprior_meas hpS_meas hpS_cont hpS_bdd hc hw hmodel hpS_fac hint_g hev_g).congr' hcongr.symm

/-- Non-sufficiency gap witness: there exists a genuine Gaussian Bayesian model on `ℝ × ℝ` with
a non-sufficient coordinate projection `S : ℝ × ℝ → EuclideanSpace ℝ (Fin 1)` whose summary-space
posterior density differs from the exact data posterior density. -/
theorem exists_summary_posterior_ne_exact_posterior :
    ∃ (prior : ℝ → ℝ) (modelPdf : ℝ → ℝ × ℝ → ℝ) (pS : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 1)) (yobs : ℝ × ℝ),
      Measurable prior ∧ (∀ θ, 0 < prior θ) ∧ (∫ θ, prior θ = 1) ∧
      Measurable S ∧
      (∀ θ, Measurable (modelPdf θ) ∧ (∀ y, 0 < modelPdf θ y) ∧ ∫ y, modelPdf θ y = 1) ∧
      (∀ θ, Measurable (pS θ) ∧ (∀ s, 0 < pS θ s) ∧ ∫ s, pS θ s = 1) ∧
      (∀ θ, (volume.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ y)).map S =
        volume.withDensity fun s ↦ ENNReal.ofReal (pS θ s)) ∧
      Integrable (fun θ ↦ prior θ * modelPdf θ yobs) volume ∧
      Integrable (fun θ ↦ prior θ * pS θ (S yobs)) volume ∧
      0 < marginalEvidence volume prior (fun θ ↦ modelPdf θ yobs) ∧
      0 < marginalEvidence volume prior (fun θ ↦ pS θ (S yobs)) ∧
      bayesPosteriorDensity volume prior (fun θ ↦ pS θ (S yobs)) ≠
        bayesPosteriorDensity volume prior (fun θ ↦ modelPdf θ yobs) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  let prior : ℝ → ℝ := gaussianPDFReal 0 1
  let modelPdf : ℝ → ℝ × ℝ → ℝ :=
    fun θ y ↦ gaussianPDFReal θ 1 y.1 * gaussianPDFReal θ 1 y.2
  let pS : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun θ s ↦ gaussianPDFReal θ 1 (s 0)
  let S : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ e y.1
  let yobs : ℝ × ℝ := (0, 0)
  have hpS_e : ∀ θ x, pS θ (e x) = gaussianPDFReal θ 1 x := fun θ x ↦ by
    simp [pS, e, MeasurableEquiv.funUnique]
  have hS_meas : Measurable S := e.measurable.comp measurable_fst
  have hm_meas : ∀ θ, Measurable (modelPdf θ) := fun θ ↦
    ((measurable_gaussianPDFReal θ 1).comp measurable_fst).mul
      ((measurable_gaussianPDFReal θ 1).comp measurable_snd)
  have hm_pos : ∀ θ y, 0 < modelPdf θ y := fun θ y ↦
    mul_pos (gaussianPDFReal_pos θ 1 y.1 one_ne_zero) (gaussianPDFReal_pos θ 1 y.2 one_ne_zero)
  have hm_one : ∀ θ, ∫ y, modelPdf θ y = 1 := fun θ ↦ by
    change ∫ y : ℝ × ℝ, gaussianPDFReal θ 1 y.1 * gaussianPDFReal θ 1 y.2 ∂(volume.prod volume) = 1
    rw [integral_prod_mul, integral_gaussianPDFReal_eq_one θ one_ne_zero, one_mul]
  have hpS_meas : ∀ θ, Measurable (pS θ) := fun θ ↦
    (measurable_gaussianPDFReal θ 1).comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  have hpS_pos : ∀ θ s, 0 < pS θ s := fun θ s ↦ gaussianPDFReal_pos θ 1 (s 0) one_ne_zero
  have hpS_one : ∀ θ, ∫ s, pS θ s = 1 := fun θ ↦ by
    rw [← he_mp.integral_comp' (f := e) (pS θ)]
    simp_rw [hpS_e]
    exact integral_gaussianPDFReal_eq_one θ one_ne_zero
  have hmap : ∀ θ, (volume.withDensity fun y ↦ ENNReal.ofReal (modelPdf θ y)).map S =
      volume.withDensity fun s ↦ ENNReal.ofReal (pS θ s) := fun θ ↦ by
    have hprod_eq : (volume.withDensity fun y : ℝ × ℝ ↦ ENNReal.ofReal (modelPdf θ y)) =
        (gaussianReal θ 1).prod (gaussianReal θ 1) := by
      rw [gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def,
        prod_withDensity (measurable_gaussianPDFReal θ 1).ennreal_ofReal
          (measurable_gaussianPDFReal θ 1).ennreal_ofReal,
        ← Measure.volume_eq_prod]
      congr 1
      ext y
      dsimp only [modelPdf]
      exact ENNReal.ofReal_mul (gaussianPDFReal_nonneg θ 1 y.1)
    have hfst : ((gaussianReal θ 1).prod (gaussianReal θ 1)).map Prod.fst = gaussianReal θ 1 := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [hprod_eq, show S = e ∘ Prod.fst from rfl,
      ← Measure.map_map e.measurable measurable_fst, hfst,
      gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def]
    ext s hs
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs),
      ← lintegral_indicator hs]
    have hcomp := he_mp.lintegral_comp_emb e.measurableEmbedding
      (s.indicator fun t ↦ ENNReal.ofReal (pS θ t))
    rw [← hcomp]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ e ⁻¹' s
    · have hex : e x ∈ s := hx
      simp [hx, hex, hpS_e]
    · have hex : e x ∉ s := hx
      simp [hx, hex]
  have hc_pos : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hpi_prod_pS : ∀ θ, prior θ * pS θ (S yobs) = (2 * π)⁻¹ * Real.exp (-1 * θ ^ 2) := by
    intro θ
    have hS0 : S yobs 0 = 0 := by simp [S, yobs, e, MeasurableEquiv.funUnique]
    simp only [prior, pS, hS0, gaussianPDFReal_def, NNReal.coe_one, mul_one, zero_sub, neg_sq,
      sub_zero]
    rw [← mul_assoc, mul_assoc (√(2 * π))⁻¹ (Real.exp _) (√(2 * π))⁻¹,
      mul_comm (Real.exp _) (√(2 * π))⁻¹, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (by positivity), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hpi_prod_m : ∀ θ, prior θ * modelPdf θ yobs =
      ((√(2 * π))⁻¹ * (2 * π)⁻¹) * Real.exp (-(3 / 2) * θ ^ 2) := by
    intro θ
    simp only [prior, modelPdf, yobs, gaussianPDFReal_def, NNReal.coe_one, mul_one, zero_sub,
      neg_sq, sub_zero]
    have h2pi : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc
      (√(2 * π))⁻¹ * Real.exp (-θ ^ 2 / 2) *
          ((√(2 * π))⁻¹ * Real.exp (-θ ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-θ ^ 2 / 2)))
          = ((√(2 * π))⁻¹ * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹)) *
              (Real.exp (-θ ^ 2 / 2) * (Real.exp (-θ ^ 2 / 2) * Real.exp (-θ ^ 2 / 2))) := by
        ring
      _ = ((√(2 * π))⁻¹ * (2 * π)⁻¹) * Real.exp (-(3 / 2) * θ ^ 2) := by
        rw [h2pi, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
  have hint_m : Integrable (fun θ ↦ prior θ * modelPdf θ yobs) volume := by
    simp_rw [hpi_prod_m]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2)).const_mul _
  have hint_pS : Integrable (fun θ ↦ prior θ * pS θ (S yobs)) volume := by
    simp_rw [hpi_prod_pS]
    exact (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hev_m_eq : marginalEvidence volume prior (fun θ ↦ modelPdf θ yobs) =
      ((√(2 * π))⁻¹ * (2 * π)⁻¹) * √(2 * π / 3) := by
    rw [marginalEvidence_def]
    simp_rw [hpi_prod_m, integral_const_mul, integral_gaussian (3 / 2)]
    congr 2
    ring
  have hev_pS_eq : marginalEvidence volume prior (fun θ ↦ pS θ (S yobs)) =
      (2 * π)⁻¹ * √π := by
    rw [marginalEvidence_def]
    simp_rw [hpi_prod_pS, integral_const_mul, integral_gaussian 1, div_one]
  have hev_m_pos : 0 < marginalEvidence volume prior (fun θ ↦ modelPdf θ yobs) := by
    rw [hev_m_eq]
    positivity
  have hev_pS_pos : 0 < marginalEvidence volume prior (fun θ ↦ pS θ (S yobs)) := by
    rw [hev_pS_eq]
    positivity
  refine ⟨prior, modelPdf, pS, S, yobs,
    measurable_gaussianPDFReal 0 1, fun θ ↦ gaussianPDFReal_pos 0 1 θ one_ne_zero,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    hS_meas, fun θ ↦ ⟨hm_meas θ, hm_pos θ, hm_one θ⟩,
    fun θ ↦ ⟨hpS_meas θ, hpS_pos θ, hpS_one θ⟩,
    hmap, hint_m, hint_pS, hev_m_pos, hev_pS_pos, ?_⟩
  intro hpost_eq
  have h0 := congrFun hpost_eq 0
  rw [bayesPosteriorDensity_apply, bayesPosteriorDensity_apply,
    hpi_prod_pS 0, hpi_prod_m 0, hev_pS_eq, hev_m_eq] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one] at h0
  have h2pi_ne : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hc_ne : (√(2 * π))⁻¹ * (2 * π)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hc_pos.ne') h2pi_ne
  rw [div_mul_cancel_left₀ h2pi_ne, div_mul_cancel_left₀ hc_ne] at h0
  have hsq_eq : Real.sqrt π = Real.sqrt (2 * π / 3) := inv_injective h0
  have hsq2 : (Real.sqrt π) ^ 2 = (Real.sqrt (2 * π / 3)) ^ 2 := by rw [hsq_eq]
  rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)] at hsq2
  linarith [Real.pi_pos]

end ABC

/-! ### 4. State-space Markov models -/

section StateSpaceModels

/-- Joint Markov density `initPdf θ (x 0) * ∏ t, transPdf t θ (x t.castSucc) (x t.succ)` on the
latent state trajectory space `Fin (T + 1) → E`. -/
def ssmLatentDensity {Θ E : Type*} {T : ℕ}
    (initPdf : Θ → E → ℝ) (transPdf : Fin T → Θ → E → E → ℝ) (θ : Θ)
    (x : Fin (T + 1) → E) : ℝ :=
  initPdf θ (x 0) * ∏ t : Fin T, transPdf t θ (x t.castSucc) (x t.succ)

/-- Definitional unfolding of `ProbabilityTheory.ssmLatentDensity`. -/
theorem ssmLatentDensity_def {Θ E : Type*} {T : ℕ}
    (initPdf : Θ → E → ℝ) (transPdf : Fin T → Θ → E → E → ℝ) (θ : Θ) :
    ssmLatentDensity initPdf transPdf θ =
      fun x ↦ initPdf θ (x 0) * ∏ t : Fin T, transPdf t θ (x t.castSucc) (x t.succ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ssmLatentDensity`. -/
@[simp, grind =]
theorem ssmLatentDensity_apply {Θ E : Type*} {T : ℕ}
    (initPdf : Θ → E → ℝ) (transPdf : Fin T → Θ → E → E → ℝ) (θ : Θ)
    (x : Fin (T + 1) → E) :
    ssmLatentDensity initPdf transPdf θ x =
      initPdf θ (x 0) * ∏ t : Fin T, transPdf t θ (x t.castSucc) (x t.succ) := rfl

/-- Nonnegativity of `ProbabilityTheory.ssmLatentDensity` from nonnegative initial and transition
densities. -/
theorem ssmLatentDensity_nonneg {Θ E : Type*} {T : ℕ}
    {initPdf : Θ → E → ℝ} {transPdf : Fin T → Θ → E → E → ℝ} {θ : Θ}
    (hinit : ∀ x₀, 0 ≤ initPdf θ x₀)
    (htrans : ∀ t xPrev xNext, 0 ≤ transPdf t θ xPrev xNext) (x : Fin (T + 1) → E) :
    0 ≤ ssmLatentDensity initPdf transPdf θ x :=
  mul_nonneg (hinit (x 0)) (Finset.prod_nonneg fun t _ ↦ htrans t _ _)

/-- Measurability of `ProbabilityTheory.ssmLatentDensity` on the product trajectory space. -/
theorem measurable_ssmLatentDensity {Θ E : Type*} [MeasurableSpace E] {T : ℕ}
    {initPdf : Θ → E → ℝ} {transPdf : Fin T → Θ → E → E → ℝ} {θ : Θ}
    (hinit : Measurable (initPdf θ))
    (htrans : ∀ t, Measurable (Function.uncurry (transPdf t θ))) :
    Measurable (ssmLatentDensity initPdf transPdf θ) := by
  rw [ssmLatentDensity_def]
  refine (hinit.comp (measurable_pi_apply 0)).mul ?_
  refine Finset.measurable_prod _ fun t _ ↦ ?_
  have heq : (fun x : Fin (T + 1) → E ↦ transPdf t θ (x t.castSucc) (x t.succ)) =
      Function.uncurry (transPdf t θ) ∘ fun x ↦ (x t.castSucc, x t.succ) := rfl
  rw [heq]
  exact (htrans t).comp ((measurable_pi_apply t.castSucc).prodMk (measurable_pi_apply t.succ))

/-- Conditional observation likelihood `∏ t, obsPdf t θ (x t) (yobs t)` given the latent state
trajectory `x : Fin (T + 1) → E`. -/
def ssmObsConditionalDensity {Θ E Y : Type*} {T : ℕ}
    (obsPdf : Fin (T + 1) → Θ → E → Y → ℝ) (yobs : Fin (T + 1) → Y) (θ : Θ)
    (x : Fin (T + 1) → E) : ℝ :=
  ∏ t : Fin (T + 1), obsPdf t θ (x t) (yobs t)

/-- Definitional unfolding of `ProbabilityTheory.ssmObsConditionalDensity`. -/
theorem ssmObsConditionalDensity_def {Θ E Y : Type*} {T : ℕ}
    (obsPdf : Fin (T + 1) → Θ → E → Y → ℝ) (yobs : Fin (T + 1) → Y) (θ : Θ) :
    ssmObsConditionalDensity obsPdf yobs θ =
      fun x ↦ ∏ t : Fin (T + 1), obsPdf t θ (x t) (yobs t) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ssmObsConditionalDensity`. -/
@[simp, grind =]
theorem ssmObsConditionalDensity_apply {Θ E Y : Type*} {T : ℕ}
    (obsPdf : Fin (T + 1) → Θ → E → Y → ℝ) (yobs : Fin (T + 1) → Y) (θ : Θ)
    (x : Fin (T + 1) → E) :
    ssmObsConditionalDensity obsPdf yobs θ x =
      ∏ t : Fin (T + 1), obsPdf t θ (x t) (yobs t) := rfl

/-- Nonnegativity of `ProbabilityTheory.ssmObsConditionalDensity`. -/
theorem ssmObsConditionalDensity_nonneg {Θ E Y : Type*} {T : ℕ}
    {obsPdf : Fin (T + 1) → Θ → E → Y → ℝ} {yobs : Fin (T + 1) → Y} {θ : Θ}
    (hobs : ∀ t s, 0 ≤ obsPdf t θ s (yobs t)) (x : Fin (T + 1) → E) :
    0 ≤ ssmObsConditionalDensity obsPdf yobs θ x :=
  Finset.prod_nonneg fun t _ ↦ hobs t (x t)

/-- Measurability of `ProbabilityTheory.ssmObsConditionalDensity` on the trajectory space. -/
theorem measurable_ssmObsConditionalDensity {Θ E Y : Type*} [MeasurableSpace E] {T : ℕ}
    {obsPdf : Fin (T + 1) → Θ → E → Y → ℝ} {yobs : Fin (T + 1) → Y} {θ : Θ}
    (hobs : ∀ t, Measurable (fun s ↦ obsPdf t θ s (yobs t))) :
    Measurable (ssmObsConditionalDensity obsPdf yobs θ) := by
  rw [ssmObsConditionalDensity_def]
  exact Finset.measurable_prod _ fun t _ ↦ (hobs t).comp (measurable_pi_apply t)

/-- Marginal likelihood of a state-space model obtained by integrating out the latent Markov
trajectory `x : Fin (T + 1) → E` against the product reference measure `Measure.pi (fun _ ↦ μE)`. -/
noncomputable def ssmMarginalLikelihood {Θ E Y : Type*} [MeasurableSpace E] {T : ℕ}
    (μE : Measure E) (initPdf : Θ → E → ℝ) (transPdf : Fin T → Θ → E → E → ℝ)
    (obsPdf : Fin (T + 1) → Θ → E → Y → ℝ) (yobs : Fin (T + 1) → Y) (θ : Θ) : ℝ :=
  ∫ x, ssmObsConditionalDensity obsPdf yobs θ x * ssmLatentDensity initPdf transPdf θ x
    ∂(Measure.pi fun _ : Fin (T + 1) ↦ μE)

/-- Definitional unfolding of `ProbabilityTheory.ssmMarginalLikelihood`. -/
theorem ssmMarginalLikelihood_def {Θ E Y : Type*} [MeasurableSpace E] {T : ℕ}
    (μE : Measure E) (initPdf : Θ → E → ℝ) (transPdf : Fin T → Θ → E → E → ℝ)
    (obsPdf : Fin (T + 1) → Θ → E → Y → ℝ) (yobs : Fin (T + 1) → Y) :
    ssmMarginalLikelihood μE initPdf transPdf obsPdf yobs =
      fun θ ↦ ∫ x, ssmObsConditionalDensity obsPdf yobs θ x *
        ssmLatentDensity initPdf transPdf θ x ∂(Measure.pi fun _ : Fin (T + 1) ↦ μE) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ssmMarginalLikelihood`. -/
@[simp, grind =]
theorem ssmMarginalLikelihood_apply {Θ E Y : Type*} [MeasurableSpace E] {T : ℕ}
    (μE : Measure E) (initPdf : Θ → E → ℝ) (transPdf : Fin T → Θ → E → E → ℝ)
    (obsPdf : Fin (T + 1) → Θ → E → Y → ℝ) (yobs : Fin (T + 1) → Y) (θ : Θ) :
    ssmMarginalLikelihood μE initPdf transPdf obsPdf yobs θ =
      ∫ x, ssmObsConditionalDensity obsPdf yobs θ x * ssmLatentDensity initPdf transPdf θ x
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ μE) := rfl

/-- State-space marginal likelihood fulfills `ProbabilityTheory.intractableLikelihood` with
trajectory conditional density `ProbabilityTheory.ssmLatentDensity` and unbiased estimator
`ProbabilityTheory.ssmObsConditionalDensity`. -/
theorem ssmMarginalLikelihood_eq_intractableLikelihood {Θ E Y : Type*} [MeasurableSpace E]
    {T : ℕ} (μE : Measure E) (initPdf : Θ → E → ℝ) (transPdf : Fin T → Θ → E → E → ℝ)
    (obsPdf : Fin (T + 1) → Θ → E → Y → ℝ) (yobs : Fin (T + 1) → Y) (θ : Θ) :
    ssmMarginalLikelihood μE initPdf transPdf obsPdf yobs θ =
      intractableLikelihood (Measure.pi fun _ : Fin (T + 1) ↦ μE)
        (ssmLatentDensity initPdf transPdf)
        (fun x y t ↦ ssmObsConditionalDensity obsPdf y t x) yobs θ := rfl

private lemma ssmLatentDensity_integrable_and_integral_eq_one {Θ E : Type*} [MeasurableSpace E]
    (μE : Measure E) [SigmaFinite μE] (initPdf : Θ → E → ℝ) (θ : Θ)
    (hinit_meas : Measurable (initPdf θ)) (hinit_nn : ∀ x₀, 0 ≤ initPdf θ x₀)
    (hinit_one : ∫ x₀, initPdf θ x₀ ∂μE = 1) :
    ∀ {T : ℕ} (transPdf : Fin T → Θ → E → E → ℝ),
      (∀ t, Measurable (Function.uncurry (transPdf t θ))) →
      (∀ t xPrev xNext, 0 ≤ transPdf t θ xPrev xNext) →
      (∀ t xPrev, ∫ xNext, transPdf t θ xPrev xNext ∂μE = 1) →
      Integrable (ssmLatentDensity initPdf transPdf θ)
        (Measure.pi fun _ : Fin (T + 1) ↦ μE) ∧
        ∫ x, ssmLatentDensity initPdf transPdf θ x ∂(Measure.pi fun _ : Fin (T + 1) ↦ μE) = 1
  | 0, transPdf, _, _, _ => by
      let e₀ : (Fin 1 → E) ≃ᵐ E := MeasurableEquiv.funUnique (Fin 1) E
      have hmp₀ : MeasurePreserving e₀ (Measure.pi fun _ : Fin 1 ↦ μE) μE :=
        measurePreserving_funUnique μE (Fin 1)
      have hfn : ssmLatentDensity initPdf transPdf θ = (initPdf θ) ∘ e₀ := by
        ext x
        simp [ssmLatentDensity_apply, e₀, MeasurableEquiv.funUnique, Fin.default_eq_zero]
      rw [hfn]
      have hinit_int : Integrable (initPdf θ) μE := integrable_of_integral_eq_one hinit_one
      refine ⟨(hmp₀.integrable_comp_emb e₀.measurableEmbedding).mpr hinit_int, ?_⟩
      simp only [Function.comp_apply]
      rw [hmp₀.integral_comp' (initPdf θ), hinit_one]
  | T + 1, transPdf, htrans_meas, htrans_nn, htrans_one => by
      let transPrefix : Fin T → Θ → E → E → ℝ := fun t ↦ transPdf t.castSucc
      have ih := ssmLatentDensity_integrable_and_integral_eq_one μE initPdf θ
        hinit_meas hinit_nn hinit_one transPrefix
        (fun t ↦ htrans_meas t.castSucc)
        (fun t ↦ htrans_nn t.castSucc)
        (fun t ↦ htrans_one t.castSucc)
      let μ_pi : Measure (Fin (T + 1) → E) := Measure.pi fun _ ↦ μE
      let μ_pi' : Measure (Fin (T + 2) → E) := Measure.pi fun _ ↦ μE
      let e : E × (Fin (T + 1) → E) ≃ᵐ (Fin (T + 2) → E) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 2) ↦ E) (Fin.last (T + 1))).symm
      have he_mp : MeasurePreserving e (μE.prod μ_pi) μ_pi' := by
        have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 2) ↦ μE)
          (Fin.last (T + 1))).symm
        simpa [e, μ_pi, μ_pi', Fin.succAbove_last] using h
      let F : E × (Fin (T + 1) → E) → ℝ := fun p ↦
        ssmLatentDensity initPdf transPrefix θ p.2 *
          transPdf (Fin.last T) θ (p.2 (Fin.last T)) p.1
      have hF_comp : ssmLatentDensity initPdf transPdf θ ∘ e = F := by
        ext ⟨xLast, xPrefix⟩
        let x : Fin (T + 2) → E :=
          @Fin.insertNth (T + 1) (fun _ ↦ E) (Fin.last (T + 1)) xLast xPrefix
        have hex : e (xLast, xPrefix) = x := rfl
        have h0 : x 0 = xPrefix 0 := by
          have hz : (0 : Fin (T + 2)) = (Fin.last (T + 1)).succAbove (0 : Fin (T + 1)) := by
            rw [Fin.succAbove_last]; rfl
          rw [hz]
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ E) (Fin.last (T + 1)) xLast xPrefix 0
        have hcast : ∀ j : Fin (T + 1), x j.castSucc = xPrefix j := fun j ↦ by
          have hj : j.castSucc = (Fin.last (T + 1)).succAbove j := (Fin.succAbove_last_apply j).symm
          rw [hj]
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ E) (Fin.last (T + 1)) xLast xPrefix j
        have hsucc : ∀ i : Fin T, x i.castSucc.succ = xPrefix i.succ := fun i ↦ by
          rw [← Fin.castSucc_succ, hcast i.succ]
        have hlast : x (Fin.last T).succ = xLast := by
          rw [Fin.succ_last]
          exact Fin.insertNth_apply_same (α := fun _ ↦ E) (Fin.last (T + 1)) xLast xPrefix
        simp only [Function.comp_apply, hex, ssmLatentDensity_apply, F, h0,
          Fin.prod_univ_castSucc, hcast, hsucc, hlast, transPrefix]
        ring
      have hF_meas : Measurable F := by
        refine (measurable_ssmLatentDensity hinit_meas (fun t ↦ htrans_meas t.castSucc)
          |>.comp measurable_snd).mul ?_
        have heq : (fun p : E × (Fin (T + 1) → E) ↦
            transPdf (Fin.last T) θ (p.2 (Fin.last T)) p.1) =
            Function.uncurry (transPdf (Fin.last T) θ) ∘ fun p ↦ (p.2 (Fin.last T), p.1) := rfl
        rw [heq]
        exact (htrans_meas (Fin.last T)).comp
          (((measurable_pi_apply (Fin.last T)).comp measurable_snd).prodMk measurable_fst)
      have hF_nn : ∀ p, 0 ≤ F p := fun p ↦
        mul_nonneg (ssmLatentDensity_nonneg hinit_nn (fun t ↦ htrans_nn t.castSucc) p.2)
          (htrans_nn (Fin.last T) _ _)
      have hfiber_int : ∀ xPrefix : Fin (T + 1) → E,
          Integrable (fun xLast ↦ F (xLast, xPrefix)) μE := fun xPrefix ↦ by
        dsimp only [F]
        exact (integrable_of_integral_eq_one
          (htrans_one (Fin.last T) (xPrefix (Fin.last T)))).const_mul _
      have hfiber_eq : ∀ xPrefix : Fin (T + 1) → E,
          ∫ xLast, ‖F (xLast, xPrefix)‖ ∂μE = ssmLatentDensity initPdf transPrefix θ xPrefix := by
        intro xPrefix
        simp_rw [Real.norm_of_nonneg (hF_nn _), F, integral_const_mul,
          htrans_one (Fin.last T) (xPrefix (Fin.last T)), mul_one]
      have hF_int : Integrable F (μE.prod μ_pi) := by
        refine (integrable_prod_iff' hF_meas.aestronglyMeasurable).mpr
          ⟨ae_of_all _ hfiber_int, ?_⟩
        simpa only [hfiber_eq] using ih.1
      have hlat_int : Integrable (ssmLatentDensity initPdf transPdf θ) μ_pi' := by
        rw [← he_mp.integrable_comp_emb e.measurableEmbedding, hF_comp]
        exact hF_int
      refine ⟨hlat_int, ?_⟩
      rw [← he_mp.integral_comp' (ssmLatentDensity initPdf transPdf θ),
        show (fun p ↦ ssmLatentDensity initPdf transPdf θ (e p)) = F from hF_comp,
        integral_prod_symm _ hF_int]
      have hinner : (fun xPrefix ↦ ∫ xLast, F (xLast, xPrefix) ∂μE) =
          ssmLatentDensity initPdf transPrefix θ := by
        ext xPrefix
        simpa only [Real.norm_of_nonneg (hF_nn _)] using hfiber_eq xPrefix
      rw [hinner, ih.2]

/-- Integrability of `ProbabilityTheory.ssmLatentDensity` with respect to the product measure
`Measure.pi (fun _ ↦ μE)`. -/
theorem integrable_ssmLatentDensity {Θ E : Type*} [MeasurableSpace E] {T : ℕ}
    {μE : Measure E} [SigmaFinite μE] {initPdf : Θ → E → ℝ}
    {transPdf : Fin T → Θ → E → E → ℝ} {θ : Θ}
    (hinit_meas : Measurable (initPdf θ)) (hinit_nn : ∀ x₀, 0 ≤ initPdf θ x₀)
    (hinit_one : ∫ x₀, initPdf θ x₀ ∂μE = 1)
    (htrans_meas : ∀ t, Measurable (Function.uncurry (transPdf t θ)))
    (htrans_nn : ∀ t xPrev xNext, 0 ≤ transPdf t θ xPrev xNext)
    (htrans_one : ∀ t xPrev, ∫ xNext, transPdf t θ xPrev xNext ∂μE = 1) :
    Integrable (ssmLatentDensity initPdf transPdf θ)
      (Measure.pi fun _ : Fin (T + 1) ↦ μE) :=
  (ssmLatentDensity_integrable_and_integral_eq_one μE initPdf θ hinit_meas hinit_nn hinit_one
    transPdf htrans_meas htrans_nn htrans_one).1

/-- Unit normalization of the Markov trajectory density `ProbabilityTheory.ssmLatentDensity` on
`Fin (T + 1) → E` proved by induction on `T`. -/
theorem integral_ssmLatentDensity_eq_one {Θ E : Type*} [MeasurableSpace E] {T : ℕ}
    {μE : Measure E} [SigmaFinite μE] {initPdf : Θ → E → ℝ}
    {transPdf : Fin T → Θ → E → E → ℝ} {θ : Θ}
    (hinit_meas : Measurable (initPdf θ)) (hinit_nn : ∀ x₀, 0 ≤ initPdf θ x₀)
    (hinit_one : ∫ x₀, initPdf θ x₀ ∂μE = 1)
    (htrans_meas : ∀ t, Measurable (Function.uncurry (transPdf t θ)))
    (htrans_nn : ∀ t xPrev xNext, 0 ≤ transPdf t θ xPrev xNext)
    (htrans_one : ∀ t xPrev, ∫ xNext, transPdf t θ xPrev xNext ∂μE = 1) :
    ∫ x, ssmLatentDensity initPdf transPdf θ x ∂(Measure.pi fun _ : Fin (T + 1) ↦ μE) = 1 :=
  (ssmLatentDensity_integrable_and_integral_eq_one μE initPdf θ hinit_meas hinit_nn hinit_one
    transPdf htrans_meas htrans_nn htrans_one).2

/-- Probability measure induced on trajectory space `Fin (T + 1) → E` by
`ProbabilityTheory.ssmLatentDensity`. -/
theorem isProbabilityMeasure_withDensity_ssmLatentDensity {Θ E : Type*} [MeasurableSpace E] {T : ℕ}
    {μE : Measure E} [SigmaFinite μE] {initPdf : Θ → E → ℝ}
    {transPdf : Fin T → Θ → E → E → ℝ} {θ : Θ}
    (hinit_meas : Measurable (initPdf θ)) (hinit_nn : ∀ x₀, 0 ≤ initPdf θ x₀)
    (hinit_one : ∫ x₀, initPdf θ x₀ ∂μE = 1)
    (htrans_meas : ∀ t, Measurable (Function.uncurry (transPdf t θ)))
    (htrans_nn : ∀ t xPrev xNext, 0 ≤ transPdf t θ xPrev xNext)
    (htrans_one : ∀ t xPrev, ∫ xNext, transPdf t θ xPrev xNext ∂μE = 1) :
    IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (T + 1) ↦ μE).withDensity
        fun x ↦ ENNReal.ofReal (ssmLatentDensity initPdf transPdf θ x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_ssmLatentDensity hinit_meas hinit_nn hinit_one htrans_meas htrans_nn htrans_one)
      (ae_of_all _ (ssmLatentDensity_nonneg hinit_nn htrans_nn)),
    integral_ssmLatentDensity_eq_one hinit_meas hinit_nn hinit_one
      htrans_meas htrans_nn htrans_one,
    ENNReal.ofReal_one]

/-- Expectation representation of `ProbabilityTheory.ssmMarginalLikelihood` with respect to the
latent trajectory probability measure. -/
theorem ssmMarginalLikelihood_eq_integral_withDensity {Θ E Y : Type*} [MeasurableSpace E] {T : ℕ}
    {μE : Measure E} {initPdf : Θ → E → ℝ} {transPdf : Fin T → Θ → E → E → ℝ}
    {obsPdf : Fin (T + 1) → Θ → E → Y → ℝ} {yobs : Fin (T + 1) → Y} {θ : Θ}
    (hinit_meas : Measurable (initPdf θ)) (hinit_nn : ∀ x₀, 0 ≤ initPdf θ x₀)
    (htrans_meas : ∀ t, Measurable (Function.uncurry (transPdf t θ)))
    (htrans_nn : ∀ t xPrev xNext, 0 ≤ transPdf t θ xPrev xNext) :
    ∫ x, ssmObsConditionalDensity obsPdf yobs θ x
        ∂((Measure.pi fun _ : Fin (T + 1) ↦ μE).withDensity
          fun x ↦ ENNReal.ofReal (ssmLatentDensity initPdf transPdf θ x)) =
      ssmMarginalLikelihood μE initPdf transPdf obsPdf yobs θ :=
  intractableLikelihood_eq_integral_withDensity
    (Ψ := fun x y t ↦ ssmObsConditionalDensity obsPdf y t x)
    (measurable_ssmLatentDensity hinit_meas htrans_meas)
    (ssmLatentDensity_nonneg hinit_nn htrans_nn)

end StateSpaceModels

end Papers.arxiv_2112_00420

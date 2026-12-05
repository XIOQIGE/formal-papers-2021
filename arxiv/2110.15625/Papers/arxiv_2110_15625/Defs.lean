module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Fowlie, "Neyman-Pearson lemma for
   Bayes factors", arXiv:2110.15625, https://arxiv.org/abs/2110.15625, DOI:
   https://doi.org/10.1080/03610926.2021.2007265. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.Sufficiency.Factorization
public import PaperLib.Statistics.Sufficiency.TwoMeasureSufficiency
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Integral.Bind

/-!
# Core Definitions for the Neyman–Pearson Lemma for Bayes Factors

Shared measure-theoretic definitions and basic identities for Andrew Fowlie,
*Neyman-Pearson lemma for Bayes factors* (`arXiv:2110.15625`, DOI
`10.1080/03610926.2021.2007265`):

- Rejection regions, *p*-value threshold regions (`main.tex:117`), frequentist Type-I error rate
  `α` (`\label{eq:alpha}`, eq. `(1.3)`), power `1 - β` (eq. `(1.4)`), Type-II error rate `β`
  (`main.tex:139`), and weighted error sum `W = w₁ α + w₂ β` (`\label{eq:weighted_sum}`,
  eq. `(1.5)`).
- Simple likelihood ratios `λ(D)` (eq. `(2.1)`) and likelihood-ratio contour rejection regions
  (`main.tex:155`).
- Prior predictive measures (`priorPredictiveMeasure`), marginal likelihoods / Bayesian evidences
  `p(D | H)` (eqs. `(1.2)` and `(3.1)`), Bayes factors `B(D)` (`\label{eq:bf}`, eq. `(1.1)` and
  `\label{eq:kr_bf}`, eq. `(4.4)`), and point-null / maximum Type-I error Bayes factors
  (`\label{eq:hat_bf}`, eq. `(3.5)`).
- Expected Type-I error rate `ᾱ` (`\label{eq:bar_alpha}`, eq. `(3.2)`), expected power `1 - β̄`
  (eq. `(3.3)`), expected Type-II error rate `β̄`, and point-null Type-I error rate `α̂`
  (`\label{eq:hat_alpha}`, eq. `(3.4)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15625

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-! ### 1. Rejection Regions, p-Values, Error Rates, and Weighted Error Sums (Section 1) -/

/-- The *p*-value threshold rejection region `{d | pval d < α}` (`main.tex:117`). -/
def pValueRejectRegion {D : Type*} (pval : D → ℝ) (α : ℝ) : Set D :=
  {d | pval d < α}

lemma pValueRejectRegion_def {D : Type*} (pval : D → ℝ) (α : ℝ) :
    pValueRejectRegion pval α = {d | pval d < α} := by rfl

@[local simp]
lemma mem_pValueRejectRegion_iff {D : Type*} {pval : D → ℝ} {α : ℝ} {d : D} :
    d ∈ pValueRejectRegion pval α ↔ pval d < α := by rfl

lemma pValueRejectRegion_eq_preimage {D : Type*} (pval : D → ℝ) (α : ℝ) :
    pValueRejectRegion pval α = pval ⁻¹' Iio α := by rfl

lemma measurableSet_pValueRejectRegion {D : Type*} [MeasurableSpace D]
    {pval : D → ℝ} (hp : Measurable pval) (α : ℝ) :
    MeasurableSet (pValueRejectRegion pval α) := by
  rw [pValueRejectRegion_eq_preimage]
  exact hp measurableSet_Iio

/-- Frequentist Type-I error rate `α ≡ P(R | H₀)` of a rejection region `R` under null
distribution `P₀` (`\label{eq:alpha}`, `main.tex:133`). -/
def regionType1Error {D : Type*} [MeasurableSpace D] (P₀ : Measure D) (R : Set D) : ℝ :=
  P₀.real R

lemma regionType1Error_def {D : Type*} [MeasurableSpace D] (P₀ : Measure D) (R : Set D) :
    regionType1Error P₀ R = P₀.real R := by rfl

/-- Frequentist power `1 - β ≡ P(R | H₁)` of a rejection region `R` under alternative
distribution `P₁` (`main.tex:137`). -/
def regionPower {D : Type*} [MeasurableSpace D] (P₁ : Measure D) (R : Set D) : ℝ :=
  P₁.real R

lemma regionPower_def {D : Type*} [MeasurableSpace D] (P₁ : Measure D) (R : Set D) :
    regionPower P₁ R = P₁.real R := by rfl

/-- Frequentist Type-II error rate `β = 1 - P(R | H₁)` of a rejection region `R` under
alternative distribution `P₁` (`main.tex:139`). -/
def regionType2Error {D : Type*} [MeasurableSpace D] (P₁ : Measure D) (R : Set D) : ℝ :=
  1 - regionPower P₁ R

lemma regionType2Error_def {D : Type*} [MeasurableSpace D] (P₁ : Measure D) (R : Set D) :
    regionType2Error P₁ R = 1 - regionPower P₁ R := by rfl

lemma one_sub_regionType2Error {D : Type*} [MeasurableSpace D] (P₁ : Measure D) (R : Set D) :
    1 - regionType2Error P₁ R = regionPower P₁ R := by
  rw [regionType2Error_def]
  ring

lemma regionType2Error_eq_compl {D : Type*} [MeasurableSpace D]
    (P₁ : Measure D) [IsProbabilityMeasure P₁] {R : Set D} (hR : MeasurableSet R) :
    regionType2Error P₁ R = P₁.real Rᶜ := by
  rw [regionType2Error_def, regionPower_def, probReal_compl_eq_one_sub hR]

lemma testPower_indicator_eq_regionType1Error {D : Type*} [MeasurableSpace D]
    (P₀ : Measure D) {R : Set D} (hR : MeasurableSet R) :
    testPower (R.indicator 1) P₀ = regionType1Error P₀ R := by
  rw [regionType1Error_def]
  exact testPower_indicator_one hR P₀

lemma testPower_indicator_eq_regionPower {D : Type*} [MeasurableSpace D]
    (P₁ : Measure D) {R : Set D} (hR : MeasurableSet R) :
    testPower (R.indicator 1) P₁ = regionPower P₁ R := by
  rw [regionPower_def]
  exact testPower_indicator_one hR P₁

/-- Weighted sum of Type-I and Type-II error rates `W = w₁ α + w₂ β` for a general randomized
test `φ` (`\label{eq:weighted_sum}`, `main.tex:143`). -/
def weightedErrorSum {D : Type*} [MeasurableSpace D]
    (w₁ w₂ : ℝ) (P₀ P₁ : Measure D) (φ : D → ℝ) : ℝ :=
  w₁ * testPower φ P₀ + w₂ * (1 - testPower φ P₁)

lemma weightedErrorSum_def {D : Type*} [MeasurableSpace D]
    (w₁ w₂ : ℝ) (P₀ P₁ : Measure D) (φ : D → ℝ) :
    weightedErrorSum w₁ w₂ P₀ P₁ φ = w₁ * testPower φ P₀ + w₂ * (1 - testPower φ P₁) := by rfl

/-- Weighted sum of Type-I and Type-II error rates `W = w₁ α(R) + w₂ β(R)` for a non-randomized
rejection region `R` (`\label{eq:weighted_sum}`, `main.tex:143`). -/
def regionWeightedErrorSum {D : Type*} [MeasurableSpace D]
    (w₁ w₂ : ℝ) (P₀ P₁ : Measure D) (R : Set D) : ℝ :=
  w₁ * regionType1Error P₀ R + w₂ * regionType2Error P₁ R

lemma regionWeightedErrorSum_def {D : Type*} [MeasurableSpace D]
    (w₁ w₂ : ℝ) (P₀ P₁ : Measure D) (R : Set D) :
    regionWeightedErrorSum w₁ w₂ P₀ P₁ R =
      w₁ * regionType1Error P₀ R + w₂ * regionType2Error P₁ R := by rfl

lemma weightedErrorSum_indicator_eq {D : Type*} [MeasurableSpace D]
    (w₁ w₂ : ℝ) (P₀ P₁ : Measure D) {R : Set D} (hR : MeasurableSet R) :
    weightedErrorSum w₁ w₂ P₀ P₁ (R.indicator 1) = regionWeightedErrorSum w₁ w₂ P₀ P₁ R := by
  rw [weightedErrorSum_def, regionWeightedErrorSum_def, regionType2Error_def,
    testPower_indicator_eq_regionType1Error P₀ hR, testPower_indicator_eq_regionPower P₁ hR]

/-! ### 2. Simple Likelihood Ratios and Contour Regions (Section 2) -/

/-- Simple likelihood ratio `λ(D) = p(D | H₁) / p(D | H₀)` (`main.tex:153`, eq. `(2.1)`). -/
def simpleLikelihoodRatio {D : Type*} (p₀ p₁ : D → ℝ) (d : D) : ℝ :=
  p₁ d / p₀ d

lemma simpleLikelihoodRatio_def {D : Type*} (p₀ p₁ : D → ℝ) :
    simpleLikelihoodRatio p₀ p₁ = fun d ↦ p₁ d / p₀ d := by rfl

@[local simp]
lemma simpleLikelihoodRatio_apply {D : Type*} (p₀ p₁ : D → ℝ) (d : D) :
    simpleLikelihoodRatio p₀ p₁ d = p₁ d / p₀ d := by rfl

lemma measurable_simpleLikelihoodRatio {D : Type*} [MeasurableSpace D]
    {p₀ p₁ : D → ℝ} (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) :
    Measurable (simpleLikelihoodRatio p₀ p₁) := by
  rw [simpleLikelihoodRatio_def]
  exact hp₁.div hp₀

/-- Likelihood-ratio contour rejection region `R = {D : λ(D) ≥ lam₀}` (`main.tex:155`). -/
def lrContourRegion {D : Type*} (p₀ p₁ : D → ℝ) (lam₀ : ℝ) : Set D :=
  {d | lam₀ ≤ simpleLikelihoodRatio p₀ p₁ d}

lemma lrContourRegion_def {D : Type*} (p₀ p₁ : D → ℝ) (lam₀ : ℝ) :
    lrContourRegion p₀ p₁ lam₀ = {d | lam₀ ≤ simpleLikelihoodRatio p₀ p₁ d} := by rfl

@[local simp]
lemma mem_lrContourRegion_iff {D : Type*} {p₀ p₁ : D → ℝ} {lam₀ : ℝ} {d : D} :
    d ∈ lrContourRegion p₀ p₁ lam₀ ↔ lam₀ ≤ simpleLikelihoodRatio p₀ p₁ d := by rfl

lemma lrContourRegion_eq_preimage {D : Type*} (p₀ p₁ : D → ℝ) (lam₀ : ℝ) :
    lrContourRegion p₀ p₁ lam₀ = simpleLikelihoodRatio p₀ p₁ ⁻¹' Ici lam₀ := by rfl

lemma measurableSet_lrContourRegion {D : Type*} [MeasurableSpace D]
    {p₀ p₁ : D → ℝ} (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) (lam₀ : ℝ) :
    MeasurableSet (lrContourRegion p₀ p₁ lam₀) := by
  rw [lrContourRegion_eq_preimage]
  exact (measurable_simpleLikelihoodRatio hp₀ hp₁) measurableSet_Ici

/-! ### 3. Prior Predictive Measures, Marginal Likelihoods, and Bayes Factors (Sections 1 & 3) -/

/-- Measure-theoretic prior predictive distribution `P̄_π = ∫ P(θ) dπ(θ)` obtained by
marginalizing a parametric family `P : Θ → Measure D` over a prior `π` (`main.tex:127, 169`). -/
def priorPredictiveMeasure {Θ D : Type*} [MeasurableSpace Θ] [MeasurableSpace D]
    (P : Θ → Measure D) (π : Measure Θ) : Measure D :=
  π.bind P

lemma priorPredictiveMeasure_def {Θ D : Type*} [MeasurableSpace Θ] [MeasurableSpace D]
    (P : Θ → Measure D) (π : Measure Θ) :
    priorPredictiveMeasure P π = π.bind P := by rfl

lemma priorPredictiveMeasure_dirac {Θ D : Type*} [MeasurableSpace Θ] [MeasurableSpace D]
    {P : Θ → Measure D} (hP : Measurable P) (θ₀ : Θ) :
    priorPredictiveMeasure P (Measure.dirac θ₀) = P θ₀ := by
  rw [priorPredictiveMeasure_def]
  exact Measure.dirac_bind hP θ₀

lemma isProbabilityMeasure_priorPredictiveMeasure {Θ D : Type*}
    [MeasurableSpace Θ] [MeasurableSpace D]
    {P : Θ → Measure D} {π : Measure Θ} (hP_meas : AEMeasurable P π)
    [IsProbabilityMeasure π] [hP_prob : ∀ θ, IsProbabilityMeasure (P θ)] :
    IsProbabilityMeasure (priorPredictiveMeasure P π) := by
  refine ⟨?_⟩
  rw [priorPredictiveMeasure_def, Measure.bind_apply MeasurableSet.univ hP_meas]
  simp [measure_univ]

/-- Marginal likelihood (Bayesian evidence / prior predictive density)
`p(D | H) = ∫ p(D | H, θ) dπ(θ)` (`main.tex:127`, eq. `(1.2)` and `main.tex:169`, eq. `(3.1)`). -/
def marginalDensity {Θ D : Type*} [MeasurableSpace Θ]
    (L : Θ → D → ℝ) (π : Measure Θ) (d : D) : ℝ :=
  ∫ θ, L θ d ∂π

lemma marginalDensity_def {Θ D : Type*} [MeasurableSpace Θ]
    (L : Θ → D → ℝ) (π : Measure Θ) :
    marginalDensity L π = fun d ↦ ∫ θ, L θ d ∂π := by rfl

@[local simp]
lemma marginalDensity_apply {Θ D : Type*} [MeasurableSpace Θ]
    (L : Θ → D → ℝ) (π : Measure Θ) (d : D) :
    marginalDensity L π d = ∫ θ, L θ d ∂π := by rfl

lemma marginalDensity_nonneg {Θ D : Type*} [MeasurableSpace Θ]
    {L : Θ → D → ℝ} (π : Measure Θ) (hL : ∀ θ d, 0 ≤ L θ d) (d : D) :
    0 ≤ marginalDensity L π d := by
  rw [marginalDensity_apply]
  exact integral_nonneg fun θ ↦ hL θ d

lemma marginalDensity_dirac {Θ D : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (L : Θ → D → ℝ) (θ₀ : Θ) (d : D) :
    marginalDensity L (Measure.dirac θ₀) d = L θ₀ d := by
  rw [marginalDensity_apply, integral_dirac]

/-- When the prior `π` has density `pPrior` with respect to a reference parameter measure `τ`,
`marginalDensity` matches the explicit parameter-density integral
`∫ p(D | H, θ) p(θ | H) dτ(θ)` (`main.tex:127, 169`). -/
lemma marginalDensity_withDensity {Θ D : Type*} [MeasurableSpace Θ]
    (L : Θ → D → ℝ) (τ : Measure Θ) {pPrior : Θ → ℝ}
    (hp_meas : Measurable pPrior) (hp_nonneg : ∀ θ, 0 ≤ pPrior θ) (d : D) :
    marginalDensity L (τ.withDensity fun θ ↦ ENNReal.ofReal (pPrior θ)) d =
      ∫ θ, L θ d * pPrior θ ∂τ := by
  rw [marginalDensity_apply,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all τ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with θ
  rw [ENNReal.toReal_ofReal (hp_nonneg θ), smul_eq_mul, mul_comm]

/-- Bayes factor `B(D) ≡ p(D | H₁) / p(D | H₀)` comparing composite models `(L₁, π₁)` and
`(L₀, π₀)` (`\label{eq:bf}`, `main.tex:123` and `\label{eq:kr_bf}`, `main.tex:232`). -/
def bayesFactor {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (π₀ : Measure Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (d : D) : ℝ :=
  marginalDensity L₁ π₁ d / marginalDensity L₀ π₀ d

lemma bayesFactor_def {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (π₀ : Measure Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) :
    bayesFactor L₀ π₀ L₁ π₁ =
      simpleLikelihoodRatio (marginalDensity L₀ π₀) (marginalDensity L₁ π₁) := by rfl

@[local simp]
lemma bayesFactor_apply {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (π₀ : Measure Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (d : D) :
    bayesFactor L₀ π₀ L₁ π₁ d = marginalDensity L₁ π₁ d / marginalDensity L₀ π₀ d := by rfl

lemma bayesFactor_nonneg {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    {L₀ : Θ₀ → D → ℝ} (π₀ : Measure Θ₀) {L₁ : Θ₁ → D → ℝ} (π₁ : Measure Θ₁)
    (hL₀ : ∀ θ₀ d, 0 ≤ L₀ θ₀ d) (hL₁ : ∀ θ₁ d, 0 ≤ L₁ θ₁ d) (d : D) :
    0 ≤ bayesFactor L₀ π₀ L₁ π₁ d := by
  rw [bayesFactor_apply]
  exact div_nonneg (marginalDensity_nonneg π₁ hL₁ d) (marginalDensity_nonneg π₀ hL₀ d)

/-- Bayes-factor contour rejection region `R = {D : B(D) ≥ B₀}` (`main.tex:171, 243`). -/
def bfContourRegion {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (π₀ : Measure Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (B₀ : ℝ) : Set D :=
  {d | B₀ ≤ bayesFactor L₀ π₀ L₁ π₁ d}

lemma bfContourRegion_def {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (π₀ : Measure Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (B₀ : ℝ) :
    bfContourRegion L₀ π₀ L₁ π₁ B₀ =
      lrContourRegion (marginalDensity L₀ π₀) (marginalDensity L₁ π₁) B₀ := by rfl

@[local simp]
lemma mem_bfContourRegion_iff {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    {L₀ : Θ₀ → D → ℝ} {π₀ : Measure Θ₀} {L₁ : Θ₁ → D → ℝ} {π₁ : Measure Θ₁}
    {B₀ : ℝ} {d : D} :
    d ∈ bfContourRegion L₀ π₀ L₁ π₁ B₀ ↔ B₀ ≤ bayesFactor L₀ π₀ L₁ π₁ d := by rfl

/-- Point-null / maximum Type-I error Bayes factor
`B̂(D) = (∫ p(D | H₁, θ₁) dπ₁(θ₁)) / p(D | H₀, θ̂₀)` (`\label{eq:hat_bf}`, `main.tex:186-190`). -/
def maxNullBayesFactor {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (θHat₀ : Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (d : D) : ℝ :=
  marginalDensity L₁ π₁ d / L₀ θHat₀ d

lemma maxNullBayesFactor_def {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (θHat₀ : Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) :
    maxNullBayesFactor L₀ θHat₀ L₁ π₁ =
      simpleLikelihoodRatio (L₀ θHat₀) (marginalDensity L₁ π₁) := by rfl

@[local simp]
lemma maxNullBayesFactor_apply {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (θHat₀ : Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (d : D) :
    maxNullBayesFactor L₀ θHat₀ L₁ π₁ d = marginalDensity L₁ π₁ d / L₀ θHat₀ d := by rfl

/-- Contour rejection region `{D : B̂(D) ≥ B₀}` for the point-null Bayes factor
(`main.tex:185-191, 240`). -/
def maxNullBfContourRegion {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (θHat₀ : Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (B₀ : ℝ) : Set D :=
  {d | B₀ ≤ maxNullBayesFactor L₀ θHat₀ L₁ π₁ d}

lemma maxNullBfContourRegion_def {Θ₀ Θ₁ D : Type*} [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (θHat₀ : Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (B₀ : ℝ) :
    maxNullBfContourRegion L₀ θHat₀ L₁ π₁ B₀ =
      lrContourRegion (L₀ θHat₀) (marginalDensity L₁ π₁) B₀ := by rfl

/-- Choosing the sharp Dirac prior `π₀ = δ(θ₀ - θ̂₀)` reduces the general Bayes factor
`bayesFactor` to `maxNullBayesFactor` (`main.tex:184-191`). -/
theorem bayesFactor_dirac_left_eq_maxNullBayesFactor {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (θHat₀ : Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) :
    bayesFactor L₀ (Measure.dirac θHat₀) L₁ π₁ = maxNullBayesFactor L₀ θHat₀ L₁ π₁ := by
  ext d
  rw [bayesFactor_apply, marginalDensity_dirac, maxNullBayesFactor_apply]

theorem bfContourRegion_dirac_left_eq {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (θHat₀ : Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁) (B₀ : ℝ) :
    bfContourRegion L₀ (Measure.dirac θHat₀) L₁ π₁ B₀ =
      maxNullBfContourRegion L₀ θHat₀ L₁ π₁ B₀ := by
  rw [bfContourRegion_def, maxNullBfContourRegion_def]
  ext d
  simp only [mem_lrContourRegion_iff, simpleLikelihoodRatio_apply, marginalDensity_dirac]

/-! ### 4. Expected and Point-Null Error Rates and Power (Section 3) -/

/-- Expected Type-I error rate `ᾱ = ∫ β_φ(P₀(θ₀)) dπ₀(θ₀)` averaging over the null parameter
space (`\label{eq:bar_alpha}`, `main.tex:173`). -/
def expectedType1Error {Θ₀ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace D]
    (P₀ : Θ₀ → Measure D) (π₀ : Measure Θ₀) (φ : D → ℝ) : ℝ :=
  ∫ θ₀, testPower φ (P₀ θ₀) ∂π₀

lemma expectedType1Error_def {Θ₀ D : Type*} [MeasurableSpace Θ₀] [MeasurableSpace D]
    (P₀ : Θ₀ → Measure D) (π₀ : Measure Θ₀) (φ : D → ℝ) :
    expectedType1Error P₀ π₀ φ = ∫ θ₀, testPower φ (P₀ θ₀) ∂π₀ := by rfl

/-- Expected power `1 - β̄ = ∫ β_φ(P₁(θ₁)) dπ₁(θ₁)` averaging over the alternative parameter
space (`main.tex:174`). -/
def expectedPower {Θ₁ D : Type*} [MeasurableSpace Θ₁] [MeasurableSpace D]
    (P₁ : Θ₁ → Measure D) (π₁ : Measure Θ₁) (φ : D → ℝ) : ℝ :=
  ∫ θ₁, testPower φ (P₁ θ₁) ∂π₁

lemma expectedPower_def {Θ₁ D : Type*} [MeasurableSpace Θ₁] [MeasurableSpace D]
    (P₁ : Θ₁ → Measure D) (π₁ : Measure Θ₁) (φ : D → ℝ) :
    expectedPower P₁ π₁ φ = ∫ θ₁, testPower φ (P₁ θ₁) ∂π₁ := by rfl

/-- Expected Type-II error rate `β̄ = 1 - (1 - β̄)` (`main.tex:174`). -/
def expectedType2Error {Θ₁ D : Type*} [MeasurableSpace Θ₁] [MeasurableSpace D]
    (P₁ : Θ₁ → Measure D) (π₁ : Measure Θ₁) (φ : D → ℝ) : ℝ :=
  1 - expectedPower P₁ π₁ φ

lemma expectedType2Error_def {Θ₁ D : Type*} [MeasurableSpace Θ₁] [MeasurableSpace D]
    (P₁ : Θ₁ → Measure D) (π₁ : Measure Θ₁) (φ : D → ℝ) :
    expectedType2Error P₁ π₁ φ = 1 - expectedPower P₁ π₁ φ := by rfl

lemma one_sub_expectedType2Error {Θ₁ D : Type*} [MeasurableSpace Θ₁] [MeasurableSpace D]
    (P₁ : Θ₁ → Measure D) (π₁ : Measure Θ₁) (φ : D → ℝ) :
    1 - expectedType2Error P₁ π₁ φ = expectedPower P₁ π₁ φ := by
  rw [expectedType2Error_def]
  ring

/-- Point-null (maximum-attaining) Type-I error rate `α̂ = P(R | H₀, θ̂₀)`
(`\label{eq:hat_alpha}`, `main.tex:182`). -/
def pointNullType1Error {Θ₀ D : Type*} [MeasurableSpace D]
    (P₀ : Θ₀ → Measure D) (θHat₀ : Θ₀) (φ : D → ℝ) : ℝ :=
  testPower φ (P₀ θHat₀)

lemma pointNullType1Error_def {Θ₀ D : Type*} [MeasurableSpace D]
    (P₀ : Θ₀ → Measure D) (θHat₀ : Θ₀) (φ : D → ℝ) :
    pointNullType1Error P₀ θHat₀ φ = testPower φ (P₀ θHat₀) := by rfl

/-- Under the sharp Dirac prior `π₀ = δ(θ₀ - θ̂₀)`, `expectedType1Error` coincides identically
with `pointNullType1Error` (`main.tex:184`). -/
theorem expectedType1Error_dirac {Θ₀ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀] [MeasurableSpace D]
    (P₀ : Θ₀ → Measure D) (θHat₀ : Θ₀) (φ : D → ℝ) :
    expectedType1Error P₀ (Measure.dirac θHat₀) φ = pointNullType1Error P₀ θHat₀ φ := by
  rw [expectedType1Error_def, integral_dirac, pointNullType1Error_def]

end Papers.arxiv_2110_15625

end

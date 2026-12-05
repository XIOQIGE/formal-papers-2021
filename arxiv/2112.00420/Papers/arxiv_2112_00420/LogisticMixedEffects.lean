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

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Integration

/-!
# Generalized Linear Mixed Models and Logistic Random-Intercept Estimation

This module formalizes under standard Lean axioms the generalized linear mixed model (GLMM)
marginal likelihood, its unbiased Monte Carlo product estimator, and the Six City longitudinal
binary wheezing logistic random-intercept model.

For independent individuals `i = 1, ..., n` with random effects `α_i ~ p(α_i | θ)` and
conditional likelihoods `p(y_i | α_i, θ)`, the marginal individual likelihood is
`p(y_i | θ) = ∫ p(y_i | α_i, θ) dp(α_i | θ)` and the joint likelihood is
`p(y_obs | θ) = ∏ i, p(y_i | θ)`. Drawing `N_i` independent random-effect replicates per
individual yields the individual average estimator
`hat_p_{N_i}(y_i | θ) = N_i⁻¹ ∑ j, p(y_i | α_i^(j), θ)` and the product estimator
`hat_p(y_obs | θ) = ∏ i, hat_p_{N_i}(y_i | θ)`. We establish nonnegativity, strict positivity,
`N_i⁻¹` variance reduction for individual estimators, and exact unbiasedness of the product
estimator on both an abstract probability space with mutually independent sample blocks and the
canonical product measure / Lebesgue sample-density spaces.

We then specialize to the random-intercept logistic regression model for longitudinal binary
responses `y_{ij} ∈ {0, 1}` with centered age covariates `A_{ij}`, maternal smoking indicator
`S_i`, random intercept `α_i ~ N(0, τ²)`, unconstrained parameter vector
`θ = (β₁, β₂, β₃, log τ²) ∈ ℝ⁴`, and independent prior `β_k ~ N(0, 50)`, `τ ~ Gamma(1, 0.1)`.

## Main declarations

* `Papers.arxiv_2112_00420.glmmIndividualLikelihood`, `Papers.arxiv_2112_00420.glmmJointLikelihood`:
  individual marginal likelihood and independent-individual joint likelihood.
* `glmmIndividualMCEstimator`, `glmmProductMCEstimator`:
  individual average and product Monte Carlo likelihood estimators.
* `glmmSampleMeasure`, `glmmSampleDensity`: canonical
  product sample measure and Lebesgue sample density over `∀ i : Fin n, Fin (N i) → ℝ`.
* `Papers.arxiv_2112_00420.integral_glmmIndividualMCEstimator`,
  `Papers.arxiv_2112_00420.variance_glmmIndividualMCEstimator`: exact expectation and `N_i⁻¹`
  variance scaling of the individual Monte Carlo estimator.
* `Papers.arxiv_2112_00420.integral_glmmProductMCEstimator_of_iIndepFun`,
  `Papers.arxiv_2112_00420.integral_glmmProductMCEstimator_glmmSampleMeasure`,
  `integral_glmmProductMCEstimator_mul_glmmSampleDensity`: unbiasedness of the
  product Monte Carlo likelihood estimator under independent sample blocks, the product sample
  measure, and the Lebesgue sample density.
* `sixCityCenteredAge`, `randomInterceptLinearPredictor`,
  `logisticRandomInterceptProb`, `logisticGLMMCondLikelihood`:
  centered age covariate and Bernoulli longitudinal likelihood for the random-intercept logistic
  GLMM, with normalization `Papers.arxiv_2112_00420.sum_logisticGLMMCondLikelihood_eq_one`.
* `logisticGLMMRandomEffectPdf`, `logisticGLMMRandomEffectLaw`,
  `logisticGLMMParametersEquiv`: unconstrained parameter bijection and Gaussian
  random-effect distribution `N(0, τ²)`.
* `Papers.arxiv_2112_00420.logisticGLMM_mcEstimator_unbiased_and_pos`,
  `Papers.arxiv_2112_00420.sixCityGLMM_mcEstimator_unbiased_and_pos`: unconditional integrability,
  strict positivity, `[0, 1]` bounds, and exact unbiasedness of the product Monte Carlo estimator
  for the logistic random-intercept GLMM and its Six City specification (`n = 537`, `m = 4`,
  `N_i = 500`).
* `Papers.arxiv_2112_00420.variance_logisticGLMMIndividualMCEstimator_le`: unconditional `N_i⁻¹`
  variance scaling and `(4 * N_i)⁻¹` Popoviciu bound for the individual logistic GLMM estimator.
* `Papers.arxiv_2112_00420.logisticGLMMPriorDensity`,
  `Papers.arxiv_2112_00420.map_log_sq_gammaMeasure_eq_withDensity`: normalized strictly positive
  independent prior density on `EuclideanSpace ℝ (Fin 4)` and its `Gamma(1, 1/10)` log-variance
  pushforward justification.

## Source correspondence

Formalizes Section 4.2 of Zhijian He, Shifeng Huo, and Tianhui Yang,
"An adaptive mixture-population Monte Carlo method for likelihood-free inference",
`arXiv:2112.00420v1`:
* General GLMM marginal and joint likelihoods (`glmmIndividualLikelihood`, `glmmJointLikelihood`),
  individual estimator (Eq. (30), `glmmIndividualMCEstimator`), and product estimator
  (Eq. (29), `glmmProductMCEstimator`) with unbiasedness (`E[Ψ(X; y_obs, θ) | θ] = p(y_obs | θ)`).
* Six City random-intercept logistic regression GLMM (`sixCityCenteredAge`,
  `logisticRandomInterceptProb`, `logisticGLMMCondLikelihood`, `logisticGLMMRandomEffectLaw`,
  `logisticGLMMParametersEquiv`, `logisticGLMM_mcEstimator_unbiased_and_pos`,
  `logisticGLMMPriorDensity`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2112_00420

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ a, f a ∂μ = 1) : Integrable f μ := by
  by_contra hnot
  rw [integral_undef hnot] at hf
  norm_num at hf

section GeneralGLMM

/-- Marginal individual likelihood `p(y_i | θ) = ∫ condLik θ a y_i d(effectLaw θ)`. -/
noncomputable def glmmIndividualLikelihood {Θ A Y : Type*} [MeasurableSpace A]
    (effectLaw : Θ → Measure A) (condLik : Θ → A → Y → ℝ) (y_i : Y) (θ : Θ) : ℝ :=
  ∫ a, condLik θ a y_i ∂(effectLaw θ)

lemma glmmIndividualLikelihood_def {Θ A Y : Type*} [MeasurableSpace A]
    (effectLaw : Θ → Measure A) (condLik : Θ → A → Y → ℝ) (y_i : Y) :
    glmmIndividualLikelihood effectLaw condLik y_i =
      fun θ ↦ ∫ a, condLik θ a y_i ∂(effectLaw θ) := rfl

@[simp, grind =]
lemma glmmIndividualLikelihood_apply {Θ A Y : Type*} [MeasurableSpace A]
    (effectLaw : Θ → Measure A) (condLik : Θ → A → Y → ℝ) (y_i : Y) (θ : Θ) :
    glmmIndividualLikelihood effectLaw condLik y_i θ =
      ∫ a, condLik θ a y_i ∂(effectLaw θ) := rfl

/-- Density-form specialization of `glmmIndividualLikelihood` when `effectLaw θ` has density
`effectPdf θ` with respect to a reference measure `μA`. -/
theorem glmmIndividualLikelihood_withDensity {Θ A Y : Type*} [MeasurableSpace A]
    {μA : Measure A} {effectLaw : Θ → Measure A} {effectPdf : Θ → A → ℝ}
    {condLik : Θ → A → Y → ℝ} {y_i : Y} {θ : Θ}
    (h_law : effectLaw θ = μA.withDensity (fun a ↦ ENNReal.ofReal (effectPdf θ a)))
    (h_meas : AEMeasurable (effectPdf θ) μA)
    (h_nonneg : ∀ᵐ a ∂μA, 0 ≤ effectPdf θ a) :
    glmmIndividualLikelihood effectLaw condLik y_i θ =
      ∫ a, condLik θ a y_i * effectPdf θ a ∂μA := by
  rw [glmmIndividualLikelihood_apply, h_law,
    integral_withDensity_eq_integral_toReal_smul₀ h_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [h_nonneg] with a ha
  rw [smul_eq_mul, ENNReal.toReal_ofReal ha, mul_comm]

/-- Joint marginal likelihood of `n` independent individuals,
`p(y_obs | θ) = ∏ i, p(y_i | θ)`. -/
noncomputable def glmmJointLikelihood {n : ℕ} {Θ A Y : Type*} [MeasurableSpace A]
    (effectLaw : Fin n → Θ → Measure A) (condLik : Fin n → Θ → A → Y → ℝ)
    (yobs : Fin n → Y) (θ : Θ) : ℝ :=
  ∏ i : Fin n, glmmIndividualLikelihood (effectLaw i) (condLik i) (yobs i) θ

lemma glmmJointLikelihood_def {n : ℕ} {Θ A Y : Type*} [MeasurableSpace A]
    (effectLaw : Fin n → Θ → Measure A) (condLik : Fin n → Θ → A → Y → ℝ)
    (yobs : Fin n → Y) :
    glmmJointLikelihood effectLaw condLik yobs =
      fun θ ↦ ∏ i : Fin n, glmmIndividualLikelihood (effectLaw i) (condLik i) (yobs i) θ := rfl

@[simp, grind =]
lemma glmmJointLikelihood_apply {n : ℕ} {Θ A Y : Type*} [MeasurableSpace A]
    (effectLaw : Fin n → Θ → Measure A) (condLik : Fin n → Θ → A → Y → ℝ)
    (yobs : Fin n → Y) (θ : Θ) :
    glmmJointLikelihood effectLaw condLik yobs θ =
      ∏ i : Fin n, glmmIndividualLikelihood (effectLaw i) (condLik i) (yobs i) θ := rfl

/-- Individual Monte Carlo likelihood estimator
`hat_p_{N_i}(y_i | θ) = N_i⁻¹ * ∑ j : Fin N_i, condLik_i (αSample j) y_i`. -/
noncomputable def glmmIndividualMCEstimator {A Y : Type*} {N_i : ℕ}
    (condLik_i : A → Y → ℝ) (y_i : Y) (αSample : Fin N_i → A) : ℝ :=
  (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, condLik_i (αSample j) y_i

lemma glmmIndividualMCEstimator_def {A Y : Type*} {N_i : ℕ}
    (condLik_i : A → Y → ℝ) (y_i : Y) :
    glmmIndividualMCEstimator (N_i := N_i) condLik_i y_i =
      fun αSample ↦ (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, condLik_i (αSample j) y_i := rfl

@[simp, grind =]
lemma glmmIndividualMCEstimator_apply {A Y : Type*} {N_i : ℕ}
    (condLik_i : A → Y → ℝ) (y_i : Y) (αSample : Fin N_i → A) :
    glmmIndividualMCEstimator condLik_i y_i αSample =
      (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, condLik_i (αSample j) y_i := rfl

/-- Product Monte Carlo likelihood estimator across `n` independent individuals,
`hat_p(y_obs | θ) = ∏ i, hat_p_{N_i}(y_i | θ)`. -/
noncomputable def glmmProductMCEstimator {n : ℕ} {Θ A Y : Type*} (N : Fin n → ℕ)
    (condLik : Fin n → Θ → A → Y → ℝ) (x : ∀ i : Fin n, Fin (N i) → A)
    (yobs : Fin n → Y) (θ : Θ) : ℝ :=
  ∏ i : Fin n, glmmIndividualMCEstimator (condLik i θ) (yobs i) (x i)

lemma glmmProductMCEstimator_def {n : ℕ} {Θ A Y : Type*} (N : Fin n → ℕ)
    (condLik : Fin n → Θ → A → Y → ℝ) (x : ∀ i : Fin n, Fin (N i) → A)
    (yobs : Fin n → Y) :
    glmmProductMCEstimator N condLik x yobs =
      fun θ ↦ ∏ i : Fin n, glmmIndividualMCEstimator (condLik i θ) (yobs i) (x i) := rfl

@[simp, grind =]
lemma glmmProductMCEstimator_apply {n : ℕ} {Θ A Y : Type*} (N : Fin n → ℕ)
    (condLik : Fin n → Θ → A → Y → ℝ) (x : ∀ i : Fin n, Fin (N i) → A)
    (yobs : Fin n → Y) (θ : Θ) :
    glmmProductMCEstimator N condLik x yobs θ =
      ∏ i : Fin n, glmmIndividualMCEstimator (condLik i θ) (yobs i) (x i) := rfl

/-- Canonical product measure on the random-effect simulation space
`∀ i : Fin n, Fin (N i) → A`, representing `α_i^(j) ~ effectLaw i θ` i.i.d. across `j` and
independent across `i`. -/
noncomputable def glmmSampleMeasure {n : ℕ} {Θ A : Type*} [MeasurableSpace A]
    (N : Fin n → ℕ) (effectLaw : Fin n → Θ → Measure A) (θ : Θ) :
    Measure (∀ i : Fin n, Fin (N i) → A) :=
  Measure.pi fun i ↦ Measure.pi fun _ : Fin (N i) ↦ effectLaw i θ

lemma glmmSampleMeasure_def {n : ℕ} {Θ A : Type*} [MeasurableSpace A]
    (N : Fin n → ℕ) (effectLaw : Fin n → Θ → Measure A) (θ : Θ) :
    glmmSampleMeasure N effectLaw θ =
      Measure.pi fun i ↦ Measure.pi fun _ : Fin (N i) ↦ effectLaw i θ := rfl

/-- `glmmSampleMeasure N effectLaw θ` is a probability measure whenever each individual random
effect law `effectLaw i θ` is a probability measure. -/
instance instIsProbabilityMeasureGlmmSampleMeasure {n : ℕ} {Θ A : Type*} [MeasurableSpace A]
    (N : Fin n → ℕ) (effectLaw : Fin n → Θ → Measure A) (θ : Θ)
    [∀ i, IsProbabilityMeasure (effectLaw i θ)] :
    IsProbabilityMeasure (glmmSampleMeasure N effectLaw θ) := by
  rw [glmmSampleMeasure_def]
  infer_instance

/-- The individual Monte Carlo estimator is nonnegative when all evaluated conditional likelihoods
are nonnegative. -/
theorem glmmIndividualMCEstimator_nonneg {A Y : Type*} {N_i : ℕ}
    {condLik_i : A → Y → ℝ} {y_i : Y} {αSample : Fin N_i → A}
    (h_nonneg : ∀ j, 0 ≤ condLik_i (αSample j) y_i) :
    0 ≤ glmmIndividualMCEstimator condLik_i y_i αSample := by
  rw [glmmIndividualMCEstimator_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ h_nonneg j)

/-- The individual Monte Carlo estimator is strictly positive when `0 < N_i` and all evaluated
conditional likelihoods are strictly positive. -/
theorem glmmIndividualMCEstimator_pos {A Y : Type*} {N_i : ℕ}
    {condLik_i : A → Y → ℝ} {y_i : Y} {αSample : Fin N_i → A}
    (hN : 0 < N_i) (h_pos : ∀ j, 0 < condLik_i (αSample j) y_i) :
    0 < glmmIndividualMCEstimator condLik_i y_i αSample := by
  rw [glmmIndividualMCEstimator_apply]
  have : Nonempty (Fin N_i) := ⟨⟨0, hN⟩⟩
  have hN_pos : (0 : ℝ) < N_i := Nat.cast_pos.mpr hN
  exact mul_pos (inv_pos.mpr hN_pos)
    (Finset.sum_pos (fun j _ ↦ h_pos j) Finset.univ_nonempty)

/-- The individual Monte Carlo estimator is bounded above by `1` whenever all evaluated conditional
likelihoods are at most `1`. -/
theorem glmmIndividualMCEstimator_le_one {A Y : Type*} {N_i : ℕ}
    {condLik_i : A → Y → ℝ} {y_i : Y} {αSample : Fin N_i → A}
    (h_le : ∀ j, condLik_i (αSample j) y_i ≤ 1) :
    glmmIndividualMCEstimator condLik_i y_i αSample ≤ 1 := by
  rw [glmmIndividualMCEstimator_apply]
  by_cases hN : N_i = 0
  · subst hN
    simp
  · have hN_pos : (0 : ℝ) < N_i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc
      (N_i : ℝ)⁻¹ * ∑ j : Fin N_i, condLik_i (αSample j) y_i
          ≤ (N_i : ℝ)⁻¹ * ∑ _j : Fin N_i, (1 : ℝ) := by
            gcongr with j
            exact h_le j
      _ = (N_i : ℝ)⁻¹ * N_i := by simp
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- The product Monte Carlo estimator is nonnegative when all evaluated conditional likelihoods
are nonnegative. -/
theorem glmmProductMCEstimator_nonneg {n : ℕ} {Θ A Y : Type*} {N : Fin n → ℕ}
    {condLik : Fin n → Θ → A → Y → ℝ} {x : ∀ i : Fin n, Fin (N i) → A}
    {yobs : Fin n → Y} {θ : Θ}
    (h_nonneg : ∀ i j, 0 ≤ condLik i θ (x i j) (yobs i)) :
    0 ≤ glmmProductMCEstimator N condLik x yobs θ := by
  rw [glmmProductMCEstimator_apply]
  exact Finset.prod_nonneg fun i _ ↦ glmmIndividualMCEstimator_nonneg (h_nonneg i)

/-- The product Monte Carlo estimator is strictly positive when `∀ i, 0 < N i` and all evaluated
conditional likelihoods are strictly positive. -/
theorem glmmProductMCEstimator_pos {n : ℕ} {Θ A Y : Type*} {N : Fin n → ℕ}
    {condLik : Fin n → Θ → A → Y → ℝ} {x : ∀ i : Fin n, Fin (N i) → A}
    {yobs : Fin n → Y} {θ : Θ}
    (hN : ∀ i, 0 < N i) (h_pos : ∀ i j, 0 < condLik i θ (x i j) (yobs i)) :
    0 < glmmProductMCEstimator N condLik x yobs θ := by
  rw [glmmProductMCEstimator_apply]
  exact Finset.prod_pos fun i _ ↦ glmmIndividualMCEstimator_pos (hN i) (h_pos i)

/-- The product Monte Carlo estimator is bounded above by `1` whenever all evaluated conditional
likelihoods lie in `[0, 1]`. -/
theorem glmmProductMCEstimator_le_one {n : ℕ} {Θ A Y : Type*} {N : Fin n → ℕ}
    {condLik : Fin n → Θ → A → Y → ℝ} {x : ∀ i : Fin n, Fin (N i) → A}
    {yobs : Fin n → Y} {θ : Θ}
    (h_nonneg : ∀ i j, 0 ≤ condLik i θ (x i j) (yobs i))
    (h_le : ∀ i j, condLik i θ (x i j) (yobs i) ≤ 1) :
    glmmProductMCEstimator N condLik x yobs θ ≤ 1 := by
  rw [glmmProductMCEstimator_apply]
  exact Finset.prod_le_one₀ (fun i _ ↦ glmmIndividualMCEstimator_nonneg (h_nonneg i))
    fun i _ ↦ glmmIndividualMCEstimator_le_one (h_le i)

/-- Integrability of `glmmIndividualMCEstimator` under the i.i.d. product law
`Measure.pi (fun _ : Fin N_i ↦ μ_i)`. -/
theorem integrable_glmmIndividualMCEstimator {A Y : Type*} {N_i : ℕ}
    [MeasurableSpace A] {μ_i : Measure A} [IsProbabilityMeasure μ_i]
    {condLik_i : A → Y → ℝ} {y_i : Y}
    (h_int : Integrable (fun a ↦ condLik_i a y_i) μ_i) :
    Integrable (glmmIndividualMCEstimator (N_i := N_i) condLik_i y_i)
      (Measure.pi fun _ : Fin N_i ↦ μ_i) := by
  rw [glmmIndividualMCEstimator_def]
  refine Integrable.const_mul ?_ (N_i : ℝ)⁻¹
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrable_comp_eval (μ := fun _ : Fin N_i ↦ μ_i) (i := j) h_int

/-- Exact unbiasedness of the individual Monte Carlo estimator under the i.i.d. product measure
`Measure.pi (fun _ : Fin N_i ↦ μ_i)`. -/
theorem integral_glmmIndividualMCEstimator {A Y : Type*} {N_i : ℕ}
    [MeasurableSpace A] {μ_i : Measure A} [IsProbabilityMeasure μ_i]
    {condLik_i : A → Y → ℝ} {y_i : Y} (hN : 0 < N_i)
    (h_int : Integrable (fun a ↦ condLik_i a y_i) μ_i) :
    ∫ αSample : Fin N_i → A, glmmIndividualMCEstimator condLik_i y_i αSample
        ∂(Measure.pi fun _ : Fin N_i ↦ μ_i) =
      ∫ a, condLik_i a y_i ∂μ_i := by
  have hN_pos : (0 : ℝ) < N_i := Nat.cast_pos.mpr hN
  simp_rw [glmmIndividualMCEstimator_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (f := fun j (αSample : Fin N_i → A) ↦ condLik_i (αSample j) y_i)
    fun j _ ↦ integrable_comp_eval (μ := fun _ : Fin N_i ↦ μ_i) (i := j) h_int]
  have h_eval : ∀ j : Fin N_i,
      ∫ αSample : Fin N_i → A, condLik_i (αSample j) y_i ∂(Measure.pi fun _ : Fin N_i ↦ μ_i) =
        ∫ a, condLik_i a y_i ∂μ_i :=
    fun j ↦ integral_comp_eval (μ := fun _ : Fin N_i ↦ μ_i) (i := j) h_int.aestronglyMeasurable
  simp_rw [h_eval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- Exact variance scaling `Var[hat_p_{N_i}] = N_i⁻¹ * Var[p(y_i | α, θ)]` for the individual
Monte Carlo estimator under the i.i.d. product measure. -/
theorem variance_glmmIndividualMCEstimator {A Y : Type*} {N_i : ℕ}
    [MeasurableSpace A] {μ_i : Measure A} [IsProbabilityMeasure μ_i]
    {condLik_i : A → Y → ℝ} {y_i : Y} (hN : 0 < N_i)
    (h_memLp : MemLp (fun a ↦ condLik_i a y_i) 2 μ_i) :
    Var[glmmIndividualMCEstimator condLik_i y_i; Measure.pi fun _ : Fin N_i ↦ μ_i] =
      (N_i : ℝ)⁻¹ * Var[fun a ↦ condLik_i a y_i; μ_i] := by
  have hN_pos : (0 : ℝ) < N_i := Nat.cast_pos.mpr hN
  have h_eq : glmmIndividualMCEstimator (N_i := N_i) condLik_i y_i =
      fun αSample ↦ (N_i : ℝ)⁻¹ *
        (∑ j : Fin N_i, fun x : Fin N_i → A ↦ condLik_i (x j) y_i) αSample := by
    ext αSample
    simp [glmmIndividualMCEstimator_apply, Finset.sum_apply]
  rw [h_eq, variance_const_mul,
    variance_sum_pi (μ := fun _ : Fin N_i ↦ μ_i) (X := fun _ a ↦ condLik_i a y_i)
      (fun _ ↦ h_memLp)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [inv_pow, ← mul_assoc, mul_comm ((N_i : ℝ) ^ 2)⁻¹ (N_i : ℝ), sq, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hN_pos.ne', one_mul]

/-- Unbiasedness of the product Monte Carlo likelihood estimator on an abstract probability space
with mutually independent random-effect sample blocks. -/
theorem integral_glmmProductMCEstimator_of_iIndepFun {n : ℕ} {Θ A Y Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] {P : Measure Ω}
    {N : Fin n → ℕ} {effectLaw : Fin n → Θ → Measure A}
    {condLik : Fin n → Θ → A → Y → ℝ} {yobs : Fin n → Y} {θ : Θ}
    [∀ i, IsProbabilityMeasure (effectLaw i θ)]
    {X : ∀ i : Fin n, Ω → Fin (N i) → A}
    (hN : ∀ i, 0 < N i)
    (h_indep : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) (Measure.pi fun _ : Fin (N i) ↦ effectLaw i θ) P)
    (h_int : ∀ i, Integrable (fun a ↦ condLik i θ a (yobs i)) (effectLaw i θ)) :
    ∫ ω, glmmProductMCEstimator N condLik (fun i ↦ X i ω) yobs θ ∂P =
      glmmJointLikelihood effectLaw condLik yobs θ := by
  simp_rw [glmmProductMCEstimator_apply, glmmJointLikelihood_apply, glmmIndividualLikelihood_apply]
  have h_aesm : ∀ i, AEStronglyMeasurable
      (glmmIndividualMCEstimator (condLik i θ) (yobs i)) (P.map (X i)) := fun i ↦ by
    rw [(h_law i).map_eq]
    exact (integrable_glmmIndividualMCEstimator (h_int i)).aestronglyMeasurable
  rw [h_indep.integral_fun_prod_comp (fun i ↦ (h_law i).aemeasurable) h_aesm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h_comp := (h_law i).integral_comp (f := glmmIndividualMCEstimator (condLik i θ) (yobs i))
    ((integrable_glmmIndividualMCEstimator (h_int i)).aestronglyMeasurable)
  change ∫ ω, glmmIndividualMCEstimator (condLik i θ) (yobs i) (X i ω) ∂P = _
  rw [show (fun ω ↦ glmmIndividualMCEstimator (condLik i θ) (yobs i) (X i ω)) =
      glmmIndividualMCEstimator (condLik i θ) (yobs i) ∘ X i from rfl, h_comp]
  exact integral_glmmIndividualMCEstimator (hN i) (h_int i)

/-- Integrability of `glmmProductMCEstimator` under `glmmSampleMeasure`. -/
theorem integrable_glmmProductMCEstimator_glmmSampleMeasure {n : ℕ} {Θ A Y : Type*}
    [MeasurableSpace A] {N : Fin n → ℕ} {effectLaw : Fin n → Θ → Measure A}
    {condLik : Fin n → Θ → A → Y → ℝ} {yobs : Fin n → Y} {θ : Θ}
    [∀ i, IsProbabilityMeasure (effectLaw i θ)]
    (h_int : ∀ i, Integrable (fun a ↦ condLik i θ a (yobs i)) (effectLaw i θ)) :
    Integrable (fun x ↦ glmmProductMCEstimator N condLik x yobs θ)
      (glmmSampleMeasure N effectLaw θ) := by
  simp_rw [glmmSampleMeasure_def, glmmProductMCEstimator_apply]
  exact Integrable.fintype_prod_dep fun i ↦ integrable_glmmIndividualMCEstimator (h_int i)

/-- Direct unbiasedness of the product Monte Carlo likelihood estimator under
`glmmSampleMeasure`, proved via Fubini's theorem on finite products. -/
theorem integral_glmmProductMCEstimator_glmmSampleMeasure {n : ℕ} {Θ A Y : Type*}
    [MeasurableSpace A] {N : Fin n → ℕ} {effectLaw : Fin n → Θ → Measure A}
    {condLik : Fin n → Θ → A → Y → ℝ} {yobs : Fin n → Y} {θ : Θ}
    [∀ i, IsProbabilityMeasure (effectLaw i θ)]
    (hN : ∀ i, 0 < N i)
    (h_int : ∀ i, Integrable (fun a ↦ condLik i θ a (yobs i)) (effectLaw i θ)) :
    ∫ x, glmmProductMCEstimator N condLik x yobs θ ∂(glmmSampleMeasure N effectLaw θ) =
      glmmJointLikelihood effectLaw condLik yobs θ := by
  simp_rw [glmmSampleMeasure_def, glmmProductMCEstimator_apply, glmmJointLikelihood_apply,
    glmmIndividualLikelihood_apply]
  rw [integral_fintype_prod_eq_prod
    (fun i x_i ↦ glmmIndividualMCEstimator (condLik i θ) (yobs i) x_i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact integral_glmmIndividualMCEstimator (hN i) (h_int i)

/-- Lebesgue-density form of the random-effect sampling distribution on
`∀ i : Fin n, Fin (N i) → ℝ`. -/
noncomputable def glmmSampleDensity {n : ℕ} {Θ : Type*} (N : Fin n → ℕ)
    (effectPdf : Fin n → Θ → ℝ → ℝ) (θ : Θ) (x : ∀ i : Fin n, Fin (N i) → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin (N i), effectPdf i θ (x i j)

lemma glmmSampleDensity_def {n : ℕ} {Θ : Type*} (N : Fin n → ℕ)
    (effectPdf : Fin n → Θ → ℝ → ℝ) (θ : Θ) :
    glmmSampleDensity N effectPdf θ =
      fun x ↦ ∏ i : Fin n, ∏ j : Fin (N i), effectPdf i θ (x i j) := rfl

@[simp, grind =]
lemma glmmSampleDensity_apply {n : ℕ} {Θ : Type*} (N : Fin n → ℕ)
    (effectPdf : Fin n → Θ → ℝ → ℝ) (θ : Θ) (x : ∀ i : Fin n, Fin (N i) → ℝ) :
    glmmSampleDensity N effectPdf θ x =
      ∏ i : Fin n, ∏ j : Fin (N i), effectPdf i θ (x i j) := rfl

/-- `glmmSampleDensity` is nonnegative whenever all individual densities are nonnegative. -/
theorem glmmSampleDensity_nonneg {n : ℕ} {Θ : Type*} {N : Fin n → ℕ}
    {effectPdf : Fin n → Θ → ℝ → ℝ} {θ : Θ} {x : ∀ i : Fin n, Fin (N i) → ℝ}
    (h_nonneg : ∀ i a, 0 ≤ effectPdf i θ a) :
    0 ≤ glmmSampleDensity N effectPdf θ x := by
  rw [glmmSampleDensity_apply]
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ h_nonneg i (x i j)

/-- `glmmSampleDensity` is strictly positive whenever all individual densities are strictly
positive. -/
theorem glmmSampleDensity_pos {n : ℕ} {Θ : Type*} {N : Fin n → ℕ}
    {effectPdf : Fin n → Θ → ℝ → ℝ} {θ : Θ} {x : ∀ i : Fin n, Fin (N i) → ℝ}
    (h_pos : ∀ i a, 0 < effectPdf i θ a) :
    0 < glmmSampleDensity N effectPdf θ x := by
  rw [glmmSampleDensity_apply]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ h_pos i (x i j)

/-- Measurability of `glmmSampleDensity` in the sample configuration `x`. -/
@[fun_prop]
theorem measurable_glmmSampleDensity {n : ℕ} {Θ : Type*} (N : Fin n → ℕ)
    {effectPdf : Fin n → Θ → ℝ → ℝ} {θ : Θ}
    (h_meas : ∀ i, Measurable (effectPdf i θ)) :
    Measurable (glmmSampleDensity N effectPdf θ) := by
  rw [glmmSampleDensity_def]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    Finset.measurable_prod Finset.univ fun j _ ↦
      (h_meas i).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Integrability of `glmmSampleDensity` against Lebesgue product measure when each individual
random-effect density is integrable. -/
theorem integrable_glmmSampleDensity {n : ℕ} {Θ : Type*} {N : Fin n → ℕ}
    {effectPdf : Fin n → Θ → ℝ → ℝ} {θ : Θ}
    (h_int : ∀ i, Integrable (effectPdf i θ)) :
    Integrable (glmmSampleDensity N effectPdf θ) := by
  rw [glmmSampleDensity_def]
  exact Integrable.fintype_prod_dep fun i ↦ Integrable.fintype_prod fun _ ↦ h_int i

/-- The Lebesgue integral of `glmmSampleDensity` over `∀ i : Fin n, Fin (N i) → ℝ` equals `1`
when each individual random-effect density integrates to `1`. -/
theorem integral_glmmSampleDensity_eq_one {n : ℕ} {Θ : Type*} {N : Fin n → ℕ}
    {effectPdf : Fin n → Θ → ℝ → ℝ} {θ : Θ}
    (h_one : ∀ i, ∫ a, effectPdf i θ a = 1) :
    ∫ x : ∀ i : Fin n, Fin (N i) → ℝ, glmmSampleDensity N effectPdf θ x = 1 := by
  simp_rw [glmmSampleDensity_apply]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : Fin n) (x_i : Fin (N i) → ℝ) ↦ ∏ j : Fin (N i), effectPdf i θ (x_i j))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [integral_fintype_prod_volume_eq_pow, h_one i, one_pow]

private lemma mc_mul_block_density_eq {M : ℕ} (g f : ℝ → ℝ) :
    (fun x : Fin M → ℝ ↦ ((M : ℝ)⁻¹ * ∑ k : Fin M, g (x k)) * ∏ j : Fin M, f (x j)) =
      fun x ↦ (M : ℝ)⁻¹ * ∑ k : Fin M,
        ∏ j : Fin M, (if j = k then g (x j) * f (x j) else f (x j)) := by
  ext x
  rw [mul_assoc, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  classical
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
      (fun j ↦ if j = k then g (x j) * f (x j) else f (x j)),
    ite_eq_left rfl,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k) (fun j ↦ f (x j)),
    ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [ite_eq_right (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2)]

private lemma integrable_mc_mul_block_density {M : ℕ} {g f : ℝ → ℝ}
    (hf : Integrable f) (hgf : Integrable (fun a ↦ g a * f a)) :
    Integrable (fun x : Fin M → ℝ ↦
      ((M : ℝ)⁻¹ * ∑ k : Fin M, g (x k)) * ∏ j : Fin M, f (x j)) := by
  rw [mc_mul_block_density_eq]
  refine Integrable.const_mul (integrable_finsetSum _ fun k _ ↦ ?_) _
  let h : Fin M → ℝ → ℝ := fun j a ↦ if j = k then g a * f a else f a
  refine Integrable.fintype_prod (f := h) fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simpa [h] using hgf
  · simpa [h, hjk] using hf

private lemma integral_mc_mul_block_density {M : ℕ} {g f : ℝ → ℝ}
    (hM : 0 < M) (hf_one : ∫ a, f a = 1) (hgf : Integrable (fun a ↦ g a * f a)) :
    ∫ x : Fin M → ℝ, ((M : ℝ)⁻¹ * ∑ k : Fin M, g (x k)) * ∏ j : Fin M, f (x j) =
      ∫ a, g a * f a := by
  have hf : Integrable f := integrable_of_integral_eq_one hf_one
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h_term : ∀ k : Fin M,
      Integrable (fun x : Fin M → ℝ ↦
        ∏ j : Fin M, (if j = k then g (x j) * f (x j) else f (x j))) := by
    intro k
    let h : Fin M → ℝ → ℝ := fun j a ↦ if j = k then g a * f a else f a
    refine Integrable.fintype_prod (f := h) fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simpa [h] using hgf
    · simpa [h, hjk] using hf
  rw [mc_mul_block_density_eq, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ h_term k]
  have h_prod : ∀ k : Fin M,
      ∫ x : Fin M → ℝ, ∏ j : Fin M, (if j = k then g (x j) * f (x j) else f (x j)) =
        ∫ a, g a * f a := by
    intro k
    rw [integral_fintype_prod_volume_eq_prod
      (fun j a ↦ if j = k then g a * f a else f a)]
    classical
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
      (fun j ↦ ∫ a, if j = k then g a * f a else f a)]
    simp only [↓reduceIte]
    have h_rest : ∏ j ∈ Finset.univ \ {k},
        ∫ a, (if j = k then g a * f a else f a) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2
      simp [hjk, hf_one]
    rw [h_rest, mul_one]
  simp_rw [h_prod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hM_pos.ne', one_mul]

/-- Integrability of `glmmProductMCEstimator * glmmSampleDensity` against Lebesgue product
measure on `∀ i : Fin n, Fin (N i) → ℝ`. -/
theorem integrable_glmmProductMCEstimator_mul_glmmSampleDensity {n : ℕ} {Θ Y : Type*}
    {N : Fin n → ℕ} {effectPdf : Fin n → Θ → ℝ → ℝ}
    {condLik : Fin n → Θ → ℝ → Y → ℝ} {yobs : Fin n → Y} {θ : Θ}
    (h_pdf_int : ∀ i, Integrable (effectPdf i θ))
    (h_lik_int : ∀ i, Integrable (fun a ↦ condLik i θ a (yobs i) * effectPdf i θ a)) :
    Integrable (fun x : ∀ i : Fin n, Fin (N i) → ℝ ↦
      glmmProductMCEstimator N condLik x yobs θ * glmmSampleDensity N effectPdf θ x) := by
  have h_eq : (fun x : ∀ i : Fin n, Fin (N i) → ℝ ↦
      glmmProductMCEstimator N condLik x yobs θ * glmmSampleDensity N effectPdf θ x) =
      fun x ↦ ∏ i : Fin n,
        glmmIndividualMCEstimator (condLik i θ) (yobs i) (x i) *
          ∏ j : Fin (N i), effectPdf i θ (x i j) := by
    ext x
    simp [glmmProductMCEstimator_apply, glmmSampleDensity_apply, Finset.prod_mul_distrib]
  rw [h_eq]
  exact Integrable.fintype_prod_dep fun i ↦
    integrable_mc_mul_block_density (h_pdf_int i) (h_lik_int i)

/-- Product-of-integrals form of unbiasedness against `glmmSampleDensity`. -/
theorem integral_glmmProductMCEstimator_mul_glmmSampleDensity_eq_prod {n : ℕ} {Θ Y : Type*}
    {N : Fin n → ℕ} {effectPdf : Fin n → Θ → ℝ → ℝ}
    {condLik : Fin n → Θ → ℝ → Y → ℝ} {yobs : Fin n → Y} {θ : Θ}
    (hN : ∀ i, 0 < N i)
    (h_pdf_one : ∀ i, ∫ a, effectPdf i θ a = 1)
    (h_lik_int : ∀ i, Integrable (fun a ↦ condLik i θ a (yobs i) * effectPdf i θ a)) :
    ∫ x : ∀ i : Fin n, Fin (N i) → ℝ,
        glmmProductMCEstimator N condLik x yobs θ * glmmSampleDensity N effectPdf θ x =
      ∏ i : Fin n, ∫ a, condLik i θ a (yobs i) * effectPdf i θ a := by
  have h_eq : (fun x : ∀ i : Fin n, Fin (N i) → ℝ ↦
      glmmProductMCEstimator N condLik x yobs θ * glmmSampleDensity N effectPdf θ x) =
      fun x ↦ ∏ i : Fin n,
        glmmIndividualMCEstimator (condLik i θ) (yobs i) (x i) *
          ∏ j : Fin (N i), effectPdf i θ (x i j) := by
    ext x
    simp [glmmProductMCEstimator_apply, glmmSampleDensity_apply, Finset.prod_mul_distrib]
  rw [h_eq, integral_fintype_prod_volume_eq_prod
    (fun (i : Fin n) (x_i : Fin (N i) → ℝ) ↦
      glmmIndividualMCEstimator (condLik i θ) (yobs i) x_i *
        ∏ j : Fin (N i), effectPdf i θ (x_i j))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [glmmIndividualMCEstimator_apply] using
    integral_mc_mul_block_density (hN i) (h_pdf_one i) (h_lik_int i)

/-- Unbiasedness of `glmmProductMCEstimator` with respect to the Lebesgue sample density
`glmmSampleDensity`, equating the extended expectation to `glmmJointLikelihood`. -/
theorem integral_glmmProductMCEstimator_mul_glmmSampleDensity {n : ℕ} {Θ Y : Type*}
    {N : Fin n → ℕ} {effectLaw : Fin n → Θ → Measure ℝ}
    {effectPdf : Fin n → Θ → ℝ → ℝ}
    {condLik : Fin n → Θ → ℝ → Y → ℝ} {yobs : Fin n → Y} {θ : Θ}
    (hN : ∀ i, 0 < N i)
    (h_law : ∀ i, effectLaw i θ = volume.withDensity (fun a ↦ ENNReal.ofReal (effectPdf i θ a)))
    (h_meas : ∀ i, AEMeasurable (effectPdf i θ) volume)
    (h_nonneg : ∀ i, ∀ᵐ a, 0 ≤ effectPdf i θ a)
    (h_pdf_one : ∀ i, ∫ a, effectPdf i θ a = 1)
    (h_lik_int : ∀ i, Integrable (fun a ↦ condLik i θ a (yobs i) * effectPdf i θ a)) :
    ∫ x : ∀ i : Fin n, Fin (N i) → ℝ,
        glmmProductMCEstimator N condLik x yobs θ * glmmSampleDensity N effectPdf θ x =
      glmmJointLikelihood effectLaw condLik yobs θ := by
  rw [integral_glmmProductMCEstimator_mul_glmmSampleDensity_eq_prod hN h_pdf_one h_lik_int,
    glmmJointLikelihood_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (glmmIndividualLikelihood_withDensity (h_law i) (h_meas i) (h_nonneg i)).symm

end GeneralGLMM

section SixCityLogisticGLMM

/-- Centered age covariate for the four longitudinal time points of the Six City study
(`-2, -1, 0, 1` for ages `7, 8, 9, 10` centered at `9`). -/
noncomputable def sixCityCenteredAge (j : Fin 4) : ℝ := (j : ℝ) - 2

lemma sixCityCenteredAge_def : sixCityCenteredAge = fun j : Fin 4 ↦ (j : ℝ) - 2 := rfl

@[simp, grind =]
lemma sixCityCenteredAge_apply (j : Fin 4) : sixCityCenteredAge j = (j : ℝ) - 2 := rfl

/-- Centered age at time point `0` (age `7` centered at `9`). -/
lemma sixCityCenteredAge_zero : sixCityCenteredAge 0 = -2 := by simp

/-- Centered age at time point `1` (age `8` centered at `9`). -/
lemma sixCityCenteredAge_one : sixCityCenteredAge 1 = -1 := by simp; norm_num

/-- Centered age at time point `2` (age `9` centered at `9`). -/
lemma sixCityCenteredAge_two : sixCityCenteredAge 2 = 0 := by simp

/-- Centered age at time point `3` (age `10` centered at `9`). -/
lemma sixCityCenteredAge_three : sixCityCenteredAge 3 = 1 := by simp; norm_num

/-- Linear predictor `β₁ + β₂ * A_ij + β₃ * S_i + α_i` for the random-intercept logistic
regression model. -/
noncomputable def randomInterceptLinearPredictor (β₁ β₂ β₃ A_ij S_i α_i : ℝ) : ℝ :=
  β₁ + β₂ * A_ij + β₃ * S_i + α_i

lemma randomInterceptLinearPredictor_def :
    randomInterceptLinearPredictor =
      fun β₁ β₂ β₃ A_ij S_i α_i ↦ β₁ + β₂ * A_ij + β₃ * S_i + α_i := rfl

@[simp, grind =]
lemma randomInterceptLinearPredictor_apply (β₁ β₂ β₃ A_ij S_i α_i : ℝ) :
    randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i =
      β₁ + β₂ * A_ij + β₃ * S_i + α_i := rfl

/-- Bernoulli success probability `exp(η) / (1 + exp(η))` for the random-intercept logistic
regression model. -/
noncomputable def logisticRandomInterceptProb (β₁ β₂ β₃ A_ij S_i α_i : ℝ) : ℝ :=
  Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i) /
    (1 + Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i))

lemma logisticRandomInterceptProb_def :
    logisticRandomInterceptProb = fun β₁ β₂ β₃ A_ij S_i α_i ↦
      Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i) /
        (1 + Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i)) := rfl

@[simp, grind =]
lemma logisticRandomInterceptProb_apply (β₁ β₂ β₃ A_ij S_i α_i : ℝ) :
    logisticRandomInterceptProb β₁ β₂ β₃ A_ij S_i α_i =
      Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i) /
        (1 + Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i)) := rfl

private lemma exp_div_one_add_exp_eq_sigmoid (x : ℝ) :
    Real.exp x / (1 + Real.exp x) = Real.sigmoid x := by
  rw [Real.sigmoid_def]
  have hx : (1 + Real.exp (-x)) ≠ 0 := by positivity
  have hx' : (1 + Real.exp x) ≠ 0 := by positivity
  field_simp [hx, hx']
  rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]

/-- Identity equating `logisticRandomInterceptProb` with `Real.sigmoid` applied to the linear
predictor. -/
theorem logisticRandomInterceptProb_eq_sigmoid (β₁ β₂ β₃ A_ij S_i α_i : ℝ) :
    logisticRandomInterceptProb β₁ β₂ β₃ A_ij S_i α_i =
      Real.sigmoid (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i) :=
  exp_div_one_add_exp_eq_sigmoid _

/-- `logisticRandomInterceptProb` is strictly positive everywhere. -/
theorem logisticRandomInterceptProb_pos (β₁ β₂ β₃ A_ij S_i α_i : ℝ) :
    0 < logisticRandomInterceptProb β₁ β₂ β₃ A_ij S_i α_i := by
  rw [logisticRandomInterceptProb_eq_sigmoid]
  exact Real.sigmoid_pos _

/-- `logisticRandomInterceptProb` is strictly less than `1` everywhere. -/
theorem logisticRandomInterceptProb_lt_one (β₁ β₂ β₃ A_ij S_i α_i : ℝ) :
    logisticRandomInterceptProb β₁ β₂ β₃ A_ij S_i α_i < 1 := by
  rw [logisticRandomInterceptProb_eq_sigmoid]
  exact Real.sigmoid_lt_one _

/-- `logisticRandomInterceptProb` lies strictly in `(0, 1)` everywhere. -/
theorem logisticRandomInterceptProb_bounds (β₁ β₂ β₃ A_ij S_i α_i : ℝ) :
    0 < logisticRandomInterceptProb β₁ β₂ β₃ A_ij S_i α_i ∧
      logisticRandomInterceptProb β₁ β₂ β₃ A_ij S_i α_i < 1 :=
  ⟨logisticRandomInterceptProb_pos _ _ _ _ _ _, logisticRandomInterceptProb_lt_one _ _ _ _ _ _⟩

private lemma one_sub_logisticRandomInterceptProb (β₁ β₂ β₃ A_ij S_i α_i : ℝ) :
    1 - logisticRandomInterceptProb β₁ β₂ β₃ A_ij S_i α_i =
      1 / (1 + Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i)) := by
  rw [logisticRandomInterceptProb_apply]
  have hden : (1 + Real.exp (randomInterceptLinearPredictor β₁ β₂ β₃ A_ij S_i α_i)) ≠ 0 := by
    positivity
  field_simp [hden]
  ring

/-- Conditional longitudinal binary likelihood `p(y_i | α_i, θ)` for the random-intercept
logistic regression model under unconstrained parameter vector
`θ = (β₁, β₂, β₃, log τ²) ∈ EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def logisticGLMMCondLikelihood {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) (y_i : Fin m → Bool) : ℝ :=
  ∏ j : Fin m,
    Real.exp ((if y_i j then (1 : ℝ) else 0) *
        randomInterceptLinearPredictor (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i) /
      (1 + Real.exp (randomInterceptLinearPredictor (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i))

lemma logisticGLMMCondLikelihood_def {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) :
    logisticGLMMCondLikelihood A_i S_i θ α_i = fun y_i ↦ ∏ j : Fin m,
      Real.exp ((if y_i j then (1 : ℝ) else 0) *
          randomInterceptLinearPredictor (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i) /
        (1 + Real.exp (randomInterceptLinearPredictor (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i)) := rfl

@[simp, grind =]
lemma logisticGLMMCondLikelihood_apply {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) (y_i : Fin m → Bool) :
    logisticGLMMCondLikelihood A_i S_i θ α_i y_i = ∏ j : Fin m,
      Real.exp ((if y_i j then (1 : ℝ) else 0) *
          randomInterceptLinearPredictor (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i) /
        (1 + Real.exp (randomInterceptLinearPredictor (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i)) := rfl

/-- Product-of-Bernoulli-PMF factorization of `logisticGLMMCondLikelihood`. -/
theorem logisticGLMMCondLikelihood_eq_bernoulli_prod {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) (y_i : Fin m → Bool) :
    logisticGLMMCondLikelihood A_i S_i θ α_i y_i =
      ∏ j : Fin m,
        if y_i j then logisticRandomInterceptProb (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
        else 1 - logisticRandomInterceptProb (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i := by
  rw [logisticGLMMCondLikelihood_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hy : y_i j
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Real.exp_zero, one_div]
    rw [one_sub_logisticRandomInterceptProb, one_div]
  · simp [logisticRandomInterceptProb_apply]

/-- `logisticGLMMCondLikelihood` is strictly positive everywhere. -/
theorem logisticGLMMCondLikelihood_pos {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) (y_i : Fin m → Bool) :
    0 < logisticGLMMCondLikelihood A_i S_i θ α_i y_i := by
  rw [logisticGLMMCondLikelihood_apply]
  exact Finset.prod_pos fun j _ ↦ by positivity

/-- `logisticGLMMCondLikelihood` is nonnegative everywhere. -/
theorem logisticGLMMCondLikelihood_nonneg {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) (y_i : Fin m → Bool) :
    0 ≤ logisticGLMMCondLikelihood A_i S_i θ α_i y_i :=
  (logisticGLMMCondLikelihood_pos A_i S_i θ α_i y_i).le

/-- `logisticGLMMCondLikelihood` is at most `1` everywhere. -/
theorem logisticGLMMCondLikelihood_le_one {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) (y_i : Fin m → Bool) :
    logisticGLMMCondLikelihood A_i S_i θ α_i y_i ≤ 1 := by
  rw [logisticGLMMCondLikelihood_eq_bernoulli_prod]
  refine Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · have hp := logisticRandomInterceptProb_bounds (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
    cases hy : y_i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · have hp := logisticRandomInterceptProb_bounds (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
    cases hy : y_i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- `logisticGLMMCondLikelihood` is strictly less than `1` whenever `0 < m`. -/
theorem logisticGLMMCondLikelihood_lt_one {m : ℕ} (hm : 0 < m) (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) (y_i : Fin m → Bool) :
    logisticGLMMCondLikelihood A_i S_i θ α_i y_i < 1 := by
  rw [logisticGLMMCondLikelihood_eq_bernoulli_prod]
  let j0 : Fin m := ⟨0, hm⟩
  let f : Fin m → ℝ := fun j ↦
    if y_i j = true then logisticRandomInterceptProb (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
    else 1 - logisticRandomInterceptProb (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j ↦ by
    have hp := logisticRandomInterceptProb_bounds (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
    dsimp only [f]
    cases hy : y_i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hf_le_one : ∀ j, f j ≤ 1 := fun j ↦ by
    have hp := logisticRandomInterceptProb_bounds (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
    dsimp only [f]
    cases hy : y_i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hf0_lt_one : f j0 < 1 := by
    have hp := logisticRandomInterceptProb_bounds (θ 0) (θ 1) (θ 2) (A_i j0) S_i α_i
    dsimp only [f]
    cases hy : y_i j0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  change (∏ j : Fin m, f j) < 1
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j0) f]
  calc
    f j0 * ∏ j ∈ Finset.univ \ {j0}, f j
        ≤ f j0 * 1 := mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun j _ ↦ hf_nonneg j) fun j _ ↦ hf_le_one j) (hf_nonneg j0)
    _ = f j0 := mul_one _
    _ < 1 := hf0_lt_one

/-- Joint continuity of `logisticGLMMCondLikelihood` in `(θ, α_i)`. -/
theorem continuous_logisticGLMMCondLikelihood_uncurry {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (y_i : Fin m → Bool) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
      logisticGLMMCondLikelihood A_i S_i p.1 p.2 y_i) := by
  simp_rw [logisticGLMMCondLikelihood_apply, randomInterceptLinearPredictor_apply]
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp continuous_fst
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).comp continuous_fst
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1 2 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp continuous_fst
  have hlin : Continuous fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
      p.1 0 + p.1 1 * A_i j + p.1 2 * S_i + p.2 :=
    ((h0.add (h1.mul continuous_const)).add (h2.mul continuous_const)).add continuous_snd
  refine Continuous.div (Real.continuous_exp.comp (continuous_const.mul hlin))
    (continuous_const.add (Real.continuous_exp.comp hlin)) fun p ↦ ?_
  positivity

/-- Joint measurability of `logisticGLMMCondLikelihood` in `(θ, α_i)`. -/
theorem measurable_logisticGLMMCondLikelihood_uncurry {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (y_i : Fin m → Bool) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
      logisticGLMMCondLikelihood A_i S_i p.1 p.2 y_i) :=
  (continuous_logisticGLMMCondLikelihood_uncurry A_i S_i y_i).measurable

/-- Measurability of `logisticGLMMCondLikelihood` as a function of the random effect `α_i`. -/
@[fun_prop]
theorem measurable_logisticGLMMCondLikelihood {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (y_i : Fin m → Bool) :
    Measurable (fun α_i ↦ logisticGLMMCondLikelihood A_i S_i θ α_i y_i) := by
  simp_rw [logisticGLMMCondLikelihood_apply, randomInterceptLinearPredictor_apply]
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have hlin : Measurable fun α_i : ℝ ↦ θ 0 + θ 1 * A_i j + θ 2 * S_i + α_i :=
    measurable_const.add measurable_id
  exact (measurable_const.mul hlin).exp.div (measurable_const.add hlin.exp)

/-- Exact probability normalization of the binary longitudinal likelihood over `Fin m → Bool`. -/
theorem sum_logisticGLMMCondLikelihood_eq_one {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) :
    ∑ y_i : Fin m → Bool, logisticGLMMCondLikelihood A_i S_i θ α_i y_i = 1 := by
  let p : Fin m → Bool → ℝ := fun j b ↦
    if b = true then logisticRandomInterceptProb (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
    else 1 - logisticRandomInterceptProb (θ 0) (θ 1) (θ 2) (A_i j) S_i α_i
  calc
    ∑ y_i : Fin m → Bool, logisticGLMMCondLikelihood A_i S_i θ α_i y_i
        = ∑ y_i : Fin m → Bool, ∏ j : Fin m, p j (y_i j) :=
          Finset.sum_congr rfl fun y_i _ ↦
            logisticGLMMCondLikelihood_eq_bernoulli_prod A_i S_i θ α_i y_i
    _ = ∏ j : Fin m, ∑ b : Bool, p j b := (Fintype.prod_sum p).symm
    _ = 1 := Finset.prod_eq_one fun j _ ↦ by simp [p]

/-- Random-effect Gaussian PDF `N(0, τ²)` at unconstrained parameter `θ` with `θ 3 = log τ²`. -/
noncomputable def logisticGLMMRandomEffectPdf (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) : ℝ :=
  gaussianPDFReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩ α_i

lemma logisticGLMMRandomEffectPdf_def (θ : EuclideanSpace ℝ (Fin 4)) :
    logisticGLMMRandomEffectPdf θ =
      gaussianPDFReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩ := rfl

@[simp, grind =]
lemma logisticGLMMRandomEffectPdf_apply (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) :
    logisticGLMMRandomEffectPdf θ α_i =
      gaussianPDFReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩ α_i := rfl

private lemma nnreal_exp_ne_zero (t : ℝ) : (⟨Real.exp t, (Real.exp_pos t).le⟩ : ℝ≥0) ≠ 0 :=
  NNReal.coe_ne_zero.mp (Real.exp_pos t).ne'

/-- `logisticGLMMRandomEffectPdf` is strictly positive everywhere. -/
theorem logisticGLMMRandomEffectPdf_pos (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) :
    0 < logisticGLMMRandomEffectPdf θ α_i :=
  gaussianPDFReal_pos 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩ α_i (nnreal_exp_ne_zero (θ 3))

/-- `logisticGLMMRandomEffectPdf` is nonnegative everywhere. -/
theorem logisticGLMMRandomEffectPdf_nonneg (θ : EuclideanSpace ℝ (Fin 4)) (α_i : ℝ) :
    0 ≤ logisticGLMMRandomEffectPdf θ α_i :=
  (logisticGLMMRandomEffectPdf_pos θ α_i).le

/-- Joint measurability of `logisticGLMMRandomEffectPdf` in `(θ, α_i)`. -/
@[fun_prop]
theorem measurable_logisticGLMMRandomEffectPdf_uncurry :
    Measurable (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
      logisticGLMMRandomEffectPdf p.1 p.2) := by
  have h_var : Continuous fun θ : EuclideanSpace ℝ (Fin 4) ↦
      (⟨Real.exp (θ 3), (Real.exp_pos _).le⟩ : ℝ≥0) :=
    Continuous.subtype_mk
      (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3)) _
  have h_map : Measurable (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
      ((0 : ℝ), (⟨Real.exp (p.1 3), (Real.exp_pos _).le⟩ : ℝ≥0), p.2)) :=
    measurable_const.prodMk ((h_var.measurable.comp measurable_fst).prodMk measurable_snd)
  exact measurable_uncurry_gaussianPDFReal.comp h_map

/-- Measurability of `logisticGLMMRandomEffectPdf θ`. -/
@[fun_prop]
theorem measurable_logisticGLMMRandomEffectPdf (θ : EuclideanSpace ℝ (Fin 4)) :
    Measurable (logisticGLMMRandomEffectPdf θ) :=
  measurable_gaussianPDFReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩

/-- Integrability of `logisticGLMMRandomEffectPdf θ` with respect to Lebesgue measure. -/
@[fun_prop]
theorem integrable_logisticGLMMRandomEffectPdf (θ : EuclideanSpace ℝ (Fin 4)) :
    Integrable (logisticGLMMRandomEffectPdf θ) :=
  integrable_gaussianPDFReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩

/-- `logisticGLMMRandomEffectPdf θ` integrates to `1`. -/
theorem integral_logisticGLMMRandomEffectPdf_eq_one (θ : EuclideanSpace ℝ (Fin 4)) :
    ∫ α_i, logisticGLMMRandomEffectPdf θ α_i = 1 :=
  integral_gaussianPDFReal_eq_one 0 (nnreal_exp_ne_zero (θ 3))

/-- Random-effect Gaussian measure `N(0, τ²)` at unconstrained parameter `θ` with
`θ 3 = log τ²`. -/
noncomputable def logisticGLMMRandomEffectLaw (θ : EuclideanSpace ℝ (Fin 4)) : Measure ℝ :=
  gaussianReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩

lemma logisticGLMMRandomEffectLaw_def (θ : EuclideanSpace ℝ (Fin 4)) :
    logisticGLMMRandomEffectLaw θ =
      gaussianReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩ := rfl

/-- `logisticGLMMRandomEffectLaw θ` is a probability measure for every `θ`. -/
instance instIsProbabilityMeasureLogisticGLMMRandomEffectLaw (θ : EuclideanSpace ℝ (Fin 4)) :
    IsProbabilityMeasure (logisticGLMMRandomEffectLaw θ) :=
  instIsProbabilityMeasureGaussianReal 0 ⟨Real.exp (θ 3), (Real.exp_pos _).le⟩

/-- Density representation of `logisticGLMMRandomEffectLaw θ` against Lebesgue measure. -/
theorem logisticGLMMRandomEffectLaw_eq_withDensity (θ : EuclideanSpace ℝ (Fin 4)) :
    logisticGLMMRandomEffectLaw θ =
      volume.withDensity (fun α_i ↦ ENNReal.ofReal (logisticGLMMRandomEffectPdf θ α_i)) := by
  exact (gaussianReal_of_var_ne_zero 0 (nnreal_exp_ne_zero (θ 3))).trans rfl

/-- Bijection between the constrained GLMM parameters `(β₁, β₂, β₃, τ²)` with `0 < τ²`
and the unconstrained parameter space `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def logisticGLMMParametersEquiv :
    (ℝ × ℝ × ℝ × {τSq : ℝ // 0 < τSq}) ≃ EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, Real.log p.2.2.2.1]
  invFun θ := (θ 0, θ 1, θ 2, ⟨Real.exp (θ 3), Real.exp_pos (θ 3)⟩)
  left_inv p := by
    rcases p with ⟨β₁, β₂, β₃, ⟨τSq, hτ⟩⟩
    simp [Real.exp_log hτ]
  right_inv θ := by
    ext i
    fin_cases i <;> simp

lemma logisticGLMMParametersEquiv_def :
    logisticGLMMParametersEquiv =
      { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, Real.log p.2.2.2.1]
        invFun := fun θ ↦ (θ 0, θ 1, θ 2, ⟨Real.exp (θ 3), Real.exp_pos (θ 3)⟩)
        left_inv := logisticGLMMParametersEquiv.left_inv
        right_inv := logisticGLMMParametersEquiv.right_inv } := rfl

@[simp]
lemma logisticGLMMParametersEquiv_apply (p : ℝ × ℝ × ℝ × {τSq : ℝ // 0 < τSq}) :
    logisticGLMMParametersEquiv p =
      WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, Real.log p.2.2.2.1] := rfl

@[simp]
lemma logisticGLMMParametersEquiv_symm_apply (θ : EuclideanSpace ℝ (Fin 4)) :
    logisticGLMMParametersEquiv.symm θ =
      (θ 0, θ 1, θ 2, ⟨Real.exp (θ 3), Real.exp_pos (θ 3)⟩) := rfl

private lemma integrable_logisticGLMMCondLikelihood_law {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (y_i : Fin m → Bool) :
    Integrable (fun α_i ↦ logisticGLMMCondLikelihood A_i S_i θ α_i y_i)
      (logisticGLMMRandomEffectLaw θ) := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_logisticGLMMCondLikelihood A_i S_i θ y_i).aestronglyMeasurable ?_
  exact ae_of_all _ fun α_i ↦ by
    rw [Real.norm_of_nonneg (logisticGLMMCondLikelihood_nonneg A_i S_i θ α_i y_i)]
    exact logisticGLMMCondLikelihood_le_one A_i S_i θ α_i y_i

private lemma integrable_logisticGLMMCondLikelihood_mul_pdf {m : ℕ} (A_i : Fin m → ℝ) (S_i : ℝ)
    (θ : EuclideanSpace ℝ (Fin 4)) (y_i : Fin m → Bool) :
    Integrable (fun α_i ↦
      logisticGLMMCondLikelihood A_i S_i θ α_i y_i * logisticGLMMRandomEffectPdf θ α_i) := by
  refine (integrable_logisticGLMMRandomEffectPdf θ).mono'
    ((measurable_logisticGLMMCondLikelihood A_i S_i θ y_i).mul
      (measurable_logisticGLMMRandomEffectPdf θ)).aestronglyMeasurable ?_
  refine ae_of_all _ fun α_i ↦ ?_
  have h1 : 0 ≤ logisticGLMMCondLikelihood A_i S_i θ α_i y_i :=
    logisticGLMMCondLikelihood_nonneg _ _ _ _ _
  have h2 : 0 ≤ logisticGLMMRandomEffectPdf θ α_i := logisticGLMMRandomEffectPdf_nonneg θ α_i
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
  calc
    logisticGLMMCondLikelihood A_i S_i θ α_i y_i * logisticGLMMRandomEffectPdf θ α_i
        ≤ 1 * logisticGLMMRandomEffectPdf θ α_i := by
          gcongr
          exact logisticGLMMCondLikelihood_le_one _ _ _ _ _
    _ = logisticGLMMRandomEffectPdf θ α_i := one_mul _

/-- Strict positivity of the logistic random-intercept GLMM joint marginal likelihood without
additional integrability hypotheses. -/
theorem logisticGLMMJointLikelihood_pos {n m : ℕ}
    (A : Fin n → Fin m → ℝ) (S : Fin n → ℝ) (yobs : Fin n → Fin m → Bool)
    (θ : EuclideanSpace ℝ (Fin 4)) :
    0 < glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
      (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) yobs θ := by
  rw [glmmJointLikelihood_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [glmmIndividualLikelihood_apply, integral_pos_iff_support_of_nonneg
    (fun α_i ↦ logisticGLMMCondLikelihood_nonneg (A i) (S i) θ α_i (yobs i))
    (integrable_logisticGLMMCondLikelihood_law (A i) (S i) θ (yobs i))]
  have h_supp : Function.support
      (fun α_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i (yobs i)) = Set.univ := by
    ext α_i
    simp only [Function.mem_support, ne_eq,
      (logisticGLMMCondLikelihood_pos (A i) (S i) θ α_i (yobs i)).ne', not_false_eq_true,
      Set.mem_univ]
  rw [h_supp]
  simp

/-- Unconditional integrability, strict positivity, `[0, 1]` bounds, and exact unbiasedness of the
Monte Carlo product likelihood estimator for the logistic random-intercept GLMM under both
`glmmSampleMeasure` and `glmmSampleDensity`. -/
theorem logisticGLMM_mcEstimator_unbiased_and_pos {n m : ℕ}
    (A : Fin n → Fin m → ℝ) (S : Fin n → ℝ) (yobs : Fin n → Fin m → Bool)
    (N : Fin n → ℕ) (hN : ∀ i, 0 < N i) (θ : EuclideanSpace ℝ (Fin 4)) :
    0 < glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
        (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) yobs θ ∧
      (∀ x, 0 < glmmProductMCEstimator N
          (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) x yobs θ ∧
        glmmProductMCEstimator N
          (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) x yobs θ ≤ 1) ∧
      Integrable (fun x ↦ glmmProductMCEstimator N
        (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) x yobs θ)
        (glmmSampleMeasure N (fun _ ↦ logisticGLMMRandomEffectLaw) θ) ∧
      Integrable (fun x ↦ glmmProductMCEstimator N
        (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) x yobs θ *
        glmmSampleDensity N (fun _ ↦ logisticGLMMRandomEffectPdf) θ x) ∧
      (∫ x, glmmProductMCEstimator N
          (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) x yobs θ
          ∂(glmmSampleMeasure N (fun _ ↦ logisticGLMMRandomEffectLaw) θ) =
        glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
          (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) yobs θ) ∧
      (∫ x : ∀ i : Fin n, Fin (N i) → ℝ,
          glmmProductMCEstimator N
            (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) x yobs θ *
            glmmSampleDensity N (fun _ ↦ logisticGLMMRandomEffectPdf) θ x =
        glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
          (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) yobs θ) := by
  refine ⟨logisticGLMMJointLikelihood_pos A S yobs θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨glmmProductMCEstimator_pos hN fun i j ↦
        logisticGLMMCondLikelihood_pos (A i) (S i) θ (x i j) (yobs i),
      glmmProductMCEstimator_le_one
        (fun i j ↦ logisticGLMMCondLikelihood_nonneg (A i) (S i) θ (x i j) (yobs i))
        (fun i j ↦ logisticGLMMCondLikelihood_le_one (A i) (S i) θ (x i j) (yobs i))⟩
  · exact integrable_glmmProductMCEstimator_glmmSampleMeasure
      fun i ↦ integrable_logisticGLMMCondLikelihood_law (A i) (S i) θ (yobs i)
  · exact integrable_glmmProductMCEstimator_mul_glmmSampleDensity
      (fun _ ↦ integrable_logisticGLMMRandomEffectPdf θ)
      (fun i ↦ integrable_logisticGLMMCondLikelihood_mul_pdf (A i) (S i) θ (yobs i))
  · exact integral_glmmProductMCEstimator_glmmSampleMeasure hN
      fun i ↦ integrable_logisticGLMMCondLikelihood_law (A i) (S i) θ (yobs i)
  · exact integral_glmmProductMCEstimator_mul_glmmSampleDensity hN
      (fun _ ↦ logisticGLMMRandomEffectLaw_eq_withDensity θ)
      (fun _ ↦ (measurable_logisticGLMMRandomEffectPdf θ).aemeasurable)
      (fun _ ↦ ae_of_all _ (logisticGLMMRandomEffectPdf_nonneg θ))
      (fun _ ↦ integral_logisticGLMMRandomEffectPdf_eq_one θ)
      (fun i ↦ integrable_logisticGLMMCondLikelihood_mul_pdf (A i) (S i) θ (yobs i))

/-- Joint measurability of the logistic GLMM product Monte Carlo estimator in `(θ, x)`. -/
theorem measurable_logisticGLMMProductMCEstimator_uncurry {n m : ℕ}
    (A : Fin n → Fin m → ℝ) (S : Fin n → ℝ) (yobs : Fin n → Fin m → Bool) (N : Fin n → ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦
      glmmProductMCEstimator N
        (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood (A i) (S i) θ α_i y_i) p.2 yobs p.1) := by
  have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦ p.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).measurable.comp measurable_fst
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦ p.1 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).measurable.comp measurable_fst
  have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦ p.1 2 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).measurable.comp measurable_fst
  simp_rw [glmmProductMCEstimator_apply, glmmIndividualMCEstimator_apply,
    logisticGLMMCondLikelihood_apply, randomInterceptLinearPredictor_apply]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  have h_re : Measurable fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦
      p.2 i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have h_lin : Measurable fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦
      p.1 0 + p.1 1 * A i k + p.1 2 * S i + p.2 i j :=
    ((h0.add (h1.mul measurable_const)).add (h2.mul measurable_const)).add h_re
  exact (measurable_const.mul h_lin).exp.div (measurable_const.add h_lin.exp)

/-- Joint measurability of `glmmSampleDensity` for `logisticGLMMRandomEffectPdf` in `(θ, x)`. -/
theorem measurable_logisticGLMMSampleDensity_uncurry {n : ℕ} (N : Fin n → ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦
      glmmSampleDensity N (fun _ ↦ logisticGLMMRandomEffectPdf) p.1 p.2) := by
  simp_rw [glmmSampleDensity_apply]
  refine Finset.measurable_prod Finset.univ fun i _ ↦
    Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have h_coord : Measurable (fun p : EuclideanSpace ℝ (Fin 4) × (∀ i : Fin n, Fin (N i) → ℝ) ↦
      (p.1, p.2 i j)) :=
    measurable_fst.prodMk
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))
  exact measurable_logisticGLMMRandomEffectPdf_uncurry.comp h_coord

/-- Unconditional `N_i⁻¹` variance identity and Popoviciu upper bound `(4 * N_i)⁻¹` for the
individual Monte Carlo estimator of the logistic random-intercept GLMM. -/
theorem variance_logisticGLMMIndividualMCEstimator_le {m N_i : ℕ} (hN : 0 < N_i)
    (A_i : Fin m → ℝ) (S_i : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) (y_i : Fin m → Bool) :
    Var[glmmIndividualMCEstimator (logisticGLMMCondLikelihood A_i S_i θ) y_i;
        Measure.pi fun _ : Fin N_i ↦ logisticGLMMRandomEffectLaw θ] =
      (N_i : ℝ)⁻¹ *
        Var[fun α_i ↦ logisticGLMMCondLikelihood A_i S_i θ α_i y_i;
          logisticGLMMRandomEffectLaw θ] ∧
    Var[glmmIndividualMCEstimator (logisticGLMMCondLikelihood A_i S_i θ) y_i;
        Measure.pi fun _ : Fin N_i ↦ logisticGLMMRandomEffectLaw θ] ≤
      (4 * (N_i : ℝ))⁻¹ := by
  have h_memLp : MemLp (fun α_i ↦ logisticGLMMCondLikelihood A_i S_i θ α_i y_i) 2
      (logisticGLMMRandomEffectLaw θ) :=
    memLp_of_bounded (ae_of_all _ fun α_i ↦
        ⟨logisticGLMMCondLikelihood_nonneg A_i S_i θ α_i y_i,
          logisticGLMMCondLikelihood_le_one A_i S_i θ α_i y_i⟩)
      (measurable_logisticGLMMCondLikelihood A_i S_i θ y_i).aestronglyMeasurable 2
  have h_var := variance_glmmIndividualMCEstimator hN h_memLp
  refine ⟨h_var, ?_⟩
  rw [h_var]
  have h_pop : Var[fun α_i ↦ logisticGLMMCondLikelihood A_i S_i θ α_i y_i;
      logisticGLMMRandomEffectLaw θ] ≤ 1 / 4 := by
    have h_bd := variance_le_sq_of_bounded
      (ae_of_all (logisticGLMMRandomEffectLaw θ) fun α_i ↦
        ⟨logisticGLMMCondLikelihood_nonneg A_i S_i θ α_i y_i,
          logisticGLMMCondLikelihood_le_one A_i S_i θ α_i y_i⟩)
      (measurable_logisticGLMMCondLikelihood A_i S_i θ y_i).aemeasurable
    exact h_bd.trans_eq (by norm_num)
  have hN_nonneg : (0 : ℝ) ≤ (N_i : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N_i)
  calc
    (N_i : ℝ)⁻¹ * Var[fun α_i ↦ logisticGLMMCondLikelihood A_i S_i θ α_i y_i;
          logisticGLMMRandomEffectLaw θ]
        ≤ (N_i : ℝ)⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_left h_pop hN_nonneg
    _ = (4 * (N_i : ℝ))⁻¹ := by ring

/-- Specialization of `logisticGLMM_mcEstimator_unbiased_and_pos` to the Six City data geometry
(`n = 537` children, `m = 4` time points, centered age `sixCityCenteredAge`, `N_i = 500` random
effect draws per child). -/
theorem sixCityGLMM_mcEstimator_unbiased_and_pos
    (S : Fin 537 → ℝ) (yobs : Fin 537 → Fin 4 → Bool) (θ : EuclideanSpace ℝ (Fin 4)) :
    0 < glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
        (fun i θ α_i y_i ↦
          logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) yobs θ ∧
      (∀ x, 0 < glmmProductMCEstimator (fun _ ↦ 500)
          (fun i θ α_i y_i ↦
            logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x yobs θ ∧
        glmmProductMCEstimator (fun _ ↦ 500)
          (fun i θ α_i y_i ↦
            logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x yobs θ ≤ 1) ∧
      Integrable (fun x ↦ glmmProductMCEstimator (fun _ ↦ 500)
        (fun i θ α_i y_i ↦
          logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x yobs θ)
        (glmmSampleMeasure (fun _ ↦ 500) (fun _ ↦ logisticGLMMRandomEffectLaw) θ) ∧
      Integrable (fun x ↦ glmmProductMCEstimator (fun _ ↦ 500)
        (fun i θ α_i y_i ↦
          logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x yobs θ *
        glmmSampleDensity (fun _ ↦ 500) (fun _ ↦ logisticGLMMRandomEffectPdf) θ x) ∧
      (∫ x, glmmProductMCEstimator (fun _ ↦ 500)
          (fun i θ α_i y_i ↦
            logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x yobs θ
          ∂(glmmSampleMeasure (fun _ ↦ 500) (fun _ ↦ logisticGLMMRandomEffectLaw) θ) =
        glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
          (fun i θ α_i y_i ↦
            logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) yobs θ) ∧
      (∫ x : ∀ _ : Fin 537, Fin 500 → ℝ,
          glmmProductMCEstimator (fun _ ↦ 500)
            (fun i θ α_i y_i ↦
              logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x yobs θ *
            glmmSampleDensity (fun _ ↦ 500) (fun _ ↦ logisticGLMMRandomEffectPdf) θ x =
        glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
          (fun i θ α_i y_i ↦
            logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) yobs θ) :=
  logisticGLMM_mcEstimator_unbiased_and_pos (fun _ ↦ sixCityCenteredAge) S yobs
    (fun _ ↦ 500) (fun _ ↦ by norm_num) θ

/-- Independent prior density on the unconstrained parameter vector `θ = (β₁, β₂, β₃, log τ²)`,
combining `β_k ~ N(0, 50)` for `k = 0, 1, 2` and the density on `θ_3 = log τ²` induced by
`τ = exp(θ_3 / 2) ~ Gamma(1, 1/10)`. -/
noncomputable def logisticGLMMPriorDensity (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  gaussianPDFReal 0 50 (θ 0) * gaussianPDFReal 0 50 (θ 1) * gaussianPDFReal 0 50 (θ 2) *
    ((1 / 20 : ℝ) * Real.exp (θ 3 / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (θ 3 / 2)))

lemma logisticGLMMPriorDensity_def :
    logisticGLMMPriorDensity = fun θ : EuclideanSpace ℝ (Fin 4) ↦
      gaussianPDFReal 0 50 (θ 0) * gaussianPDFReal 0 50 (θ 1) * gaussianPDFReal 0 50 (θ 2) *
        ((1 / 20 : ℝ) * Real.exp (θ 3 / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (θ 3 / 2))) :=
  rfl

@[simp, grind =]
lemma logisticGLMMPriorDensity_apply (θ : EuclideanSpace ℝ (Fin 4)) :
    logisticGLMMPriorDensity θ =
      gaussianPDFReal 0 50 (θ 0) * gaussianPDFReal 0 50 (θ 1) * gaussianPDFReal 0 50 (θ 2) *
        ((1 / 20 : ℝ) * Real.exp (θ 3 / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (θ 3 / 2))) :=
  rfl

/-- `logisticGLMMPriorDensity` is strictly positive everywhere on `EuclideanSpace ℝ (Fin 4)`. -/
theorem logisticGLMMPriorDensity_pos (θ : EuclideanSpace ℝ (Fin 4)) :
    0 < logisticGLMMPriorDensity θ := by
  rw [logisticGLMMPriorDensity_apply]
  have h50 : (50 : ℝ≥0) ≠ 0 := by norm_num
  refine mul_pos (mul_pos (mul_pos (gaussianPDFReal_pos 0 50 (θ 0) h50)
    (gaussianPDFReal_pos 0 50 (θ 1) h50)) (gaussianPDFReal_pos 0 50 (θ 2) h50)) ?_
  positivity

/-- `logisticGLMMPriorDensity` is nonnegative everywhere on `EuclideanSpace ℝ (Fin 4)`. -/
theorem logisticGLMMPriorDensity_nonneg (θ : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ logisticGLMMPriorDensity θ :=
  (logisticGLMMPriorDensity_pos θ).le

/-- Measurability of `logisticGLMMPriorDensity` on `EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop]
theorem measurable_logisticGLMMPriorDensity : Measurable logisticGLMMPriorDensity := by
  rw [logisticGLMMPriorDensity_def]
  have hcoord : ∀ k : Fin 4, Measurable fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ k :=
    fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).measurable
  refine (((measurable_gaussianPDFReal 0 50).comp (hcoord 0)).mul
    ((measurable_gaussianPDFReal 0 50).comp (hcoord 1))).mul
    ((measurable_gaussianPDFReal 0 50).comp (hcoord 2)) |>.mul ?_
  refine ((measurable_const.mul (((hcoord 3).div_const 2).exp)).mul
    ((measurable_const.mul (((hcoord 3).div_const 2).exp)).exp))

private noncomputable def varPriorFactor (u : ℝ) : ℝ :=
  (1 / 20 : ℝ) * Real.exp (u / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (u / 2))

private lemma varPriorFactor_eq (u : ℝ) :
    varPriorFactor u = (1 / 2 : ℝ) *
      ((fun z ↦ Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z)))
        ((1 / 2 : ℝ) * u)) := by
  simp only [varPriorFactor]
  ring_nf

private lemma integrable_varPriorFactor : Integrable varPriorFactor := by
  have hg : IntegrableOn (fun y : ℝ ↦ (1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * y)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(1 / 10)) (by norm_num) 0).const_mul (1 / 10)
  have hu : Integrable
      (fun z : ℝ ↦ Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z))) :=
    (integrable_comp_exp (fun y : ℝ ↦ (1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * y))).2 hg
  have hhalf : Integrable
      (fun u : ℝ ↦
        (fun z ↦ Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z)))
          ((1 / 2 : ℝ) * u)) :=
    (integrable_comp_mul_left_iff
      (fun z ↦ Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z)))
      (by norm_num : (1 / 2 : ℝ) ≠ 0)).2 hu
  have hscaled := hhalf.const_mul (1 / 2 : ℝ)
  have heq : (fun u : ℝ ↦ (1 / 2 : ℝ) *
      ((fun z ↦ Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z)))
        ((1 / 2 : ℝ) * u))) = varPriorFactor := by
    ext u
    exact (varPriorFactor_eq u).symm
  rwa [heq] at hscaled

private lemma integral_varPriorFactor_eq_one : ∫ u : ℝ, varPriorFactor u = 1 := by
  have hcomp :
      ∫ u : ℝ,
          (fun z ↦ Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z)))
            ((1 / 2 : ℝ) * u) =
        2 := by
    rw [Measure.integral_comp_mul_left
      (fun z ↦ Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z))) (1 / 2 : ℝ)]
    have h_abs : |((1 / 2 : ℝ)⁻¹)| = (2 : ℝ) := by norm_num
    rw [smul_eq_mul, h_abs]
    have hexp :
        ∫ z : ℝ, Real.exp z * ((1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * Real.exp z)) =
          ∫ y : ℝ in Ioi 0, (1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * y) := by
      simpa only [smul_eq_mul] using
        integral_comp_exp (fun y : ℝ ↦ (1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * y))
    rw [hexp, integral_const_mul, integral_exp_mul_Ioi (a := -(1 / 10)) (by norm_num) 0]
    norm_num
  simp_rw [varPriorFactor_eq]
  rw [integral_const_mul, hcomp]
  norm_num

private noncomputable def priorFactorFn : Fin 4 → ℝ → ℝ
  | 0 => gaussianPDFReal 0 50
  | 1 => gaussianPDFReal 0 50
  | 2 => gaussianPDFReal 0 50
  | 3 => varPriorFactor

private lemma logisticGLMMPriorDensity_eq_prod (θ : EuclideanSpace ℝ (Fin 4)) :
    logisticGLMMPriorDensity θ = ∏ i : Fin 4, priorFactorFn i (θ i) := by
  rw [logisticGLMMPriorDensity_apply, Fin.prod_univ_four]
  simp only [priorFactorFn, varPriorFactor]

private lemma integrable_priorFactorFn (i : Fin 4) : Integrable (priorFactorFn i) := by
  fin_cases i
  · exact integrable_gaussianPDFReal 0 50
  · exact integrable_gaussianPDFReal 0 50
  · exact integrable_gaussianPDFReal 0 50
  · exact integrable_varPriorFactor

private lemma integral_priorFactorFn_eq_one (i : Fin 4) : ∫ t, priorFactorFn i t = 1 := by
  fin_cases i
  · exact integral_gaussianPDFReal_eq_one 0 (by norm_num)
  · exact integral_gaussianPDFReal_eq_one 0 (by norm_num)
  · exact integral_gaussianPDFReal_eq_one 0 (by norm_num)
  · exact integral_varPriorFactor_eq_one

/-- Integrability of `logisticGLMMPriorDensity` with respect to Lebesgue measure on
`EuclideanSpace ℝ (Fin 4)`. -/
@[fun_prop]
theorem integrable_logisticGLMMPriorDensity : Integrable logisticGLMMPriorDensity volume := by
  have h_prod : Integrable (fun x : Fin 4 → ℝ ↦ ∏ i : Fin 4, priorFactorFn i (x i)) volume :=
    Integrable.fintype_prod integrable_priorFactorFn
  have h_mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h_comp := h_mp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding
    (g := fun x : Fin 4 → ℝ ↦ ∏ i : Fin 4, priorFactorFn i (x i)) |>.2 h_prod
  refine h_comp.congr (ae_of_all _ fun θ ↦ ?_)
  simpa [Function.comp_def] using (logisticGLMMPriorDensity_eq_prod θ).symm

/-- Exact normalization of the independent prior density on `EuclideanSpace ℝ (Fin 4)`:
`∫ θ, logisticGLMMPriorDensity θ = 1`. -/
theorem integral_logisticGLMMPriorDensity_eq_one :
    ∫ θ : EuclideanSpace ℝ (Fin 4), logisticGLMMPriorDensity θ = 1 := by
  have h_mp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm
  have h_eq : (fun x : Fin 4 → ℝ ↦
      logisticGLMMPriorDensity ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) x)) =
      fun x : Fin 4 → ℝ ↦ ∏ i : Fin 4, priorFactorFn i (x i) := by
    ext x
    rw [logisticGLMMPriorDensity_eq_prod]
    rfl
  rw [← h_mp.integral_comp' (g := logisticGLMMPriorDensity)]
  simp_rw [MeasurableEquiv.symm_symm]
  rw [h_eq, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_eq_one fun i _ ↦ integral_priorFactorFn_eq_one i

/-- The pushforward of `τ ~ Gamma(1, 1/10)` under the log-variance transformation
`τ ↦ log (τ ^ 2)` has Lebesgue density `(1 / 20) * exp (u / 2) * exp (-(1 / 10) * exp (u / 2))`,
justifying the fourth factor of `logisticGLMMPriorDensity`. -/
theorem map_log_sq_gammaMeasure_eq_withDensity :
    (gammaMeasure 1 (1 / 10)).map (fun τ : ℝ ↦ Real.log (τ ^ 2)) =
      volume.withDensity (fun u : ℝ ↦
        ENNReal.ofReal
          ((1 / 20 : ℝ) * Real.exp (u / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (u / 2)))) := by
  ext s hs
  have h_log_meas : Measurable (fun τ : ℝ ↦ Real.log (τ ^ 2)) :=
    (measurable_id.pow_const 2).log
  let t : Set ℝ := (fun τ : ℝ ↦ Real.log (τ ^ 2)) ⁻¹' s
  have ht : MeasurableSet t := h_log_meas hs
  let g0 : ℝ → ℝ := fun τ ↦ (1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * τ)
  have hg0_int : IntegrableOn (t.indicator g0) (Ioi (0 : ℝ)) :=
    ((integrableOn_exp_mul_Ioi (a := -(1 / 10)) (by norm_num) 0).const_mul (1 / 10)).indicator ht
  have h_var_nonneg : ∀ u : ℝ, 0 ≤ varPriorFactor u := fun u ↦ by
    dsimp [varPriorFactor]
    positivity
  have h_lhs :
      ∫⁻ τ in t, gammaPDF 1 (1 / 10) τ = ENNReal.ofReal (∫ τ in Ioi (0 : ℝ), t.indicator g0 τ) := by
    rw [← lintegral_indicator ht (gammaPDF 1 (1 / 10)),
      ← lintegral_add_compl (t.indicator (gammaPDF 1 (1 / 10)))
        (measurableSet_Ioi (a := (0 : ℝ)))]
    have h_compl : ∫⁻ τ in (Ioi (0 : ℝ))ᶜ, t.indicator (gammaPDF 1 (1 / 10)) τ = 0 := by
      rw [compl_Ioi]
      have h_io : Iio (0 : ℝ) =ᵐ[volume] Iic (0 : ℝ) := Iio_ae_eq_Iic
      rw [← Measure.restrict_congr_set h_io]
      refine (lintegral_eq_zero_iff' ?_).2 ?_
      · exact ((measurable_gammaPDFReal 1 (1 / 10)).ennreal_ofReal.indicator ht).aemeasurable
      · refine (ae_restrict_mem measurableSet_Iio).mono fun τ (hτ : τ < 0) ↦ ?_
        by_cases hmem : τ ∈ t
        · simp [Set.indicator_of_mem hmem, gammaPDF_of_neg hτ]
        · simp [Set.indicator_of_notMem hmem]
    rw [h_compl, add_zero]
    have h_congr :
        ∫⁻ τ in Ioi (0 : ℝ), t.indicator (gammaPDF 1 (1 / 10)) τ =
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (t.indicator g0 τ) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
      by_cases hmem : τ ∈ t
      · simp only [Set.indicator_of_mem hmem, gammaPDF_of_nonneg hτ.le, Real.Gamma_one, g0]
        norm_num
      · simp [Set.indicator_of_notMem hmem]
    rw [h_congr, ← ofReal_integral_eq_lintegral_ofReal hg0_int]
    exact ae_of_all _ fun τ ↦ Set.indicator_nonneg (fun _ _ ↦ by dsimp [g0]; positivity) τ
  have h_rhs :
      ∫⁻ u in s, ENNReal.ofReal
          ((1 / 20 : ℝ) * Real.exp (u / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (u / 2))) =
        ENNReal.ofReal (∫ u, s.indicator varPriorFactor u) := by
    rw [← lintegral_indicator hs]
    have h_ind :
        s.indicator (fun u : ℝ ↦
            ENNReal.ofReal
              ((1 / 20 : ℝ) * Real.exp (u / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (u / 2)))) =
          fun u ↦ ENNReal.ofReal (s.indicator varPriorFactor u) := by
      ext u
      by_cases hmem : u ∈ s
      · simp [Set.indicator_of_mem hmem, varPriorFactor]
      · simp [Set.indicator_of_notMem hmem]
    rw [h_ind, ← ofReal_integral_eq_lintegral_ofReal (integrable_varPriorFactor.indicator hs)]
    exact ae_of_all _ fun u ↦ Set.indicator_nonneg (fun x _ ↦ h_var_nonneg x) u
  have h_int_eq : ∫ τ in Ioi (0 : ℝ), t.indicator g0 τ = ∫ u, s.indicator varPriorFactor u := by
    classical
    let k : ℝ → ℝ := fun z ↦ Real.exp z * (if 2 * z ∈ s then g0 (Real.exp z) else 0)
    have hk_eq : (fun u : ℝ ↦ s.indicator varPriorFactor u) =
        fun u ↦ (1 / 2 : ℝ) * k ((1 / 2 : ℝ) * u) := by
      ext u
      dsimp only [k, g0, varPriorFactor]
      have h2 : 2 * ((1 / 2 : ℝ) * u) = u := by ring
      rw [h2]
      by_cases hmem : u ∈ s
      · simp only [Set.indicator_of_mem hmem, ite_eq_left hmem, varPriorFactor]
        ring_nf
      · simp [hmem]
    rw [hk_eq, integral_const_mul, Measure.integral_comp_mul_left k (1 / 2 : ℝ)]
    have h_abs : |((1 / 2 : ℝ)⁻¹)| = (2 : ℝ) := by norm_num
    rw [smul_eq_mul, h_abs, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
    have hk_exp : ∫ z : ℝ, k z =
        ∫ y in Ioi (0 : ℝ), (if 2 * Real.log y ∈ s then g0 y else 0) := by
      simpa only [k, smul_eq_mul, Real.log_exp] using
        integral_comp_exp (fun y : ℝ ↦ if 2 * Real.log y ∈ s then g0 y else 0)
    rw [hk_exp]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have h_log_sq : Real.log (y ^ 2) = 2 * Real.log y := by
      rw [Real.log_pow]
      norm_num
    by_cases hmem : y ∈ t
    · have h2y : 2 * Real.log y ∈ s := by simpa [t, h_log_sq] using hmem
      simp [Set.indicator_of_mem hmem, h2y]
    · have h2y : 2 * Real.log y ∉ s := by simpa [t, h_log_sq] using hmem
      simp [Set.indicator_of_notMem hmem, h2y]
  rw [Measure.map_apply h_log_meas hs, gammaMeasure, withDensity_apply _ (h_log_meas hs),
    withDensity_apply _ hs]
  change (∫⁻ τ in t, gammaPDF 1 (1 / 10) τ) =
    ∫⁻ u in s, ENNReal.ofReal
      ((1 / 20 : ℝ) * Real.exp (u / 2) * Real.exp (-(1 / 10 : ℝ) * Real.exp (u / 2)))
  rw [h_lhs, h_rhs, h_int_eq]

end SixCityLogisticGLMM

end Papers.arxiv_2112_00420

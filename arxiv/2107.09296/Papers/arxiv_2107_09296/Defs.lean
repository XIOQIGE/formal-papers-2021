module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Generalized maximum likelihood estimation of the mean of parameters of mixtures, with
   applications to sampling", arXiv:2107.09296, https://arxiv.org/abs/2107.09296. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.MixtureLikelihood
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Core Definitions and Sampling Models (`arXiv:2107.09296`, Sections 1–2 & 3.1.1)

This module formalizes the core statistical functionals, sampling models, and reparametrization
identities from Eitan Greenshtein and Ya'acov Ritov, *Generalized maximum likelihood estimation
of the mean of parameters of mixtures, with applications to sampling* (`arXiv:2107.09296`).

All mixture densities, posterior expectations, identifiability, and GMLEs are built directly on
the canonical upstream `PaperLib.Statistics.Bayesian.MixtureLikelihood` API
(`ProbabilityTheory.mixingDensity`, `ProbabilityTheory.mixturePosteriorMean`,
`ProbabilityTheory.IsMixtureIdentifiable`, `ProbabilityTheory.IsGMLE`) and `Mathlib` probability
measures (`MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.poissonMeasure`,
`ProbabilityTheory.binomial`).

## Main Definitions and Results

* `etaFunctional`: the target mixing-distribution functional $\eta^*(G) = E_G[\eta(\theta)]$.
* `modelOneKernel`: Model (i) stratified sampling with non-response density
  $P(X = x, K = k \mid \pi, p) = \mathrm{Bin}(\kappa, \pi)\{k\} \cdot \mathrm{Bin}(k, p)\{x\}$.
* `modelTwoKernel`: Model (ii) post-stratification density
  $P(X = x, K = k \mid \lambda, p) = \mathrm{Po}(\lambda)\{k\} \cdot \mathrm{Bin}(k, p)\{x\}$.
* `reparamXi` and `bivPoissonKernel`: bivariate independent Poisson reparametrization
  $\xi_1 = p\lambda$, $\xi_2 = (1 - p)\lambda$, $W_1 = X$, $W_2 = K - X$.
* `modelTwoKernel_eq_bivPoissonKernel`: exact Poisson thinning identity between Model (ii) and
  bivariate independent Poisson densities.
* `naiveEstimator` and `extremeCollapsingEstimator`: Section 2.1 benchmark estimators.
* `truncatedReweight_eq_etaFunctional`: Section 2.1 truncated-case inverse-probability
  reweighting identity.
-/

public section

namespace Papers.arxiv_2107_09296

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval BigOperators

private lemma measureReal_le_one_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := s))

/-! ### Target Mixing-Distribution Functional $\eta^*(G) = E_G[\eta(\theta)]$ -/

/-- The target functional $\eta^*(G) = \eta_G = E_G[\eta(\theta)] = \int \eta(\theta)\, dG(\theta)$
from Section 1 (`GMLE-EJS.july26.tex`). -/
noncomputable def etaFunctional {Θ : Type*} [MeasurableSpace Θ] (η : Θ → ℝ)
    (G : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, η θ ∂(G : Measure Θ)

lemma etaFunctional_def {Θ : Type*} [MeasurableSpace Θ] (η : Θ → ℝ) :
    etaFunctional η = fun G : ProbabilityMeasure Θ ↦ ∫ θ, η θ ∂(G : Measure Θ) := by
  rfl

@[simp]
lemma etaFunctional_apply {Θ : Type*} [MeasurableSpace Θ] (η : Θ → ℝ)
    (G : ProbabilityMeasure Θ) :
    etaFunctional η G = ∫ θ, η θ ∂(G : Measure Θ) := by
  rfl

/-- Evaluation of `etaFunctional` at a Dirac mixing distribution. -/
theorem etaFunctional_dirac {Θ : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (η : Θ → ℝ) (θ₀ : Θ) :
    etaFunctional η (diracProba θ₀) = η θ₀ := by
  rw [etaFunctional_apply]
  simp [diracProba]

/-- Affinity of $\eta^*(G) = E_G[\eta(\theta)]$ under convex combinations of mixing distributions
(used in Section 5, `GMLE-EJS.july26.tex`). -/
theorem etaFunctional_convexComb {Θ : Type*} [MeasurableSpace Θ] {η : Θ → ℝ}
    {G₁ G₂ : ProbabilityMeasure Θ} {a b : ℝ≥0∞} (hab : a + b = 1)
    (h₁ : Integrable η (G₁ : Measure Θ)) (h₂ : Integrable η (G₂ : Measure Θ)) :
    etaFunctional η (G₁.convexComb hab G₂) =
      a.toReal * etaFunctional η G₁ + b.toReal * etaFunctional η G₂ := by
  have ha_ne : a ≠ ∞ := by
    intro ha
    have : (∞ : ℝ≥0∞) + b = 1 := ha ▸ hab
    simp at this
  have hb_ne : b ≠ ∞ := by
    intro hb
    have : a + (∞ : ℝ≥0∞) = 1 := hb ▸ hab
    simp at this
  rw [etaFunctional_apply, ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (h₁.smul_measure ha_ne) (h₂.smul_measure hb_ne),
    integral_smul_measure, integral_smul_measure]
  simp [etaFunctional_apply, smul_eq_mul]

/-! ### Benchmark Estimators (Section 2.1) -/

/-- The naive estimator $\hat{p}_N = \frac{1}{n} \sum_{i=1}^n \frac{X_i}{K_i}$
from Section 2.1 (`GMLE-EJS.july26.tex`). -/
noncomputable def naiveEstimator {ι : Type*} [Fintype ι] (y : ι → ℕ × ℕ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, (y i).1 / ((y i).2 : ℝ)

lemma naiveEstimator_def {ι : Type*} [Fintype ι] (y : ι → ℕ × ℕ) :
    naiveEstimator y = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (y i).1 / ((y i).2 : ℝ) := by
  rfl

/-- The extreme collapsing estimator $\hat{p}_{EC} = \frac{\sum X_i}{\sum K_i}$
from Section 2.1 (`GMLE-EJS.july26.tex`). -/
noncomputable def extremeCollapsingEstimator {ι : Type*} [Fintype ι] (y : ι → ℕ × ℕ) : ℝ :=
  (∑ i, ((y i).1 : ℝ)) / (∑ i, ((y i).2 : ℝ))

lemma extremeCollapsingEstimator_def {ι : Type*} [Fintype ι] (y : ι → ℕ × ℕ) :
    extremeCollapsingEstimator y = (∑ i, ((y i).1 : ℝ)) / (∑ i, ((y i).2 : ℝ)) := by
  rfl

/-! ### Model (i): Stratified Sampling with Non-Response (Section 2.1) -/

/-- Joint probability mass function $P(X = x, K = k \mid \pi, p)$ in Model (i) with stratum
sample size $\kappa$, where $K \sim \mathrm{Bin}(\kappa, \pi)$ and
$X \mid K \sim \mathrm{Bin}(K, p)$. -/
noncomputable def modelOneKernel (κ : ℕ) (y : ℕ × ℕ) (θ : I × I) : ℝ :=
  (binomial κ θ.1).real {y.2} * (binomial y.2 θ.2).real {y.1}

lemma modelOneKernel_def (κ : ℕ) :
    modelOneKernel κ =
      fun y θ ↦ (binomial κ θ.1).real {y.2} * (binomial y.2 θ.2).real {y.1} := by
  rfl

@[simp]
lemma modelOneKernel_apply (κ : ℕ) (y : ℕ × ℕ) (θ : I × I) :
    modelOneKernel κ y θ = (binomial κ θ.1).real {y.2} * (binomial y.2 θ.2).real {y.1} := by
  rfl

lemma modelOneKernel_eq_choose (κ : ℕ) (x k : ℕ) (θ : I × I) :
    modelOneKernel κ (x, k) θ =
      ((κ.choose k : ℝ) * (θ.1 : ℝ) ^ k * (1 - (θ.1 : ℝ)) ^ (κ - k)) *
      ((k.choose x : ℝ) * (θ.2 : ℝ) ^ x * (1 - (θ.2 : ℝ)) ^ (k - x)) := by
  simp [modelOneKernel_apply, binomial_real_singleton]

lemma modelOneKernel_nonneg (κ : ℕ) (y : ℕ × ℕ) (θ : I × I) :
    0 ≤ modelOneKernel κ y θ :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

lemma modelOneKernel_le_one (κ : ℕ) (y : ℕ × ℕ) (θ : I × I) :
    modelOneKernel κ y θ ≤ 1 := by
  rw [modelOneKernel_apply]
  have h1 : (binomial κ θ.1).real {y.2} ≤ 1 :=
    measureReal_le_one_of_isProbabilityMeasure (binomial κ θ.1) {y.2}
  have h2 : (binomial y.2 θ.2).real {y.1} ≤ 1 :=
    measureReal_le_one_of_isProbabilityMeasure (binomial y.2 θ.2) {y.1}
  nlinarith [measureReal_nonneg (μ := binomial κ θ.1) (s := {y.2}),
    measureReal_nonneg (μ := binomial y.2 θ.2) (s := {y.1})]

lemma continuous_modelOneKernel (κ : ℕ) (y : ℕ × ℕ) :
    Continuous (modelOneKernel κ y) := by
  have h : modelOneKernel κ y = fun θ : I × I ↦
      ((κ.choose y.2 : ℝ) * (θ.1 : ℝ) ^ y.2 * (1 - (θ.1 : ℝ)) ^ (κ - y.2)) *
      ((y.2.choose y.1 : ℝ) * (θ.2 : ℝ) ^ y.1 * (1 - (θ.2 : ℝ)) ^ (y.2 - y.1)) := by
    funext θ
    exact modelOneKernel_eq_choose κ y.1 y.2 θ
  rw [h]
  fun_prop

/-- Model (i) with $\kappa = 1$ yields the three-outcome probabilities
$(\pi p, \pi (1 - p), 1 - \pi)$ for $(X, K) = (1, 1), (0, 1), (0, 0)$
(`GMLE-EJS.july26.tex`, Example 1, lines 460–470). -/
lemma modelOneKernel_one_one_one (θ : I × I) :
    modelOneKernel 1 (1, 1) θ = (θ.1 : ℝ) * (θ.2 : ℝ) := by
  rw [modelOneKernel_eq_choose]
  simp

lemma modelOneKernel_one_zero_one (θ : I × I) :
    modelOneKernel 1 (0, 1) θ = (θ.1 : ℝ) * (1 - (θ.2 : ℝ)) := by
  rw [modelOneKernel_eq_choose]
  simp

lemma modelOneKernel_one_zero_zero (θ : I × I) :
    modelOneKernel 1 (0, 0) θ = 1 - (θ.1 : ℝ) := by
  rw [modelOneKernel_eq_choose]
  simp

/-! ### Model (ii): Post-Stratification and Bivariate Poisson Reparametrization -/

/-- Joint probability mass function $P(X = x, K = k \mid \lambda, p)$ in Model (ii), where
$K \sim \mathrm{Poisson}(\lambda)$ and $X \mid K \sim \mathrm{Bin}(K, p)$
(`GMLE-EJS.july26.tex`, Section 2.1). -/
noncomputable def modelTwoKernel (y : ℕ × ℕ) (θ : ℝ≥0 × I) : ℝ :=
  (poissonMeasure θ.1).real {y.2} * (binomial y.2 θ.2).real {y.1}

lemma modelTwoKernel_def :
    modelTwoKernel =
      fun y θ ↦ (poissonMeasure θ.1).real {y.2} * (binomial y.2 θ.2).real {y.1} := by
  rfl

@[simp]
lemma modelTwoKernel_apply (y : ℕ × ℕ) (θ : ℝ≥0 × I) :
    modelTwoKernel y θ = (poissonMeasure θ.1).real {y.2} * (binomial y.2 θ.2).real {y.1} := by
  rfl

lemma modelTwoKernel_nonneg (y : ℕ × ℕ) (θ : ℝ≥0 × I) :
    0 ≤ modelTwoKernel y θ :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

lemma modelTwoKernel_le_one (y : ℕ × ℕ) (θ : ℝ≥0 × I) :
    modelTwoKernel y θ ≤ 1 := by
  rw [modelTwoKernel_apply]
  have h1 : (poissonMeasure θ.1).real {y.2} ≤ 1 :=
    measureReal_le_one_of_isProbabilityMeasure (poissonMeasure θ.1) {y.2}
  have h2 : (binomial y.2 θ.2).real {y.1} ≤ 1 :=
    measureReal_le_one_of_isProbabilityMeasure (binomial y.2 θ.2) {y.1}
  nlinarith [measureReal_nonneg (μ := poissonMeasure θ.1) (s := {y.2}),
    measureReal_nonneg (μ := binomial y.2 θ.2) (s := {y.1})]

lemma continuous_modelTwoKernel (y : ℕ × ℕ) :
    Continuous (modelTwoKernel y) := by
  have h : modelTwoKernel y = fun θ : ℝ≥0 × I ↦
      (Real.exp (-(θ.1 : ℝ)) * (θ.1 : ℝ) ^ y.2 / (y.2.factorial : ℝ)) *
      ((y.2.choose y.1 : ℝ) * (θ.2 : ℝ) ^ y.1 * (1 - (θ.2 : ℝ)) ^ (y.2 - y.1)) := by
    funext θ
    simp [modelTwoKernel_apply, poissonMeasure_real_singleton, binomial_real_singleton]
  rw [h]
  fun_prop

/-- The Model (ii) reparametrization $(\lambda, p) \mapsto (\xi_1, \xi_2) =
(p\lambda, (1-p)\lambda)$ from Section 3.1.1 (`GMLE-EJS.july26.tex`). -/
def reparamXi (θ : ℝ≥0 × I) : ℝ≥0 × ℝ≥0 :=
  (θ.1 * ⟨θ.2.1, θ.2.2.1⟩, θ.1 * ⟨1 - θ.2.1, sub_nonneg.mpr θ.2.2.2⟩)

lemma reparamXi_def :
    reparamXi = fun θ : ℝ≥0 × I ↦
      (θ.1 * ⟨θ.2.1, θ.2.2.1⟩, θ.1 * ⟨1 - θ.2.1, sub_nonneg.mpr θ.2.2.2⟩) := by
  rfl

@[simp]
lemma reparamXi_fst_coe (θ : ℝ≥0 × I) :
    ((reparamXi θ).1 : ℝ) = (θ.1 : ℝ) * (θ.2 : ℝ) := by
  rfl

@[simp]
lemma reparamXi_snd_coe (θ : ℝ≥0 × I) :
    ((reparamXi θ).2 : ℝ) = (θ.1 : ℝ) * (1 - (θ.2 : ℝ)) := by
  rfl

lemma reparamXi_sum_coe (θ : ℝ≥0 × I) :
    ((reparamXi θ).1 : ℝ) + ((reparamXi θ).2 : ℝ) = (θ.1 : ℝ) := by
  simp only [reparamXi_fst_coe, reparamXi_snd_coe]
  ring

lemma continuous_reparamXi : Continuous reparamXi := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_fst.mul
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
  · exact continuous_fst.mul
      (Continuous.subtype_mk
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd)) _)

lemma measurable_reparamXi : Measurable reparamXi :=
  continuous_reparamXi.measurable

/-- Bivariate independent Poisson density
$P(W_1 = w_1, W_2 = w_2 \mid \xi_1, \xi_2) =
\mathrm{Po}(\xi_1)\{w_1\} \cdot \mathrm{Po}(\xi_2)\{w_2\}$
(`GMLE-EJS.july26.tex`, Section 3.1.1). -/
noncomputable def bivPoissonKernel (w : ℕ × ℕ) (ξ : ℝ≥0 × ℝ≥0) : ℝ :=
  (poissonMeasure ξ.1).real {w.1} * (poissonMeasure ξ.2).real {w.2}

lemma bivPoissonKernel_def :
    bivPoissonKernel =
      fun w ξ ↦ (poissonMeasure ξ.1).real {w.1} * (poissonMeasure ξ.2).real {w.2} := by
  rfl

@[simp]
lemma bivPoissonKernel_apply (w : ℕ × ℕ) (ξ : ℝ≥0 × ℝ≥0) :
    bivPoissonKernel w ξ = (poissonMeasure ξ.1).real {w.1} * (poissonMeasure ξ.2).real {w.2} := by
  rfl

lemma bivPoissonKernel_eq_exp (w : ℕ × ℕ) (ξ : ℝ≥0 × ℝ≥0) :
    bivPoissonKernel w ξ =
      (Real.exp (-(ξ.1 : ℝ)) * (ξ.1 : ℝ) ^ w.1 / (w.1.factorial : ℝ)) *
      (Real.exp (-(ξ.2 : ℝ)) * (ξ.2 : ℝ) ^ w.2 / (w.2.factorial : ℝ)) := by
  simp [bivPoissonKernel_apply, poissonMeasure_real_singleton]

lemma bivPoissonKernel_nonneg (w : ℕ × ℕ) (ξ : ℝ≥0 × ℝ≥0) :
    0 ≤ bivPoissonKernel w ξ :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

lemma bivPoissonKernel_le_one (w : ℕ × ℕ) (ξ : ℝ≥0 × ℝ≥0) :
    bivPoissonKernel w ξ ≤ 1 := by
  rw [bivPoissonKernel_apply]
  have h1 : (poissonMeasure ξ.1).real {w.1} ≤ 1 :=
    measureReal_le_one_of_isProbabilityMeasure (poissonMeasure ξ.1) {w.1}
  have h2 : (poissonMeasure ξ.2).real {w.2} ≤ 1 :=
    measureReal_le_one_of_isProbabilityMeasure (poissonMeasure ξ.2) {w.2}
  nlinarith [measureReal_nonneg (μ := poissonMeasure ξ.1) (s := {w.1}),
    measureReal_nonneg (μ := poissonMeasure ξ.2) (s := {w.2})]

lemma continuous_bivPoissonKernel (w : ℕ × ℕ) :
    Continuous (bivPoissonKernel w) := by
  have h : bivPoissonKernel w = fun ξ : ℝ≥0 × ℝ≥0 ↦
      (Real.exp (-(ξ.1 : ℝ)) * (ξ.1 : ℝ) ^ w.1 / (w.1.factorial : ℝ)) *
      (Real.exp (-(ξ.2 : ℝ)) * (ξ.2 : ℝ) ^ w.2 / (w.2.factorial : ℝ)) := by
    funext ξ
    exact bivPoissonKernel_eq_exp w ξ
  rw [h]
  fun_prop

lemma hasSum_bivPoissonKernel (ξ : ℝ≥0 × ℝ≥0) :
    HasSum (fun w : ℕ × ℕ ↦ bivPoissonKernel w ξ) 1 := by
  have h1 : HasSum (fun n : ℕ ↦ (poissonMeasure ξ.1).real {n}) 1 := by
    simpa [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure ξ.1
  have h2 : HasSum (fun n : ℕ ↦ (poissonMeasure ξ.2).real {n}) 1 := by
    simpa [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure ξ.2
  have hsum : Summable (fun w : ℕ × ℕ ↦
      (poissonMeasure ξ.1).real {w.1} * (poissonMeasure ξ.2).real {w.2}) :=
    h1.summable.mul_of_nonneg h2.summable
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
  simpa [bivPoissonKernel_apply, mul_one] using h1.mul h2 hsum

/-- Exact Poisson thinning reparametrization identity (`GMLE-EJS.july26.tex`, Section 3.1.1):
setting $W_1 = X$ and $W_2 = K - X$ transforms the Model (ii) joint PMF at $(w_1, w_1 + w_2)$
into the bivariate independent Poisson PMF at $(w_1, w_2)$ with parameters
$(\xi_1, \xi_2) = (p\lambda, (1-p)\lambda)$. -/
theorem modelTwoKernel_eq_bivPoissonKernel (w : ℕ × ℕ) (θ : ℝ≥0 × I) :
    modelTwoKernel (w.1, w.1 + w.2) θ = bivPoissonKernel w (reparamXi θ) := by
  rw [modelTwoKernel_apply, bivPoissonKernel_eq_exp, poissonMeasure_real_singleton,
    binomial_real_singleton]
  simp only [reparamXi_fst_coe, reparamXi_snd_coe, Nat.add_sub_cancel_left]
  have hchoose : ((w.1 + w.2).choose w.1 : ℝ) * (w.1.factorial : ℝ) * (w.2.factorial : ℝ) =
      ((w.1 + w.2).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right w.1 w.2)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have h1 : (w.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w.1)
  have h2 : (w.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w.2)
  have h12 : ((w.1 + w.2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (w.1 + w.2))
  have hexp : Real.exp (-(θ.1 : ℝ)) =
      Real.exp (-((θ.1 : ℝ) * (θ.2 : ℝ))) * Real.exp (-((θ.1 : ℝ) * (1 - (θ.2 : ℝ)))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, pow_add, mul_pow, mul_pow]
  field_simp [h1, h2, h12]
  rw [← hchoose]
  ring

/-- Pushing a Model (ii) mixing distribution $G$ forward along `reparamXi` preserves the
mixture density at $(w_1, w_1 + w_2)$ (`GMLE-EJS.july26.tex`, Section 3.1.1). -/
theorem mixingDensity_modelTwoKernel_eq_bivPoissonKernel
    (G : ProbabilityMeasure (ℝ≥0 × I)) (w : ℕ × ℕ) :
    mixingDensity modelTwoKernel G (w.1, w.1 + w.2) =
      mixingDensity bivPoissonKernel (G.map reparamXi) w := by
  rw [mixingDensity_apply, mixingDensity_apply]
  have hmap : ((G.map reparamXi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0)) =
      (G : Measure (ℝ≥0 × I)).map reparamXi :=
    ProbabilityMeasure.toMeasure_map G
  rw [hmap, integral_map measurable_reparamXi.aemeasurable
    (continuous_bivPoissonKernel w).aestronglyMeasurable]
  congr 1
  funext θ
  exact modelTwoKernel_eq_bivPoissonKernel w θ

/-! ### Truncated-Case Reweighting Identity (Section 2.1, lines 334–342) -/

/-- Inverse-probability reweighting identity for the truncated sampling model
(`GMLE-EJS.july26.tex`, lines 334–342): if $G^t$ has density $q(\theta) / Z$ with respect to $G$
where $q(\theta) = P_\theta(\kappa_i \le \kappa^0) > 0$ $G$-a.e. and
$Z = \int q(\theta)\, dG(\theta) > 0$, then
$$\int \eta(\theta)\, dG(\theta) =
  \frac{\int \eta(\theta)\, q(\theta)^{-1}\, dG^t(\theta)}
       {\int q(\theta)^{-1}\, dG^t(\theta)}.$$ -/
theorem truncatedReweight_eq_etaFunctional {Θ : Type*} [MeasurableSpace Θ]
    {G G_t : ProbabilityMeasure Θ} {η q : Θ → ℝ}
    (hq_meas : Measurable q) (hq_pos : ∀ᵐ θ ∂(G : Measure Θ), 0 < q θ)
    (hZ_pos : 0 < ∫ θ, q θ ∂(G : Measure Θ))
    (hGt : (G_t : Measure Θ) =
      (G : Measure Θ).withDensity
        (fun θ ↦ ENNReal.ofReal (q θ / ∫ θ', q θ' ∂(G : Measure Θ)))) :
    etaFunctional η G =
      (∫ θ, η θ * (q θ)⁻¹ ∂(G_t : Measure Θ)) /
      (∫ θ, (q θ)⁻¹ ∂(G_t : Measure Θ)) := by
  set Z : ℝ := ∫ θ', q θ' ∂(G : Measure Θ)
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
  have hdens_meas : Measurable (fun θ ↦ q θ / Z) := hq_meas.div_const Z
  have hnum : ∫ θ, η θ * (q θ)⁻¹ ∂(G_t : Measure Θ) = (∫ θ, η θ ∂(G : Measure Θ)) / Z := by
    rw [hGt, integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal hdens_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae : (fun θ ↦ (ENNReal.ofReal (q θ / Z)).toReal • (η θ * (q θ)⁻¹)) =ᵐ[(G : Measure Θ)]
        fun θ ↦ Z⁻¹ * η θ := by
      filter_upwards [hq_pos] with θ hθ
      rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt hθ) (le_of_lt hZ_pos)), smul_eq_mul]
      have hq_ne : q θ ≠ 0 := ne_of_gt hθ
      field_simp [hq_ne, hZ_ne]
    rw [integral_congr_ae hae, integral_const_mul, div_eq_inv_mul]
  have hden : ∫ θ, (q θ)⁻¹ ∂(G_t : Measure Θ) = Z⁻¹ := by
    rw [hGt, integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal hdens_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae : (fun θ ↦ (ENNReal.ofReal (q θ / Z)).toReal • (q θ)⁻¹) =ᵐ[(G : Measure Θ)]
        fun _ ↦ Z⁻¹ := by
      filter_upwards [hq_pos] with θ hθ
      rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt hθ) (le_of_lt hZ_pos)), smul_eq_mul]
      have hq_ne : q θ ≠ 0 := ne_of_gt hθ
      field_simp [hq_ne, hZ_ne]
    rw [integral_congr_ae hae, integral_const]
    simp
  rw [hnum, hden, etaFunctional_apply, div_eq_mul_inv, inv_inv, div_mul_cancel₀ _ hZ_ne]

end Papers.arxiv_2107_09296

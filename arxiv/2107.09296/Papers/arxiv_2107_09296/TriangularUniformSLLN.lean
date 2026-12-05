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
public import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
public import TauCeti.Probability.Process.EmpiricalMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Basic.Real.Sign

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Triangular-Array Setup, Sampling Equivalence, and Uniform SLLN (`arXiv:2107.09296`)

This module formalizes the Section 3.3 triangular-array setup (Assumptions A1–A5, sampling with
replacement $G_1^n$ vs. sampling without replacement $G_2^n$, Equation (3)) and Appendix Lemma 1
of Eitan Greenshtein and Ya'acov Ritov, *Generalized maximum likelihood estimation of the mean of
parameters of mixtures, with applications to sampling* (`arXiv:2107.09296`), under standard Lean
axioms.

## Main Definitions and Results

* `logEnvelope`, `logTrunc`, `densityMeasure`, `mixtureMeasure`, and `AssumptionsA1toA5`:
  Section 3.3 envelope $h(y) = \sup_\theta |\log f(y \mid \theta)|$, truncated log-density,
  component and mixture laws, and Assumptions A1–A5.
* `empiricalMeasure`, `withReplacementMeasure`, `withoutReplacementMeasure`, and
  `eq_three_sum_expectation`: triangular-array empirical mixing distribution and Equation (3).
* `pi_measureReal_abs_avg_sub_le`: fourth-moment $O(1/n^2)$ concentration bound for independent
  (not necessarily identically distributed) random variables.
* `tendsto_expectedLogLik`: deterministic convergence of expected log-likelihood under weak
  convergence of both the data-generating and model mixing distributions.
* `ae_tendsto_uniform_logLik_withReplacement` and `ae_tendsto_uniform_logLik_withoutReplacement`:
  almost sure uniform strong law of large numbers over all mixtures under $G_1^n$ and $G_2^n$.
* `lemma_one_withReplacement` and `lemma_one_withoutReplacement`: Appendix Lemma 1, parts (i)
  and (ii), under both sampling regimes.
-/

public section

namespace Papers.arxiv_2107_09296

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators

/-! ### Section 3.3 Envelope, Truncation, Measures, and Assumptions A1–A5 -/

/-- The log-density envelope $h(y) = \sup_{\theta \in \Omega} |\log f(y \mid \theta)|$. -/
noncomputable def logEnvelope {Y Ω : Type*} (f : Y → Ω → ℝ) (y : Y) : ℝ :=
  ⨆ θ : Ω, |Real.log (f y θ)|

lemma logEnvelope_def {Y Ω : Type*} (f : Y → Ω → ℝ) :
    logEnvelope f = fun y ↦ ⨆ θ : Ω, |Real.log (f y θ)| := by rfl

@[simp] lemma logEnvelope_apply {Y Ω : Type*} (f : Y → Ω → ℝ) (y : Y) :
    logEnvelope f y = ⨆ θ : Ω, |Real.log (f y θ)| := by rfl

/-- Truncation of $\log x$ at level $M > 0$: $\max(-M, \min(M, \log x))$. -/
noncomputable def logTrunc (M x : ℝ) : ℝ := max (-M) (min M (Real.log x))

lemma logTrunc_def (M : ℝ) : logTrunc M = fun x ↦ max (-M) (min M (Real.log x)) := by rfl

@[simp] lemma logTrunc_apply (M x : ℝ) : logTrunc M x = max (-M) (min M (Real.log x)) := by rfl

/-- Equivalence of `logTrunc` with the indicator-and-sign formula
$\log x \cdot \mathbf{1}_{|\log x| < M} + M \cdot \mathrm{sign}(\log x) \cdot
\mathbf{1}_{|\log x| \ge M}$. -/
theorem logTrunc_eq_indicator {M : ℝ} (hM : 0 < M) (x : ℝ) :
    logTrunc M x =
      Real.log x * Set.indicator {z : ℝ | |z| < M} (1 : ℝ → ℝ) (Real.log x) +
      M * Real.sign (Real.log x) * Set.indicator {z : ℝ | M ≤ |z|} (1 : ℝ → ℝ) (Real.log x) := by
  rw [logTrunc_apply]
  set t := Real.log x
  by_cases ht : |t| < M
  · have hlt := abs_lt.mp ht
    rw [Set.indicator_of_mem ht, Set.indicator_of_notMem (not_le.mpr ht), Pi.one_apply, mul_one,
      mul_zero, add_zero, min_eq_right (le_of_lt hlt.2), max_eq_right (le_of_lt hlt.1)]
  · have hge : M ≤ |t| := not_lt.mp ht
    rw [Set.indicator_of_notMem ht, Set.indicator_of_mem hge, Pi.one_apply, mul_zero, zero_add,
      mul_one]
    rcases le_or_gt 0 t with h0 | h0
    · have htM : M ≤ t := by rwa [abs_of_nonneg h0] at hge
      rw [Real.sign_of_pos (lt_of_lt_of_le hM htM), mul_one, min_eq_left htM,
        max_eq_right (by linarith)]
    · have htM : t ≤ -M := by rw [abs_of_neg h0] at hge; linarith
      rw [Real.sign_of_neg h0, mul_neg_one, min_eq_right (by linarith), max_eq_left htM]

lemma abs_logTrunc_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |logTrunc M x| ≤ M := by
  rw [logTrunc_apply, abs_le]
  exact ⟨le_max_left (-M) _, max_le (by linarith) (min_le_left M _)⟩

lemma logTrunc_eq_log_of_abs_le {M x : ℝ} (h : |Real.log x| ≤ M) :
    logTrunc M x = Real.log x := by
  have h1 := abs_le.mp h; rw [logTrunc_apply, min_eq_right h1.2, max_eq_right h1.1]

lemma abs_log_sub_logTrunc_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |Real.log x - logTrunc M x| ≤ |Real.log x| := by
  rw [logTrunc_apply]; set t := Real.log x
  rcases le_total t M with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-M) t with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg t
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith

lemma abs_log_sub_logTrunc_le_indicator {M x H : ℝ} (hM : 0 ≤ M) (hx : |Real.log x| ≤ H) :
    |Real.log x - logTrunc M x| ≤ Set.indicator {z : ℝ | M ≤ z} id H := by
  by_cases hH : M ≤ H
  · rw [Set.indicator_of_mem hH, id_eq]; exact (abs_log_sub_logTrunc_le hM x).trans hx
  · rw [Set.indicator_of_notMem hH,
      logTrunc_eq_log_of_abs_le (le_trans hx (le_of_lt (not_le.mp hH))), sub_self, abs_zero]

/-- Component probability measure $f(\cdot \mid \theta)\, d\mu$ for parameter
$\theta \in \Omega$. -/
noncomputable def densityMeasure {Y Ω : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → Ω → ℝ) (θ : Ω) : Measure Y :=
  μ.withDensity (fun y ↦ ENNReal.ofReal (f y θ))

lemma densityMeasure_def {Y Ω : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → Ω → ℝ) :
    densityMeasure μ f = fun θ ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (f y θ)) := by rfl

@[simp] lemma densityMeasure_apply {Y Ω : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → Ω → ℝ) (θ : Ω) :
    densityMeasure μ f θ = μ.withDensity (fun y ↦ ENNReal.ofReal (f y θ)) := by rfl

/-- Mixture probability measure $f_G(\cdot)\, d\mu$ for mixing distribution
$G \in \mathcal{P}(\Omega)$. -/
noncomputable def mixtureMeasure {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Y) (f : Y → Ω → ℝ) (G : ProbabilityMeasure Ω) : Measure Y :=
  μ.withDensity (fun y ↦ ENNReal.ofReal (mixingDensity f G y))

lemma mixtureMeasure_def {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Y) (f : Y → Ω → ℝ) :
    mixtureMeasure μ f =
      fun G ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (mixingDensity f G y)) := by rfl

@[simp] lemma mixtureMeasure_apply {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Y) (f : Y → Ω → ℝ) (G : ProbabilityMeasure Ω) :
    mixtureMeasure μ f G = μ.withDensity (fun y ↦ ENNReal.ofReal (mixingDensity f G y)) := by rfl

/-- Standing Assumptions A1–A5 of Section 3.3, together with standard joint measurability and
normalization of the density family $\{f(\cdot \mid \theta) : \theta \in \Omega\}$ with respect
to $\mu$. -/
structure AssumptionsA1toA5 {Y Ω : Type*} [MeasurableSpace Y] [Nonempty Y]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [Nonempty Ω]
    (μ : Measure Y) (f : Y → Ω → ℝ) : Prop where
  /-- Strict positivity of component densities. -/
  f_pos : ∀ y θ, 0 < f y θ
  /-- Joint measurability of $(y, \theta) \mapsto f(y \mid \theta)$. -/
  f_meas : Measurable (Function.uncurry f)
  /-- Each component density integrates to $1$ with respect to $\mu$. -/
  f_integral_one : ∀ θ, ∫ y, f y θ ∂μ = 1
  /-- Assumption A2: uniform boundedness of the fourth moment of $h(Y)$. -/
  hA2 : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ θ,
    Integrable (fun y ↦ (logEnvelope f y) ^ 4) (densityMeasure μ f θ) ∧
    ∫ y, (logEnvelope f y) ^ 4 ∂(densityMeasure μ f θ) ≤ C₄
  /-- Assumption A3 (continuity): $\theta \mapsto f(y \mid \theta)$ is continuous for every $y$. -/
  hA3_cont : ∀ y, Continuous (f y)
  /-- Assumption A3 (boundedness): $f(y \mid \theta)$ is uniformly bounded. -/
  hA3_bdd : ∃ B : ℝ, ∀ y θ, f y θ ≤ B
  /-- Assumption A4: identifiability of the mixture density family. -/
  hA4_ident : ∀ G₁ G₂ : ProbabilityMeasure Ω,
    (mixingDensity f G₁ =ᵐ[μ] mixingDensity f G₂) → G₁ = G₂
  /-- Assumption A5: openness of $\ell_\infty$-balls of truncated log-mixture densities under
  weak convergence. -/
  hA5_open : ∀ (G₀ : ProbabilityMeasure Ω) (ε : ℝ), 0 < ε → ∀ (M : ℝ), 0 < M →
    IsOpen {G : ProbabilityMeasure Ω |
      (⨆ y, |logTrunc M (mixingDensity f G y) - logTrunc M (mixingDensity f G₀ y)|) < ε}

private lemma abs_pow_four_eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
  rw [this, sq_abs]; ring

private lemma integrable_pow_of_four {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {g : Y → ℝ}
    (hg_meas : Measurable g) (hg4 : Integrable (fun y ↦ (g y) ^ 4) ν) :
    Integrable g ν ∧ Integrable (fun y ↦ (g y) ^ 2) ν ∧ Integrable (fun y ↦ (g y) ^ 3) ν := by
  have hdom : Integrable (fun y ↦ (1 : ℝ) + (g y) ^ 4) ν := (integrable_const (1 : ℝ)).add hg4
  refine ⟨hdom.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_),
    hdom.mono' (hg_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_),
    hdom.mono' (hg_meas.pow_const 3).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)⟩
  · rw [Real.norm_eq_abs]
    rcases le_total |g y| 1 with hle | hge
    · linarith [show 0 ≤ (g y) ^ 4 by positivity]
    · have h3 : 1 ≤ |g y| ^ 3 := one_le_pow₀ hge
      have : |g y| ≤ |g y| ^ 4 := by nlinarith [abs_nonneg (g y)]
      linarith [abs_pow_four_eq (g y)]
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg ((g y) ^ 2 - 1)]
  · rw [Real.norm_eq_abs, abs_pow]
    rcases le_total |g y| 1 with hle | hge
    · have : |g y| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
      linarith [show 0 ≤ (g y) ^ 4 by positivity]
    · have : |g y| ^ 3 ≤ |g y| ^ 4 := by nlinarith [pow_nonneg (abs_nonneg (g y)) 3]
      linarith [abs_pow_four_eq (g y)]

private lemma integrable_of_abs_le_dom {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {g dom : Y → ℝ}
    (hg_meas : Measurable g) (hdom : ∀ y, |g y| ≤ dom y)
    (h4 : Integrable (fun y ↦ (dom y) ^ 4) ν) :
    Integrable g ν ∧ Integrable (fun y ↦ (g y) ^ 4) ν := by
  have hg4 : Integrable (fun y ↦ (g y) ^ 4) ν :=
    h4.mono' (hg_meas.pow_const 4).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdom y) 4)
  exact ⟨(integrable_pow_of_four hg_meas hg4).1, hg4⟩

namespace AssumptionsA1toA5

variable {Y Ω : Type*} [MeasurableSpace Y] [Nonempty Y]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {μ : Measure Y} {f : Y → Ω → ℝ}

lemma measurable_f_left (h : AssumptionsA1toA5 μ f) (θ : Ω) : Measurable (fun y ↦ f y θ) :=
  h.f_meas.comp (measurable_id.prodMk measurable_const)

lemma integrable_f (h : AssumptionsA1toA5 μ f) (θ : Ω) : Integrable (fun y ↦ f y θ) μ := by
  by_contra hnot
  linarith [integral_undef hnot, h.f_integral_one θ]

lemma lintegral_ofReal_f (h : AssumptionsA1toA5 μ f) (θ : Ω) :
    ∫⁻ y, ENNReal.ofReal (f y θ) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_f θ)
      (ae_of_all _ fun y ↦ le_of_lt (h.f_pos y θ)),
    h.f_integral_one θ, ENNReal.ofReal_one]

lemma sigmaFinite (h : AssumptionsA1toA5 μ f) : SigmaFinite μ := by
  obtain ⟨θ₀⟩ := ‹Nonempty Ω›
  refine ⟨⟨⟨fun n ↦ {y : Y | ((n : ℝ) + 1)⁻¹ ≤ f y θ₀}, fun _ ↦ trivial, ?_, ?_⟩⟩⟩
  · intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hset : {y : Y | ((n : ℝ) + 1)⁻¹ ≤ f y θ₀} =
        {y : Y | ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal (f y θ₀)} := by
      ext y; exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt (h.f_pos y θ₀))).symm
    have hle : ENNReal.ofReal (((n : ℝ) + 1)⁻¹) * μ {y : Y | ((n : ℝ) + 1)⁻¹ ≤ f y θ₀} ≤ 1 := by
      rw [hset, ← h.lintegral_ofReal_f θ₀]
      exact mul_meas_ge_le_lintegral₀ (h.measurable_f_left θ₀).ennreal_ofReal.aemeasurable _
    have hne : ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos]
    refine lt_top_iff_ne_top.mpr fun hinf ↦ ?_
    rw [hinf, ENNReal.mul_top hne] at hle
    exact absurd hle (by simp)
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h.f_pos y θ₀)
    exact ⟨n, by simpa [one_div] using le_of_lt hn⟩

lemma isProbabilityMeasure_densityMeasure (h : AssumptionsA1toA5 μ f) (θ : Ω) :
    IsProbabilityMeasure (densityMeasure μ f θ) :=
  ⟨by rw [densityMeasure_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact h.lintegral_ofReal_f θ⟩

lemma integrable_f_param (h : AssumptionsA1toA5 μ f) (y : Y) (G : ProbabilityMeasure Ω) :
    Integrable (f y) (G : Measure Ω) := (h.hA3_cont y).integrable_probabilityMeasure G

lemma measurable_mixingDensity (h : AssumptionsA1toA5 μ f) (G : ProbabilityMeasure Ω) :
    Measurable (mixingDensity f G) := by
  simpa [mixingDensity_def] using (h.f_meas.stronglyMeasurable.integral_prod_right').measurable

lemma continuous_mixingDensity (h : AssumptionsA1toA5 μ f) (y : Y) :
    Continuous (fun G : ProbabilityMeasure Ω ↦ mixingDensity f G y) := by
  simpa [mixingDensity_apply] using (h.hA3_cont y).continuous_integral_probabilityMeasure

lemma logEnvelope_bddAbove (h : AssumptionsA1toA5 μ f) (y : Y) :
    BddAbove (Set.range fun θ : Ω ↦ |Real.log (f y θ)|) :=
  (isCompact_range (((h.hA3_cont y).log (fun θ ↦ ne_of_gt (h.f_pos y θ))).abs)).bddAbove

lemma abs_log_f_le_logEnvelope (h : AssumptionsA1toA5 μ f) (y : Y) (θ : Ω) :
    |Real.log (f y θ)| ≤ logEnvelope f y := le_ciSup (h.logEnvelope_bddAbove y) θ

lemma logEnvelope_nonneg (h : AssumptionsA1toA5 μ f) (y : Y) : 0 ≤ logEnvelope f y :=
  let ⟨θ₀⟩ := ‹Nonempty Ω›; le_trans (abs_nonneg _) (h.abs_log_f_le_logEnvelope y θ₀)

lemma exp_neg_logEnvelope_le (h : AssumptionsA1toA5 μ f) (y : Y) (θ : Ω) :
    Real.exp (-logEnvelope f y) ≤ f y θ :=
  (Real.exp_le_exp.mpr (abs_le.mp (h.abs_log_f_le_logEnvelope y θ)).1).trans_eq
    (Real.exp_log (h.f_pos y θ))

lemma f_le_exp_logEnvelope (h : AssumptionsA1toA5 μ f) (y : Y) (θ : Ω) :
    f y θ ≤ Real.exp (logEnvelope f y) :=
  (Real.exp_log (h.f_pos y θ)).symm.trans_le
    (Real.exp_le_exp.mpr (abs_le.mp (h.abs_log_f_le_logEnvelope y θ)).2)

lemma exp_neg_logEnvelope_le_mixingDensity (h : AssumptionsA1toA5 μ f)
    (G : ProbabilityMeasure Ω) (y : Y) :
    Real.exp (-logEnvelope f y) ≤ mixingDensity f G y :=
  le_mixingDensity_of_forall_le (h.exp_neg_logEnvelope_le y) (h.integrable_f_param y G)

lemma mixingDensity_le_exp_logEnvelope (h : AssumptionsA1toA5 μ f)
    (G : ProbabilityMeasure Ω) (y : Y) :
    mixingDensity f G y ≤ Real.exp (logEnvelope f y) :=
  mixingDensity_le_of_forall_le (h.f_le_exp_logEnvelope y) (h.integrable_f_param y G)

lemma mixingDensity_pos (h : AssumptionsA1toA5 μ f) (G : ProbabilityMeasure Ω) (y : Y) :
    0 < mixingDensity f G y :=
  lt_of_lt_of_le (Real.exp_pos _) (h.exp_neg_logEnvelope_le_mixingDensity G y)

lemma abs_log_mixingDensity_le_logEnvelope (h : AssumptionsA1toA5 μ f)
    (G : ProbabilityMeasure Ω) (y : Y) :
    |Real.log (mixingDensity f G y)| ≤ logEnvelope f y :=
  abs_le.mpr ⟨(Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      (h.exp_neg_logEnvelope_le_mixingDensity G y)),
    (Real.log_le_log (h.mixingDensity_pos G y) (h.mixingDensity_le_exp_logEnvelope G y)).trans_eq
      (Real.log_exp _)⟩

lemma measurable_logEnvelope (h : AssumptionsA1toA5 μ f) : Measurable (logEnvelope f) := by
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq Ω
  have heq : logEnvelope f =
      fun y ↦ (⨆ n : ℕ, ENNReal.ofReal |Real.log (f y (u n))|).toReal := by
    funext y
    have hcont : Continuous (fun θ : Ω ↦ |Real.log (f y θ)|) :=
      ((h.hA3_cont y).log (fun θ ↦ ne_of_gt (h.f_pos y θ))).abs
    have hbdd_u : BddAbove (Set.range fun n : ℕ ↦ |Real.log (f y (u n))|) :=
      ⟨logEnvelope f y, by rintro _ ⟨n, rfl⟩; exact h.abs_log_f_le_logEnvelope y (u n)⟩
    have hsup_eq : logEnvelope f y = ⨆ n : ℕ, |Real.log (f y (u n))| := by
      apply le_antisymm
      · refine ciSup_le fun θ ↦ ?_
        have hmem : θ ∈ closure (Set.range u) := by rw [hu_dense.closure_eq]; exact Set.mem_univ θ
        have himg := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hmem)
        have hsub : (fun θ ↦ |Real.log (f y θ)|) '' Set.range u ⊆
            Set.Iic (⨆ n : ℕ, |Real.log (f y (u n))|) := by
          rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact le_ciSup hbdd_u n
        exact (closure_minimal hsub isClosed_Iic) himg
      · exact ciSup_le fun n ↦ h.abs_log_f_le_logEnvelope y (u n)
    have hne : (⨆ n : ℕ, ENNReal.ofReal |Real.log (f y (u n))|) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (h.abs_log_f_le_logEnvelope y (u k)))
    have hofReal : ENNReal.ofReal (⨆ n : ℕ, |Real.log (f y (u n))|) =
        ⨆ n : ℕ, ENNReal.ofReal |Real.log (f y (u n))| := by
      apply le_antisymm
      · rw [ENNReal.ofReal_le_iff_le_toReal hne]
        refine ciSup_le fun n ↦ ?_
        rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
        exact ENNReal.toReal_mono hne (le_iSup (fun n ↦ ENNReal.ofReal |Real.log (f y (u n))|) n)
      · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd_u n)
    rw [hsup_eq, ← hofReal, ENNReal.toReal_ofReal (by rw [← hsup_eq]; exact h.logEnvelope_nonneg y)]
  rw [heq]
  exact (Measurable.iSup fun n ↦
    (continuous_abs.measurable.comp (h.measurable_f_left (u n)).log).ennreal_ofReal).ennreal_toReal

lemma ofReal_mixingDensity_eq_lintegral (h : AssumptionsA1toA5 μ f)
    (G : ProbabilityMeasure Ω) (y : Y) :
    ENNReal.ofReal (mixingDensity f G y) = ∫⁻ θ, ENNReal.ofReal (f y θ) ∂(G : Measure Ω) := by
  rw [mixingDensity_apply]
  exact ofReal_integral_eq_lintegral_ofReal (h.integrable_f_param y G)
    (ae_of_all _ fun θ ↦ le_of_lt (h.f_pos y θ))

lemma lintegral_mixtureMeasure (h : AssumptionsA1toA5 μ f) (G : ProbabilityMeasure Ω)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(mixtureMeasure μ f G) =
      ∫⁻ θ, (∫⁻ y, g y ∂(densityMeasure μ f θ)) ∂(G : Measure Ω) := by
  have : SigmaFinite μ := h.sigmaFinite
  rw [mixtureMeasure_apply,
    lintegral_withDensity_eq_lintegral_mul _ (h.measurable_mixingDensity G).ennreal_ofReal hg]
  simp only [Pi.mul_apply]
  have h1 : (fun y ↦ ENNReal.ofReal (mixingDensity f G y) * g y) =
      fun y ↦ ∫⁻ θ, ENNReal.ofReal (f y θ) * g y ∂(G : Measure Ω) := by
    funext y
    rw [h.ofReal_mixingDensity_eq_lintegral G y,
      lintegral_mul_const _ ((h.hA3_cont y).measurable.ennreal_ofReal)]
  rw [h1, lintegral_lintegral_swap
    ((h.f_meas.ennreal_ofReal.mul (hg.comp measurable_fst)).aemeasurable)]
  congr 1; funext θ
  rw [densityMeasure_apply,
    lintegral_withDensity_eq_lintegral_mul _ (h.measurable_f_left θ).ennreal_ofReal hg]
  simp only [Pi.mul_apply]

lemma isProbabilityMeasure_mixtureMeasure (h : AssumptionsA1toA5 μ f) (G : ProbabilityMeasure Ω) :
    IsProbabilityMeasure (mixtureMeasure μ f G) := by
  constructor
  have h1 : (mixtureMeasure μ f G) Set.univ = ∫⁻ _y, 1 ∂(mixtureMeasure μ f G) := by simp
  rw [h1, h.lintegral_mixtureMeasure G measurable_const]
  have h2 : (fun θ ↦ ∫⁻ _y, (1 : ℝ≥0∞) ∂(densityMeasure μ f θ)) = fun _ ↦ 1 := by
    funext θ; have := h.isProbabilityMeasure_densityMeasure θ; rw [lintegral_one, measure_univ]
  rw [h2, lintegral_one, measure_univ]

lemma integrable_logEnvelope_pow_four_mixture (h : AssumptionsA1toA5 μ f)
    {C₄ : ℝ} (hC₄ : ∀ θ, Integrable (fun y ↦ (logEnvelope f y) ^ 4) (densityMeasure μ f θ) ∧
      ∫ y, (logEnvelope f y) ^ 4 ∂(densityMeasure μ f θ) ≤ C₄)
    (G : ProbabilityMeasure Ω) :
    Integrable (fun y ↦ (logEnvelope f y) ^ 4) (mixtureMeasure μ f G) ∧
    ∫ y, (logEnvelope f y) ^ 4 ∂(mixtureMeasure μ f G) ≤ C₄ := by
  have hm : Measurable (fun y ↦ (logEnvelope f y) ^ 4) := h.measurable_logEnvelope.pow_const 4
  have hnn : ∀ y, 0 ≤ (logEnvelope f y) ^ 4 := fun y ↦ by positivity
  have hlint : ∫⁻ y, ENNReal.ofReal ((logEnvelope f y) ^ 4) ∂(mixtureMeasure μ f G) ≤
      ENNReal.ofReal C₄ := by
    rw [h.lintegral_mixtureMeasure G hm.ennreal_ofReal]
    calc ∫⁻ θ, (∫⁻ y, ENNReal.ofReal ((logEnvelope f y) ^ 4) ∂(densityMeasure μ f θ))
          ∂(G : Measure Ω)
        ≤ ∫⁻ _θ, ENNReal.ofReal C₄ ∂(G : Measure Ω) := lintegral_mono fun θ ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hC₄ θ).1 (ae_of_all _ hnn)]
          exact ENNReal.ofReal_le_ofReal (hC₄ θ).2
      _ = ENNReal.ofReal C₄ := by simp
  have hint : Integrable (fun y ↦ (logEnvelope f y) ^ 4) (mixtureMeasure μ f G) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun y ↦ ‖(logEnvelope f y) ^ 4‖ₑ) =
        fun y ↦ ENNReal.ofReal ((logEnvelope f y) ^ 4) := by
      funext y; rw [Real.eNorm_eq_ofReal (hnn y)]
    rw [hnorm]; exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  obtain ⟨θ₀⟩ := ‹Nonempty Ω›
  have hC4_nn : 0 ≤ C₄ := le_trans (integral_nonneg hnn) (hC₄ θ₀).2
  rw [← ENNReal.ofReal_le_ofReal_iff hC4_nn,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  exact hlint

end AssumptionsA1toA5

/-! ### Triangular-Array Empirical Measure & Sampling With vs. Without Replacement -/

/-- The empirical distribution $G^n = \frac{1}{n+1} \sum_{i=0}^n \delta_{\theta_i}$ of a finite
parameter array $\theta : \mathrm{Fin}(n+1) \to \Omega$. -/
noncomputable def empiricalMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (θ : Fin (n + 1) → Ω) : ProbabilityMeasure Ω :=
  TauCeti.Probability.empiricalMeasureOfFintype θ

lemma empiricalMeasure_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (θ : Fin (n + 1) → Ω) :
    empiricalMeasure θ = TauCeti.Probability.empiricalMeasureOfFintype θ := by rfl

/-- Sampling with replacement ($G_1^n$): $n + 1$ i.i.d. observations drawn from the empirical
mixture $f_{G^n}$. -/
noncomputable def withReplacementMeasure {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Y) (f : Y → Ω → ℝ) {n : ℕ} (θ : Fin (n + 1) → Ω) : Measure (Fin (n + 1) → Y) :=
  Measure.pi (fun _ : Fin (n + 1) ↦ mixtureMeasure μ f (empiricalMeasure θ))

lemma withReplacementMeasure_def {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Y) (f : Y → Ω → ℝ) {n : ℕ} (θ : Fin (n + 1) → Ω) :
    withReplacementMeasure μ f θ =
      Measure.pi (fun _ : Fin (n + 1) ↦ mixtureMeasure μ f (empiricalMeasure θ)) := by rfl

/-- Sampling without replacement ($G_2^n$): independent observations
$Y_i \sim f(\cdot \mid \theta_i)$ for $i = 0, \dots, n$. -/
noncomputable def withoutReplacementMeasure {Y Ω : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → Ω → ℝ) {n : ℕ} (θ : Fin (n + 1) → Ω) : Measure (Fin (n + 1) → Y) :=
  Measure.pi (fun i : Fin (n + 1) ↦ densityMeasure μ f (θ i))

lemma withoutReplacementMeasure_def {Y Ω : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → Ω → ℝ) {n : ℕ} (θ : Fin (n + 1) → Ω) :
    withoutReplacementMeasure μ f θ =
      Measure.pi (fun i : Fin (n + 1) ↦ densityMeasure μ f (θ i)) := by rfl

section ArraySection

variable {Y Ω : Type*} [MeasurableSpace Y] [Nonempty Y]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {μ : Measure Y} {f : Y → Ω → ℝ}

lemma mixingDensity_empiricalMeasure (h : AssumptionsA1toA5 μ f)
    {n : ℕ} (θ : Fin (n + 1) → Ω) (y : Y) :
    mixingDensity f (empiricalMeasure θ) y = ((n + 1 : ℝ)⁻¹) * ∑ i, f y (θ i) := by
  rw [mixingDensity_apply, empiricalMeasure_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype (h.hA3_cont y).stronglyMeasurable]
  simp [smul_eq_mul]

lemma mixtureMeasure_empiricalMeasure_eq (h : AssumptionsA1toA5 μ f)
    {n : ℕ} (θ : Fin (n + 1) → Ω) :
    mixtureMeasure μ f (empiricalMeasure θ) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1), densityMeasure μ f (θ i) := by
  ext s hs
  rw [mixtureMeasure_apply, withDensity_apply _ hs, FunLike.coe_smul, Pi.smul_apply,
    ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  have hfn : (fun y ↦ ENNReal.ofReal (mixingDensity f (empiricalMeasure θ) y)) =
      fun y ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), ENNReal.ofReal (f y (θ i)) := by
    funext y
    rw [mixingDensity_empiricalMeasure h θ y, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_add_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ le_of_lt (h.f_pos y (θ i)))]
  rw [hfn, lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦
      (h.measurable_f_left (θ i)).ennreal_ofReal),
    lintegral_finsetSum _ fun i _ ↦ (h.measurable_f_left (θ i)).ennreal_ofReal]
  simp only [densityMeasure_apply, withDensity_apply _ hs, smul_eq_mul]

lemma integral_mixtureMeasure_empiricalMeasure (h : AssumptionsA1toA5 μ f)
    {n : ℕ} (θ : Fin (n + 1) → Ω) {ψ : Y → ℝ}
    (hψ : ∀ i, Integrable ψ (densityMeasure μ f (θ i))) :
    Integrable ψ (mixtureMeasure μ f (empiricalMeasure θ)) ∧
    ∫ y, ψ y ∂(mixtureMeasure μ f (empiricalMeasure θ)) =
      ((n + 1 : ℝ)⁻¹) * ∑ i, ∫ y, ψ y ∂(densityMeasure μ f (θ i)) := by
  rw [mixtureMeasure_empiricalMeasure_eq h θ]
  have hne : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ∞ := by simp [ENNReal.inv_eq_top]
  have hsum_int : Integrable ψ (∑ i : Fin (n + 1), densityMeasure μ f (θ i)) :=
    integrable_finsetSum_measure.mpr fun i _ ↦ hψ i
  refine ⟨hsum_int.smul_measure hne, ?_⟩
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ ↦ hψ i),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Equation (3): the expected sum $\sum_i \psi(Y_i)$ is identical under sampling with
replacement ($G_1^n$) and sampling without replacement ($G_2^n$). -/
theorem eq_three_sum_expectation (h : AssumptionsA1toA5 μ f)
    {n : ℕ} (θ : Fin (n + 1) → Ω) {ψ : Y → ℝ}
    (hψ : ∀ i, Integrable ψ (densityMeasure μ f (θ i))) :
    ∫ y, (∑ i, ψ (y i)) ∂(withReplacementMeasure μ f θ) =
      ∫ y, (∑ i, ψ (y i)) ∂(withoutReplacementMeasure μ f θ) := by
  have : ∀ i, IsProbabilityMeasure (densityMeasure μ f (θ i)) :=
    fun i ↦ h.isProbabilityMeasure_densityMeasure (θ i)
  have : IsProbabilityMeasure (mixtureMeasure μ f (empiricalMeasure θ)) :=
    h.isProbabilityMeasure_mixtureMeasure (empiricalMeasure θ)
  obtain ⟨hψ_mix, hψ_eq⟩ := integral_mixtureMeasure_empiricalMeasure h θ hψ
  have heval : ∀ (ν : Fin (n + 1) → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]
      (hν : ∀ i, Integrable ψ (ν i)),
      ∫ y, (∑ i, ψ (y i)) ∂(Measure.pi ν) = ∑ i, ∫ z, ψ z ∂(ν i) := by
    intro ν _ hν
    have hi : ∀ i, Integrable (fun y : Fin (n + 1) → Y ↦ ψ (y i)) (Measure.pi ν) ∧
        ∫ y, ψ (y i) ∂(Measure.pi ν) = ∫ z, ψ z ∂(ν i) := fun i ↦ by
      have hmp := measurePreserving_eval ν i
      refine ⟨hmp.integrable_comp_of_integrable (hν i), ?_⟩
      have hmap := integral_map (φ := Function.eval i) hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hν i).aestronglyMeasurable)
      rw [hmp.map_eq] at hmap; exact hmap.symm
    rw [integral_finsetSum _ fun i _ ↦ (hi i).1]; exact Finset.sum_congr rfl fun i _ ↦ (hi i).2
  rw [withReplacementMeasure_def, withoutReplacementMeasure_def,
    heval _ (fun _ ↦ hψ_mix), heval _ hψ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hψ_eq]
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

end ArraySection

/-! ### Fourth-Moment $O(1/n^2)$ Concentration for Independent Non-i.d. Observations -/

private lemma sq_integral_le_integral_sq {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {u : Y → ℝ}
    (hu1 : Integrable u ν) (hu2 : Integrable (fun y ↦ (u y) ^ 2) ν) :
    (∫ y, u y ∂ν) ^ 2 ≤ ∫ y, (u y) ^ 2 ∂ν := by
  set m := ∫ y, u y ∂ν
  have hnn : 0 ≤ ∫ y, (u y - m) ^ 2 ∂ν := integral_nonneg fun y ↦ sq_nonneg _
  have hexp : (fun y ↦ (u y - m) ^ 2) = fun y ↦ ((u y) ^ 2 - 2 * m * u y) + m ^ 2 := by
    funext y; ring
  rw [hexp, integral_add (f := fun y ↦ (u y) ^ 2 - 2 * m * u y) (g := fun _ ↦ m ^ 2)
      (hu2.sub (hu1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun y ↦ (u y) ^ 2) (g := fun y ↦ 2 * m * u y)
      hu2 (hu1.const_mul (2 * m)), integral_const_mul, integral_const] at hnn
  simp only [probReal_univ, one_smul] at hnn; linarith

private lemma centered_fourth_moment_bounds {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {g : Y → ℝ} {C : ℝ}
    (hg_meas : Measurable g) (hg4 : Integrable (fun y ↦ (g y) ^ 4) ν)
    (hC : ∫ y, (g y) ^ 4 ∂ν ≤ C) :
    let u := fun y ↦ g y - ∫ z, g z ∂ν
    Integrable (fun y ↦ (u y) ^ 4) ν ∧ ∫ y, u y ∂ν = 0 ∧
    (∫ y, (u y) ^ 2 ∂ν) ^ 2 ≤ C ∧ ∫ y, (u y) ^ 4 ∂ν ≤ 16 * C := by
  obtain ⟨hg1, hg2, _⟩ := integrable_pow_of_four hg_meas hg4
  set m := ∫ z, g z ∂ν; set u : Y → ℝ := fun y ↦ g y - m
  have hu_meas : Measurable u := hg_meas.sub measurable_const
  have hm2 : m ^ 2 ≤ ∫ y, (g y) ^ 2 ∂ν := sq_integral_le_integral_sq hg1 hg2
  have hg2_sq : (∫ y, (g y) ^ 2 ∂ν) ^ 2 ≤ ∫ y, (g y) ^ 4 ∂ν := by
    have h4eq : (fun y ↦ ((g y) ^ 2) ^ 2) = fun y ↦ (g y) ^ 4 := by funext y; ring
    simpa only [h4eq] using sq_integral_le_integral_sq hg2 (h4eq.symm ▸ hg4)
  have hm4 : m ^ 4 ≤ C := by
    have hnn : 0 ≤ ∫ y, (g y) ^ 2 ∂ν := integral_nonneg fun y ↦ sq_nonneg _
    have : m ^ 4 ≤ (∫ y, (g y) ^ 2 ∂ν) ^ 2 := by nlinarith [sq_nonneg m]
    linarith
  have hpt : ∀ y, (u y) ^ 4 ≤ 8 * ((g y) ^ 4 + m ^ 4) := fun y ↦ by
    have h1 : (g y - m) ^ 2 ≤ 2 * ((g y) ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (g y + m)]
    have h2 : ((g y - m) ^ 2) ^ 2 ≤ (2 * ((g y) ^ 2 + m ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg (g y - m)]
    have h3 : ((g y) ^ 2 + m ^ 2) ^ 2 ≤ 2 * ((g y) ^ 4 + m ^ 4) := by
      nlinarith [sq_nonneg ((g y) ^ 2 - m ^ 2)]
    have : (u y) ^ 4 = ((g y - m) ^ 2) ^ 2 := by ring
    linarith
  have hu4_int : Integrable (fun y ↦ (u y) ^ 4) ν :=
    ((hg4.add (integrable_const (m ^ 4))).const_mul 8).mono'
      (hu_meas.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt y)
  have hu0 : ∫ y, u y ∂ν = 0 := by
    rw [integral_sub hg1 (integrable_const m), integral_const]; simp [m]
  have hu2_le : ∫ y, (u y) ^ 2 ∂ν ≤ ∫ y, (g y) ^ 2 ∂ν := by
    have hexp : (fun y ↦ (u y) ^ 2) = fun y ↦ ((g y) ^ 2 - 2 * m * g y) + m ^ 2 := by
      funext y; ring
    rw [hexp, integral_add (f := fun y ↦ (g y) ^ 2 - 2 * m * g y) (g := fun _ ↦ m ^ 2)
        (hg2.sub (hg1.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun y ↦ (g y) ^ 2) (g := fun y ↦ 2 * m * g y)
        hg2 (hg1.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]; nlinarith [sq_nonneg m]
  have hu2_sq : (∫ y, (u y) ^ 2 ∂ν) ^ 2 ≤ C := by
    have hnn : 0 ≤ ∫ y, (u y) ^ 2 ∂ν := integral_nonneg fun y ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ y, (g y) ^ 2 ∂ν := integral_nonneg fun y ↦ sq_nonneg _
    nlinarith
  have hu4_le : ∫ y, (u y) ^ 4 ∂ν ≤ 16 * C := by
    have hmono := integral_mono hu4_int ((hg4.add (integrable_const (m ^ 4))).const_mul 8) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (f := fun y ↦ (g y) ^ 4) (g := fun _ ↦ m ^ 4)
      hg4 (integrable_const (m ^ 4)), integral_const] at hmono
    simp only [probReal_univ, one_smul] at hmono; linarith
  exact ⟨hu4_int, hu0, hu2_sq, hu4_le⟩

private lemma integrable_pi_prod_of_integrable {Y : Type*} [MeasurableSpace Y]
    {n : ℕ} {ν : Fin (n + 1) → Measure Y} [∀ i, IsProbabilityMeasure (ν i)]
    {φ : Fin (n + 1) → Y → ℝ} (hφ : ∀ i, Integrable (φ i) (ν i)) :
    Integrable (fun y : Fin (n + 1) → Y ↦ ∏ i, φ i (y i)) (Measure.pi ν) := by
  have hsm : AEStronglyMeasurable (fun y : Fin (n + 1) → Y ↦ ∏ i, φ i (y i)) (Measure.pi ν) :=
    (Finset.aestronglyMeasurable_prod (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦
      (hφ i).aestronglyMeasurable.comp_measurePreserving (measurePreserving_eval ν i)).congr
      (ae_of_all _ fun y ↦ by simp [Finset.prod_apply])
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun y : Fin (n + 1) → Y ↦ ‖∏ i, φ i (y i)‖ₑ) = fun y ↦ ∏ i, ‖φ i (y i)‖ₑ := by
    funext y; rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simp only [ofReal_norm]
  rw [hnorm, TauCeti.lintegral_fintype_prod_eq_prod₀ ν (fun i ↦ (hφ i).aestronglyMeasurable.eNorm)]
  exact ENNReal.prod_lt_top fun i _ ↦ (hφ i).2

private lemma integral_pi_quadruple {Y : Type*} [MeasurableSpace Y]
    {n : ℕ} {ν : Fin (n + 1) → Measure Y} [∀ i, IsProbabilityMeasure (ν i)]
    {u : Fin (n + 1) → Y → ℝ}
    (hu_meas : ∀ i, Measurable (u i))
    (hu4 : ∀ i, Integrable (fun z ↦ (u i z) ^ 4) (ν i))
    (hu0 : ∀ i, ∫ z, u i z ∂(ν i) = 0)
    (i j k l : Fin (n + 1)) :
    Integrable (fun y : Fin (n + 1) → Y ↦ u i (y i) * u j (y j) * u k (y k) * u l (y l))
      (Measure.pi ν) ∧
    ∫ y : Fin (n + 1) → Y, u i (y i) * u j (y j) * u k (y k) * u l (y l) ∂(Measure.pi ν) =
      if i = j ∧ j = k ∧ k = l then ∫ z, (u i z) ^ 4 ∂(ν i)
      else if (i = j ∧ k = l ∧ i ≠ k) then
        (∫ z, (u i z) ^ 2 ∂(ν i)) * (∫ z, (u k z) ^ 2 ∂(ν k))
      else if (i = k ∧ j = l ∧ i ≠ j) then
        (∫ z, (u i z) ^ 2 ∂(ν i)) * (∫ z, (u j z) ^ 2 ∂(ν j))
      else if (i = l ∧ j = k ∧ i ≠ j) then
        (∫ z, (u i z) ^ 2 ∂(ν i)) * (∫ z, (u j z) ^ 2 ∂(ν j))
      else 0 := by
  let cnt : Fin (n + 1) → ℕ := fun m ↦
    (if m = i then 1 else 0) + (if m = j then 1 else 0) +
    (if m = k then 1 else 0) + (if m = l then 1 else 0)
  have hprod : (fun y : Fin (n + 1) → Y ↦ u i (y i) * u j (y j) * u k (y k) * u l (y l)) =
      fun y ↦ ∏ m : Fin (n + 1), (u m (y m)) ^ (cnt m) := by
    funext y
    simp only [cnt, pow_add, Finset.prod_mul_distrib]
    have hsingle : ∀ a : Fin (n + 1),
        ∏ m : Fin (n + 1), (u m (y m)) ^ (if m = a then 1 else 0) = u a (y a) := fun a ↦ by
      rw [Finset.prod_eq_single a (fun b _ hba ↦ by simp [hba])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
    rw [hsingle i, hsingle j, hsingle k, hsingle l]
  have hint_m : ∀ m : Fin (n + 1), Integrable (fun z ↦ (u m z) ^ (cnt m)) (ν m) := by
    intro m
    obtain ⟨h1, h2, h3⟩ := integrable_pow_of_four (hu_meas m) (hu4 m)
    have hle4 : cnt m ≤ 4 := by dsimp only [cnt]; split_ifs <;> omega
    have : cnt m = 0 ∨ cnt m = 1 ∨ cnt m = 2 ∨ cnt m = 3 ∨ cnt m = 4 := by omega
    rcases this with hc | hc | hc | hc | hc
    · simp [hc]
    · simpa [hc] using h1
    · simpa [hc] using h2
    · simpa [hc] using h3
    · simpa [hc] using hu4 m
  rw [hprod]
  refine ⟨integrable_pi_prod_of_integrable hint_m, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun m z ↦ (u m z) ^ cnt m)]
  have hone : ∀ m : Fin (n + 1), cnt m = 0 → ∫ z, (u m z) ^ (cnt m) ∂(ν m) = 1 :=
    fun m hm ↦ by simp [hm]
  have hpair : ∀ a b : Fin (n + 1), a ≠ b → cnt a = 2 → cnt b = 2 →
      (∀ m, m ≠ a → m ≠ b → cnt m = 0) →
      ∏ m : Fin (n + 1), ∫ z, (u m z) ^ (cnt m) ∂(ν m) =
        (∫ z, (u a z) ^ 2 ∂(ν a)) * (∫ z, (u b z) ^ 2 ∂(ν b)) := by
    intro a b hab hca hcb hother
    have hsub : ∏ m : Fin (n + 1), ∫ z, (u m z) ^ (cnt m) ∂(ν m) =
        ∏ m ∈ ({a, b} : Finset (Fin (n + 1))), ∫ z, (u m z) ^ (cnt m) ∂(ν m) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hone m (hother m hm.1 hm.2)
    rw [hsub, Finset.prod_pair hab, hca, hcb]
  split_ifs with hA hB hC hD
  · rcases hA with ⟨rfl, rfl, rfl⟩
    rw [Finset.prod_eq_single i (fun b _ hbi ↦ hone b (by simp [cnt, hbi]))
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    have : cnt i = 4 := by simp [cnt]
    rw [this]
  · rcases hB with ⟨rfl, rfl, hik⟩
    exact hpair i k hik (by simp [cnt, hik]) (by simp [cnt, hik.symm])
      (fun m hmi hmk ↦ by simp [cnt, hmi, hmk])
  · rcases hC with ⟨rfl, rfl, hij⟩
    exact hpair i j hij (by simp [cnt, hij]) (by simp [cnt, hij.symm])
      (fun m hmi hmj ↦ by simp [cnt, hmi, hmj])
  · rcases hD with ⟨rfl, rfl, hij⟩
    exact hpair i j hij (by simp [cnt, hij]) (by simp [cnt, hij.symm])
      (fun m hmi hmj ↦ by simp [cnt, hmi, hmj])
  · have hex : ∃ m : Fin (n + 1), cnt m = 1 := by
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · subst hik
          have hil : i ≠ l := fun h ↦ hA ⟨rfl, rfl, h⟩
          exact ⟨l, by simp [cnt, hil.symm]⟩
        · have hkl : k ≠ l := fun h ↦ hB ⟨rfl, h, hik⟩
          by_cases hil : i = l
          · subst hil; exact ⟨k, by simp [cnt, Ne.symm hik]⟩
          · exact ⟨k, by simp [cnt, Ne.symm hik, hkl]⟩
      · by_cases hik : i = k
        · subst hik
          have hjl : j ≠ l := fun h ↦ hC ⟨rfl, h, hij⟩
          by_cases hil : i = l
          · subst hil; exact ⟨j, by simp [cnt, Ne.symm hij]⟩
          · exact ⟨j, by simp [cnt, Ne.symm hij, hjl]⟩
        · by_cases hil : i = l
          · subst hil
            have hjk : j ≠ k := fun h ↦ hD ⟨rfl, h, hij⟩
            exact ⟨j, by simp [cnt, Ne.symm hij, hjk]⟩
          · exact ⟨i, by simp [cnt, hij, hik, hil]⟩
    obtain ⟨m, hm⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm, hu0 m])

/-- Fourth-moment $O(1/n^2)$ concentration bound for the empirical average of independent
(not necessarily identically distributed) observations under any finite product probability
measure `Measure.pi ν`. -/
theorem pi_measureReal_abs_avg_sub_le {Y : Type*} [MeasurableSpace Y]
    {n : ℕ} {ν : Fin (n + 1) → Measure Y} [∀ i, IsProbabilityMeasure (ν i)]
    {g : Y → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hg_meas : Measurable g)
    (hg4 : ∀ i, Integrable (fun z ↦ (g z) ^ 4) (ν i))
    (hC : ∀ i, ∫ z, (g z) ^ 4 ∂(ν i) ≤ C) :
    (Measure.pi ν).real
      {y : Fin (n + 1) → Y |
        ε < |((n + 1 : ℝ)⁻¹ * ∑ i, g (y i)) - ((n + 1 : ℝ)⁻¹ * ∑ i, ∫ z, g z ∂(ν i))|} ≤
      19 * C / (((n + 1 : ℝ) ^ 2) * ε ^ 4) := by
  have hC_nn : 0 ≤ C := le_trans (integral_nonneg fun z ↦ by positivity) (hC 0)
  let u : Fin (n + 1) → Y → ℝ := fun i z ↦ g z - ∫ w, g w ∂(ν i)
  have hu_meas : ∀ i, Measurable (u i) := fun i ↦ hg_meas.sub measurable_const
  have hu_props := fun i ↦ centered_fourth_moment_bounds hg_meas (hg4 i) (hC i)
  have hquad := fun i j k l ↦ integral_pi_quadruple hu_meas (fun i ↦ (hu_props i).1)
    (fun i ↦ (hu_props i).2.1) i j k l
  have hsum4_eq : (fun y : Fin (n + 1) → Y ↦ (∑ i, u i (y i)) ^ 4) =
      fun y ↦ ∑ i, ∑ j, ∑ k, ∑ l, u i (y i) * u j (y j) * u k (y k) * u l (y l) := by
    funext y
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_sum4 : Integrable (fun y : Fin (n + 1) → Y ↦ (∑ i, u i (y i)) ^ 4) (Measure.pi ν) := by
    rw [hsum4_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hquad i j k l).1
  have hbound_sum4 : ∫ y : Fin (n + 1) → Y, (∑ i, u i (y i)) ^ 4 ∂(Measure.pi ν) ≤
      19 * C * ((n + 1 : ℝ) ^ 2) := by
    rw [hsum4_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hquad i j k l).1]
    have hstep : ∀ i : Fin (n + 1),
        ∫ y : Fin (n + 1) → Y,
          (∑ j, ∑ k, ∑ l, u i (y i) * u j (y j) * u k (y k) * u l (y l)) ∂(Measure.pi ν) =
        ∑ j, ∑ k, ∑ l,
          ∫ y : Fin (n + 1) → Y, u i (y i) * u j (y j) * u k (y k) * u l (y l) ∂(Measure.pi ν) := by
      intro i
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ (hquad i j k l).1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hquad i j k l).1]
      refine Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ (hquad i j k l).1
    simp_rw [hstep, (hquad _ _ _ _).2]
    have hprod_le : ∀ a b : Fin (n + 1),
        (∫ z, (u a z) ^ 2 ∂(ν a)) * (∫ z, (u b z) ^ 2 ∂(ν b)) ≤ C := fun a b ↦ by
      nlinarith [(hu_props a).2.2.1, (hu_props b).2.2.1,
        sq_nonneg ((∫ z, (u a z) ^ 2 ∂(ν a)) - (∫ z, (u b z) ^ 2 ∂(ν b)))]
    have hterm_le : ∀ i j k l : Fin (n + 1),
        (if i = j ∧ j = k ∧ k = l then ∫ z, (u i z) ^ 4 ∂(ν i)
         else if i = j ∧ k = l ∧ i ≠ k then
           (∫ z, (u i z) ^ 2 ∂(ν i)) * (∫ z, (u k z) ^ 2 ∂(ν k))
         else if i = k ∧ j = l ∧ i ≠ j then
           (∫ z, (u i z) ^ 2 ∂(ν i)) * (∫ z, (u j z) ^ 2 ∂(ν j))
         else if i = l ∧ j = k ∧ i ≠ j then
           (∫ z, (u i z) ^ 2 ∂(ν i)) * (∫ z, (u j z) ^ 2 ∂(ν j))
         else 0) ≤
        (if i = j ∧ j = k ∧ k = l then 16 * C else 0) +
        (if i = j ∧ k = l then C else 0) +
        (if i = k ∧ j = l then C else 0) +
        (if i = l ∧ j = k then C else 0) := fun i j k l ↦ by
      have hnn1 : 0 ≤ if i = j ∧ j = k ∧ k = l then 16 * C else 0 := by split_ifs <;> linarith
      have hnn2 : 0 ≤ if i = j ∧ k = l then C else 0 := by split_ifs <;> linarith
      have hnn3 : 0 ≤ if i = k ∧ j = l then C else 0 := by split_ifs <;> linarith
      have hnn4 : 0 ≤ if i = l ∧ j = k then C else 0 := by split_ifs <;> linarith
      by_cases h1 : i = j ∧ j = k ∧ k = l
      · simp only [eq_true h1, ↓reduceIte]; linarith [(hu_props i).2.2.2]
      · simp only [eq_false h1, ↓reduceIte]
        by_cases h2 : i = j ∧ k = l ∧ i ≠ k
        · simp only [eq_true h2, eq_true (And.intro h2.1 h2.2.1), ↓reduceIte]
          linarith [hprod_le i k]
        · simp only [eq_false h2, ↓reduceIte]
          by_cases h3 : i = k ∧ j = l ∧ i ≠ j
          · simp only [eq_true h3, eq_true (And.intro h3.1 h3.2.1), ↓reduceIte]
            linarith [hprod_le i j]
          · simp only [eq_false h3, ↓reduceIte]
            by_cases h4 : i = l ∧ j = k ∧ i ≠ j
            · simp only [eq_true h4, eq_true (And.intro h4.1 h4.2.1), ↓reduceIte]
              linarith [hprod_le i j]
            · simp only [eq_false h4, ↓reduceIte]; linarith
    have hite : ∀ {p : Prop} [Decidable p] (φ : Fin (n + 1) → ℝ),
        (∑ x : Fin (n + 1), if p then φ x else 0) = if p then ∑ x, φ x else 0 := fun φ ↦ by
      split_ifs <;> simp
    calc ∑ i, ∑ j, ∑ k, ∑ l, _
        ≤ ∑ i, ∑ j, ∑ k, ∑ l,
            ((if i = j ∧ j = k ∧ k = l then 16 * C else 0) +
             (if i = j ∧ k = l then C else 0) +
             (if i = k ∧ j = l then C else 0) +
             (if i = l ∧ j = k then C else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm_le i j k l
      _ = (n + 1 : ℝ) * (16 * C) + 3 * ((n + 1 : ℝ) ^ 2 * C) := by
          simp only [Finset.sum_add_distrib, ite_and, hite, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring
      _ ≤ 19 * C * ((n + 1 : ℝ) ^ 2) := by
          have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hn2 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
          have h16 : (n + 1 : ℝ) * (16 * C) ≤ (n + 1 : ℝ) ^ 2 * (16 * C) :=
            mul_le_mul_of_nonneg_right hn2 (by positivity)
          linarith
  have hsub : {y : Fin (n + 1) → Y |
        ε < |((n + 1 : ℝ)⁻¹ * ∑ i, g (y i)) - ((n + 1 : ℝ)⁻¹ * ∑ i, ∫ z, g z ∂(ν i))|} ⊆
      {y : Fin (n + 1) → Y | (((n + 1 : ℝ) * ε) ^ 4) ≤ (∑ i, u i (y i)) ^ 4} := by
    intro y hy
    change ε < |((n + 1 : ℝ)⁻¹ * ∑ i, g (y i)) - ((n + 1 : ℝ)⁻¹ * ∑ i, ∫ z, g z ∂(ν i))| at hy
    change (((n + 1 : ℝ) * ε) ^ 4) ≤ (∑ i, u i (y i)) ^ 4
    have hdiff : ((n + 1 : ℝ)⁻¹ * ∑ i, g (y i)) - ((n + 1 : ℝ)⁻¹ * ∑ i, ∫ z, g z ∂(ν i)) =
        (n + 1 : ℝ)⁻¹ * ∑ i, u i (y i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, abs_mul, abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity)] at hy
    have hgt : (n + 1 : ℝ) * ε < |∑ i, u i (y i)| := by
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have := mul_lt_mul_of_pos_left hy hpos
      rwa [mul_inv_cancel_left₀ (ne_of_gt hpos)] at this
    rw [← abs_pow_four_eq (∑ i, u i (y i))]
    exact pow_le_pow_left₀ (by positivity) (le_of_lt hgt) 4
  have hmarkov : (((n + 1 : ℝ) * ε) ^ 4) *
      (Measure.pi ν).real {y : Fin (n + 1) → Y | (((n + 1 : ℝ) * ε) ^ 4) ≤ (∑ i, u i (y i)) ^ 4} ≤
      ∫ y : Fin (n + 1) → Y, (∑ i, u i (y i)) ^ 4 ∂(Measure.pi ν) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ by positivity) hint_sum4 _
  have hden_pos : (0 : ℝ) < ((n + 1 : ℝ) * ε) ^ 4 := by positivity
  have hle_div : (Measure.pi ν).real
      {y : Fin (n + 1) → Y |
        ε < |((n + 1 : ℝ)⁻¹ * ∑ i, g (y i)) - ((n + 1 : ℝ)⁻¹ * ∑ i, ∫ z, g z ∂(ν i))|} ≤
      (19 * C * ((n + 1 : ℝ) ^ 2)) / (((n + 1 : ℝ) * ε) ^ 4) := by
    rw [le_div_iff₀ hden_pos]
    calc (Measure.pi ν).real _ * ((n + 1 : ℝ) * ε) ^ 4
        ≤ (Measure.pi ν).real {y | ((n + 1 : ℝ) * ε) ^ 4 ≤ (∑ i, u i (y i)) ^ 4} *
            ((n + 1 : ℝ) * ε) ^ 4 :=
          mul_le_mul_of_nonneg_right (measureReal_mono hsub) (le_of_lt hden_pos)
      _ ≤ ∫ y, (∑ i, u i (y i)) ^ 4 ∂(Measure.pi ν) := by linarith
      _ ≤ 19 * C * ((n + 1 : ℝ) ^ 2) := hbound_sum4
  refine hle_div.trans_eq ?_
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  field_simp

/-! ### Deterministic Convergence of Expected Log-Likelihood (Eq. (7), L1270–1292) -/

section LimitSection

variable {Y Ω : Type*} [MeasurableSpace Y] [Nonempty Y]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {μ : Measure Y} {f : Y → Ω → ℝ}

/-- Equation (7) (`GMLE.june.2021.tex`, lines 1270–1292): under Assumptions A1–A5, if
$G_k \Rightarrow G_0$ and $H_k \Rightarrow H_0$ weakly in $\mathcal{P}(\Omega)$, then
$E_{G_k}[\log f_{H_k}(Y)] \to E_{G_0}[\log f_{H_0}(Y)]$. -/
theorem tendsto_expectedLogLik (h : AssumptionsA1toA5 μ f)
    {G_k H_k : ℕ → ProbabilityMeasure Ω} {G₀ H₀ : ProbabilityMeasure Ω}
    (hG : Tendsto G_k atTop (𝓝 G₀)) (hH : Tendsto H_k atTop (𝓝 H₀)) :
    Tendsto
      (fun k ↦ ∫ y, Real.log (mixingDensity f (H_k k) y) ∂(mixtureMeasure μ f (G_k k)))
      atTop
      (𝓝 (∫ y, Real.log (mixingDensity f H₀ y) ∂(mixtureMeasure μ f G₀))) := by
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := h.hA2
  let A : ℝ → Set Y := fun m ↦ {y : Y | logEnvelope f y ≤ m}
  have hA_meas : ∀ m : ℝ, MeasurableSet (A m) :=
    fun m ↦ measurableSet_le h.measurable_logEnvelope measurable_const
  have htail : ∀ (G' G'' : ProbabilityMeasure Ω) (m : ℝ), 0 < m →
      |∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f G'' y)) y
          ∂(mixtureMeasure μ f G') -
       ∫ y, Real.log (mixingDensity f G'' y) ∂(mixtureMeasure μ f G')| ≤ C₄ / m ^ 3 := by
    intro G' G'' m hm
    have : IsProbabilityMeasure (mixtureMeasure μ f G') :=
      h.isProbabilityMeasure_mixtureMeasure G'
    obtain ⟨h4_int, h4_le⟩ := h.integrable_logEnvelope_pow_four_mixture hC₄ G'
    have hlog_int : Integrable (fun y ↦ Real.log (mixingDensity f G'' y))
        (mixtureMeasure μ f G') :=
      (integrable_of_abs_le_dom (h.measurable_mixingDensity G'').log
        (h.abs_log_mixingDensity_le_logEnvelope G'') h4_int).1
    rw [← integral_sub (hlog_int.indicator (hA_meas m)) hlog_int]
    have hdiff : (fun y ↦ (A m).indicator (fun y ↦ Real.log (mixingDensity f G'' y)) y -
          Real.log (mixingDensity f G'' y)) =
        fun y ↦ -(A m)ᶜ.indicator (fun y ↦ Real.log (mixingDensity f G'' y)) y := by
      funext y
      by_cases hy : y ∈ A m
      · simp [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy)]
    rw [hdiff, integral_neg, abs_neg]
    calc |∫ y, (A m)ᶜ.indicator (fun y ↦ Real.log (mixingDensity f G'' y)) y
            ∂(mixtureMeasure μ f G')|
        ≤ ∫ y, |(A m)ᶜ.indicator (fun y ↦ Real.log (mixingDensity f G'' y)) y|
            ∂(mixtureMeasure μ f G') := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              ((A m)ᶜ.indicator fun y ↦ Real.log (mixingDensity f G'' y))
      _ ≤ ∫ y, (logEnvelope f y) ^ 4 / m ^ 3 ∂(mixtureMeasure μ f G') := by
          refine integral_mono (hlog_int.indicator (hA_meas m).compl).abs (h4_int.div_const _)
            fun y ↦ ?_
          by_cases hy : y ∈ A m
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), abs_zero]; positivity
          · rw [Set.indicator_of_mem (Set.mem_compl hy), le_div_iff₀ (pow_pos hm 3)]
            have hm3 : m ^ 3 ≤ (logEnvelope f y) ^ 3 :=
              pow_le_pow_left₀ (le_of_lt hm) (le_of_lt (not_le.mp hy)) 3
            calc |Real.log (mixingDensity f G'' y)| * m ^ 3
                ≤ logEnvelope f y * (logEnvelope f y) ^ 3 :=
                  mul_le_mul (h.abs_log_mixingDensity_le_logEnvelope G'' y) hm3
                    (by positivity) (h.logEnvelope_nonneg y)
              _ = (logEnvelope f y) ^ 4 := by ring
      _ = (∫ y, (logEnvelope f y) ^ 4 ∂(mixtureMeasure μ f G')) / m ^ 3 := integral_div _ _
      _ ≤ C₄ / m ^ 3 := div_le_div_of_nonneg_right h4_le (by positivity)
  have hrewrite : ∀ (G H : ProbabilityMeasure Ω) (m : ℝ),
      ∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f H y)) y ∂(mixtureMeasure μ f G) =
      ∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f H y) *
        (mixingDensity f G y / mixingDensity f G₀ y)) y ∂(mixtureMeasure μ f G₀) := by
    intro G H m
    rw [mixtureMeasure_apply, mixtureMeasure_apply,
      integral_withDensity_eq_integral_toReal_smul (h.measurable_mixingDensity G).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (h.measurable_mixingDensity G₀).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; funext y
    rw [ENNReal.toReal_ofReal (le_of_lt (h.mixingDensity_pos G y)),
      ENNReal.toReal_ofReal (le_of_lt (h.mixingDensity_pos G₀ y)), smul_eq_mul, smul_eq_mul]
    by_cases hy : y ∈ A m
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hpos := ne_of_gt (h.mixingDensity_pos G₀ y); field_simp
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]
  have htrunc_tendsto : ∀ m : ℝ, 0 < m →
      Tendsto (fun k ↦ ∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f (H_k k) y)) y
          ∂(mixtureMeasure μ f (G_k k)))
        atTop
        (𝓝 (∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f H₀ y)) y
          ∂(mixtureMeasure μ f G₀))) := by
    intro m hm
    have : IsProbabilityMeasure (mixtureMeasure μ f G₀) :=
      h.isProbabilityMeasure_mixtureMeasure G₀
    simp_rw [hrewrite _ _ m]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ m * Real.exp (2 * m))
      (fun k ↦ (((h.measurable_mixingDensity (H_k k)).log.mul
        ((h.measurable_mixingDensity (G_k k)).div (h.measurable_mixingDensity G₀))).indicator
          (hA_meas m)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hy : y ∈ A m
      · rw [Set.indicator_of_mem hy, abs_mul]
        have hy_le : logEnvelope f y ≤ m := hy
        have hrat_nn : 0 ≤ mixingDensity f (G_k k) y / mixingDensity f G₀ y :=
          div_nonneg (le_of_lt (h.mixingDensity_pos (G_k k) y))
            (le_of_lt (h.mixingDensity_pos G₀ y))
        have hrat_le : mixingDensity f (G_k k) y / mixingDensity f G₀ y ≤ Real.exp (2 * m) := by
          calc mixingDensity f (G_k k) y / mixingDensity f G₀ y
              ≤ Real.exp m / Real.exp (-m) :=
                div_le_div₀ (Real.exp_nonneg _)
                  ((h.mixingDensity_le_exp_logEnvelope (G_k k) y).trans (Real.exp_le_exp.mpr hy_le))
                  (Real.exp_pos _)
                  ((Real.exp_le_exp.mpr (neg_le_neg hy_le)).trans
                    (h.exp_neg_logEnvelope_le_mixingDensity G₀ y))
            _ = Real.exp (m - -m) := (Real.exp_sub m (-m)).symm
            _ = Real.exp (2 * m) := by ring_nf
        rw [abs_of_nonneg hrat_nn]
        exact mul_le_mul ((h.abs_log_mixingDensity_le_logEnvelope (H_k k) y).trans hy_le)
          hrat_le hrat_nn (le_of_lt hm)
      · rw [Set.indicator_of_notMem hy, abs_zero]; positivity
    · by_cases hy : y ∈ A m
      · simp only [Set.indicator_of_mem hy]
        have h1 : Tendsto (fun k ↦ Real.log (mixingDensity f (H_k k) y)) atTop
            (𝓝 (Real.log (mixingDensity f H₀ y))) :=
          (Real.continuousAt_log (ne_of_gt (h.mixingDensity_pos H₀ y))).tendsto.comp
            (((h.continuous_mixingDensity y).tendsto H₀).comp hH)
        have h2 : Tendsto (fun k ↦ mixingDensity f (G_k k) y / mixingDensity f G₀ y) atTop
            (𝓝 (mixingDensity f G₀ y / mixingDensity f G₀ y)) :=
          (((h.continuous_mixingDensity y).tendsto G₀).comp hG).div_const (mixingDensity f G₀ y)
        exact h1.mul h2
      · simp only [Set.indicator_of_notMem hy]; exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m : ℝ := max 1 (4 * C₄ / ε + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm3_ge : m ≤ m ^ 3 := by nlinarith
  have htail_lt : C₄ / m ^ 3 < ε / 3 := by
    have h4 : 4 * C₄ / ε < m ^ 3 := by linarith [le_max_right (1 : ℝ) (4 * C₄ / ε + 1)]
    rw [div_lt_iff₀ (pow_pos hm_pos 3)]
    linarith [(div_lt_iff₀ hε).mp h4]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (htrunc_tendsto m hm_pos)) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hmid : |∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f (H_k k) y)) y
        ∂(mixtureMeasure μ f (G_k k)) -
      ∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f H₀ y)) y
        ∂(mixtureMeasure μ f G₀)| < ε / 3 := by
    simpa [Real.dist_eq] using hN k hk
  have ht1 := htail (G_k k) (H_k k) m hm_pos
  have ht2 := htail G₀ H₀ m hm_pos
  rw [abs_sub_comm] at ht1
  have h1 := abs_sub_le
    (∫ y, Real.log (mixingDensity f (H_k k) y) ∂(mixtureMeasure μ f (G_k k)))
    (∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f (H_k k) y)) y
      ∂(mixtureMeasure μ f (G_k k)))
    (∫ y, Real.log (mixingDensity f H₀ y) ∂(mixtureMeasure μ f G₀))
  have h2 := abs_sub_le
    (∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f (H_k k) y)) y
      ∂(mixtureMeasure μ f (G_k k)))
    (∫ y, (A m).indicator (fun y ↦ Real.log (mixingDensity f H₀ y)) y
      ∂(mixtureMeasure μ f G₀))
    (∫ y, Real.log (mixingDensity f H₀ y) ∂(mixtureMeasure μ f G₀))
  linarith

/-! ### Uniform Strong Law of Large Numbers (Eq. (11), L1313–1358) -/

private lemma bddAbove_logLik_dev (h : AssumptionsA1toA5 μ f)
    {n : ℕ} (θ : Fin (n + 1) → Ω) (y : Fin (n + 1) → Y) :
    BddAbove (Set.range fun G : ProbabilityMeasure Ω ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i))) -
        ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure θ))|) := by
  obtain ⟨C₄, _, hC₄⟩ := h.hA2
  have : IsProbabilityMeasure (mixtureMeasure μ f (empiricalMeasure θ)) :=
    h.isProbabilityMeasure_mixtureMeasure (empiricalMeasure θ)
  obtain ⟨h4_int, _⟩ := h.integrable_logEnvelope_pow_four_mixture hC₄ (empiricalMeasure θ)
  have henv_int : Integrable (logEnvelope f) (mixtureMeasure μ f (empiricalMeasure θ)) :=
    (integrable_pow_of_four h.measurable_logEnvelope h4_int).1
  refine ⟨((n + 1 : ℝ)⁻¹ * ∑ i, logEnvelope f (y i)) +
      ∫ z, logEnvelope f z ∂(mixtureMeasure μ f (empiricalMeasure θ)), ?_⟩
  rintro _ ⟨G, rfl⟩
  have hlog_int : Integrable (fun z ↦ Real.log (mixingDensity f G z))
      (mixtureMeasure μ f (empiricalMeasure θ)) :=
    (integrable_of_abs_le_dom (h.measurable_mixingDensity G).log
      (h.abs_log_mixingDensity_le_logEnvelope G) h4_int).1
  have h1 : |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i)))| ≤
      (n + 1 : ℝ)⁻¹ * ∑ i, logEnvelope f (y i) := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ h.abs_log_mixingDensity_le_logEnvelope G (y i))) (by positivity)
  have h2 : |∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure θ))| ≤
      ∫ z, logEnvelope f z ∂(mixtureMeasure μ f (empiricalMeasure θ)) := by
    have hn : |∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure θ))| ≤
        ∫ z, |Real.log (mixingDensity f G z)| ∂(mixtureMeasure μ f (empiricalMeasure θ)) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun z ↦ Real.log (mixingDensity f G z))
    exact hn.trans (integral_mono hlog_int.abs henv_int (h.abs_log_mixingDensity_le_logEnvelope G))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma ae_tendsto_uniform_logLik_of_pi {S : Type*} [MeasurableSpace S]
    (h : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (ν : (n : ℕ) → Fin (n + 1) → Measure Y)
    (hν_prob : ∀ n i, IsProbabilityMeasure (ν n i))
    (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y) (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = Measure.pi (ν n))
    {C₄ : ℝ} (hC₄_nn : 0 ≤ C₄)
    (hν4 : ∀ n i, Integrable (fun y ↦ (logEnvelope f y) ^ 4) (ν n i) ∧
      ∫ y, (logEnvelope f y) ^ 4 ∂(ν n i) ≤ C₄)
    (hν_avg : ∀ (n : ℕ) (g : Y → ℝ), Measurable g → (∀ y, |g y| ≤ logEnvelope f y) →
      ((n + 1 : ℝ)⁻¹ * ∑ i, ∫ z, g z ∂(ν n i)) =
        ∫ z, g z ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ⨆ G : ProbabilityMeasure Ω,
        |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (Y_arr n ω i))) -
          ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|)
      atTop (𝓝 0) := by
  have : ∀ n i, IsProbabilityMeasure (ν n i) := hν_prob
  have hcomp_prob : CompactSpace (ProbabilityMeasure Ω) :=
    MeasureTheory.compactSpace_iff_compactSpace_probabilityMeasure.mp ‹CompactSpace Ω›
  have hne_prob : Nonempty (ProbabilityMeasure Ω) := let ⟨θ₀⟩ := ‹Nonempty Ω›; ⟨diracProba θ₀⟩
  obtain ⟨C₄', _, hC₄'⟩ := h.hA2
  let D : (n : ℕ) → (Fin (n + 1) → Y) → ProbabilityMeasure Ω → ℝ := fun n y G ↦
    |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i))) -
      ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|
  have hae_eps : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (⨆ G : ProbabilityMeasure Ω, D n (Y_arr n ω) G) ≤ ε := by
    intro ε hε
    set C : ℝ := max C₄ C₄'
    have hC_nn : 0 ≤ C := le_trans hC₄_nn (le_max_left _ _)
    set M : ℝ := max 1 (16 * C / ε + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hM3_ge : M ≤ M ^ 3 := by nlinarith
    have hM3 : C / M ^ 3 ≤ ε / 16 := by
      have h16 : 16 * C / ε < M ^ 3 := by linarith [le_max_right (1 : ℝ) (16 * C / ε + 1)]
      rw [div_le_iff₀ (pow_pos hM_pos 3)]; linarith [(div_lt_iff₀ hε).mp h16]
    set δ : ℝ := ε / 8
    have hδ : 0 < δ := by positivity
    let U : ProbabilityMeasure Ω → Set (ProbabilityMeasure Ω) := fun G₀ ↦
      {G : ProbabilityMeasure Ω |
        (⨆ y : Y, |logTrunc M (mixingDensity f G y) - logTrunc M (mixingDensity f G₀ y)|) < δ}
    have hU_cover : (Set.univ : Set (ProbabilityMeasure Ω)) ⊆ ⋃ G₀, U G₀ := fun G _ ↦
      Set.mem_iUnion.mpr ⟨G, by
        change (⨆ y : Y, |logTrunc M (mixingDensity f G y) - logTrunc M (mixingDensity f G y)|) < δ
        simp [hδ]⟩
    obtain ⟨s, hs⟩ :=
      isCompact_univ.elim_finite_subcover U (fun G₀ ↦ h.hA5_open G₀ δ hδ M hM_pos) hU_cover
    let TM : Y → ℝ := Set.indicator {y : Y | M ≤ logEnvelope f y} (logEnvelope f)
    have hTM_meas : Measurable TM := h.measurable_logEnvelope.indicator
      (measurableSet_le measurable_const h.measurable_logEnvelope)
    have hTM_nn : ∀ y, 0 ≤ TM y :=
      fun y ↦ Set.indicator_nonneg (fun _ _ ↦ h.logEnvelope_nonneg _) y
    have hTM_le : ∀ y, |TM y| ≤ logEnvelope f y := fun y ↦ by
      rw [abs_of_nonneg (hTM_nn y)]
      exact Set.indicator_le_self' (fun _ _ ↦ h.logEnvelope_nonneg _) y
    have hTM_le_div : ∀ y, TM y ≤ (logEnvelope f y) ^ 4 / M ^ 3 := fun y ↦ by
      dsimp only [TM]; by_cases hy : M ≤ logEnvelope f y
      · rw [Set.indicator_of_mem (show y ∈ {y | M ≤ logEnvelope f y} from hy),
          le_div_iff₀ (pow_pos hM_pos 3)]
        have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hM_pos) hy 3)
          (h.logEnvelope_nonneg y)
        linarith [show logEnvelope f y * (logEnvelope f y) ^ 3 = (logEnvelope f y) ^ 4 by ring]
      · rw [Set.indicator_of_notMem (show y ∉ {y | M ≤ logEnvelope f y} from hy)]; positivity
    have hTM_exp_le : ∀ n : ℕ,
        ∫ z, TM z ∂(mixtureMeasure μ f (empiricalMeasure (θ n))) ≤ ε / 16 := by
      intro n
      have : IsProbabilityMeasure (mixtureMeasure μ f (empiricalMeasure (θ n))) :=
        h.isProbabilityMeasure_mixtureMeasure _
      obtain ⟨h4_int, h4_le⟩ :=
        h.integrable_logEnvelope_pow_four_mixture hC₄' (empiricalMeasure (θ n))
      have hTM_int := (integrable_of_abs_le_dom hTM_meas hTM_le h4_int).1
      calc ∫ z, TM z ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))
          ≤ ∫ z, (logEnvelope f z) ^ 4 / M ^ 3 ∂(mixtureMeasure μ f (empiricalMeasure (θ n))) :=
            integral_mono hTM_int (h4_int.div_const _) hTM_le_div
        _ = (∫ z, (logEnvelope f z) ^ 4 ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))) / M ^ 3 :=
            integral_div _ _
        _ ≤ C / M ^ 3 := div_le_div_of_nonneg_right (h4_le.trans (le_max_right _ _)) (by positivity)
        _ ≤ ε / 16 := hM3
    have htrunc_err : ∀ (G : ProbabilityMeasure Ω) (y : Y),
        |Real.log (mixingDensity f G y) - logTrunc M (mixingDensity f G y)| ≤ TM y := fun G y ↦ by
      have h1 := abs_log_sub_logTrunc_le_indicator (le_of_lt hM_pos)
        (h.abs_log_mixingDensity_le_logEnvelope G y)
      dsimp only [TM]; by_cases hy : M ≤ logEnvelope f y
      · rw [Set.indicator_of_mem (show y ∈ {y | M ≤ logEnvelope f y} from hy)]
        rwa [Set.indicator_of_mem (show logEnvelope f y ∈ {z | M ≤ z} from hy), id_eq] at h1
      · rw [Set.indicator_of_notMem (show y ∉ {y | M ≤ logEnvelope f y} from hy)]
        rwa [Set.indicator_of_notMem (show logEnvelope f y ∉ {z | M ≤ z} from hy)] at h1
    have hcover_pt : ∀ G : ProbabilityMeasure Ω, ∃ G₀ ∈ s, ∀ y : Y,
        |Real.log (mixingDensity f G y) - Real.log (mixingDensity f G₀ y)| ≤ 2 * TM y + δ := by
      intro G; obtain ⟨G₀, hG₀_mem, hG_in⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ G))
      refine ⟨G₀, hG₀_mem, fun y ↦ ?_⟩
      have hbdd : BddAbove (Set.range fun y' : Y ↦
          |logTrunc M (mixingDensity f G y') - logTrunc M (mixingDensity f G₀ y')|) :=
        ⟨2 * M, by rintro _ ⟨y', rfl⟩; exact (abs_sub _ _).trans (by
          linarith [abs_logTrunc_le (le_of_lt hM_pos) (mixingDensity f G y'),
            abs_logTrunc_le (le_of_lt hM_pos) (mixingDensity f G₀ y')])⟩
      have htr : |logTrunc M (mixingDensity f G y) - logTrunc M (mixingDensity f G₀ y)| ≤ δ :=
        le_of_lt (lt_of_le_of_lt (le_ciSup hbdd y) hG_in)
      have h1 := abs_sub_le (Real.log (mixingDensity f G y)) (logTrunc M (mixingDensity f G y))
        (Real.log (mixingDensity f G₀ y))
      have h2 := abs_sub_le (logTrunc M (mixingDensity f G y)) (logTrunc M (mixingDensity f G₀ y))
        (Real.log (mixingDensity f G₀ y))
      rw [abs_sub_comm (logTrunc M (mixingDensity f G₀ y))] at h2
      linarith [htrunc_err G y, htrunc_err G₀ y]
    let E_n : (n : ℕ) → Set (Fin (n + 1) → Y) := fun n ↦
      (⋃ G₀ ∈ s, {y : Fin (n + 1) → Y | ε / 4 < D n y G₀}) ∪
      {y : Fin (n + 1) → Y |
        ε / 8 < |((n + 1 : ℝ)⁻¹ * ∑ i, TM (y i)) -
          ∫ z, TM z ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|}
    have hE_sub : ∀ (n : ℕ) (y : Fin (n + 1) → Y),
        ε < (⨆ G : ProbabilityMeasure Ω, D n y G) → y ∈ E_n n := by
      intro n y hy
      by_contra hnot
      simp only [E_n, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
      have hG0_le : ∀ G₀ ∈ s, D n y G₀ ≤ ε / 4 := fun G₀ hG₀ ↦ not_lt.mp (hnot.1 G₀ hG₀)
      have hTM_dev : |((n + 1 : ℝ)⁻¹ * ∑ i, TM (y i)) -
          ∫ z, TM z ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))| ≤ ε / 8 := not_lt.mp hnot.2
      have : IsProbabilityMeasure (mixtureMeasure μ f (empiricalMeasure (θ n))) :=
        h.isProbabilityMeasure_mixtureMeasure _
      obtain ⟨h4_int, _⟩ := h.integrable_logEnvelope_pow_four_mixture hC₄' (empiricalMeasure (θ n))
      have hTM_int : Integrable TM (mixtureMeasure μ f (empiricalMeasure (θ n))) :=
        (integrable_of_abs_le_dom hTM_meas hTM_le h4_int).1
      have hsup_le : (⨆ G : ProbabilityMeasure Ω, D n y G) ≤ ε := by
        refine ciSup_le fun G ↦ ?_
        obtain ⟨G₀, hG₀_mem, hpt⟩ := hcover_pt G
        set μ_n := mixtureMeasure μ f (empiricalMeasure (θ n))
        have hG_int : Integrable (fun z ↦ Real.log (mixingDensity f G z)) μ_n :=
          (integrable_of_abs_le_dom (h.measurable_mixingDensity G).log
            (h.abs_log_mixingDensity_le_logEnvelope G) h4_int).1
        have hG0_int : Integrable (fun z ↦ Real.log (mixingDensity f G₀ z)) μ_n :=
          (integrable_of_abs_le_dom (h.measurable_mixingDensity G₀).log
            (h.abs_log_mixingDensity_le_logEnvelope G₀) h4_int).1
        have havg_diff :
            |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i))) -
              ((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G₀ (y i)))| ≤
            2 * ((n + 1 : ℝ)⁻¹ * ∑ i, TM (y i)) + δ := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity)]
          calc (n + 1 : ℝ)⁻¹ * |∑ i, (Real.log (mixingDensity f G (y i)) -
                Real.log (mixingDensity f G₀ (y i)))|
              ≤ (n + 1 : ℝ)⁻¹ * ∑ i, (2 * TM (y i) + δ) :=
                mul_le_mul_of_nonneg_left
                  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpt (y i)))
                  (by positivity)
            _ = 2 * ((n + 1 : ℝ)⁻¹ * ∑ i, TM (y i)) + δ := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_add]
                have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
                push_cast; field_simp
        have hint_diff :
            |∫ z, Real.log (mixingDensity f G z) ∂μ_n -
              ∫ z, Real.log (mixingDensity f G₀ z) ∂μ_n| ≤ 2 * (∫ z, TM z ∂μ_n) + δ := by
          rw [← integral_sub hG_int hG0_int]
          calc |∫ z, (Real.log (mixingDensity f G z) - Real.log (mixingDensity f G₀ z)) ∂μ_n|
              ≤ ∫ z, |Real.log (mixingDensity f G z) - Real.log (mixingDensity f G₀ z)| ∂μ_n := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm
                    (fun z ↦ Real.log (mixingDensity f G z) - Real.log (mixingDensity f G₀ z))
            _ ≤ ∫ z, (2 * TM z + δ) ∂μ_n :=
                integral_mono (hG_int.sub hG0_int).abs
                  ((hTM_int.const_mul 2).add (integrable_const δ)) hpt
            _ = 2 * (∫ z, TM z ∂μ_n) + δ := by
                rw [integral_add (hTM_int.const_mul 2) (integrable_const δ), integral_const_mul,
                  integral_const]
                simp
        have hTM_avg_le : (n + 1 : ℝ)⁻¹ * ∑ i, TM (y i) ≤ (∫ z, TM z ∂μ_n) + ε / 8 := by
          linarith [(abs_le.mp hTM_dev).2]
        have htri : D n y G ≤ D n y G₀ +
            |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i))) -
              ((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G₀ (y i)))| +
            |∫ z, Real.log (mixingDensity f G z) ∂μ_n -
              ∫ z, Real.log (mixingDensity f G₀ z) ∂μ_n| := by
          dsimp only [D]
          set a := (n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i))
          set b := (n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G₀ (y i))
          set c := ∫ z, Real.log (mixingDensity f G z) ∂μ_n
          set d := ∫ z, Real.log (mixingDensity f G₀ z) ∂μ_n
          have hsub_eq : a - c = ((b - d) + (a - b)) - (c - d) := by ring
          rw [hsub_eq]
          linarith [abs_sub ((b - d) + (a - b)) (c - d), abs_add_le (b - d) (a - b)]
        have hTM_exp_n : ∫ z, TM z ∂μ_n ≤ ε / 16 := hTM_exp_le n
        dsimp only [δ] at havg_diff hint_diff
        linarith [hG0_le G₀ hG₀_mem]
      linarith
    have hE_meas : ∀ n : ℕ, MeasurableSet (E_n n) := fun n ↦ by
      refine MeasurableSet.union (Finset.measurableSet_biUnion s fun G₀ _ ↦ ?_) ?_
      · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((Finset.measurable_sum _ fun i _ ↦
            ((h.measurable_mixingDensity G₀).log).comp (measurable_pi_apply i)).const_mul _).sub
              measurable_const))
      · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((Finset.measurable_sum _ fun i _ ↦ hTM_meas.comp (measurable_pi_apply i)).const_mul
            _).sub measurable_const))
    set κ : ℝ := (s.card : ℝ) * (19 * C₄ / (ε / 4) ^ 4) + 19 * C₄ / (ε / 8) ^ 4
    have hP_le : ∀ n : ℕ,
        P {ω : S | ε < (⨆ G : ProbabilityMeasure Ω, D n (Y_arr n ω) G)} ≤
        ENNReal.ofReal (κ / ((n + 1 : ℝ) ^ 2)) := by
      intro n
      have hpre : {ω : S | ε < (⨆ G : ProbabilityMeasure Ω, D n (Y_arr n ω) G)} ⊆
          (Y_arr n) ⁻¹' (E_n n) := fun ω hω ↦ hE_sub n (Y_arr n ω) hω
      calc P {ω : S | ε < (⨆ G : ProbabilityMeasure Ω, D n (Y_arr n ω) G)}
          ≤ P ((Y_arr n) ⁻¹' (E_n n)) := measure_mono hpre
        _ = (Measure.pi (ν n)) (E_n n) := by
            rw [← Measure.map_apply (hY_meas n) (hE_meas n), hY_law n]
        _ ≤ (∑ G₀ ∈ s, (Measure.pi (ν n)) {y | ε / 4 < D n y G₀}) +
            (Measure.pi (ν n)) {y | ε / 8 < |((n + 1 : ℝ)⁻¹ * ∑ i, TM (y i)) -
              ∫ z, TM z ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|} :=
            (measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _) le_rfl)
        _ ≤ (∑ _G₀ ∈ s, ENNReal.ofReal (19 * C₄ / (((n + 1 : ℝ) ^ 2) * (ε / 4) ^ 4))) +
            ENNReal.ofReal (19 * C₄ / (((n + 1 : ℝ) ^ 2) * (ε / 8) ^ 4)) := by
            refine add_le_add (Finset.sum_le_sum fun G₀ _ ↦ ?_) ?_
            · have hconc := pi_measureReal_abs_avg_sub_le (ν := ν n)
                (g := fun z ↦ Real.log (mixingDensity f G₀ z)) (C := C₄) (ε := ε / 4)
                (by positivity) (h.measurable_mixingDensity G₀).log
                (fun i ↦ (integrable_of_abs_le_dom (h.measurable_mixingDensity G₀).log
                  (h.abs_log_mixingDensity_le_logEnvelope G₀) (hν4 n i).1).2)
                (fun i ↦ (integral_mono
                  (integrable_of_abs_le_dom (h.measurable_mixingDensity G₀).log
                    (h.abs_log_mixingDensity_le_logEnvelope G₀) (hν4 n i).1).2
                  (hν4 n i).1 fun z ↦ by
                    rw [← abs_pow_four_eq]
                    exact pow_le_pow_left₀ (abs_nonneg _)
                      (h.abs_log_mixingDensity_le_logEnvelope G₀ z) 4).trans (hν4 n i).2)
              rw [hν_avg n _ (h.measurable_mixingDensity G₀).log
                (h.abs_log_mixingDensity_le_logEnvelope G₀)] at hconc
              rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi (ν n)) _)]
              exact ENNReal.ofReal_le_ofReal hconc
            · have hconc := pi_measureReal_abs_avg_sub_le (ν := ν n)
                (g := TM) (C := C₄) (ε := ε / 8) (by positivity) hTM_meas
                (fun i ↦ (integrable_of_abs_le_dom hTM_meas hTM_le (hν4 n i).1).2)
                (fun i ↦ (integral_mono
                  (integrable_of_abs_le_dom hTM_meas hTM_le (hν4 n i).1).2
                  (hν4 n i).1 fun z ↦ by
                    rw [← abs_pow_four_eq]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hTM_le z) 4).trans (hν4 n i).2)
              rw [hν_avg n TM hTM_meas hTM_le] at hconc
              rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi (ν n)) _)]
              exact ENNReal.ofReal_le_ofReal hconc
        _ = ENNReal.ofReal (κ / ((n + 1 : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [κ]
            have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
            have h2 : ε ≠ 0 := ne_of_gt hε
            field_simp
    have hsum_real : Summable (fun n : ℕ ↦ κ / ((n + 1 : ℝ) ^ 2)) := by
      have h2' : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
      simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using h2'.mul_left κ
    have htsum_ne : (∑' n : ℕ, P {ω : S | ε < (⨆ G : ProbabilityMeasure Ω, D n (Y_arr n ω) G)}) ≠
        ∞ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' n : ℕ, κ / ((n + 1 : ℝ) ^ 2)))
        ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
      exact tsum_le_tsum hP_le
    have hbc := measure_limsup_atTop_eq_zero htsum_ne
    rw [ae_iff]; refine measure_mono_null ?_ hbc
    intro ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_eventually, not_le] at hω ⊢
    intro N; obtain ⟨n, hn, hgt⟩ := Filter.frequently_atTop.mp hω N; exact ⟨n, hn, hgt⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (⨆ G : ProbabilityMeasure Ω, D n (Y_arr n ω) G) ≤ ((k : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun k ↦ hae_eps (((k : ℝ) + 1)⁻¹) (by positivity)
  filter_upwards [hae_all] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hnn : 0 ≤ ⨆ G : ProbabilityMeasure Ω, D n (Y_arr n ω) G := by
    obtain ⟨θ₀⟩ := ‹Nonempty Ω›
    exact le_trans (abs_nonneg _)
      (le_ciSup (bddAbove_logLik_dev h (θ n) (Y_arr n ω)) (diracProba θ₀))
  rw [abs_of_nonneg hnn]
  exact (hN n hn).trans_lt (by simpa [one_div] using hk)

/-- Almost sure uniform strong law of large numbers over all mixtures under sampling with
replacement ($G_1^n$). -/
theorem ae_tendsto_uniform_logLik_withReplacement {S : Type*} [MeasurableSpace S]
    (h : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withReplacementMeasure μ f (θ n)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ⨆ G : ProbabilityMeasure Ω,
        |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (Y_arr n ω i))) -
          ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|)
      atTop (𝓝 0) := by
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := h.hA2
  exact ae_tendsto_uniform_logLik_of_pi h θ
    (fun n _ ↦ mixtureMeasure μ f (empiricalMeasure (θ n)))
    (fun n _ ↦ h.isProbabilityMeasure_mixtureMeasure _) Y_arr hY_meas
    (fun n ↦ by simpa [withReplacementMeasure_def] using hY_law n) hC₄_nn
    (fun n _ ↦ h.integrable_logEnvelope_pow_four_mixture hC₄ (empiricalMeasure (θ n)))
    (fun n g _ _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp)

/-- Almost sure uniform strong law of large numbers over all mixtures under sampling without
replacement ($G_2^n$). -/
theorem ae_tendsto_uniform_logLik_withoutReplacement {S : Type*} [MeasurableSpace S]
    (h : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withoutReplacementMeasure μ f (θ n)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ⨆ G : ProbabilityMeasure Ω,
        |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (Y_arr n ω i))) -
          ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|)
      atTop (𝓝 0) := by
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := h.hA2
  exact ae_tendsto_uniform_logLik_of_pi h θ
    (fun n i ↦ densityMeasure μ f (θ n i))
    (fun n i ↦ h.isProbabilityMeasure_densityMeasure (θ n i)) Y_arr hY_meas
    (fun n ↦ by simpa [withoutReplacementMeasure_def] using hY_law n) hC₄_nn
    (fun n i ↦ hC₄ (θ n i))
    (fun n g hg_meas hg_dom ↦ by
      have : ∀ i, IsProbabilityMeasure (densityMeasure μ f (θ n i)) :=
        fun i ↦ h.isProbabilityMeasure_densityMeasure (θ n i)
      have hint : ∀ i, Integrable g (densityMeasure μ f (θ n i)) :=
        fun i ↦ (integrable_of_abs_le_dom hg_meas hg_dom (hC₄ (θ n i)).1).1
      exact (integral_mixtureMeasure_empiricalMeasure h (θ n) hint).2.symm)

/-! ### Appendix Lemma 1 -/

private lemma lemma_one_of_uniform {S : Type*} [MeasurableSpace S]
    (h : AssumptionsA1toA5 μ f) {P : Measure S}
    {θ : (n : ℕ) → Fin (n + 1) → Ω} {Y_arr : (n : ℕ) → S → Fin (n + 1) → Y}
    (hUnif : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ⨆ G : ProbabilityMeasure Ω,
        |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (Y_arr n ω i))) -
          ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|)
      atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {G₀ : ProbabilityMeasure Ω}
    (hG₀ : Tendsto (fun j ↦ empiricalMeasure (θ (φ j))) atTop (𝓝 G₀)) :
    ∀ᵐ ω ∂P,
      (∀ (H_n : ℕ → ProbabilityMeasure Ω) (H₀ : ProbabilityMeasure Ω),
        Tendsto (fun j ↦ H_n (φ j)) atTop (𝓝 H₀) →
        Tendsto (fun j ↦ ((φ j + 1 : ℝ)⁻¹) *
            ∑ i, Real.log (mixingDensity f (H_n (φ j)) (Y_arr (φ j) ω i)))
          atTop (𝓝 (∫ y, Real.log (mixingDensity f H₀ y) ∂(mixtureMeasure μ f G₀)))) ∧
      Tendsto (fun j ↦ ((φ j + 1 : ℝ)⁻¹) *
          ∑ i, Real.log (mixingDensity f (empiricalMeasure (θ (φ j))) (Y_arr (φ j) ω i)))
        atTop (𝓝 (∫ y, Real.log (mixingDensity f G₀ y) ∂(mixtureMeasure μ f G₀))) := by
  filter_upwards [hUnif] with ω hω
  have hpart1 : ∀ (H_n : ℕ → ProbabilityMeasure Ω) (H₀ : ProbabilityMeasure Ω),
      Tendsto (fun j ↦ H_n (φ j)) atTop (𝓝 H₀) →
      Tendsto (fun j ↦ ((φ j + 1 : ℝ)⁻¹) *
          ∑ i, Real.log (mixingDensity f (H_n (φ j)) (Y_arr (φ j) ω i)))
        atTop (𝓝 (∫ y, Real.log (mixingDensity f H₀ y) ∂(mixtureMeasure μ f G₀))) := by
    intro H_n H₀ hH
    have hdiff_abs : Tendsto
        (fun j ↦ |((φ j + 1 : ℝ)⁻¹ *
            ∑ i, Real.log (mixingDensity f (H_n (φ j)) (Y_arr (φ j) ω i))) -
          ∫ z, Real.log (mixingDensity f (H_n (φ j)) z)
            ∂(mixtureMeasure μ f (empiricalMeasure (θ (φ j))))|)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun j ↦ le_ciSup (bddAbove_logLik_dev h (θ (φ j)) (Y_arr (φ j) ω)) (H_n (φ j)))
        (hω.comp hφ)
    have hdiff : Tendsto
        (fun j ↦ ((φ j + 1 : ℝ)⁻¹ *
            ∑ i, Real.log (mixingDensity f (H_n (φ j)) (Y_arr (φ j) ω i))) -
          ∫ z, Real.log (mixingDensity f (H_n (φ j)) z)
            ∂(mixtureMeasure μ f (empiricalMeasure (θ (φ j)))))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff_abs)
    simpa [sub_add_cancel, zero_add] using hdiff.add (tendsto_expectedLogLik h hG₀ hH)
  exact ⟨hpart1, hpart1 (fun n ↦ empiricalMeasure (θ n)) G₀ hG₀⟩

/-- Appendix Lemma 1 under sampling with replacement ($G_1^{n_j}$): parts (i) and (ii) hold
simultaneously almost surely for all (possibly sample-path-dependent) converging sequences
$H_{n_j} \Rightarrow H_0$. -/
theorem lemma_one_withReplacement {S : Type*} [MeasurableSpace S]
    (h : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withReplacementMeasure μ f (θ n))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {G₀ : ProbabilityMeasure Ω}
    (hG₀ : Tendsto (fun j ↦ empiricalMeasure (θ (φ j))) atTop (𝓝 G₀)) :
    ∀ᵐ ω ∂P,
      (∀ (H_n : ℕ → ProbabilityMeasure Ω) (H₀ : ProbabilityMeasure Ω),
        Tendsto (fun j ↦ H_n (φ j)) atTop (𝓝 H₀) →
        Tendsto (fun j ↦ ((φ j + 1 : ℝ)⁻¹) *
            ∑ i, Real.log (mixingDensity f (H_n (φ j)) (Y_arr (φ j) ω i)))
          atTop (𝓝 (∫ y, Real.log (mixingDensity f H₀ y) ∂(mixtureMeasure μ f G₀)))) ∧
      Tendsto (fun j ↦ ((φ j + 1 : ℝ)⁻¹) *
          ∑ i, Real.log (mixingDensity f (empiricalMeasure (θ (φ j))) (Y_arr (φ j) ω i)))
        atTop (𝓝 (∫ y, Real.log (mixingDensity f G₀ y) ∂(mixtureMeasure μ f G₀))) :=
  lemma_one_of_uniform h
    (ae_tendsto_uniform_logLik_withReplacement h θ Y_arr hY_meas hY_law) hφ hG₀

/-- Appendix Lemma 1 under sampling without replacement ($G_2^{n_j}$): parts (i) and (ii) hold
simultaneously almost surely for all (possibly sample-path-dependent) converging sequences
$H_{n_j} \Rightarrow H_0$. -/
theorem lemma_one_withoutReplacement {S : Type*} [MeasurableSpace S]
    (h : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withoutReplacementMeasure μ f (θ n))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {G₀ : ProbabilityMeasure Ω}
    (hG₀ : Tendsto (fun j ↦ empiricalMeasure (θ (φ j))) atTop (𝓝 G₀)) :
    ∀ᵐ ω ∂P,
      (∀ (H_n : ℕ → ProbabilityMeasure Ω) (H₀ : ProbabilityMeasure Ω),
        Tendsto (fun j ↦ H_n (φ j)) atTop (𝓝 H₀) →
        Tendsto (fun j ↦ ((φ j + 1 : ℝ)⁻¹) *
            ∑ i, Real.log (mixingDensity f (H_n (φ j)) (Y_arr (φ j) ω i)))
          atTop (𝓝 (∫ y, Real.log (mixingDensity f H₀ y) ∂(mixtureMeasure μ f G₀)))) ∧
      Tendsto (fun j ↦ ((φ j + 1 : ℝ)⁻¹) *
          ∑ i, Real.log (mixingDensity f (empiricalMeasure (θ (φ j))) (Y_arr (φ j) ω i)))
        atTop (𝓝 (∫ y, Real.log (mixingDensity f G₀ y) ∂(mixtureMeasure μ f G₀))) :=
  lemma_one_of_uniform h
    (ae_tendsto_uniform_logLik_withoutReplacement h θ Y_arr hY_meas hY_law) hφ hG₀

end LimitSection

end Papers.arxiv_2107_09296

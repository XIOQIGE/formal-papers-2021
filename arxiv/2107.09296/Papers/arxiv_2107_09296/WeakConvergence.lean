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

public import Papers.arxiv_2107_09296.Defs
public import Papers.arxiv_2107_09296.TriangularUniformSLLN
public import Papers.arxiv_2107_09296.PoissonIdentifiability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Triangular-Array Weak Convergence, Compound Decision, and Non-Vacuity (`arXiv:2107.09296`)

This module formalizes Section 3.3 Theorem 4, the strict Gibbs inequality
and uniqueness of the population log-likelihood maximizer under Assumptions A1–A5, the Compound
Decision Remark on posterior mean convergence, and a genuine non-vacuity witness for
`AssumptionsA1toA5` given by the 1D Poisson family on the compact interval $[1, 2]$, from Eitan
Greenshtein and Ya'acov Ritov, *Generalized maximum likelihood estimation of the mean of
parameters of mixtures, with applications to sampling* (`arXiv:2107.09296`). All results are
proved under standard Lean axioms.

## Main Definitions and Results

* `expectedLogLik_le_self` and `eq_of_expectedLogLik_eq_self`: Gibbs inequality and strict
  uniqueness of the maximizer of $H \mapsto E_{G_0}[\log f_H(Y)]$ under Assumptions A1–A5.
* `tendsto_sub_integral_of_uniform_logLik`: deterministic subsequence-extraction core proving
  weak convergence $\int \varphi\, d\hat{G}^n - \int \varphi\, dG^n \to 0$ on every sample path
  satisfying the uniform strong law of large numbers.
* `theorem_weak_convergence_withoutReplacement`,
  `theorem_weak_convergence_withoutReplacement_of_continuous`,
  `theorem_weak_convergence_withReplacement`, and
  `theorem_weak_convergence_withReplacement_of_continuous`: Theorem 4 under both fixed-parameter
  sampling without replacement ($G_2^n$) and i.i.d. sampling with replacement ($G_1^n$).
* `remark_compound_decision_posterior_convergence` and
  `remark_compound_decision_posterior_convergence_fixed`: Section 3.3 Compound Decision Remark on
  convergence of plug-in posterior expectations $E_{G^n}(\eta(\theta) \mid Y) -
  E_{\hat{G}^n}(\eta(\theta) \mid Y) \to 0$.
* `compactPoissonKernel` and `assumptionsA1toA5_compactPoisson`: genuine non-vacuity witness for
  `AssumptionsA1toA5` on $\Omega = [1, 2]$ with counting measure on $\mathbb{N}$.
-/

public section

namespace Papers.arxiv_2107_09296

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators

/-! ### Strict Gibbs Inequality and Uniqueness of Maximizer (Lines 822–835) -/

section GibbsAndWeakConvergence

variable {Y Ω : Type*} [MeasurableSpace Y] [Nonempty Y]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {μ : Measure Y} {f : Y → Ω → ℝ}

private lemma integrable_and_integral_mixingDensity (hA : AssumptionsA1toA5 μ f)
    (G : ProbabilityMeasure Ω) :
    Integrable (mixingDensity f G) μ ∧ ∫ y, mixingDensity f G y ∂μ = 1 := by
  have hprob : IsProbabilityMeasure (mixtureMeasure μ f G) :=
    hA.isProbabilityMeasure_mixtureMeasure G
  have hlint : ∫⁻ y, ENNReal.ofReal (mixingDensity f G y) ∂μ = 1 := by
    have huniv : (mixtureMeasure μ f G) Set.univ = 1 := measure_univ
    rwa [mixtureMeasure_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      at huniv
  have hint : Integrable (mixingDensity f G) μ := by
    refine ⟨(hA.measurable_mixingDensity G).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun y ↦ ‖mixingDensity f G y‖ₑ) =
        fun y ↦ ENNReal.ofReal (mixingDensity f G y) := by
      funext y
      rw [Real.eNorm_eq_ofReal (le_of_lt (hA.mixingDensity_pos G y))]
    rw [hnorm, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ ∫ y, mixingDensity f G y ∂μ :=
    integral_nonneg fun y ↦ le_of_lt (hA.mixingDensity_pos G y)
  have hof : ENNReal.ofReal (∫ y, mixingDensity f G y ∂μ) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ le_of_lt (hA.mixingDensity_pos G y)), hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).mp hof

private lemma integrable_log_mixingDensity (hA : AssumptionsA1toA5 μ f)
    (G₀ H : ProbabilityMeasure Ω) :
    Integrable (fun y ↦ Real.log (mixingDensity f H y)) (mixtureMeasure μ f G₀) := by
  obtain ⟨C₄, _, hC₄⟩ := hA.hA2
  have : IsProbabilityMeasure (mixtureMeasure μ f G₀) :=
    hA.isProbabilityMeasure_mixtureMeasure G₀
  obtain ⟨h4_int, _⟩ := hA.integrable_logEnvelope_pow_four_mixture hC₄ G₀
  have hdom : Integrable (fun y ↦ (1 : ℝ) + (logEnvelope f y) ^ 4) (mixtureMeasure μ f G₀) :=
    (integrable_const (1 : ℝ)).add h4_int
  refine hdom.mono' ((hA.measurable_mixingDensity H).log.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have hle : |Real.log (mixingDensity f H y)| ≤ logEnvelope f y :=
    hA.abs_log_mixingDensity_le_logEnvelope H y
  have hnn : 0 ≤ logEnvelope f y := hA.logEnvelope_nonneg y
  rcases le_total (logEnvelope f y) 1 with h1 | h1
  · linarith [show 0 ≤ (logEnvelope f y) ^ 4 by positivity]
  · have h3 : 1 ≤ (logEnvelope f y) ^ 3 := one_le_pow₀ h1
    nlinarith [show logEnvelope f y * (logEnvelope f y) ^ 3 = (logEnvelope f y) ^ 4 by ring]

private lemma integrable_and_integral_densityRatio (hA : AssumptionsA1toA5 μ f)
    (G₀ H : ProbabilityMeasure Ω) :
    Integrable (fun y ↦ mixingDensity f H y / mixingDensity f G₀ y) (mixtureMeasure μ f G₀) ∧
    ∫ y, mixingDensity f H y / mixingDensity f G₀ y ∂(mixtureMeasure μ f G₀) = 1 := by
  obtain ⟨hH_int, hH_one⟩ := integrable_and_integral_mixingDensity hA H
  have hprod : (fun y ↦ (mixingDensity f H y / mixingDensity f G₀ y) *
      (ENNReal.ofReal (mixingDensity f G₀ y)).toReal) = mixingDensity f H := by
    funext y
    rw [ENNReal.toReal_ofReal (le_of_lt (hA.mixingDensity_pos G₀ y)),
      div_mul_cancel₀ _ (ne_of_gt (hA.mixingDensity_pos G₀ y))]
  have hint : Integrable (fun y ↦ mixingDensity f H y / mixingDensity f G₀ y)
      (mixtureMeasure μ f G₀) := by
    rw [mixtureMeasure_apply,
      integrable_withDensity_iff (hA.measurable_mixingDensity G₀).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hprod]
    exact hH_int
  refine ⟨hint, ?_⟩
  rw [mixtureMeasure_apply,
    integral_withDensity_eq_integral_toReal_smul (hA.measurable_mixingDensity G₀).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun y ↦ (ENNReal.ofReal (mixingDensity f G₀ y)).toReal •
      (mixingDensity f H y / mixingDensity f G₀ y)) = mixingDensity f H := by
    funext y
    rw [ENNReal.toReal_ofReal (le_of_lt (hA.mixingDensity_pos G₀ y)), smul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt (hA.mixingDensity_pos G₀ y))]
  rw [heq, hH_one]

private lemma kl_integrand_eq (hA : AssumptionsA1toA5 μ f) (G₀ H : ProbabilityMeasure Ω) :
    let g : Y → ℝ := fun y ↦
      mixingDensity f H y / mixingDensity f G₀ y - 1 -
        Real.log (mixingDensity f H y / mixingDensity f G₀ y)
    (∀ y, 0 ≤ g y) ∧ Integrable g (mixtureMeasure μ f G₀) ∧
    ∫ y, g y ∂(mixtureMeasure μ f G₀) =
      ∫ y, Real.log (mixingDensity f G₀ y) ∂(mixtureMeasure μ f G₀) -
      ∫ y, Real.log (mixingDensity f H y) ∂(mixtureMeasure μ f G₀) := by
  have hprob : IsProbabilityMeasure (mixtureMeasure μ f G₀) :=
    hA.isProbabilityMeasure_mixtureMeasure G₀
  obtain ⟨hrat_int, hrat_one⟩ := integrable_and_integral_densityRatio hA G₀ H
  have hlogH := integrable_log_mixingDensity hA G₀ H
  have hlogG := integrable_log_mixingDensity hA G₀ G₀
  have hlog_div : (fun y ↦ Real.log (mixingDensity f H y / mixingDensity f G₀ y)) =
      fun y ↦ Real.log (mixingDensity f H y) - Real.log (mixingDensity f G₀ y) := by
    funext y
    exact Real.log_div (ne_of_gt (hA.mixingDensity_pos H y))
      (ne_of_gt (hA.mixingDensity_pos G₀ y))
  have hnn : ∀ y, 0 ≤ mixingDensity f H y / mixingDensity f G₀ y - 1 -
      Real.log (mixingDensity f H y / mixingDensity f G₀ y) := fun y ↦ by
    have hpos : 0 < mixingDensity f H y / mixingDensity f G₀ y :=
      div_pos (hA.mixingDensity_pos H y) (hA.mixingDensity_pos G₀ y)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hint : Integrable (fun y ↦ mixingDensity f H y / mixingDensity f G₀ y - 1 -
      Real.log (mixingDensity f H y / mixingDensity f G₀ y)) (mixtureMeasure μ f G₀) := by
    rw [show (fun y ↦ mixingDensity f H y / mixingDensity f G₀ y - 1 -
        Real.log (mixingDensity f H y / mixingDensity f G₀ y)) =
      fun y ↦ (mixingDensity f H y / mixingDensity f G₀ y - 1) -
        (Real.log (mixingDensity f H y) - Real.log (mixingDensity f G₀ y)) by
      funext y; rw [congrFun hlog_div y]]
    exact (hrat_int.sub (integrable_const 1)).sub (hlogH.sub hlogG)
  refine ⟨hnn, hint, ?_⟩
  have heq_fn : (fun y ↦ mixingDensity f H y / mixingDensity f G₀ y - 1 -
      Real.log (mixingDensity f H y / mixingDensity f G₀ y)) =
    fun y ↦ (mixingDensity f H y / mixingDensity f G₀ y - 1) -
      (Real.log (mixingDensity f H y) - Real.log (mixingDensity f G₀ y)) := by
    funext y; rw [congrFun hlog_div y]
  have huniv : (mixtureMeasure μ f G₀).real Set.univ = 1 := by
    rw [Measure.real, hprob.measure_univ, ENNReal.toReal_one]
  rw [heq_fn,
    integral_sub (f := fun y ↦ mixingDensity f H y / mixingDensity f G₀ y - 1)
      (g := fun y ↦ Real.log (mixingDensity f H y) - Real.log (mixingDensity f G₀ y))
      (hrat_int.sub (integrable_const 1)) (hlogH.sub hlogG),
    integral_sub (f := fun y ↦ mixingDensity f H y / mixingDensity f G₀ y) (g := fun _ ↦ (1 : ℝ))
      hrat_int (integrable_const 1),
    integral_sub (f := fun y ↦ Real.log (mixingDensity f H y))
      (g := fun y ↦ Real.log (mixingDensity f G₀ y)) hlogH hlogG,
    hrat_one, integral_const, smul_eq_mul, mul_one, huniv]
  ring

/-- Gibbs inequality under Assumptions A1–A5 (`GMLE.june.2021.tex`, lines 822–826):
for any mixing distributions $G_0, H \in \mathcal{P}(\Omega)$,
$E_{G_0}[\log f_H(Y)] \le E_{G_0}[\log f_{G_0}(Y)]$. -/
theorem expectedLogLik_le_self (hA : AssumptionsA1toA5 μ f)
    (G₀ H : ProbabilityMeasure Ω) :
    ∫ y, Real.log (mixingDensity f H y) ∂(mixtureMeasure μ f G₀) ≤
      ∫ y, Real.log (mixingDensity f G₀ y) ∂(mixtureMeasure μ f G₀) := by
  obtain ⟨hnn, _, heq⟩ := kl_integrand_eq hA G₀ H
  have h0 : 0 ≤ ∫ y, (mixingDensity f H y / mixingDensity f G₀ y - 1 -
      Real.log (mixingDensity f H y / mixingDensity f G₀ y)) ∂(mixtureMeasure μ f G₀) :=
    integral_nonneg hnn
  linarith

/-- Strict uniqueness of the population expected log-likelihood maximizer under Assumptions A1–A5
(`GMLE.june.2021.tex`, lines 828–835): if $E_{G_0}[\log f_H(Y)] = E_{G_0}[\log f_{G_0}(Y)]$,
then $H = G_0$. -/
theorem eq_of_expectedLogLik_eq_self (hA : AssumptionsA1toA5 μ f)
    {G₀ H : ProbabilityMeasure Ω}
    (heq : ∫ y, Real.log (mixingDensity f H y) ∂(mixtureMeasure μ f G₀) =
      ∫ y, Real.log (mixingDensity f G₀ y) ∂(mixtureMeasure μ f G₀)) :
    H = G₀ := by
  obtain ⟨hnn, hint, hval⟩ := kl_integrand_eq hA G₀ H
  have hzero : ∫ y, (mixingDensity f H y / mixingDensity f G₀ y - 1 -
      Real.log (mixingDensity f H y / mixingDensity f G₀ y)) ∂(mixtureMeasure μ f G₀) = 0 := by
    linarith
  have hae_mix : (fun y ↦ mixingDensity f H y / mixingDensity f G₀ y - 1 -
      Real.log (mixingDensity f H y / mixingDensity f G₀ y)) =ᵐ[mixtureMeasure μ f G₀] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero
  have hae_μ : ∀ᵐ y ∂μ, mixingDensity f H y = mixingDensity f G₀ y := by
    have hwd : ∀ᵐ y ∂μ, ENNReal.ofReal (mixingDensity f G₀ y) ≠ 0 →
        mixingDensity f H y / mixingDensity f G₀ y - 1 -
          Real.log (mixingDensity f H y / mixingDensity f G₀ y) = 0 := by
      rw [← ae_withDensity_iff (hA.measurable_mixingDensity G₀).ennreal_ofReal]
      rw [mixtureMeasure_apply] at hae_mix
      exact hae_mix.mono fun y hy ↦ by simpa [Pi.zero_apply] using hy
    filter_upwards [hwd] with y hy
    have hne0 : ENNReal.ofReal (mixingDensity f G₀ y) ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr (hA.mixingDensity_pos G₀ y)]
    have h0 := hy hne0
    have hpos : 0 < mixingDensity f H y / mixingDensity f G₀ y :=
      div_pos (hA.mixingDensity_pos H y) (hA.mixingDensity_pos G₀ y)
    have hrat_eq : mixingDensity f H y / mixingDensity f G₀ y = 1 := by
      by_contra hne1
      linarith [Real.log_lt_sub_one_of_pos hpos hne1]
    exact (div_eq_one_iff_eq (ne_of_gt (hA.mixingDensity_pos G₀ y))).mp hrat_eq
  exact hA.hA4_ident H G₀ hae_μ

/-! ### Theorem 4: Triangular-Array Weak Convergence -/

private lemma bddAbove_logLik_dev' (hA : AssumptionsA1toA5 μ f)
    {n : ℕ} (θ : Fin (n + 1) → Ω) (y : Fin (n + 1) → Y) :
    BddAbove (Set.range fun G : ProbabilityMeasure Ω ↦
      |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i))) -
        ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure θ))|) := by
  obtain ⟨C₄, _, hC₄⟩ := hA.hA2
  have : IsProbabilityMeasure (mixtureMeasure μ f (empiricalMeasure θ)) :=
    hA.isProbabilityMeasure_mixtureMeasure (empiricalMeasure θ)
  obtain ⟨h4_int, _⟩ := hA.integrable_logEnvelope_pow_four_mixture hC₄ (empiricalMeasure θ)
  have hdom : Integrable (fun z ↦ (1 : ℝ) + (logEnvelope f z) ^ 4)
      (mixtureMeasure μ f (empiricalMeasure θ)) := (integrable_const (1 : ℝ)).add h4_int
  have henv_int : Integrable (logEnvelope f) (mixtureMeasure μ f (empiricalMeasure θ)) :=
    hdom.mono' hA.measurable_logEnvelope.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hA.logEnvelope_nonneg z)]
      rcases le_total (logEnvelope f z) 1 with h1 | h1
      · linarith [show 0 ≤ (logEnvelope f z) ^ 4 by positivity]
      · have h3 : 1 ≤ (logEnvelope f z) ^ 3 := one_le_pow₀ h1
        nlinarith [show logEnvelope f z * (logEnvelope f z) ^ 3 = (logEnvelope f z) ^ 4 by ring])
  refine ⟨((n + 1 : ℝ)⁻¹ * ∑ i, logEnvelope f (y i)) +
      ∫ z, logEnvelope f z ∂(mixtureMeasure μ f (empiricalMeasure θ)), ?_⟩
  rintro _ ⟨G, rfl⟩
  have hlog_int : Integrable (fun z ↦ Real.log (mixingDensity f G z))
      (mixtureMeasure μ f (empiricalMeasure θ)) :=
    integrable_log_mixingDensity hA (empiricalMeasure θ) G
  have h1 : |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y i)))| ≤
      (n + 1 : ℝ)⁻¹ * ∑ i, logEnvelope f (y i) := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hA.abs_log_mixingDensity_le_logEnvelope G (y i))) (by positivity)
  have h2 : |∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure θ))| ≤
      ∫ z, logEnvelope f z ∂(mixtureMeasure μ f (empiricalMeasure θ)) := by
    have hn : |∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure θ))| ≤
        ∫ z, |Real.log (mixingDensity f G z)| ∂(mixtureMeasure μ f (empiricalMeasure θ)) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun z ↦ Real.log (mixingDensity f G z))
    exact hn.trans (integral_mono hlog_int.abs henv_int (hA.abs_log_mixingDensity_le_logEnvelope G))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

omit [Nonempty Ω] in
private lemma exists_tendsto_subseq_pair (G₁ G₂ : ℕ → ProbabilityMeasure Ω) :
    ∃ (G₁₀ G₂₀ : ProbabilityMeasure Ω) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (G₁ ∘ σ) atTop (𝓝 G₁₀) ∧ Tendsto (G₂ ∘ σ) atTop (𝓝 G₂₀) := by
  have hcomp : CompactSpace (ProbabilityMeasure Ω) :=
    MeasureTheory.compactSpace_iff_compactSpace_probabilityMeasure.mp ‹CompactSpace Ω›
  let e : ProbabilityMeasure Ω ≃ₜ LevyProkhorov (ProbabilityMeasure Ω) :=
    LevyProkhorov.probabilityMeasureHomeomorph
  have hcompLP : CompactSpace (LevyProkhorov (ProbabilityMeasure Ω)) :=
    e.compactSpace
  let p : ℕ → LevyProkhorov (ProbabilityMeasure Ω) × LevyProkhorov (ProbabilityMeasure Ω) :=
    fun k ↦ (e (G₁ k), e (G₂ k))
  obtain ⟨⟨a, b⟩, -, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (LevyProkhorov (ProbabilityMeasure Ω) ×
      LevyProkhorov (ProbabilityMeasure Ω)))).isSeqCompact (x := p) (fun _ ↦ Set.mem_univ _)
  refine ⟨e.symm a, e.symm b, σ, hσ_mono, ?_, ?_⟩
  · have h1 : Tendsto (fun j ↦ e (G₁ (σ j))) atTop (𝓝 a) :=
      (continuous_fst.tendsto (a, b)).comp hσ_lim
    simpa [Function.comp_def] using (e.symm.continuous.tendsto a).comp h1
  · have h2 : Tendsto (fun j ↦ e (G₂ (σ j))) atTop (𝓝 b) :=
      (continuous_snd.tendsto (a, b)).comp hσ_lim
    simpa [Function.comp_def] using (e.symm.continuous.tendsto b).comp h2

/-- Deterministic subsequence-extraction core of Theorem 4 (`\label{thm:weak}`, lines 722–838):
on any sample path where the uniform strong law of large numbers holds for the mixture
log-likelihood, the GMLE $\hat{G}^n$ and the empirical mixing distribution $G^n$ satisfy
$\int \varphi\, d\hat{G}^n - \int \varphi\, dG^n \to 0$ for every bounded continuous function
$\varphi : C_b(\Omega, \mathbb{R})$. -/
theorem tendsto_sub_integral_of_uniform_logLik (hA : AssumptionsA1toA5 μ f)
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (y : (n : ℕ) → Fin (n + 1) → Y)
    (Ghat : ℕ → ProbabilityMeasure Ω) (hGhat : ∀ n, IsGMLE f (y n) (Ghat n))
    (hUnif : Tendsto
      (fun n : ℕ ↦ ⨆ G : ProbabilityMeasure Ω,
        |((n + 1 : ℝ)⁻¹ * ∑ i, Real.log (mixingDensity f G (y n i))) -
          ∫ z, Real.log (mixingDensity f G z) ∂(mixtureMeasure μ f (empiricalMeasure (θ n)))|)
      atTop (𝓝 0))
    (φ : BoundedContinuousFunction Ω ℝ) :
    Tendsto (fun n ↦ etaFunctional φ (Ghat n) - etaFunctional φ (empiricalMeasure (θ n)))
      atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop,
      δ ≤ |etaFunctional φ (Ghat n) - etaFunctional φ (empiricalMeasure (θ n))| := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    exact ⟨n, hn, by simpa [Real.dist_eq, sub_zero] using hdist⟩
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨G₀, Ghat₀, σ, hσ_mono, hG_lim, hGhat_lim⟩ :=
    exists_tendsto_subseq_pair (fun k ↦ empiricalMeasure (θ (ψ k))) (fun k ↦ Ghat (ψ k))
  let α : ℕ → ℕ := fun j ↦ ψ (σ j)
  have hG_lim' : Tendsto (fun j ↦ empiricalMeasure (θ (α j))) atTop (𝓝 G₀) := hG_lim
  have hGhat_lim' : Tendsto (fun j ↦ Ghat (α j)) atTop (𝓝 Ghat₀) := hGhat_lim
  have hα_tendsto : Tendsto α atTop atTop := (hψ_mono.comp hσ_mono).tendsto_atTop
  have havg_lim : ∀ (H_n : ℕ → ProbabilityMeasure Ω) (H₀ : ProbabilityMeasure Ω),
      Tendsto (fun j ↦ H_n (α j)) atTop (𝓝 H₀) →
      Tendsto (fun j ↦ ((α j + 1 : ℝ)⁻¹) *
          ∑ i, Real.log (mixingDensity f (H_n (α j)) (y (α j) i)))
        atTop (𝓝 (∫ z, Real.log (mixingDensity f H₀ z) ∂(mixtureMeasure μ f G₀))) := by
    intro H_n H₀ hH
    have hdiff_abs : Tendsto
        (fun j ↦ |((α j + 1 : ℝ)⁻¹ *
            ∑ i, Real.log (mixingDensity f (H_n (α j)) (y (α j) i))) -
          ∫ z, Real.log (mixingDensity f (H_n (α j)) z)
            ∂(mixtureMeasure μ f (empiricalMeasure (θ (α j))))|)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun j ↦ le_ciSup (bddAbove_logLik_dev' hA (θ (α j)) (y (α j))) (H_n (α j)))
        (hUnif.comp hα_tendsto)
    have hdiff : Tendsto
        (fun j ↦ ((α j + 1 : ℝ)⁻¹ *
            ∑ i, Real.log (mixingDensity f (H_n (α j)) (y (α j) i))) -
          ∫ z, Real.log (mixingDensity f (H_n (α j)) z)
            ∂(mixtureMeasure μ f (empiricalMeasure (θ (α j)))))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff_abs)
    simpa [sub_add_cancel, zero_add] using hdiff.add (tendsto_expectedLogLik hA hG_lim' hH)
  have hlim_Ghat := havg_lim Ghat Ghat₀ hGhat_lim'
  have hlim_G := havg_lim (fun n ↦ empiricalMeasure (θ n)) G₀ hG_lim'
  have hgmle_le : ∀ j,
      ((α j + 1 : ℝ)⁻¹) *
        ∑ i, Real.log (mixingDensity f (empiricalMeasure (θ (α j))) (y (α j) i)) ≤
      ((α j + 1 : ℝ)⁻¹) *
        ∑ i, Real.log (mixingDensity f (Ghat (α j)) (y (α j) i)) := by
    intro j
    have hll : mixtureLogLikelihood f (y (α j)) (empiricalMeasure (θ (α j))) ≤
        mixtureLogLikelihood f (y (α j)) (Ghat (α j)) := by
      have hiff := isGMLE_iff_forall_mixtureLogLikelihood_le
        (f := f) (y := y (α j)) (G := Ghat (α j))
        (fun i θ' ↦ le_of_lt (hA.f_pos (y (α j) i) θ'))
        ⟨Ghat (α j), fun i ↦ hA.mixingDensity_pos (Ghat (α j)) (y (α j) i)⟩
      exact (hiff.mp (hGhat (α j))).2 (empiricalMeasure (θ (α j)))
        (fun i ↦ hA.mixingDensity_pos (empiricalMeasure (θ (α j))) (y (α j) i))
    rw [mixtureLogLikelihood_def, mixtureLogLikelihood_def] at hll
    exact mul_le_mul_of_nonneg_left hll (by positivity)
  have hge : ∫ z, Real.log (mixingDensity f G₀ z) ∂(mixtureMeasure μ f G₀) ≤
      ∫ z, Real.log (mixingDensity f Ghat₀ z) ∂(mixtureMeasure μ f G₀) :=
    le_of_tendsto_of_tendsto hlim_G hlim_Ghat (Eventually.of_forall hgmle_le)
  have hle : ∫ z, Real.log (mixingDensity f Ghat₀ z) ∂(mixtureMeasure μ f G₀) ≤
      ∫ z, Real.log (mixingDensity f G₀ z) ∂(mixtureMeasure μ f G₀) :=
    expectedLogLik_le_self hA G₀ Ghat₀
  have hEq : Ghat₀ = G₀ := eq_of_expectedLogLik_eq_self hA (le_antisymm hle hge)
  have hφ_Ghat : Tendsto (fun j ↦ etaFunctional φ (Ghat (α j))) atTop (𝓝 (etaFunctional φ G₀)) := by
    rw [← hEq]
    simpa [etaFunctional_apply] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hGhat_lim') φ
  have hφ_G : Tendsto (fun j ↦ etaFunctional φ (empiricalMeasure (θ (α j))))
      atTop (𝓝 (etaFunctional φ G₀)) := by
    simpa [etaFunctional_apply] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hG_lim') φ
  have hsub_lim : Tendsto
      (fun j ↦ etaFunctional φ (Ghat (α j)) - etaFunctional φ (empiricalMeasure (θ (α j))))
      atTop (𝓝 0) := by
    simpa [sub_self] using hφ_Ghat.sub hφ_G
  have hdist_lim : Tendsto
      (fun j ↦ |etaFunctional φ (Ghat (α j)) - etaFunctional φ (empiricalMeasure (θ (α j)))|)
      atTop (𝓝 0) := by
    simpa [abs_zero] using hsub_lim.abs
  have hδ_le_zero : δ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdist_lim
      (Eventually.of_forall fun j ↦ hψ_ge (σ j))
  linarith

/-- Theorem 4 (`\label{thm:weak}`, lines 715–838) under sampling without replacement ($G_2^n$):
almost surely, for every bounded continuous function $\varphi : C_b(\Omega, \mathbb{R})$,
$\int \varphi\, d\hat{G}^n - \int \varphi\, dG^n \to 0$. -/
theorem theorem_weak_convergence_withoutReplacement {S : Type*} [MeasurableSpace S]
    (hA : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withoutReplacementMeasure μ f (θ n))
    (Ghat : ℕ → S → ProbabilityMeasure Ω) (hGhat : ∀ n ω, IsGMLE f (Y_arr n ω) (Ghat n ω)) :
    ∀ᵐ ω ∂P, ∀ φ : BoundedContinuousFunction Ω ℝ,
      Tendsto (fun n ↦ etaFunctional φ (Ghat n ω) - etaFunctional φ (empiricalMeasure (θ n)))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_uniform_logLik_withoutReplacement hA θ Y_arr hY_meas hY_law]
    with ω hω φ
  exact tendsto_sub_integral_of_uniform_logLik hA θ (fun n ↦ Y_arr n ω) (fun n ↦ Ghat n ω)
    (fun n ↦ hGhat n ω) hω φ

/-- Theorem 4 (`\label{thm:weak}`, lines 715–716) for a fixed continuous function $\varphi$ on the
compact parameter space $\Omega$, under sampling without replacement ($G_2^n$). -/
theorem theorem_weak_convergence_withoutReplacement_of_continuous {S : Type*} [MeasurableSpace S]
    (hA : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withoutReplacementMeasure μ f (θ n))
    (Ghat : ℕ → S → ProbabilityMeasure Ω) (hGhat : ∀ n ω, IsGMLE f (Y_arr n ω) (Ghat n ω))
    (φ : C(Ω, ℝ)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ etaFunctional φ (Ghat n ω) - etaFunctional φ (empiricalMeasure (θ n)))
        atTop (𝓝 0) := by
  filter_upwards [theorem_weak_convergence_withoutReplacement hA θ Y_arr hY_meas hY_law Ghat hGhat]
    with ω hω
  exact hω (BoundedContinuousFunction.mkOfCompact φ)

/-- Theorem 4 (`\label{thm:weak}`, lines 715–838) under sampling with replacement ($G_1^n$):
almost surely, for every bounded continuous function $\varphi : C_b(\Omega, \mathbb{R})$,
$\int \varphi\, d\hat{G}^n - \int \varphi\, dG^n \to 0$. -/
theorem theorem_weak_convergence_withReplacement {S : Type*} [MeasurableSpace S]
    (hA : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withReplacementMeasure μ f (θ n))
    (Ghat : ℕ → S → ProbabilityMeasure Ω) (hGhat : ∀ n ω, IsGMLE f (Y_arr n ω) (Ghat n ω)) :
    ∀ᵐ ω ∂P, ∀ φ : BoundedContinuousFunction Ω ℝ,
      Tendsto (fun n ↦ etaFunctional φ (Ghat n ω) - etaFunctional φ (empiricalMeasure (θ n)))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_uniform_logLik_withReplacement hA θ Y_arr hY_meas hY_law]
    with ω hω φ
  exact tendsto_sub_integral_of_uniform_logLik hA θ (fun n ↦ Y_arr n ω) (fun n ↦ Ghat n ω)
    (fun n ↦ hGhat n ω) hω φ

/-- Theorem 4 (`\label{thm:weak}`, lines 715–716) for a fixed continuous function $\varphi$ on the
compact parameter space $\Omega$, under sampling with replacement ($G_1^n$). -/
theorem theorem_weak_convergence_withReplacement_of_continuous {S : Type*} [MeasurableSpace S]
    (hA : AssumptionsA1toA5 μ f) {P : Measure S}
    (θ : (n : ℕ) → Fin (n + 1) → Ω) (Y_arr : (n : ℕ) → S → Fin (n + 1) → Y)
    (hY_meas : ∀ n, Measurable (Y_arr n))
    (hY_law : ∀ n, P.map (Y_arr n) = withReplacementMeasure μ f (θ n))
    (Ghat : ℕ → S → ProbabilityMeasure Ω) (hGhat : ∀ n ω, IsGMLE f (Y_arr n ω) (Ghat n ω))
    (φ : C(Ω, ℝ)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ etaFunctional φ (Ghat n ω) - etaFunctional φ (empiricalMeasure (θ n)))
        atTop (𝓝 0) := by
  filter_upwards [theorem_weak_convergence_withReplacement hA θ Y_arr hY_meas hY_law Ghat hGhat]
    with ω hω
  exact hω (BoundedContinuousFunction.mkOfCompact φ)

/-! ### Compound Decision Remark (`GMLE.june.2021.tex`, lines 899–907) -/

omit [Nonempty Ω] in
private lemma abs_integral_sub_le_dist (G : ProbabilityMeasure Ω) (g₁ g₂ : C(Ω, ℝ)) :
    |etaFunctional g₁ G - etaFunctional g₂ G| ≤ dist g₁ g₂ := by
  rw [etaFunctional_apply, etaFunctional_apply,
    ← integral_sub (g₁.continuous.integrable_probabilityMeasure G)
      (g₂.continuous.integrable_probabilityMeasure G)]
  calc |∫ θ, (g₁ θ - g₂ θ) ∂(G : Measure Ω)|
      ≤ ∫ θ, |g₁ θ - g₂ θ| ∂(G : Measure Ω) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, dist g₁ g₂ ∂(G : Measure Ω) :=
        integral_mono ((g₁.continuous.integrable_probabilityMeasure G).sub
          (g₂.continuous.integrable_probabilityMeasure G)).abs (integrable_const _) fun θ ↦ by
          rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist θ
    _ = dist g₁ g₂ := by simp

omit [Nonempty Ω] in
private lemma tendsto_etaFunctional_sub_of_tendsto_continuousMap
    {Gn Ghat : ℕ → ProbabilityMeasure Ω}
    (hweak : ∀ φ : BoundedContinuousFunction Ω ℝ,
      Tendsto (fun n ↦ etaFunctional φ (Ghat n) - etaFunctional φ (Gn n)) atTop (𝓝 0))
    {g_n : ℕ → C(Ω, ℝ)} {g : C(Ω, ℝ)} (hg : Tendsto g_n atTop (𝓝 g)) :
    Tendsto (fun n ↦ etaFunctional (g_n n) (Ghat n) - etaFunctional (g_n n) (Gn n))
      atTop (𝓝 0) := by
  have hlim_g : Tendsto (fun n ↦ etaFunctional g (Ghat n) - etaFunctional g (Gn n))
      atTop (𝓝 0) := hweak (BoundedContinuousFunction.mkOfCompact g)
  have hdist : Tendsto (fun n ↦ dist (g_n n) g) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hg
  have hbound : Tendsto
      (fun n ↦ 2 * dist (g_n n) g + |etaFunctional g (Ghat n) - etaFunctional g (Gn n)|)
      atTop (𝓝 0) := by
    simpa using (hdist.const_mul 2).add hlim_g.abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hbound)
  intro n
  rw [Real.norm_eq_abs]
  have hdecomp : etaFunctional (g_n n) (Ghat n) - etaFunctional (g_n n) (Gn n) =
      (etaFunctional (g_n n) (Ghat n) - etaFunctional g (Ghat n)) +
      (etaFunctional g (Ghat n) - etaFunctional g (Gn n)) +
      (etaFunctional g (Gn n) - etaFunctional (g_n n) (Gn n)) := by ring
  rw [hdecomp]
  have h1 := abs_integral_sub_le_dist (Ghat n) (g_n n) g
  have h2 := abs_integral_sub_le_dist (Gn n) (g_n n) g
  rw [abs_sub_comm] at h2
  calc |(etaFunctional (g_n n) (Ghat n) - etaFunctional g (Ghat n)) +
        (etaFunctional g (Ghat n) - etaFunctional g (Gn n)) +
        (etaFunctional g (Gn n) - etaFunctional (g_n n) (Gn n))|
      ≤ |(etaFunctional (g_n n) (Ghat n) - etaFunctional g (Ghat n)) +
          (etaFunctional g (Ghat n) - etaFunctional g (Gn n))| +
        |etaFunctional g (Gn n) - etaFunctional (g_n n) (Gn n)| := abs_add_le _ _
    _ ≤ |etaFunctional (g_n n) (Ghat n) - etaFunctional g (Ghat n)| +
        |etaFunctional g (Ghat n) - etaFunctional g (Gn n)| +
        |etaFunctional g (Gn n) - etaFunctional (g_n n) (Gn n)| := by
          linarith [abs_add_le (etaFunctional (g_n n) (Ghat n) - etaFunctional g (Ghat n))
            (etaFunctional g (Ghat n) - etaFunctional g (Gn n))]
    _ ≤ 2 * dist (g_n n) g + |etaFunctional g (Ghat n) - etaFunctional g (Gn n)| := by linarith

/-- Section 3.3 Compound Decision Remark (`GMLE.june.2021.tex`, lines 899–907):
if $\hat{G}^n$ and $G^n$ are asymptotically weakly equivalent, $\eta \in C(\Omega, \mathbb{R})$,
and a sequence of observations $(y_n)$ satisfies uniform convergence of the likelihood profiles
$f(y_n \mid \cdot) \to g$ in $C(\Omega, \mathbb{R})$ together with the lower bound
$\liminf_n f_{G^n}(y_n) > 0$, then the compound-decision posterior expectations satisfy
$E_{G^n}(\eta(\theta) \mid y_n) - E_{\hat{G}^n}(\eta(\theta) \mid y_n) \to 0$. -/
theorem remark_compound_decision_posterior_convergence (hA : AssumptionsA1toA5 μ f)
    {Gn Ghat : ℕ → ProbabilityMeasure Ω}
    (hweak : ∀ φ : BoundedContinuousFunction Ω ℝ,
      Tendsto (fun n ↦ etaFunctional φ (Ghat n) - etaFunctional φ (Gn n)) atTop (𝓝 0))
    (η : C(Ω, ℝ)) (y : ℕ → Y) {g : C(Ω, ℝ)}
    (hf_conv : Tendsto (fun n ↦ (⟨f (y n), hA.hA3_cont (y n)⟩ : C(Ω, ℝ))) atTop (𝓝 g))
    (hliminf : ∃ c > 0, ∀ᶠ n in atTop, c ≤ mixingDensity f (Gn n) (y n)) :
    Tendsto
      (fun n ↦ mixturePosteriorMean f (Gn n) η (y n) - mixturePosteriorMean f (Ghat n) η (y n))
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hc_ev⟩ := hliminf
  obtain ⟨B, hB⟩ := hA.hA3_bdd
  let fC : ℕ → C(Ω, ℝ) := fun n ↦ ⟨f (y n), hA.hA3_cont (y n)⟩
  let ηfC : ℕ → C(Ω, ℝ) := fun n ↦ η * fC n
  have hηf_conv : Tendsto ηfC atTop (𝓝 (η * g)) := tendsto_const_nhds.mul hf_conv
  have hden_diff : Tendsto (fun n ↦ mixingDensity f (Ghat n) (y n) - mixingDensity f (Gn n) (y n))
      atTop (𝓝 0) := by
    simpa [mixingDensity_apply, etaFunctional_apply, fC] using
      tendsto_etaFunctional_sub_of_tendsto_continuousMap hweak hf_conv
  have hnum_diff : Tendsto
      (fun n ↦ (∫ θ, η θ * f (y n) θ ∂(Ghat n : Measure Ω)) -
        (∫ θ, η θ * f (y n) θ ∂(Gn n : Measure Ω))) atTop (𝓝 0) := by
    simpa [etaFunctional_apply, ηfC, fC] using
      tendsto_etaFunctional_sub_of_tendsto_continuousMap hweak hηf_conv
  have hhat_ev : ∀ᶠ n in atTop, c / 2 ≤ mixingDensity f (Ghat n) (y n) := by
    have hsmall : ∀ᶠ n in atTop,
        |mixingDensity f (Ghat n) (y n) - mixingDensity f (Gn n) (y n)| < c / 2 :=
      (Metric.tendsto_atTop.mp hden_diff) (c / 2) (half_pos hc) |>
        fun ⟨N, hN⟩ ↦ Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
          simpa [Real.dist_eq, sub_zero] using hN n hn⟩
    filter_upwards [hc_ev, hsmall] with n hcn hsm
    linarith [(abs_lt.mp hsm).1]
  let M_η : ℝ := ‖BoundedContinuousFunction.mkOfCompact η‖
  have hM_η_nn : 0 ≤ M_η := norm_nonneg _
  have hB_nn : 0 ≤ B := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    obtain ⟨θ₀⟩ := ‹Nonempty Ω›
    exact le_trans (le_of_lt (hA.f_pos y₀ θ₀)) (hB y₀ θ₀)
  have hnum_bdd : ∀ n, |∫ θ, η θ * f (y n) θ ∂(Ghat n : Measure Ω)| ≤ M_η * B := by
    intro n
    have hint : Integrable (fun θ ↦ η θ * f (y n) θ) (Ghat n : Measure Ω) :=
      (η.continuous.mul (hA.hA3_cont (y n))).integrable_probabilityMeasure (Ghat n)
    calc |∫ θ, η θ * f (y n) θ ∂(Ghat n : Measure Ω)|
        ≤ ∫ θ, |η θ * f (y n) θ| ∂(Ghat n : Measure Ω) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, M_η * B ∂(Ghat n : Measure Ω) :=
          integral_mono hint.abs (integrable_const _) fun θ ↦ by
            rw [abs_mul, abs_of_pos (hA.f_pos (y n) θ)]
            have hη_le : |η θ| ≤ M_η := by
              simpa [M_η, Real.norm_eq_abs] using
                (BoundedContinuousFunction.mkOfCompact η).norm_coe_le_norm θ
            exact mul_le_mul hη_le (hB (y n) θ) (le_of_lt (hA.f_pos (y n) θ)) hM_η_nn
      _ = M_η * B := by simp
  have hdom : Tendsto
      (fun n ↦ (|((∫ θ, η θ * f (y n) θ ∂(Ghat n : Measure Ω)) -
          (∫ θ, η θ * f (y n) θ ∂(Gn n : Measure Ω)))| / c) +
        (M_η * B * |mixingDensity f (Ghat n) (y n) - mixingDensity f (Gn n) (y n)|) /
          (c * (c / 2)))
      atTop (𝓝 0) := by
    simpa using (hnum_diff.abs.div_const c).add
      ((hden_diff.abs.const_mul (M_η * B)).div_const (c * (c / 2)))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom)
  filter_upwards [hc_ev, hhat_ev] with n hcn hhatn
  rw [Real.norm_eq_abs, mixturePosteriorMean_apply, mixturePosteriorMean_apply]
  set N₁ := ∫ θ, η θ * f (y n) θ ∂(Gn n : Measure Ω)
  set N₂ := ∫ θ, η θ * f (y n) θ ∂(Ghat n : Measure Ω)
  set D₁ := mixingDensity f (Gn n) (y n)
  set D₂ := mixingDensity f (Ghat n) (y n)
  have hD1_pos : 0 < D₁ := lt_of_lt_of_le hc hcn
  have hD2_pos : 0 < D₂ := lt_of_lt_of_le (half_pos hc) hhatn
  have hident : N₁ / D₁ - N₂ / D₂ = (N₁ - N₂) / D₁ + N₂ * (D₂ - D₁) / (D₁ * D₂) := by
    field_simp [ne_of_gt hD1_pos, ne_of_gt hD2_pos]
    ring
  rw [hident]
  have h1 : |(N₁ - N₂) / D₁| ≤ |N₂ - N₁| / c := by
    rw [abs_div, abs_of_pos hD1_pos, abs_sub_comm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc hcn
  have h2 : |N₂ * (D₂ - D₁) / (D₁ * D₂)| ≤ M_η * B * |D₂ - D₁| / (c * (c / 2)) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hD1_pos hD2_pos)]
    have hprod_ge : c * (c / 2) ≤ D₁ * D₂ :=
      mul_le_mul hcn hhatn (le_of_lt (half_pos hc)) (le_of_lt hD1_pos)
    have hnum_le : |N₂| * |D₂ - D₁| ≤ M_η * B * |D₂ - D₁| :=
      mul_le_mul_of_nonneg_right (hnum_bdd n) (abs_nonneg _)
    exact (div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hD1_pos hD2_pos))).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hc (half_pos hc)) hprod_ge)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Specialization of the Section 3.3 Compound Decision Remark to a fixed observation $y \in Y$,
where the positive lower bound $f_{G^n}(y) \ge \exp(-h(y)) > 0$ holds automatically under
Assumptions A1–A5. -/
theorem remark_compound_decision_posterior_convergence_fixed (hA : AssumptionsA1toA5 μ f)
    {Gn Ghat : ℕ → ProbabilityMeasure Ω}
    (hweak : ∀ φ : BoundedContinuousFunction Ω ℝ,
      Tendsto (fun n ↦ etaFunctional φ (Ghat n) - etaFunctional φ (Gn n)) atTop (𝓝 0))
    (η : C(Ω, ℝ)) (y : Y) :
    Tendsto
      (fun n ↦ mixturePosteriorMean f (Gn n) η y - mixturePosteriorMean f (Ghat n) η y)
      atTop (𝓝 0) :=
  remark_compound_decision_posterior_convergence hA hweak η (fun _ ↦ y) tendsto_const_nhds
    ⟨Real.exp (-logEnvelope f y), Real.exp_pos _,
      Eventually.of_forall fun n ↦ hA.exp_neg_logEnvelope_le_mixingDensity (Gn n) y⟩

end GibbsAndWeakConvergence

/-! ### Non-Vacuity Witness for `AssumptionsA1toA5` -/

/-- One-dimensional Poisson density restricted to the compact parameter interval $[1, 2]$. -/
noncomputable def compactPoissonKernel (k : ℕ) (θ : Set.Icc (1 : ℝ) 2) : ℝ :=
  poissonKernel1D k ⟨θ.1, le_trans zero_le_one θ.2.1⟩

lemma compactPoissonKernel_def :
    compactPoissonKernel = fun k θ ↦ poissonKernel1D k ⟨θ.1, le_trans zero_le_one θ.2.1⟩ := by
  rfl

@[simp]
lemma compactPoissonKernel_apply (k : ℕ) (θ : Set.Icc (1 : ℝ) 2) :
    compactPoissonKernel k θ = poissonKernel1D k ⟨θ.1, le_trans zero_le_one θ.2.1⟩ := by
  rfl

private lemma compactPoissonKernel_eq_exp (k : ℕ) (θ : Set.Icc (1 : ℝ) 2) :
    compactPoissonKernel k θ = Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ k / (k.factorial : ℝ) := by
  let r : ℝ≥0 := ⟨θ.1, le_trans zero_le_one θ.2.1⟩
  have h1 : compactPoissonKernel k θ = poissonKernel1D k r := compactPoissonKernel_apply k θ
  have h2 : poissonKernel1D k r = (poissonMeasure r).real {k} := poissonKernel1D_apply k r
  have h3 : (poissonMeasure r).real {k} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) :=
    poissonMeasure_real_singleton r k
  exact h1.trans (h2.trans h3)

private lemma compactPoissonKernel_pos (k : ℕ) (θ : Set.Icc (1 : ℝ) 2) :
    0 < compactPoissonKernel k θ := by
  rw [compactPoissonKernel_eq_exp]
  have hθ : (0 : ℝ) < (θ : ℝ) := lt_of_lt_of_le zero_lt_one θ.2.1
  positivity

private lemma compactPoissonKernel_le_two_pow_div_fact (k : ℕ) (θ : Set.Icc (1 : ℝ) 2) :
    compactPoissonKernel k θ ≤ (2 : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [compactPoissonKernel_eq_exp]
  have hθ_nn : (0 : ℝ) ≤ (θ : ℝ) := le_trans zero_le_one θ.2.1
  have hexp : Real.exp (-(θ : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ_nn)
  have hpow : (θ : ℝ) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ hθ_nn θ.2.2 k
  have hmul : Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
    calc Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ k
        ≤ 1 * (2 : ℝ) ^ k := mul_le_mul hexp hpow (pow_nonneg hθ_nn k) zero_le_one
      _ = (2 : ℝ) ^ k := one_mul _
  exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)

private lemma continuous_compactPoissonKernel (k : ℕ) :
    Continuous (compactPoissonKernel k) := by
  have heq : compactPoissonKernel k =
      fun θ : Set.Icc (1 : ℝ) 2 ↦ Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ k / (k.factorial : ℝ) :=
    funext (compactPoissonKernel_eq_exp k)
  rw [heq]
  fun_prop

private lemma log_factorial_le_sq (k : ℕ) : Real.log (k.factorial : ℝ) ≤ (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    have hlog_n : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)
      push_cast at h1 ⊢
      linarith
    push_cast at hlog_n ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma abs_log_compactPoissonKernel_le (k : ℕ) (θ : Set.Icc (1 : ℝ) 2) :
    |Real.log (compactPoissonKernel k θ)| ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
  rw [compactPoissonKernel_eq_exp]
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := lt_of_lt_of_le zero_lt_one θ.2.1
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos hθ_pos k))) (ne_of_gt hfact_pos),
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hθ_pos k)),
    Real.log_exp, Real.log_pow]
  have hlogθ_nn : 0 ≤ Real.log (θ : ℝ) := Real.log_nonneg θ.2.1
  have hlogθ_le : Real.log (θ : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hθ_pos
    linarith [θ.2.2]
  have hlogf_nn : 0 ≤ Real.log (k.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)
  have h1 : |-(θ : ℝ)| ≤ 2 := by rw [abs_neg, abs_of_pos hθ_pos]; exact θ.2.2
  have h2 : |(k : ℝ) * Real.log (θ : ℝ)| ≤ (k : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hlogθ_nn)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h3 : |Real.log (k.factorial : ℝ)| ≤ (k : ℝ) ^ 2 := by
    rw [abs_of_nonneg hlogf_nn]; exact log_factorial_le_sq k
  have htri : |(-(θ : ℝ) + (k : ℝ) * Real.log (θ : ℝ)) - Real.log (k.factorial : ℝ)| ≤
      |-(θ : ℝ)| + |(k : ℝ) * Real.log (θ : ℝ)| + |Real.log (k.factorial : ℝ)| := by
    calc |(-(θ : ℝ) + (k : ℝ) * Real.log (θ : ℝ)) - Real.log (k.factorial : ℝ)|
        ≤ |-(θ : ℝ) + (k : ℝ) * Real.log (θ : ℝ)| + |Real.log (k.factorial : ℝ)| := abs_sub _ _
      _ ≤ |-(θ : ℝ)| + |(k : ℝ) * Real.log (θ : ℝ)| + |Real.log (k.factorial : ℝ)| := by
          linarith [abs_add_le (-(θ : ℝ)) ((k : ℝ) * Real.log (θ : ℝ))]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma logEnvelope_compactPoissonKernel_le (k : ℕ) :
    logEnvelope compactPoissonKernel k ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
  have : Nonempty (Set.Icc (1 : ℝ) 2) := ⟨⟨1, left_mem_Icc.mpr one_le_two⟩⟩
  rw [logEnvelope_apply]
  exact ciSup_le fun θ ↦ abs_log_compactPoissonKernel_le k θ

private lemma nonneg_logEnvelope_compactPoissonKernel (k : ℕ) :
    0 ≤ logEnvelope compactPoissonKernel k := by
  rw [logEnvelope_apply]
  let θ₀ : Set.Icc (1 : ℝ) 2 := ⟨1, left_mem_Icc.mpr one_le_two⟩
  have hbdd : BddAbove (Set.range fun θ : Set.Icc (1 : ℝ) 2 ↦
      |Real.log (compactPoissonKernel k θ)|) :=
    ⟨2 * ((k : ℝ) + 1) ^ 2, by rintro _ ⟨θ, rfl⟩; exact abs_log_compactPoissonKernel_le k θ⟩
  exact le_trans (abs_nonneg _) (le_ciSup hbdd θ₀)

private lemma compactPoisson_hasSum_one (θ : Set.Icc (1 : ℝ) 2) :
    HasSum (fun k : ℕ ↦ compactPoissonKernel k θ) 1 := by
  let r : ℝ≥0 := ⟨θ.1, le_trans zero_le_one θ.2.1⟩
  have heq : (fun k : ℕ ↦ compactPoissonKernel k θ) =
      fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) :=
    funext fun k ↦ compactPoissonKernel_eq_exp k θ
  rw [heq]
  exact hasSum_one_poissonMeasure r

private lemma compactPoisson_fourth_moment_bound :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ θ : Set.Icc (1 : ℝ) 2,
      Integrable (fun k ↦ (logEnvelope compactPoissonKernel k) ^ 4)
        (densityMeasure Measure.count compactPoissonKernel θ) ∧
      ∫ k, (logEnvelope compactPoissonKernel k) ^ 4
        ∂(densityMeasure Measure.count compactPoissonKernel θ) ≤ C₄ := by
  let R : ℝ := 2 * Real.exp 8
  let C₄ : ℝ := 16 * Real.exp 8 * Real.exp R
  have hexp_sum : HasSum (fun k : ℕ ↦ R ^ k / (k.factorial : ℝ)) (Real.exp R) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp R
  have hdom_sum : HasSum (fun k : ℕ ↦ (16 * Real.exp 8) * (R ^ k / (k.factorial : ℝ))) C₄ :=
    hexp_sum.mul_left (16 * Real.exp 8)
  have hpt : ∀ (θ : Set.Icc (1 : ℝ) 2) (k : ℕ),
      (logEnvelope compactPoissonKernel k) ^ 4 * compactPoissonKernel k θ ≤
        (16 * Real.exp 8) * (R ^ k / (k.factorial : ℝ)) := by
    intro θ k
    have h4 : (logEnvelope compactPoissonKernel k) ^ 4 ≤ 16 * ((k : ℝ) + 1) ^ 8 := by
      have h1 := pow_le_pow_left₀ (nonneg_logEnvelope_compactPoissonKernel k)
        (logEnvelope_compactPoissonKernel_le k) 4
      linarith [show (2 * ((k : ℝ) + 1) ^ 2) ^ 4 = 16 * ((k : ℝ) + 1) ^ 8 by ring]
    have h8 : ((k : ℝ) + 1) ^ 8 ≤ Real.exp 8 * (Real.exp 8) ^ k := by
      have hk1 : (k : ℝ) + 1 ≤ Real.exp ((k : ℝ) + 1) := by
        linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
      have hpow8 := pow_le_pow_left₀ (by positivity) hk1 8
      have heq : (Real.exp ((k : ℝ) + 1)) ^ 8 = Real.exp 8 * (Real.exp 8) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      linarith
    have hf := compactPoissonKernel_le_two_pow_div_fact k θ
    have hmul : (logEnvelope compactPoissonKernel k) ^ 4 * compactPoissonKernel k θ ≤
        (16 * (Real.exp 8 * (Real.exp 8) ^ k)) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) :=
      mul_le_mul (h4.trans (by nlinarith)) hf (le_of_lt (compactPoissonKernel_pos k θ))
        (by positivity)
    refine hmul.trans_eq ?_
    dsimp only [R]
    rw [mul_pow]
    ring
  refine ⟨C₄, by positivity, fun θ ↦ ?_⟩
  have hmeas_dens : Measurable (fun k : ℕ ↦ ENNReal.ofReal (compactPoissonKernel k θ)) :=
    measurable_of_countable _
  have hsumm : Summable (fun k : ℕ ↦
      (logEnvelope compactPoissonKernel k) ^ 4 * compactPoissonKernel k θ) :=
    hdom_sum.summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (le_of_lt (compactPoissonKernel_pos k θ)))
      (hpt θ)
  have hint_count : Integrable (fun k : ℕ ↦
      (logEnvelope compactPoissonKernel k) ^ 4 *
        (ENNReal.ofReal (compactPoissonKernel k θ)).toReal) Measure.count := by
    have heq : (fun k : ℕ ↦ (logEnvelope compactPoissonKernel k) ^ 4 *
        (ENNReal.ofReal (compactPoissonKernel k θ)).toReal) =
      fun k : ℕ ↦ (logEnvelope compactPoissonKernel k) ^ 4 * compactPoissonKernel k θ := by
      funext k
      rw [ENNReal.toReal_ofReal (le_of_lt (compactPoissonKernel_pos k θ))]
    rw [heq]
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_count_iff]
    refine hsumm.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_of_lt (compactPoissonKernel_pos k θ)))]
  have hint : Integrable (fun k ↦ (logEnvelope compactPoissonKernel k) ^ 4)
      (densityMeasure Measure.count compactPoissonKernel θ) := by
    rw [densityMeasure_apply,
      integrable_withDensity_iff hmeas_dens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hint_count
  refine ⟨hint, ?_⟩
  rw [densityMeasure_apply,
    integral_withDensity_eq_integral_toReal_smul hmeas_dens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun k : ℕ ↦ (ENNReal.ofReal (compactPoissonKernel k θ)).toReal •
      (logEnvelope compactPoissonKernel k) ^ 4) =
    fun k : ℕ ↦ (logEnvelope compactPoissonKernel k) ^ 4 * compactPoissonKernel k θ := by
    funext k
    rw [ENNReal.toReal_ofReal (le_of_lt (compactPoissonKernel_pos k θ)), smul_eq_mul, mul_comm]
  rw [heq]
  have hint_fn : Integrable (fun k : ℕ ↦
      (logEnvelope compactPoissonKernel k) ^ 4 * compactPoissonKernel k θ) Measure.count := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_count_iff]
    exact hsumm.congr fun k ↦
      (Real.norm_of_nonneg (mul_nonneg (by positivity)
        (le_of_lt (compactPoissonKernel_pos k θ)))).symm
  rw [integral_countable hint_fn]
  have hcount : ∀ k : ℕ, (Measure.count : Measure ℕ).real {k} = 1 := fun k ↦ by
    simp [Measure.real]
  simp only [hcount, one_smul]
  rw [← hdom_sum.tsum_eq]
  exact hsumm.tsum_le_tsum (hpt θ) hdom_sum.summable

private lemma compactPoisson_ident :
    ∀ G₁ G₂ : ProbabilityMeasure (Set.Icc (1 : ℝ) 2),
      (mixingDensity compactPoissonKernel G₁ =ᵐ[Measure.count]
        mixingDensity compactPoissonKernel G₂) → G₁ = G₂ := by
  intro G₁ G₂ hae
  have hpt : ∀ k : ℕ, mixingDensity compactPoissonKernel G₁ k =
      mixingDensity compactPoissonKernel G₂ k := Measure.ae_count_iff.mp hae
  let ι : Set.Icc (1 : ℝ) 2 → ℝ≥0 := fun θ ↦ ⟨θ.1, le_trans zero_le_one θ.2.1⟩
  have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have hι_meas : Measurable ι := hι_cont.measurable
  have hmix_map : ∀ (G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2)) (k : ℕ),
      mixingDensity poissonKernel1D (G.map ι) k = mixingDensity compactPoissonKernel G k := by
    intro G k
    have hcont1D : Continuous (poissonKernel1D k) := by
      have heq : poissonKernel1D k =
          fun ξ : ℝ≥0 ↦ Real.exp (-(ξ : ℝ)) * (ξ : ℝ) ^ k / (k.factorial : ℝ) := by
        funext ξ; simp [poissonKernel1D_apply, poissonMeasure_real_singleton]
      rw [heq]; fun_prop
    rw [mixingDensity_apply, ProbabilityMeasure.toMeasure_map,
      integral_map hι_meas.aemeasurable hcont1D.aestronglyMeasurable, mixingDensity_apply]
    rfl
  have h1D_eq : mixingDensity poissonKernel1D (G₁.map ι) =
      mixingDensity poissonKernel1D (G₂.map ι) := by
    funext k
    rw [hmix_map G₁ k, hmix_map G₂ k, hpt k]
  have hmap_eq : G₁.map ι = G₂.map ι :=
    (isMixtureIdentifiable_iff.mp isMixtureIdentifiable_poissonKernel1D) _ _ h1D_eq
  let π : ℝ≥0 → Set.Icc (1 : ℝ) 2 := fun x ↦
    ⟨max 1 (min 2 (x : ℝ)), ⟨le_max_left _ _, max_le one_le_two (min_le_left _ _)⟩⟩
  have hπ_meas : Measurable π :=
    (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min NNReal.continuous_coe)) _).measurable
  have hleft : π ∘ ι = id := by
    funext θ
    apply Subtype.ext
    change max 1 (min 2 (θ : ℝ)) = (θ : ℝ)
    rw [min_eq_right θ.2.2, max_eq_right θ.2.1]
  apply ProbabilityMeasure.toMeasure_injective
  have hpull : ∀ G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2),
      Measure.map π ((G.map ι : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
        (G : Measure (Set.Icc (1 : ℝ) 2)) := by
    intro G
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hπ_meas hι_meas, hleft, Measure.map_id]
  rw [← hpull G₁, ← hpull G₂]
  exact congrArg (Measure.map π)
    (congrArg (fun P : ProbabilityMeasure ℝ≥0 ↦ (P : Measure ℝ≥0)) hmap_eq)

private lemma compactPoisson_open (G₀ : ProbabilityMeasure (Set.Icc (1 : ℝ) 2))
    (ε : ℝ) (hε : 0 < ε) (M : ℝ) (hM : 0 < M) :
    IsOpen {G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2) |
      (⨆ k : ℕ, |logTrunc M (mixingDensity compactPoissonKernel G k) -
        logTrunc M (mixingDensity compactPoissonKernel G₀ k)|) < ε} := by
  have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
    (NormedSpace.expSeries_div_hasSum_exp (2 : ℝ)).summable.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (Real.exp (-M)) (Real.exp_pos _)
  have htail : ∀ (G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2)) (k : ℕ), K ≤ k →
      logTrunc M (mixingDensity compactPoissonKernel G k) = -M := by
    intro G k hk
    have h2k : (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (-M) := by
      have hk' := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk'
      exact le_of_lt hk'
    have hmix_le : mixingDensity compactPoissonKernel G k ≤ Real.exp (-M) :=
      mixingDensity_le_of_forall_le
        (fun θ ↦ (compactPoissonKernel_le_two_pow_div_fact k θ).trans h2k)
        ((continuous_compactPoissonKernel k).integrable_probabilityMeasure G)
    have hmix_pos : 0 < mixingDensity compactPoissonKernel G k := by
      let θ₀ : Set.Icc (1 : ℝ) 2 := ⟨1, left_mem_Icc.mpr one_le_two⟩
      have hmin : 0 < Real.exp (-2) * (1 : ℝ) ^ k / (k.factorial : ℝ) := by positivity
      refine lt_of_lt_of_le hmin (le_mixingDensity_of_forall_le (fun θ ↦ ?_)
        ((continuous_compactPoissonKernel k).integrable_probabilityMeasure G))
      rw [compactPoissonKernel_eq_exp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (Real.exp_le_exp.mpr (by linarith [θ.2.2]))
          (pow_le_pow_left₀ zero_le_one θ.2.1 k) (by positivity) (Real.exp_nonneg _))
        (Nat.cast_nonneg _)
    have hlog_le : Real.log (mixingDensity compactPoissonKernel G k) ≤ -M :=
      (Real.log_le_log hmix_pos hmix_le).trans_eq (Real.log_exp (-M))
    rw [logTrunc_apply, min_eq_right (le_trans hlog_le (by linarith)), max_eq_left hlog_le]
  let d : ProbabilityMeasure (Set.Icc (1 : ℝ) 2) → ℕ → ℝ := fun G k ↦
    |logTrunc M (mixingDensity compactPoissonKernel G k) -
      logTrunc M (mixingDensity compactPoissonKernel G₀ k)|
  have hd_zero : ∀ G k, K ≤ k → d G k = 0 := fun G k hk ↦ by
    dsimp only [d]; rw [htail G k hk, htail G₀ k hk, sub_self, abs_zero]
  have hset_eq : {G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2) | (⨆ k : ℕ, d G k) < ε} =
      ⋂ k ∈ Finset.range K, {G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2) | d G k < ε} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    have hbdd : BddAbove (Set.range (d G)) :=
      ⟨2 * M, by rintro _ ⟨k, rfl⟩; exact (abs_sub _ _).trans (by
        linarith [abs_logTrunc_le (le_of_lt hM) (mixingDensity compactPoissonKernel G k),
          abs_logTrunc_le (le_of_lt hM) (mixingDensity compactPoissonKernel G₀ k)])⟩
    constructor
    · intro hlt k _
      exact lt_of_le_of_lt (le_ciSup hbdd k) hlt
    · intro hall
      rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · have h0 : ∀ k, d G k = 0 := fun k ↦ hd_zero G k (Nat.zero_le k)
        simpa [h0] using hε
      · have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (ne_of_gt hKpos)
        set m := (Finset.range K).sup' hne (d G)
        have hm_lt : m < ε :=
          (Finset.sup'_lt_iff hne).mpr fun k hk ↦ hall k (Finset.mem_range.mp hk)
        have hm_nn : 0 ≤ m := le_trans (abs_nonneg _)
          (Finset.le_sup' (d G) (Finset.mem_range.mpr hKpos))
        have hsup_le : (⨆ k : ℕ, d G k) ≤ m := ciSup_le fun k ↦ by
          by_cases hk : k < K
          · exact Finset.le_sup' (d G) (Finset.mem_range.mpr hk)
          · rw [hd_zero G k (not_lt.mp hk)]; exact hm_nn
        exact lt_of_le_of_lt hsup_le hm_lt
  rw [hset_eq]
  refine isOpen_biInter_finset fun k _ ↦ isOpen_lt ?_ continuous_const
  have hmix_cont : Continuous (fun G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2) ↦
      mixingDensity compactPoissonKernel G k) := by
    simpa [mixingDensity_apply] using
      (continuous_compactPoissonKernel k).continuous_integral_probabilityMeasure
  have hmix_pos : ∀ G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2),
      0 < mixingDensity compactPoissonKernel G k := fun G ↦ by
    have hmin : 0 < Real.exp (-2) * (1 : ℝ) ^ k / (k.factorial : ℝ) := by positivity
    refine lt_of_lt_of_le hmin (le_mixingDensity_of_forall_le (fun θ ↦ ?_)
      ((continuous_compactPoissonKernel k).integrable_probabilityMeasure G))
    rw [compactPoissonKernel_eq_exp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (Real.exp_le_exp.mpr (by linarith [θ.2.2]))
        (pow_le_pow_left₀ zero_le_one θ.2.1 k) (by positivity) (Real.exp_nonneg _))
      (Nat.cast_nonneg _)
  have hlog_cont : Continuous (fun G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2) ↦
      Real.log (mixingDensity compactPoissonKernel G k)) :=
    hmix_cont.log fun G ↦ ne_of_gt (hmix_pos G)
  have htrunc_cont : Continuous (fun G : ProbabilityMeasure (Set.Icc (1 : ℝ) 2) ↦
      logTrunc M (mixingDensity compactPoissonKernel G k)) := by
    simpa [logTrunc_apply] using continuous_const.max (continuous_const.min hlog_cont)
  exact (htrunc_cont.sub continuous_const).abs

/-- Genuine non-vacuity witness for `AssumptionsA1toA5`: the 1D Poisson family restricted to the
compact parameter interval $\Omega = [1, 2]$ with counting measure $\mu = \mathrm{count}$ on
$Y = \mathbb{N}$ satisfies all of Assumptions A1–A5 simultaneously. -/
theorem assumptionsA1toA5_compactPoisson :
    let _ : Nonempty (Set.Icc (1 : ℝ) 2) := ⟨⟨1, left_mem_Icc.mpr one_le_two⟩⟩
    AssumptionsA1toA5 (Measure.count : Measure ℕ) compactPoissonKernel := by
  let _ : Nonempty (Set.Icc (1 : ℝ) 2) := ⟨⟨1, left_mem_Icc.mpr one_le_two⟩⟩
  refine
    { f_pos := compactPoissonKernel_pos
      f_meas := (continuous_prod_of_discrete_left.mpr continuous_compactPoissonKernel).measurable
      f_integral_one := fun θ ↦ by
        have hsum := compactPoisson_hasSum_one θ
        have hint : Integrable (fun k : ℕ ↦ compactPoissonKernel k θ) Measure.count := by
          refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_count_iff]
          exact hsum.summable.congr fun k ↦
            (Real.norm_of_nonneg (le_of_lt (compactPoissonKernel_pos k θ))).symm
        rw [integral_countable hint]
        have hcount : ∀ k : ℕ, (Measure.count : Measure ℕ).real {k} = 1 := fun k ↦ by
          simp [Measure.real]
        simp only [hcount, one_smul]
        exact hsum.tsum_eq
      hA2 := compactPoisson_fourth_moment_bound
      hA3_cont := continuous_compactPoissonKernel
      hA3_bdd := ⟨1, fun k θ ↦ by
        let r : ℝ≥0 := ⟨θ.1, le_trans zero_le_one θ.2.1⟩
        have h1 : compactPoissonKernel k θ = (poissonMeasure r).real {k} :=
          (compactPoissonKernel_apply k θ).trans (poissonKernel1D_apply k r)
        rw [h1, Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
      hA4_ident := compactPoisson_ident
      hA5_open := compactPoisson_open }

end Papers.arxiv_2107_09296

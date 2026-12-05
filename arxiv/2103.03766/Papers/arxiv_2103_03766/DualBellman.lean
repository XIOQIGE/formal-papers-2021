module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anni Sapountzi, Sandjai Bhulai, Ilja
   Cornelisz, Chris van Klaveren, "Personalized Stopping Rules in Bayesian Adaptive Mastery
   Assessment", arXiv:2103.03766v1, https://arxiv.org/abs/2103.03766v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03766.StoppingBellman

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf

/-!
# Dual Bellman Equation, Oracle Risk Bound, and Telescoping Step Bound

Formalization of the dual Bellman equation, the Bayes-risk oracle upper bound with its conjugate
Beta--Gamma tower invariance, a Cauchy--Schwarz tail bound, and a telescoping generalized-Pareto
step bound used to certify optimal stopping decisions in Section 4.3.

## Main declarations

- `Papers.«arxiv-2103.03766».dualExpectNext`, `Papers.«arxiv-2103.03766».dualBellmanFun`,
  `Papers.«arxiv-2103.03766».dualOptimalValue`,
  `Papers.«arxiv-2103.03766».dualOptimalValue_eq_dualBellmanFun`,
  `Papers.«arxiv-2103.03766».continuationOp_gt_iff_dual_neg`.
- `Papers.«arxiv-2103.03766».oracleUpper`,
  `Papers.«arxiv-2103.03766».dualExpectNext_oracleUpper_eq`,
  `Papers.«arxiv-2103.03766».dualBellmanFun_oracleUpper_le`,
  `Papers.«arxiv-2103.03766».dualOptimalValue_le_oracleUpper`.
- `Papers.«arxiv-2103.03766».oracleUpper_le_of_cs`,
  `Papers.«arxiv-2103.03766».dualExpectNext_le_telescoping`.

## Source correspondence

- `paper.tex`, Section 3.1 and Section 4.3:
  - Dual Bellman equation, oracle upper bound, Cauchy--Schwarz bound, and telescoping generalized
    Pareto bound: `dualOptimalValue`, `oracleUpper`, `oracleUpper_le_of_cs`,
    `dualExpectNext_le_telescoping`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03766

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Dual Bellman equation -/

section DualBellman

/-- One-step POMDP conditional expectation $\mathbb{E}_s[U(S')]$ for a dual value function `U`. -/
noncomputable def dualExpectNext (s : InfoState) (U : InfoState → ℝ) : ℝ :=
  (infoAlpha s / (infoAlpha s + infoBeta s)) *
      (∫ t, U (stepCorrect s t)
        ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)) +
    (infoBeta s / (infoAlpha s + infoBeta s)) *
      (∫ t, U (stepIncorrect s t)
        ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s))

/-- Definitional equality for `dualExpectNext`. -/
theorem dualExpectNext_def (s : InfoState) (U : InfoState → ℝ) :
    dualExpectNext s U =
      (infoAlpha s / (infoAlpha s + infoBeta s)) *
          (∫ t, U (stepCorrect s t)
            ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)) +
        (infoBeta s / (infoAlpha s + infoBeta s)) *
          (∫ t, U (stepIncorrect s t)
            ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s)
              (1 / infoN s)) := rfl

/-- For bounded measurable `U`, `dualExpectNext s U` equals the integral against
`pomdpContinueKernel s`. -/
theorem dualExpectNext_eq_integral_pomdpContinueKernel {U : InfoState → ℝ} (hUm : Measurable U)
    (hUb : ∃ C, ∀ x, |U x| ≤ C) (s : InfoState) :
    dualExpectNext s U = ∫ s', U s' ∂pomdpContinueKernel s :=
  (integral_pomdpContinueKernel hUm hUb s).symm

/-- Nonnegativity of `dualExpectNext s U` when `U ≥ 0`. -/
theorem dualExpectNext_nonneg {U : InfoState → ℝ} (hU : ∀ x, 0 ≤ U x) (s : InfoState) :
    0 ≤ dualExpectNext s U := by
  rw [dualExpectNext_def]
  exact add_nonneg
    (mul_nonneg (div_nonneg (infoAlpha_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le)
      (integral_nonneg fun t ↦ hU _))
    (mul_nonneg (div_nonneg (infoBeta_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le)
      (integral_nonneg fun t ↦ hU _))

/-- Monotonicity of `dualExpectNext s` on bounded measurable functions. -/
theorem dualExpectNext_mono {U V : InfoState → ℝ} (hUm : Measurable U)
    (hUb : ∃ C, ∀ x, |U x| ≤ C) (hVm : Measurable V) (hVb : ∃ C, ∀ x, |V x| ≤ C)
    (hUV : ∀ x, U x ≤ V x) (s : InfoState) : dualExpectNext s U ≤ dualExpectNext s V := by
  obtain ⟨CU, hCU⟩ := hUb; obtain ⟨CV, hCV⟩ := hVb
  rw [dualExpectNext_eq_integral_pomdpContinueKernel hUm ⟨CU, hCU⟩ s,
    dualExpectNext_eq_integral_pomdpContinueKernel hVm ⟨CV, hCV⟩ s]
  refine integral_mono ?_ ?_ hUV
  · exact Integrable.of_bound
      (hUm.aestronglyMeasurable : AEStronglyMeasurable U (pomdpContinueKernel s)) CU
      (ae_of_all (pomdpContinueKernel s) fun x ↦ by simpa using hCU x)
  · exact Integrable.of_bound
      (hVm.aestronglyMeasurable : AEStronglyMeasurable V (pomdpContinueKernel s)) CV
      (ae_of_all (pomdpContinueKernel s) fun x ↦ by simpa using hCV x)

/-- Dual Bellman optimality functional
$\max((\xi - \mathbb{E}_s[Z]) + \eta\,\mathbb{E}_s[U(S')], 0)$. -/
noncomputable def dualBellmanFun (d η ξ : ℝ) (U : InfoState → ℝ) (s : InfoState) : ℝ :=
  max ((ξ - expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)) +
    η * dualExpectNext s U) 0

/-- Definitional equality for `dualBellmanFun`. -/
theorem dualBellmanFun_def (d η ξ : ℝ) (U : InfoState → ℝ) (s : InfoState) :
    dualBellmanFun d η ξ U s =
      max ((ξ - expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)) +
        η * dualExpectNext s U) 0 := rfl

/-- Dual optimal value function $U^\ast(s) := \xi / (1 - \eta) - V^\ast(s)$. -/
noncomputable def dualOptimalValue (d η ξ : ℝ) (s : InfoState) : ℝ :=
  ξ / (1 - η) - optimalValue d η ξ s

/-- Definitional equality for `dualOptimalValue`. -/
theorem dualOptimalValue_def (d η ξ : ℝ) (s : InfoState) :
    dualOptimalValue d η ξ s = ξ / (1 - η) - optimalValue d η ξ s := rfl

/-- Continuity of `dualOptimalValue d η ξ`. -/
@[fun_prop] theorem continuous_dualOptimalValue (d η ξ : ℝ) :
    Continuous (dualOptimalValue d η ξ) :=
  continuous_const.sub (optimalValue d η ξ).continuous

/-- Measurability of `dualOptimalValue d η ξ`. -/
@[fun_prop] theorem measurable_dualOptimalValue (d η ξ : ℝ) :
    Measurable (dualOptimalValue d η ξ) :=
  (continuous_dualOptimalValue d η ξ).measurable

/-- Nonnegativity of `dualOptimalValue` for $d > 0$, $\eta \in [0, 1)$. -/
theorem dualOptimalValue_nonneg {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    (s : InfoState) : 0 ≤ dualOptimalValue d η ξ s :=
  sub_nonneg.mpr (optimalValue_le hd hη0 hη1 ξ s)

/-- Upper bound `dualOptimalValue d η ξ s ≤ ξ / (1 - η)` when $\xi \ge 0$. -/
theorem dualOptimalValue_le {d η ξ : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (hξ : 0 ≤ ξ)
    (s : InfoState) : dualOptimalValue d η ξ s ≤ ξ / (1 - η) :=
  sub_le_self _ (optimalValue_nonneg hd hη0 hη1 hξ s)

/-- `dualOptimalValue` is monotone in the Gamma rate parameter $\gamma$. -/
theorem monotone_dualOptimalValue_gamma {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) {s₁ s₂ : InfoState} (hα : infoAlpha s₁ = infoAlpha s₂)
    (hβ : infoBeta s₁ = infoBeta s₂) (hn : infoN s₁ = infoN s₂)
    (hγ : infoGamma s₁ ≤ infoGamma s₂) :
    dualOptimalValue d η ξ s₁ ≤ dualOptimalValue d η ξ s₂ := by
  rw [dualOptimalValue_def, dualOptimalValue_def]
  exact sub_le_sub_left (antitone_optimalValue_gamma hd hη0 hη1 ξ hα hβ hn hγ) _

private lemma continuationFun_optimalValue_eq_sub {d η : ℝ} (hd : 0 < d) (_hη0 : 0 ≤ η)
    (_hη1 : η < 1) (ξ : ℝ) (s : InfoState) :
    continuationFun d η (optimalValue d η ξ) s =
      expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
        η * (ξ / (1 - η) - dualExpectNext s (dualOptimalValue d η ξ)) := by
  let V := optimalValue d η ξ
  have hVb : ∃ C, ∀ x, |V x| ≤ C := ⟨‖V‖, fun x ↦ V.norm_coe_le_norm x⟩
  have hUb : ∃ C, ∀ x, |dualOptimalValue d η ξ x| ≤ C :=
    ⟨|ξ / (1 - η)| + ‖V‖, fun x ↦ (abs_sub _ _).trans (add_le_add le_rfl (V.norm_coe_le_norm x))⟩
  rw [continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd η
    V.continuous.measurable hVb s,
    dualExpectNext_eq_integral_pomdpContinueKernel (measurable_dualOptimalValue d η ξ) hUb s]
  have hiC : Integrable (fun _ : InfoState ↦ ξ / (1 - η)) (pomdpContinueKernel s) :=
    integrable_const _
  have hiV : Integrable (fun x : InfoState ↦ V x) (pomdpContinueKernel s) :=
    Integrable.of_bound (V.continuous.aestronglyMeasurable :
      AEStronglyMeasurable V (pomdpContinueKernel s)) ‖V‖
      (ae_of_all (pomdpContinueKernel s) fun x ↦ V.norm_coe_le_norm x)
  have hsub : ∫ x, dualOptimalValue d η ξ x ∂pomdpContinueKernel s =
      ξ / (1 - η) - ∫ x, V x ∂pomdpContinueKernel s := by
    simp only [dualOptimalValue_def]
    rw [integral_sub hiC hiV, integral_const, probReal_univ, one_smul]
  rw [hsub]; ring

/-- Fixed-point equation `dualOptimalValue = dualBellmanFun dualOptimalValue`. -/
theorem dualOptimalValue_eq_dualBellmanFun {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) (s : InfoState) :
    dualOptimalValue d η ξ s = dualBellmanFun d η ξ (dualOptimalValue d η ξ) s := by
  rw [dualOptimalValue_def, optimalValue_eq_bellmanFun hd hη0 hη1 ξ s, bellmanFun_def,
    continuationFun_optimalValue_eq_sub hd hη0 hη1 ξ s, dualBellmanFun_def]
  set E := expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)
  set D := dualExpectNext s (dualOptimalValue d η ξ)
  set C := ξ / (1 - η)
  have hC : (1 - η) * C = ξ := mul_div_cancel₀ ξ (sub_pos.mpr hη1).ne'
  rcases le_total (E + η * (C - D)) C with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith)]
    calc C - (E + η * (C - D)) = (1 - η) * C - E + η * D := by ring
      _ = (ξ - E) + η * D := by rw [hC]
  · rw [min_eq_right h, sub_self, max_eq_right]
    calc (ξ - E) + η * D = (1 - η) * C - E + η * D := by rw [hC]
      _ = C - (E + η * (C - D)) := by ring
      _ ≤ 0 := sub_nonpos.mpr h

/-- Strict continuation preference `ξ / (1 - η) < continuationOp (optimalValue) s` holds iff the
dual continuation expression `(ξ - expectScorePost) + η * dualExpectNext` is strictly negative. -/
theorem continuationOp_gt_iff_dual_neg {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) (s : InfoState) :
    ξ / (1 - η) < continuationOp d η (optimalValue d η ξ) s ↔
      (ξ - expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)) +
        η * dualExpectNext s (dualOptimalValue d η ξ) < 0 := by
  rw [continuationOp_apply hd, continuationFun_optimalValue_eq_sub hd hη0 hη1 ξ s]
  have hC : (1 - η) * (ξ / (1 - η)) = ξ := mul_div_cancel₀ ξ (sub_pos.mpr hη1).ne'
  constructor <;> intro h <;> nlinarith

end DualBellman

/-! ### Bayes-risk oracle upper bound and conjugate tower dominance -/

section OracleUpperBound

/-- Bayes-risk oracle upper bound
$U_{\mathrm{oracle}}(s) := \frac{1}{1 - \eta}\,
\mathbb{E}_s[\max(\xi - \mathbb{E}[Z \mid \theta, \lambda], 0)]$. -/
noncomputable def oracleUpper (d η ξ : ℝ) (s : InfoState) : ℝ :=
  (1 / (1 - η)) * ∫ z : ℝ × ℝ, max (ξ - expectScoreParam d z.1 z.2) 0
    ∂priorMeasure (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)

/-- Definitional equality for `oracleUpper`. -/
theorem oracleUpper_def (d η ξ : ℝ) (s : InfoState) :
    oracleUpper d η ξ s = (1 / (1 - η)) * ∫ z : ℝ × ℝ, max (ξ - expectScoreParam d z.1 z.2) 0
      ∂priorMeasure (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) := rfl

private lemma ae_mem_Icc_and_pos_priorMeasure {a b n g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (hg : 0 < g) :
    ∀ᵐ z : ℝ × ℝ ∂priorMeasure a b n g, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2 := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_gammaMeasure hn hg
  rw [priorMeasure_def]
  have h1 : ∀ᵐ z : ℝ × ℝ ∂(betaMeasure a b).prod (gammaMeasure n g), z.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_mem_Icc_betaMeasure a b)
  have h2 : ∀ᵐ z : ℝ × ℝ ∂(betaMeasure a b).prod (gammaMeasure n g), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_gammaMeasure n g)
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz1.1, hz1.2, hz2⟩

private lemma measurable_expectScoreParam (d : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ expectScoreParam d z.1 z.2 := by
  simp only [expectScoreParam_def]
  have h1 : Measurable fun z : ℝ × ℝ ↦ 1 - Real.exp (-z.2 * d) :=
    measurable_const.sub
      (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_const))
  exact measurable_fst.mul (measurable_const.sub (h1.div (measurable_snd.mul measurable_const)))

private noncomputable def clampedGap (d ξ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2 then max (ξ - expectScoreParam d z.1 z.2) 0 else 0

private lemma measurable_clampedGap (d ξ : ℝ) : Measurable (clampedGap d ξ) := by
  have hS : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd))
  exact Measurable.ite hS ((measurable_const.sub (measurable_expectScoreParam d)).max
    measurable_const) measurable_const

private lemma clampedGap_bound {d : ℝ} (hd : 0 < d) (ξ : ℝ) (z : ℝ × ℝ) :
    0 ≤ clampedGap d ξ z ∧ clampedGap d ξ z ≤ max ξ 0 := by
  dsimp only [clampedGap]; split_ifs with hz
  · exact ⟨le_max_right _ _, max_le_max_right 0
      (sub_le_self ξ (expectScoreParam_nonneg hd hz.1 hz.2.2))⟩
  · exact ⟨le_rfl, le_max_right _ _⟩

/-- Nonnegativity of `oracleUpper` for $\eta < 1$. -/
theorem oracleUpper_nonneg (d : ℝ) {η : ℝ} (hη : η < 1) (ξ : ℝ) (s : InfoState) :
    0 ≤ oracleUpper d η ξ s := by
  rw [oracleUpper_def]
  exact mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hη).le)
    (integral_nonneg fun _ ↦ le_max_right _ _)

/-- Uniform upper bound `oracleUpper d η ξ s ≤ max ξ 0 / (1 - η)` for $d > 0$ and $\eta < 1$. -/
theorem oracleUpper_le {d η : ℝ} (hd : 0 < d) (hη : η < 1) (ξ : ℝ) (s : InfoState) :
    oracleUpper d η ξ s ≤ max ξ 0 / (1 - η) := by
  let P := priorMeasure (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)
  let _ := isProbabilityMeasure_priorMeasure (infoAlpha_pos s) (infoBeta_pos s)
    (infoN_pos s) (infoGamma_pos s)
  have h1 : (∫ z : ℝ × ℝ, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P) =
      ∫ z : ℝ × ℝ, clampedGap d ξ z ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_and_pos_priorMeasure (infoAlpha_pos s) (infoBeta_pos s)
      (infoN_pos s) (infoGamma_pos s)] with z hz
    simp [clampedGap, hz]
  have h2 : ∫ z : ℝ × ℝ, clampedGap d ξ z ∂P ≤ max ξ 0 := by
    calc ∫ z : ℝ × ℝ, clampedGap d ξ z ∂P ≤ ∫ _ : ℝ × ℝ, max ξ 0 ∂P :=
        integral_mono (Integrable.of_bound (measurable_clampedGap d ξ).aestronglyMeasurable
          (max ξ 0) (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (clampedGap_bound hd ξ z).1]
            exact (clampedGap_bound hd ξ z).2)) (integrable_const _)
          (fun z ↦ (clampedGap_bound hd ξ z).2)
      _ = max ξ 0 := by simp
  rw [oracleUpper_def, show (1 / (1 - η)) * ∫ z, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P =
    (∫ z, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P) / (1 - η) by ring, h1]
  exact div_le_div_of_nonneg_right h2 (sub_pos.mpr hη).le

private lemma measurable_gamma_Ioi : Measurable fun x : Set.Ioi (0 : ℝ) ↦ Real.Gamma x.1 :=
  (Real.differentiableOn_Gamma_Ioi.continuousOn.comp_continuous continuous_subtype_val
    fun x ↦ x.2).measurable

private lemma measurable_betaPDFReal_state :
    Measurable fun p : InfoState × ℝ ↦ betaPDFReal (infoAlpha p.1) (infoBeta p.1) p.2 := by
  have hG1 : Measurable fun s : InfoState ↦ Real.Gamma (infoAlpha s) :=
    measurable_gamma_Ioi.comp (measurable_fst : Measurable fun s : InfoState ↦ s.1)
  have hG2 : Measurable fun s : InfoState ↦ Real.Gamma (infoBeta s) :=
    measurable_gamma_Ioi.comp
      (measurable_fst.comp measurable_snd : Measurable fun s : InfoState ↦ s.2.1)
  have hG12 : Measurable fun s : InfoState ↦ Real.Gamma (infoAlpha s + infoBeta s) :=
    measurable_gamma_Ioi.comp
      (((continuous_infoAlpha.add continuous_infoBeta).subtype_mk
        (fun s ↦ add_pos (infoAlpha_pos s) (infoBeta_pos s))).measurable)
  have hbeta : Measurable fun s : InfoState ↦ beta (infoAlpha s) (infoBeta s) :=
    (hG1.mul hG2).div hG12
  have hS : MeasurableSet {p : InfoState × ℝ | 0 < p.2 ∧ p.2 < 1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  change Measurable fun p : InfoState × ℝ ↦ if 0 < p.2 ∧ p.2 < 1 then
    1 / beta (infoAlpha p.1) (infoBeta p.1) * p.2 ^ (infoAlpha p.1 - 1) *
      (1 - p.2) ^ (infoBeta p.1 - 1) else 0
  exact Measurable.ite hS (((measurable_const.div (hbeta.comp measurable_fst)).mul
      (measurable_snd.pow ((measurable_infoAlpha.comp measurable_fst).sub measurable_const))).mul
      ((measurable_const.sub measurable_snd).pow
        ((measurable_infoBeta.comp measurable_fst).sub measurable_const)))
    measurable_const

private lemma measurable_gammaPDFReal_state :
    Measurable fun p : InfoState × ℝ ↦ gammaPDFReal (infoN p.1) (infoGamma p.1) p.2 := by
  have hGn : Measurable fun s : InfoState ↦ Real.Gamma (infoN s) :=
    measurable_gamma_Ioi.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd) :
        Measurable fun s : InfoState ↦ s.2.2.1)
  have hS : MeasurableSet {p : InfoState × ℝ | 0 ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  change Measurable fun p : InfoState × ℝ ↦ if 0 ≤ p.2 then
    infoGamma p.1 ^ infoN p.1 / Real.Gamma (infoN p.1) * p.2 ^ (infoN p.1 - 1) *
      Real.exp (-(infoGamma p.1 * p.2)) else 0
  exact Measurable.ite hS (((((measurable_infoGamma.comp measurable_fst).pow
      (measurable_infoN.comp measurable_fst)).div (hGn.comp measurable_fst)).mul
      (measurable_snd.pow ((measurable_infoN.comp measurable_fst).sub measurable_const))).mul
      (Real.continuous_exp.measurable.comp
        (((measurable_infoGamma.comp measurable_fst).mul measurable_snd).neg)))
    measurable_const

/-- Measurability of `oracleUpper d η ξ` on `InfoState` for $d > 0$. -/
theorem measurable_oracleUpper {d : ℝ} (hd : 0 < d) (η ξ : ℝ) :
    Measurable (oracleUpper d η ξ) := by
  have heq : oracleUpper d η ξ = fun s ↦ (1 / (1 - η)) * ∫ θ, betaPDFReal (infoAlpha s)
      (infoBeta s) θ * (∫ lam, gammaPDFReal (infoN s) (infoGamma s) lam *
        clampedGap d ξ (θ, lam)) := by
    funext s
    rw [oracleUpper_def]; congr 1
    let P := priorMeasure (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)
    let _ := isProbabilityMeasureBeta (infoAlpha_pos s) (infoBeta_pos s)
    let _ := isProbabilityMeasure_gammaMeasure (infoN_pos s) (infoGamma_pos s)
    let _ := isProbabilityMeasure_priorMeasure (infoAlpha_pos s) (infoBeta_pos s)
      (infoN_pos s) (infoGamma_pos s)
    have hcon : (∫ z : ℝ × ℝ, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P) =
        ∫ z : ℝ × ℝ, clampedGap d ξ z ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Icc_and_pos_priorMeasure (infoAlpha_pos s) (infoBeta_pos s)
        (infoN_pos s) (infoGamma_pos s)] with z hz
      simp [clampedGap, hz]
    rw [hcon]; dsimp only [P]; rw [priorMeasure_def]
    have hint : Integrable (clampedGap d ξ)
        ((betaMeasure (infoAlpha s) (infoBeta s)).prod (gammaMeasure (infoN s) (infoGamma s))) :=
      Integrable.of_bound (measurable_clampedGap d ξ).aestronglyMeasurable (max ξ 0)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (clampedGap_bound hd ξ z).1]
          exact (clampedGap_bound hd ξ z).2)
    rw [integral_prod _ hint,
      TauCeti.Probability.integral_betaMeasure_eq (infoAlpha_pos s) (infoBeta_pos s)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [smul_eq_mul,
      TauCeti.Probability.integral_gammaMeasure_eq (infoN_pos s) (infoGamma_pos s)]
    simp_rw [smul_eq_mul]
  rw [heq]; refine measurable_const.mul ?_
  let H : InfoState × ℝ → ℝ := fun p ↦ ∫ lam, gammaPDFReal (infoN p.1) (infoGamma p.1) lam *
    clampedGap d ξ (p.2, lam)
  have hH : Measurable H := by
    refine StronglyMeasurable.measurable ?_
    refine StronglyMeasurable.integral_prod_right' (f := fun (q : (InfoState × ℝ) × ℝ) ↦
      gammaPDFReal (infoN q.1.1) (infoGamma q.1.1) q.2 * clampedGap d ξ (q.1.2, q.2)) ?_
    refine Measurable.stronglyMeasurable ?_
    exact (measurable_gammaPDFReal_state.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_clampedGap d ξ).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine StronglyMeasurable.measurable ?_
  refine StronglyMeasurable.integral_prod_right' (f := fun (p : InfoState × ℝ) ↦
    betaPDFReal (infoAlpha p.1) (infoBeta p.1) p.2 * H p) ?_
  exact (measurable_betaPDFReal_state.mul hH).stronglyMeasurable

private lemma beta_tower_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ}
    (hgm : Measurable g) (hgb : ∃ B, ∀ θ, |g θ| ≤ B) :
    (a / (a + b)) * (∫ θ, g θ ∂betaMeasure (a + 1) b) +
      (b / (a + b)) * (∫ θ, g θ ∂betaMeasure a (b + 1)) =
      ∫ θ, g θ ∂betaMeasure a b := by
  obtain ⟨B, hB⟩ := hgb
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasureBeta (add_pos ha one_pos) hb
  let _ := isProbabilityMeasureBeta ha (add_pos hb one_pos)
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hi1 : Integrable (fun θ ↦ (a / (a + b)) * (betaPDFReal (a + 1) b θ * g θ)) :=
    ((TauCeti.Probability.integrable_betaMeasure_iff (add_pos ha one_pos) hb).mp
      (Integrable.of_bound hgm.aestronglyMeasurable B
        (ae_of_all _ fun θ ↦ by simpa using hB θ))).const_mul _
  have hi2 : Integrable (fun θ ↦ (b / (a + b)) * (betaPDFReal a (b + 1) θ * g θ)) :=
    ((TauCeti.Probability.integrable_betaMeasure_iff ha (add_pos hb one_pos)).mp
      (Integrable.of_bound hgm.aestronglyMeasurable B
        (ae_of_all _ fun θ ↦ by simpa using hB θ))).const_mul _
  rw [TauCeti.Probability.integral_betaMeasure_eq (add_pos ha one_pos) hb,
    TauCeti.Probability.integral_betaMeasure_eq ha (add_pos hb one_pos),
    TauCeti.Probability.integral_betaMeasure_eq ha hb]
  simp_rw [smul_eq_mul, ← integral_const_mul]
  rw [← integral_add hi1 hi2]
  congr 1; funext θ
  have hL : (a / (a + b)) * betaPDFReal (a + 1) b θ = θ * betaPDFReal a b θ := by
    rw [TauCeti.Probability.betaPDFReal_add_one_left ha.ne' hab θ]; field_simp [ha.ne', hab]
  have hR : (b / (a + b)) * betaPDFReal a (b + 1) θ = (1 - θ) * betaPDFReal a b θ := by
    rw [← TauCeti.Probability.betaPDFReal_one_sub (b + 1) a θ,
      TauCeti.Probability.betaPDFReal_add_one_left hb.ne' (by linarith) (1 - θ),
      TauCeti.Probability.betaPDFReal_one_sub b a θ]
    field_simp [hb.ne', hab]; ring
  calc (a / (a + b)) * (betaPDFReal (a + 1) b θ * g θ) +
        (b / (a + b)) * (betaPDFReal a (b + 1) θ * g θ)
      = ((a / (a + b)) * betaPDFReal (a + 1) b θ +
          (b / (a + b)) * betaPDFReal a (b + 1) θ) * g θ := by ring
    _ = (θ * betaPDFReal a b θ + (1 - θ) * betaPDFReal a b θ) * g θ := by rw [hL, hR]
    _ = betaPDFReal a b θ * g θ := by ring

/-- Exact conjugate tower invariance
`dualExpectNext s (oracleUpper d η ξ) = oracleUpper d η ξ s`. -/
theorem dualExpectNext_oracleUpper_eq {d : ℝ} (hd : 0 < d) (η ξ : ℝ) (s : InfoState) :
    dualExpectNext s (oracleUpper d η ξ) = oracleUpper d η ξ s := by
  let ν := TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
    (div_pos (infoGamma_pos s) (infoN_pos s)) (1 / infoN s)
  let _ := isProbabilityMeasure_gammaMeasure (infoN_pos s) (infoGamma_pos s)
  let _ := isProbabilityMeasureBeta (infoAlpha_pos s) (infoBeta_pos s)
  let _ := isProbabilityMeasureBeta (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s)
  let _ := isProbabilityMeasureBeta (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos)
  let _ := isMarkovKernel_gammaExpPosteriorKernel (infoN_pos s) (infoGamma_pos s)
  let G := clampedGap d ξ
  have hGm := measurable_clampedGap d ξ
  have hGb := clampedGap_bound hd ξ
  have hH_meas : Measurable (fun p : ℝ × ℝ ↦
      ∫ lam, G (p.2, lam) ∂gammaExpPosteriorKernel (infoN s) (infoGamma s) p.1) := by
    have hmeas_pos : Measurable (fun p : ℝ × ℝ ↦
        ∫ lam, gammaPDFReal (infoN s + 1) (infoGamma s + p.1) lam * G (p.2, lam)) := by
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_right' (f := fun (q : (ℝ × ℝ) × ℝ) ↦
        gammaPDFReal (infoN s + 1) (infoGamma s + q.1.1) q.2 * G (q.1.2, q.2)) ?_
      have hGn : Measurable fun _ : (ℝ × ℝ) × ℝ ↦ Real.Gamma (infoN s + 1) := measurable_const
      have hmg : Measurable fun q : (ℝ × ℝ) × ℝ ↦ infoGamma s + q.1.1 :=
        measurable_const.add (measurable_fst.comp measurable_fst)
      have hS : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2} :=
        measurableSet_le measurable_const measurable_snd
      have hgpdf : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          gammaPDFReal (infoN s + 1) (infoGamma s + q.1.1) q.2 := by
        change Measurable fun q : (ℝ × ℝ) × ℝ ↦ if 0 ≤ q.2 then
          (infoGamma s + q.1.1) ^ (infoN s + 1) / Real.Gamma (infoN s + 1) *
            q.2 ^ (infoN s + 1 - 1) * Real.exp (-((infoGamma s + q.1.1) * q.2)) else 0
        exact Measurable.ite hS ((((hmg.pow measurable_const).div hGn).mul
          (measurable_snd.pow measurable_const)).mul
          (Real.continuous_exp.measurable.comp (hmg.mul measurable_snd).neg)) measurable_const
      exact (hgpdf.mul
        (hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    have hmeas_neg : Measurable (fun p : ℝ × ℝ ↦
        ∫ lam, gammaPDFReal (infoN s) (infoGamma s) lam * G (p.2, lam)) := by
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_right' (f := fun (q : (ℝ × ℝ) × ℝ) ↦
        gammaPDFReal (infoN s) (infoGamma s) q.2 * G (q.1.2, q.2)) ?_
      exact (((measurable_gammaPDFReal (infoN s) (infoGamma s)).comp measurable_snd).mul
        (hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    have heq : (fun p : ℝ × ℝ ↦
        ∫ lam, G (p.2, lam) ∂gammaExpPosteriorKernel (infoN s) (infoGamma s) p.1) =
        fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then
          ∫ lam, gammaPDFReal (infoN s + 1) (infoGamma s + p.1) lam * G (p.2, lam)
        else ∫ lam, gammaPDFReal (infoN s) (infoGamma s) lam * G (p.2, lam) := by
      funext p
      rw [gammaExpPosteriorKernel_apply]
      split_ifs with hp
      · rw [TauCeti.Probability.integral_gammaMeasure_eq (add_pos (infoN_pos s) one_pos)
          (add_pos_of_pos_of_nonneg (infoGamma_pos s) hp)]
        simp_rw [smul_eq_mul]
      · rw [TauCeti.Probability.integral_gammaMeasure_eq (infoN_pos s) (infoGamma_pos s)]
        simp_rw [smul_eq_mul]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst) hmeas_pos hmeas_neg
  have hstep : ∀ (a' b' : ℝ), 0 < a' → 0 < b' →
      (∫ t, ∫ z : ℝ × ℝ, G z ∂priorMeasure a' b' (infoN s + 1) (infoGamma s + max t 0) ∂ν) =
        ∫ θ, (∫ lam, G (θ, lam) ∂gammaMeasure (infoN s) (infoGamma s)) ∂betaMeasure a' b' := by
    intro a' b' ha' hb'
    let _ := isProbabilityMeasureBeta ha' hb'
    have heq1 : (fun t ↦ ∫ z : ℝ × ℝ, G z ∂priorMeasure a' b' (infoN s + 1)
          (infoGamma s + max t 0)) =ᵐ[ν]
        fun t ↦ ∫ θ, (∫ lam, G (θ, lam) ∂gammaExpPosteriorKernel (infoN s) (infoGamma s) t)
          ∂betaMeasure a' b' := by
      filter_upwards [TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure
        (infoGamma s / infoN s) (1 / infoN s)] with t ht
      have hpos_g : 0 < infoGamma s + max t 0 :=
        add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _)
      let _ := isProbabilityMeasure_gammaMeasure (add_pos (infoN_pos s) one_pos) hpos_g
      rw [priorMeasure_def, integral_prod _ (Integrable.of_bound hGm.aestronglyMeasurable (max ξ 0)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGb z).1]; exact (hGb z).2))]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      rw [gammaExpPosteriorKernel_apply_of_nonneg (infoN s) (infoGamma s) ht.1.le,
        max_eq_left ht.1.le]
    rw [integral_congr_ae heq1, integral_integral_swap]
    · refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      exact integral_generalizedParetoMeasure_integral_gammaExpPosteriorKernel
        (infoN_pos s) (infoGamma_pos s) (Integrable.of_bound
          (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (max ξ 0)
          (ae_of_all _ fun lam ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hGb (θ, lam)).1]; exact (hGb (θ, lam)).2))
    · exact Integrable.of_bound hH_meas.aestronglyMeasurable (max ξ 0) (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry]
        have _ : IsProbabilityMeasure (gammaExpPosteriorKernel (infoN s) (infoGamma s) p.1) :=
          inferInstance
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun lam ↦ (hGb _).1)]
        calc ∫ lam, G (p.2, lam) ∂gammaExpPosteriorKernel (infoN s) (infoGamma s) p.1
            ≤ ∫ _ : ℝ, max ξ 0 ∂gammaExpPosteriorKernel (infoN s) (infoGamma s) p.1 :=
              integral_mono (Integrable.of_bound
                (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (max ξ 0)
                (ae_of_all _ fun lam ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hGb _).1]; exact (hGb _).2))
                (integrable_const _) (fun lam ↦ (hGb _).2)
          _ = max ξ 0 := by rw [integral_const, probReal_univ, one_smul])
  have hprior_G : ∀ a' b' n' g', 0 < a' → 0 < b' → 0 < n' → 0 < g' →
      (∫ z : ℝ × ℝ, max (ξ - expectScoreParam d z.1 z.2) 0 ∂priorMeasure a' b' n' g') =
        ∫ z : ℝ × ℝ, G z ∂priorMeasure a' b' n' g' := by
    intro a' b' n' g' ha' hb' hn' hg'
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_and_pos_priorMeasure ha' hb' hn' hg'] with z hz
    simp [G, clampedGap, hz]
  have hcorr : (fun t ↦ oracleUpper d η ξ (stepCorrect s t)) =
      fun t ↦ (1 / (1 - η)) * ∫ z : ℝ × ℝ, G z
        ∂priorMeasure (infoAlpha s + 1) (infoBeta s) (infoN s + 1) (infoGamma s + max t 0) := by
    funext t; rw [oracleUpper_def, infoAlpha_stepCorrect, infoBeta_stepCorrect, infoN_stepCorrect,
      infoGamma_stepCorrect, hprior_G _ _ _ _ (add_pos (infoAlpha_pos s) one_pos)
        (infoBeta_pos s) (add_pos (infoN_pos s) one_pos)
        (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _))]
  have hinc : (fun t ↦ oracleUpper d η ξ (stepIncorrect s t)) =
      fun t ↦ (1 / (1 - η)) * ∫ z : ℝ × ℝ, G z
        ∂priorMeasure (infoAlpha s) (infoBeta s + 1) (infoN s + 1) (infoGamma s + max t 0) := by
    funext t; rw [oracleUpper_def, infoAlpha_stepIncorrect, infoBeta_stepIncorrect,
      infoN_stepIncorrect, infoGamma_stepIncorrect, hprior_G _ _ _ _ (infoAlpha_pos s)
        (add_pos (infoBeta_pos s) one_pos) (add_pos (infoN_pos s) one_pos)
        (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _))]
  rw [dualExpectNext_def, hcorr, hinc, integral_const_mul, integral_const_mul,
    hstep (infoAlpha s + 1) (infoBeta s) (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s),
    hstep (infoAlpha s) (infoBeta s + 1) (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos)]
  let gβ : ℝ → ℝ := fun θ ↦ ∫ lam, G (θ, lam) ∂gammaMeasure (infoN s) (infoGamma s)
  have hgβ_m : Measurable gβ := by
    have heq : gβ = fun θ ↦ ∫ lam, gammaPDFReal (infoN s) (infoGamma s) lam * G (θ, lam) := by
      funext θ; dsimp only [gβ]
      rw [TauCeti.Probability.integral_gammaMeasure_eq (infoN_pos s) (infoGamma_pos s)]
      simp_rw [smul_eq_mul]
    rw [heq]; refine StronglyMeasurable.measurable ?_
    refine StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦
      gammaPDFReal (infoN s) (infoGamma s) p.2 * G (p.1, p.2)) ?_
    exact (((measurable_gammaPDFReal (infoN s) (infoGamma s)).comp
      measurable_snd).mul hGm).stronglyMeasurable
  have hgβ_b : ∃ B, ∀ θ, |gβ θ| ≤ B := ⟨max ξ 0, fun θ ↦ by
    rw [abs_of_nonneg (integral_nonneg fun lam ↦ (hGb _).1)]
    calc ∫ lam, G (θ, lam) ∂gammaMeasure (infoN s) (infoGamma s)
        ≤ ∫ _ : ℝ, max ξ 0 ∂gammaMeasure (infoN s) (infoGamma s) :=
          integral_mono (Integrable.of_bound
            (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (max ξ 0)
            (ae_of_all _ fun lam ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hGb _).1]; exact (hGb _).2))
            (integrable_const _) (fun lam ↦ (hGb _).2)
      _ = max ξ 0 := by simp⟩
  have hbt := beta_tower_integral (infoAlpha_pos s) (infoBeta_pos s) hgβ_m hgβ_b
  have hor_eq : oracleUpper d η ξ s = (1 / (1 - η)) * ∫ θ, gβ θ ∂betaMeasure (infoAlpha s)
      (infoBeta s) := by
    rw [oracleUpper_def, hprior_G _ _ _ _ (infoAlpha_pos s) (infoBeta_pos s) (infoN_pos s)
      (infoGamma_pos s), priorMeasure_def, integral_prod _ (Integrable.of_bound
        hGm.aestronglyMeasurable (max ξ 0) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGb z).1]; exact (hGb z).2))]
  rw [hor_eq, ← hbt]; ring

/-- `oracleUpper` is a dual Bellman superharmonic function:
`dualBellmanFun d η ξ (oracleUpper d η ξ) s ≤ oracleUpper d η ξ s`. -/
theorem dualBellmanFun_oracleUpper_le {d η : ℝ} (hd : 0 < d) (_hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) (s : InfoState) :
    dualBellmanFun d η ξ (oracleUpper d η ξ) s ≤ oracleUpper d η ξ s := by
  let P := priorMeasure (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)
  let _ := isProbabilityMeasure_priorMeasure (infoAlpha_pos s) (infoBeta_pos s)
    (infoN_pos s) (infoGamma_pos s)
  have h_esp : ξ - expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) ≤
      (1 - η) * oracleUpper d η ξ s := by
    rw [expectScorePost_eq_integral_priorMeasure hd (infoAlpha_pos s) (infoBeta_pos s)
      (infoN_pos s) (infoGamma_pos s), oracleUpper_def]
    have hmul : (1 - η) * ((1 / (1 - η)) * ∫ z : ℝ × ℝ, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P) =
        ∫ z : ℝ × ℝ, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P := by
      field_simp [(sub_pos.mpr hη1).ne']
    rw [hmul]
    have hi_esp : Integrable (fun z : ℝ × ℝ ↦ expectScoreParam d z.1 z.2) P :=
      Integrable.mono' (integrable_const 1)
        (measurable_expectScoreParam d).aestronglyMeasurable
        ((ae_mem_Icc_and_pos_priorMeasure (infoAlpha_pos s) (infoBeta_pos s)
          (infoN_pos s) (infoGamma_pos s)).mono fun z hz ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (expectScoreParam_nonneg hd hz.1 hz.2.2)]
            exact (expectScoreParam_le_theta hd hz.1 hz.2.2).trans hz.2.1)
    have hi_gap : Integrable (fun z : ℝ × ℝ ↦ max (ξ - expectScoreParam d z.1 z.2) 0) P :=
      ((integrable_const ξ).sub hi_esp).pos_part
    have hsub_int : ξ - ∫ z : ℝ × ℝ, expectScoreParam d z.1 z.2 ∂P =
        ∫ z : ℝ × ℝ, (ξ - expectScoreParam d z.1 z.2) ∂P := by
      rw [integral_sub (integrable_const ξ) hi_esp, integral_const, probReal_univ, one_smul]
    rw [hsub_int]
    exact integral_mono ((integrable_const ξ).sub hi_esp) hi_gap fun z ↦ le_max_left _ _
  rw [dualBellmanFun_def, dualExpectNext_oracleUpper_eq hd η ξ s]
  exact max_le (by linarith) (oracleUpper_nonneg d hη1 ξ s)

/-- Any bounded measurable dual superharmonic function `W` dominates `dualOptimalValue`. -/
theorem dualOptimalValue_le_of_le_dualBellmanFun {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (ξ : ℝ) {W : InfoState → ℝ} (hWm : Measurable W) (hWb : ∃ C, ∀ x, |W x| ≤ C)
    (hW : ∀ x, dualBellmanFun d η ξ W x ≤ W x) (s : InfoState) :
    dualOptimalValue d η ξ s ≤ W s := by
  obtain ⟨CW, hCW⟩ := hWb
  let S : Set ℝ := Set.range fun x : InfoState ↦ max (dualOptimalValue d η ξ x - W x) 0
  have hne : S.Nonempty := ⟨max (dualOptimalValue d η ξ s - W s) 0, s, rfl⟩
  have hbdd : BddAbove S := ⟨|ξ / (1 - η)| + ‖optimalValue d η ξ‖ + CW, by
    rintro _ ⟨x, rfl⟩
    refine max_le ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ?_ (hCW x)))) ?_
    · rw [dualOptimalValue_def]
      exact (abs_sub _ _).trans (add_le_add le_rfl ((optimalValue d η ξ).norm_coe_le_norm x))
    · exact add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))
        ((abs_nonneg (W x)).trans (hCW x))⟩
  let M : ℝ := sSup S
  have hM_nn : 0 ≤ M := (le_max_right _ _).trans (le_csSup hbdd ⟨s, rfl⟩)
  have hle_M : ∀ x, max (dualOptimalValue d η ξ x - W x) 0 ≤ M := fun x ↦ le_csSup hbdd ⟨x, rfl⟩
  have hU_bdd : ∃ C, ∀ x, |dualOptimalValue d η ξ x| ≤ C :=
    ⟨|ξ / (1 - η)| + ‖optimalValue d η ξ‖, fun x ↦ by
      rw [dualOptimalValue_def]
      exact (abs_sub _ _).trans (add_le_add le_rfl ((optimalValue d η ξ).norm_coe_le_norm x))⟩
  obtain ⟨CU, hCU⟩ := hU_bdd
  have hstep : ∀ x, max (dualOptimalValue d η ξ x - W x) 0 ≤ η * M := fun x ↦ by
    have hdiff : dualOptimalValue d η ξ x - W x ≤
        dualBellmanFun d η ξ (dualOptimalValue d η ξ) x - dualBellmanFun d η ξ W x := by
      rw [← dualOptimalValue_eq_dualBellmanFun hd hη0 hη1 ξ x]; exact sub_le_sub_left (hW x) _
    have hmax_le : ∀ a b : ℝ, max a 0 - max b 0 ≤ max (a - b) 0 := fun a b ↦ by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, zero_sub]
        exact (neg_nonpos.mpr hb).trans (le_max_right _ _)
      · rw [max_eq_left ha, max_eq_right hb, sub_zero]
        exact (by linarith : a ≤ a - b).trans (le_max_left _ _)
      · simp [max_eq_left ha, max_eq_left hb]
    have h1 := hdiff.trans (hmax_le _ _)
    have h2 : dualExpectNext x (dualOptimalValue d η ξ) - dualExpectNext x W ≤ M := by
      rw [dualExpectNext_eq_integral_pomdpContinueKernel (measurable_dualOptimalValue d η ξ)
          ⟨CU, hCU⟩ x, dualExpectNext_eq_integral_pomdpContinueKernel hWm ⟨CW, hCW⟩ x]
      have hiU : Integrable (dualOptimalValue d η ξ) (pomdpContinueKernel x) :=
        Integrable.of_bound ((measurable_dualOptimalValue d η ξ).aestronglyMeasurable :
          AEStronglyMeasurable (dualOptimalValue d η ξ) (pomdpContinueKernel x)) CU
          (ae_of_all (pomdpContinueKernel x) fun y ↦ by simpa using hCU y)
      have hiW : Integrable W (pomdpContinueKernel x) :=
        Integrable.of_bound (hWm.aestronglyMeasurable :
          AEStronglyMeasurable W (pomdpContinueKernel x)) CW
          (ae_of_all (pomdpContinueKernel x) fun y ↦ by simpa using hCW y)
      rw [← integral_sub hiU hiW]
      calc ∫ y, (dualOptimalValue d η ξ y - W y) ∂pomdpContinueKernel x
          ≤ ∫ _ : InfoState, M ∂pomdpContinueKernel x :=
            integral_mono (hiU.sub hiW) (integrable_const M :
              Integrable (fun _ ↦ M) (pomdpContinueKernel x))
              fun y ↦ (le_max_left _ _).trans (hle_M y)
        _ = M := by simp
    have h3 : max (((ξ - expectScorePost d (infoAlpha x) (infoBeta x) (infoN x) (infoGamma x)) +
        η * dualExpectNext x (dualOptimalValue d η ξ)) -
      ((ξ - expectScorePost d (infoAlpha x) (infoBeta x) (infoN x) (infoGamma x)) +
        η * dualExpectNext x W)) 0 ≤ η * M := by
      have heq_sub : ((ξ - expectScorePost d (infoAlpha x) (infoBeta x) (infoN x) (infoGamma x)) +
            η * dualExpectNext x (dualOptimalValue d η ξ)) -
          ((ξ - expectScorePost d (infoAlpha x) (infoBeta x) (infoN x) (infoGamma x)) +
            η * dualExpectNext x W) =
          η * (dualExpectNext x (dualOptimalValue d η ξ) - dualExpectNext x W) := by ring
      rw [heq_sub]
      exact max_le (mul_le_mul_of_nonneg_left h2 hη0) (mul_nonneg hη0 hM_nn)
    exact max_le (h1.trans h3) (mul_nonneg hη0 hM_nn)
  have hM_le : M ≤ η * M := csSup_le hne (by rintro _ ⟨x, rfl⟩; exact hstep x)
  have hM_zero : M = 0 := le_antisymm (by nlinarith) hM_nn
  linarith [(le_max_left (dualOptimalValue d η ξ s - W s) 0).trans ((hle_M s).trans_eq hM_zero)]

/-- Pointwise dominance `dualOptimalValue d η ξ s ≤ oracleUpper d η ξ s`. -/
theorem dualOptimalValue_le_oracleUpper {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) (s : InfoState) : dualOptimalValue d η ξ s ≤ oracleUpper d η ξ s :=
  dualOptimalValue_le_of_le_dualBellmanFun hd hη0 hη1 ξ (measurable_oracleUpper hd η ξ)
    ⟨max ξ 0 / (1 - η), fun x ↦ by
      rw [abs_of_nonneg (oracleUpper_nonneg d hη1 ξ x)]; exact oracleUpper_le hd hη1 ξ x⟩
    (dualBellmanFun_oracleUpper_le hd hη0 hη1 ξ) s

end OracleUpperBound

/-! ### Cauchy-Schwarz upper bound on `oracleUpper` -/

section CauchySchwarzBound

/-- Cauchy--Schwarz closed-form upper bound on `oracleUpper d η ξ s`
for $\mathrm{infoN}\; s > 2$. -/
theorem oracleUpper_le_of_cs {d η ξ : ℝ} (hd : 0 < d) (hη : η < 1) {s : InfoState}
    (hn2 : 2 < infoN s) :
    let a := infoAlpha s
    let b := infoBeta s
    let n := infoN s
    let g := infoGamma s
    let mu := (a / (a + b)) * (1 - g / (d * (n - 1)))
    let mu2 := (a * (a + 1) / ((a + b) * (a + b + 1))) *
      (1 - 2 * g / (d * (n - 1)) + g ^ 2 / (d ^ 2 * (n - 1) * (n - 2)))
    oracleUpper d η ξ s ≤
      (1 / (2 * (1 - η))) * ((ξ - mu) + Real.sqrt ((ξ - mu) ^ 2 + (mu2 - mu ^ 2))) := by
  intro a b n g mu mu2
  have ha : 0 < a := infoAlpha_pos s
  have hb : 0 < b := infoBeta_pos s
  have hn : 0 < n := infoN_pos s
  have hg : 0 < g := infoGamma_pos s
  change 2 < n at hn2
  let P := priorMeasure a b n g
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_gammaMeasure hn hg
  let _ := isProbabilityMeasure_priorMeasure ha hb hn hg
  let X1 : ℝ → ℝ := fun θ ↦ θ
  let X2 : ℝ → ℝ := fun lam ↦ 1 - lam⁻¹ / d
  let X : ℝ × ℝ → ℝ := fun z ↦ X1 z.1 * X2 z.2
  have hi_θ1 : Integrable (fun θ : ℝ ↦ θ) (betaMeasure a b) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure ha hb 1
  have hi_θ2 : Integrable (fun θ : ℝ ↦ θ ^ 2) (betaMeasure a b) :=
    TauCeti.Probability.integrable_pow_betaMeasure ha hb 2
  have hi_l1 : Integrable (fun lam : ℝ ↦ lam⁻¹) (gammaMeasure n g) := by
    simpa only [pow_one] using (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff hn hg 1).mpr
      (by simp only [Nat.cast_one]; linarith)
  have hi_l2 : Integrable (fun lam : ℝ ↦ (lam ^ 2)⁻¹) (gammaMeasure n g) :=
    (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff hn hg 2).mpr
      (by simp only [Nat.cast_ofNat]; linarith)
  have hi_X2 : Integrable X2 (gammaMeasure n g) := (integrable_const 1).sub (hi_l1.div_const d)
  have hi_X2_sq : Integrable (fun lam ↦ (X2 lam) ^ 2) (gammaMeasure n g) := by
    have heq : (fun lam : ℝ ↦ (X2 lam) ^ 2) =
        fun lam ↦ 1 - 2 * lam⁻¹ / d + (lam ^ 2)⁻¹ / d ^ 2 := by
      funext lam; dsimp [X2]; ring
    rw [heq]; exact ((integrable_const 1).sub ((hi_l1.const_mul 2).div_const d)).add
      (hi_l2.div_const (d ^ 2))
  have hθ1 : ∫ θ, X1 θ ∂betaMeasure a b = a / (a + b) :=
    TauCeti.Probability.integral_id_betaMeasure ha hb
  have hθ2 : ∫ θ, (X1 θ) ^ 2 ∂betaMeasure a b = a * (a + 1) / ((a + b) * (a + b + 1)) := by
    dsimp [X1]; rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod ha hb 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one]
    field_simp [ha.ne', (add_pos ha hb).ne', (by linarith : a + b + 1 ≠ 0)]
  have hl1_val : ∫ lam, lam⁻¹ ∂gammaMeasure n g = g / (n - 1) := by
    have h := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := n) hg 1
      (by simp only [Nat.cast_one]; linarith)
    simp only [pow_one, Nat.cast_one] at h
    have hG : Real.Gamma n = (n - 1) * Real.Gamma (n - 1) := by
      have := Real.Gamma_add_one (by linarith : n - 1 ≠ 0); rwa [sub_add_cancel] at this
    rw [h, hG]
    field_simp [(by linarith : n - 1 ≠ 0), (Real.Gamma_pos_of_pos (by linarith : 0 < n - 1)).ne']
  have hl2_val : ∫ lam, (lam ^ 2)⁻¹ ∂gammaMeasure n g = g ^ 2 / ((n - 1) * (n - 2)) := by
    have h := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := n) hg 2
      (by simp only [Nat.cast_ofNat]; linarith)
    norm_num only [Nat.cast_ofNat] at h
    have hG1 : Real.Gamma (n - 1) = (n - 2) * Real.Gamma (n - 2) := by
      have := Real.Gamma_add_one (by linarith : n - 2 ≠ 0)
      rwa [show n - 2 + 1 = n - 1 by ring] at this
    have hG0 : Real.Gamma n = (n - 1) * Real.Gamma (n - 1) := by
      have := Real.Gamma_add_one (by linarith : n - 1 ≠ 0); rwa [sub_add_cancel] at this
    rw [h, hG0, hG1]
    field_simp [(by linarith : n - 1 ≠ 0), (by linarith : n - 2 ≠ 0),
      (Real.Gamma_pos_of_pos (by linarith : 0 < n - 2)).ne']
  have hX2_int : ∫ lam, X2 lam ∂gammaMeasure n g = 1 - g / (d * (n - 1)) := by
    dsimp [X2]; rw [integral_sub (integrable_const 1) (hi_l1.div_const d), integral_const,
      probReal_univ, one_smul, integral_div, hl1_val]
    field_simp [hd.ne', (by linarith : n - 1 ≠ 0)]
  have hX2_sq_int : ∫ lam, (X2 lam) ^ 2 ∂gammaMeasure n g =
      1 - 2 * g / (d * (n - 1)) + g ^ 2 / (d ^ 2 * (n - 1) * (n - 2)) := by
    have heq : (fun lam : ℝ ↦ (X2 lam) ^ 2) =
        fun lam ↦ 1 - 2 * lam⁻¹ / d + (lam ^ 2)⁻¹ / d ^ 2 := by
      funext lam; dsimp [X2]; ring
    rw [heq,
      integral_add (f := fun lam ↦ 1 - 2 * lam⁻¹ / d) (g := fun lam ↦ (lam ^ 2)⁻¹ / d ^ 2)
        ((integrable_const 1).sub ((hi_l1.const_mul 2).div_const d))
        (hi_l2.div_const (d ^ 2)),
      integral_sub (integrable_const 1) ((hi_l1.const_mul 2).div_const d),
      integral_const, probReal_univ, one_smul, integral_div, integral_const_mul, hl1_val,
      integral_div, hl2_val]
    field_simp [hd.ne', (by linarith : n - 1 ≠ 0), (by linarith : n - 2 ≠ 0)]
  have hi_X : Integrable X P := by dsimp only [P]; rw [priorMeasure_def]; exact hi_θ1.mul_prod hi_X2
  have hi_X_sq : Integrable (fun z ↦ (X z) ^ 2) P := by
    dsimp only [P]; rw [priorMeasure_def]; simpa only [X, mul_pow] using hi_θ2.mul_prod hi_X2_sq
  have hX_int : ∫ z, X z ∂P = mu := by
    dsimp only [P]; rw [priorMeasure_def, integral_prod_mul, hθ1, hX2_int]
  have hX_sq_int : ∫ z, (X z) ^ 2 ∂P = mu2 := by
    have heq : (fun z : ℝ × ℝ ↦ (X z) ^ 2) = fun z ↦ (X1 z.1) ^ 2 * (X2 z.2) ^ 2 := by
      funext z; dsimp [X]; ring
    rw [heq]; dsimp only [P]
    rw [priorMeasure_def, integral_prod_mul (fun θ ↦ X1 θ ^ 2) (fun lam ↦ X2 lam ^ 2),
      hθ2, hX2_sq_int]
  have hi_abs : Integrable (fun z ↦ |ξ - X z|) P := ((integrable_const ξ).sub hi_X).abs
  have hmax_le : ∫ z, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P ≤
      (1 / 2) * ((ξ - mu) + ∫ z, |ξ - X z| ∂P) := by
    have hi_rhs : Integrable (fun z ↦ (1 / 2) * ((ξ - X z) + |ξ - X z|)) P :=
      (((integrable_const ξ).sub hi_X).add hi_abs).const_mul (1 / 2)
    calc ∫ z, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P
        ≤ ∫ z, (1 / 2) * ((ξ - X z) + |ξ - X z|) ∂P := by
          refine integral_mono_ae ?_ hi_rhs ?_
          · refine Integrable.mono' (integrable_const (max ξ 0))
              ((measurable_const.sub (measurable_expectScoreParam d)).max
                measurable_const).aestronglyMeasurable ?_
            exact (ae_mem_Icc_and_pos_priorMeasure ha hb hn hg).mono fun z hz ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              exact max_le_max_right 0 (sub_le_self ξ (expectScoreParam_nonneg hd hz.1 hz.2.2))
          · filter_upwards [ae_mem_Icc_and_pos_priorMeasure ha hb hn hg] with z hz
            have hX_le : X z ≤ expectScoreParam d z.1 z.2 := by
              have hexp : 1 - Real.exp (-(z.2 * d)) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
              have hdiv : (1 - Real.exp (-(z.2 * d))) / (z.2 * d) ≤ 1 / (z.2 * d) :=
                div_le_div_of_nonneg_right hexp (mul_pos hz.2.2 hd).le
              have heq_X : X z = z.1 * (1 - 1 / (z.2 * d)) := by dsimp [X, X1, X2]; ring
              rw [heq_X, expectScoreParam_def, neg_mul]
              exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) hz.1
            calc max (ξ - expectScoreParam d z.1 z.2) 0
                ≤ max (ξ - X z) 0 := max_le_max_right 0 (sub_le_sub_left hX_le ξ)
              _ = (1 / 2) * ((ξ - X z) + |ξ - X z|) := by
                  rcases le_total 0 (ξ - X z) with h | h
                  · rw [max_eq_left h, abs_of_nonneg h]; ring
                  · rw [max_eq_right h, abs_of_nonpos h]; ring
      _ = (1 / 2) * ((ξ - mu) + ∫ z, |ξ - X z| ∂P) := by
          rw [integral_const_mul,
            integral_add (f := fun z ↦ ξ - X z) (g := fun z ↦ |ξ - X z|)
              ((integrable_const ξ).sub hi_X) hi_abs,
            integral_sub (integrable_const ξ) hi_X, integral_const, probReal_univ, one_smul,
            hX_int]
  have hi_sq_diff : Integrable (fun z ↦ (ξ - X z) ^ 2) P := by
    have heq : (fun z : ℝ × ℝ ↦ (ξ - X z) ^ 2) =
        fun z ↦ ξ ^ 2 - 2 * ξ * X z + (X z) ^ 2 := by funext z; ring
    rw [heq]; exact ((integrable_const _).sub (hi_X.const_mul (2 * ξ))).add hi_X_sq
  have hcs_sq : (∫ z, |ξ - X z| ∂P) ^ 2 ≤ (ξ - mu) ^ 2 + (mu2 - mu ^ 2) := by
    let Y : ℝ × ℝ → ℝ := fun z ↦ |ξ - X z|
    let c : ℝ := ∫ z, Y z ∂P
    have hvar : 0 ≤ ∫ z, (Y z - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have heq_var : (fun z : ℝ × ℝ ↦ (Y z - c) ^ 2) =
        fun z ↦ (ξ - X z) ^ 2 - 2 * c * Y z + c ^ 2 := by
      funext z
      calc (Y z - c) ^ 2 = |ξ - X z| ^ 2 - 2 * c * |ξ - X z| + c ^ 2 := by dsimp [Y]; ring
        _ = (ξ - X z) ^ 2 - 2 * c * |ξ - X z| + c ^ 2 := by rw [sq_abs]
    rw [heq_var,
      integral_add (f := fun z ↦ (ξ - X z) ^ 2 - 2 * c * Y z) (g := fun _ ↦ c ^ 2)
        (hi_sq_diff.sub (hi_abs.const_mul (2 * c))) (integrable_const _),
      integral_sub hi_sq_diff (hi_abs.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hvar
    have hsq_val : ∫ z, (ξ - X z) ^ 2 ∂P = (ξ - mu) ^ 2 + (mu2 - mu ^ 2) := by
      have heq : (fun z : ℝ × ℝ ↦ (ξ - X z) ^ 2) =
          fun z ↦ ξ ^ 2 - 2 * ξ * X z + (X z) ^ 2 := by funext z; ring
      rw [heq,
        integral_add (f := fun z ↦ ξ ^ 2 - 2 * ξ * X z) (g := fun z ↦ (X z) ^ 2)
          ((integrable_const _).sub (hi_X.const_mul (2 * ξ))) hi_X_sq,
        integral_sub (integrable_const _) (hi_X.const_mul (2 * ξ)), integral_const_mul,
        integral_const, probReal_univ, one_smul, hX_int, hX_sq_int]; ring
    change 0 ≤ ∫ z, (ξ - X z) ^ 2 ∂P - 2 * c * c + c ^ 2 at hvar
    rw [hsq_val] at hvar; dsimp [c] at hvar; linarith
  have hcs : ∫ z, |ξ - X z| ∂P ≤ Real.sqrt ((ξ - mu) ^ 2 + (mu2 - mu ^ 2)) :=
    Real.le_sqrt_of_sq_le hcs_sq
  rw [oracleUpper_def]
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη
  calc (1 / (1 - η)) * ∫ z, max (ξ - expectScoreParam d z.1 z.2) 0 ∂P
      ≤ (1 / (1 - η)) * ((1 / 2) * ((ξ - mu) + ∫ z, |ξ - X z| ∂P)) :=
        mul_le_mul_of_nonneg_left hmax_le (one_div_nonneg.mpr h1mη_pos.le)
    _ ≤ (1 / (1 - η)) * ((1 / 2) * ((ξ - mu) + Real.sqrt ((ξ - mu) ^ 2 + (mu2 - mu ^ 2)))) := by
        gcongr
    _ = (1 / (2 * (1 - η))) * ((ξ - mu) + Real.sqrt ((ξ - mu) ^ 2 + (mu2 - mu ^ 2))) := by
        field_simp [h1mη_pos.ne']

end CauchySchwarzBound

/-! ### Telescoping generalized-Pareto expectation bound -/

section Telescoping

private lemma infoState_eq_local {s₁ s₂ : InfoState} (hα : infoAlpha s₁ = infoAlpha s₂)
    (hβ : infoBeta s₁ = infoBeta s₂) (hn : infoN s₁ = infoN s₂)
    (hγ : infoGamma s₁ = infoGamma s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨a₁, _⟩, ⟨b₁, _⟩, ⟨n₁, _⟩, ⟨g₁, _⟩⟩
  rcases s₂ with ⟨⟨a₂, _⟩, ⟨b₂, _⟩, ⟨n₂, _⟩, ⟨g₂, _⟩⟩
  simp only [infoAlpha_def, infoBeta_def, infoN_def, infoGamma_def] at hα hβ hn hγ
  subst hα hβ hn hγ; rfl

private lemma mono_nat_step {f : ℕ → ℝ} {j M : ℕ}
    (hf : ∀ k, j ≤ k → k < M → f k ≤ f (k + 1)) :
    ∀ k, j ≤ k → k ≤ M → f j ≤ f k := by
  intro k hjk hkM
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (ih hf (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hkM)).trans
        (hf k (Nat.lt_succ_iff.mp hlt) hkM)

private lemma integrable_finset_sum_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ m ∈ s, Integrable (f m) μ) :
    Integrable (fun t ↦ ∑ m ∈ s, f m t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ m ∈ s, Integrable (f m) μ) :
    ∫ t, ∑ m ∈ s, f m t ∂μ = ∑ m ∈ s, ∫ t, f m t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ m ∈ s, Integrable (f m) μ := fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_local s f h2), ih h2]

private lemma integral_gp_le_telescoping {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hfm : Measurable f) {B : ℝ} (hfb : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (hf_mono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    {M j : ℕ} (hj : j < M) {x w b : ℕ → ℝ} (hx0 : x j = 0)
    (hx_mono : ∀ k, j ≤ k → k < M → x k ≤ x (k + 1))
    (hb_g : ∀ k, j < k → k ≤ M → f (x k) ≤ b k)
    (hb_mono : ∀ k, j < k → k < M → b k ≤ b (k + 1)) (hb_top : b M ≤ B)
    (hsurv : ∀ m, j < m → m ≤ M → ν.real (Ioi (x m)) ≤ w m) :
    ∫ t, f (max t 0) ∂ν ≤ b (j + 1) +
      (∑ m ∈ Finset.Ico (j + 1) M, (b (m + 1) - b m) * w m) + (B - b M) * w M := by
  have hx_nn : ∀ k, j ≤ k → k ≤ M → 0 ≤ x k := fun k h1 h2 ↦ hx0 ▸ mono_nat_step hx_mono k h1 h2
  let H : ℝ → ℝ := fun t ↦ b (j + 1) +
    (∑ m ∈ Finset.Ico (j + 1) M, (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t) +
    (Ioi (x M)).indicator (fun _ ↦ B - b M) t
  have hsum_eq : ∀ k, j + 1 ≤ k → k ≤ M →
      b (j + 1) + ∑ m ∈ Finset.Ico (j + 1) k, (b (m + 1) - b m) = b k := by
    intro k hjk hkM; induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hjk with heq | hlt
      · obtain rfl : k = j := by omega
        simp
      · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt)]
        have := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hkM); linarith
  have hpt : ∀ t, f (max t 0) ≤ H t := fun t ↦ by
    have hnn_ind : ∀ m ∈ Finset.Ico (j + 1) M,
        0 ≤ (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t := fun m hm ↦
      indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (hb_mono m (Finset.mem_Ico.mp hm).1
        (Finset.mem_Ico.mp hm).2)) _
    have hnn_top : 0 ≤ (Ioi (x M)).indicator (fun _ ↦ B - b M) t :=
      indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr hb_top) _
    by_cases htop : x M < max t 0
    · have ht_M : t ∈ Ioi (x M) := by
        rcases le_total 0 t with ht | ht
        · rwa [max_eq_left ht] at htop
        · linarith [hx_nn M hj.le le_rfl, max_eq_right ht ▸ htop]
      have hxm_lt : ∀ m ∈ Finset.Ico (j + 1) M, t ∈ Ioi (x m) := fun m hm ↦ by
        have hm1 : m ≤ M := Nat.le_of_lt (Finset.mem_Ico.mp hm).2
        have hxm_le : x m ≤ x M :=
          mono_nat_step (f := x) (j := m) (M := M)
            (fun k h1 h2 ↦ hx_mono k
              (Nat.le_trans (Nat.le_of_succ_le (Finset.mem_Ico.mp hm).1) h1) h2) M hm1 le_rfl
        exact lt_of_le_of_lt hxm_le ht_M
      have hsum_all : ∑ m ∈ Finset.Ico (j + 1) M,
          (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t =
          ∑ m ∈ Finset.Ico (j + 1) M, (b (m + 1) - b m) :=
        Finset.sum_congr rfl fun m hm ↦ indicator_of_mem (hxm_lt m hm) _
      dsimp only [H]; rw [hsum_all, indicator_of_mem ht_M]
      linarith [hsum_eq M (Nat.succ_le_of_lt hj) le_rfl, (hfb (max t 0)).2]
    · push Not at htop
      have hex : ∃ k, j + 1 ≤ k ∧ k ≤ M ∧ max t 0 ≤ x k := ⟨M, hj, le_rfl, htop⟩
      classical
      let k₀ := Nat.find hex
      have hk₀ := Nat.find_spec hex
      have hk₀_le : f (max t 0) ≤ b k₀ :=
        (hf_mono (le_max_right _ _) hk₀.2.2).trans (hb_g k₀ hk₀.1 hk₀.2.1)
      have hlow : ∑ m ∈ Finset.Ico (j + 1) k₀,
          (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t =
          ∑ m ∈ Finset.Ico (j + 1) k₀, (b (m + 1) - b m) := by
        refine Finset.sum_congr rfl fun m hm ↦ indicator_of_mem ?_ _
        have hlt_m : x m < max t 0 := by
          by_contra hle; push Not at hle
          have hmin := Nat.find_min' hex
            ⟨(Finset.mem_Ico.mp hm).1,
              Nat.le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hm).2) hk₀.2.1, hle⟩
          change k₀ ≤ m at hmin
          have hm_lt : m < k₀ := (Finset.mem_Ico.mp hm).2
          omega
        rcases le_total 0 t with ht | ht
        · rwa [max_eq_left ht] at hlt_m
        · linarith [hx_nn m (Nat.le_of_succ_le (Finset.mem_Ico.mp hm).1)
            (Nat.le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hm).2) hk₀.2.1),
            max_eq_right ht ▸ hlt_m]
      have hrem : 0 ≤ ∑ m ∈ Finset.Ico k₀ M,
          (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t :=
        Finset.sum_nonneg fun m hm ↦ hnn_ind m (Finset.mem_Ico.mpr
          ⟨Nat.le_trans hk₀.1 (Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2⟩)
      have hsum_ge : b k₀ ≤ b (j + 1) + ∑ m ∈ Finset.Ico (j + 1) M,
          (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t := by
        rw [← Finset.Ico_union_Ico_eq_Ico hk₀.1 hk₀.2.1,
          Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), hlow,
          ← add_assoc, hsum_eq k₀ hk₀.1 hk₀.2.1]
        linarith
      dsimp only [H]; linarith
  have hi_f : Integrable (fun t ↦ f (max t 0)) ν :=
    Integrable.of_bound (hfm.comp (measurable_id.max measurable_const)).aestronglyMeasurable B
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hfb _).1]; exact (hfb _).2)
  have hi_ind : ∀ m, Integrable ((Ioi (x m)).indicator fun _ : ℝ ↦ b (m + 1) - b m) ν := fun m ↦
    (integrable_const _).indicator measurableSet_Ioi
  have hi_sum : Integrable (fun t ↦ ∑ m ∈ Finset.Ico (j + 1) M,
      (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t) ν :=
    integrable_finset_sum_local _ _ fun m _ ↦ hi_ind m
  have hi_H : Integrable H ν :=
    ((integrable_const _).add hi_sum).add ((integrable_const _).indicator measurableSet_Ioi)
  have hH_val : ∫ t, H t ∂ν = b (j + 1) +
      (∑ m ∈ Finset.Ico (j + 1) M, (b (m + 1) - b m) * ν.real (Ioi (x m))) +
      (B - b M) * ν.real (Ioi (x M)) := by
    dsimp only [H]
    rw [integral_add
        (f := fun t ↦ b (j + 1) +
          ∑ m ∈ Finset.Ico (j + 1) M, (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t)
        (g := fun t ↦ (Ioi (x M)).indicator (fun _ ↦ B - b M) t)
        ((integrable_const _).add hi_sum) ((integrable_const _).indicator measurableSet_Ioi),
      integral_add (f := fun _ ↦ b (j + 1))
        (g := fun t ↦ ∑ m ∈ Finset.Ico (j + 1) M,
          (Ioi (x m)).indicator (fun _ ↦ b (m + 1) - b m) t)
        (integrable_const _) hi_sum,
      integral_const, probReal_univ, one_smul, integral_finset_sum_local _ _ fun m _ ↦ hi_ind m]
    simp_rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm (ν.real _)]
  have hsurv_sum : ∑ m ∈ Finset.Ico (j + 1) M, (b (m + 1) - b m) * ν.real (Ioi (x m)) ≤
      ∑ m ∈ Finset.Ico (j + 1) M, (b (m + 1) - b m) * w m :=
    Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
      (hsurv m (Finset.mem_Ico.mp hm).1 (Nat.le_of_lt (Finset.mem_Ico.mp hm).2))
      (sub_nonneg.mpr (hb_mono m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2))
  have hsurv_top : (B - b M) * ν.real (Ioi (x M)) ≤ (B - b M) * w M :=
    mul_le_mul_of_nonneg_left (hsurv M hj le_rfl) (sub_nonneg.mpr hb_top)
  linarith [integral_mono hi_f hi_H hpt, hH_val, hsurv_sum, hsurv_top]

/-- Telescoping step upper bound on `dualExpectNext s U` for a nonnegative, bounded,
$\gamma$-monotone function `U` using exact generalized-Pareto survival probabilities
$(g_0 / g_m)^n$. -/
theorem dualExpectNext_le_telescoping {s : InfoState} {U : InfoState → ℝ} (hUm : Measurable U)
    {B : ℝ} (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ B)
    (hU_mono : ∀ ⦃x y : InfoState⦄, infoAlpha x = infoAlpha y → infoBeta x = infoBeta y →
      infoN x = infoN y → infoGamma x ≤ infoGamma y → U x ≤ U y)
    {M j : ℕ} (hj : j < M) {g w bC bI : ℕ → ℝ} (hg0 : g j = infoGamma s)
    (hg_mono : ∀ k, j ≤ k → k < M → g k ≤ g (k + 1))
    (hw : ∀ m, j < m → m ≤ M → (infoGamma s / g m) ^ infoN s ≤ w m)
    (hbC : ∀ k (hk1 : j < k) (hk2 : k ≤ M),
      U (mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1) (g k)
        (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s) (add_pos (infoN_pos s) one_pos)
        (by linarith [infoGamma_pos s, hg0 ▸ mono_nat_step hg_mono k hk1.le hk2])) ≤ bC k)
    (hbC_mono : ∀ k, j < k → k < M → bC k ≤ bC (k + 1)) (hbC_top : bC M ≤ B)
    (hbI : ∀ k (hk1 : j < k) (hk2 : k ≤ M),
      U (mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1) (g k)
        (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos) (add_pos (infoN_pos s) one_pos)
        (by linarith [infoGamma_pos s, hg0 ▸ mono_nat_step hg_mono k hk1.le hk2])) ≤ bI k)
    (hbI_mono : ∀ k, j < k → k < M → bI k ≤ bI (k + 1)) (hbI_top : bI M ≤ B) :
    dualExpectNext s U ≤
      (infoAlpha s / (infoAlpha s + infoBeta s)) * (bC (j + 1) +
        (∑ m ∈ Finset.Ico (j + 1) M, (bC (m + 1) - bC m) * w m) + (B - bC M) * w M) +
      (infoBeta s / (infoAlpha s + infoBeta s)) * (bI (j + 1) +
        (∑ m ∈ Finset.Ico (j + 1) M, (bI (m + 1) - bI m) * w m) + (B - bI M) * w M) := by
  have hg_ge : ∀ k, j ≤ k → k ≤ M → infoGamma s ≤ g k := fun k h1 h2 ↦
    hg0 ▸ mono_nat_step hg_mono k h1 h2
  let ν := TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
    (div_pos (infoGamma_pos s) (infoN_pos s)) (1 / infoN s)
  have hsurv : ∀ m, j < m → m ≤ M → ν.real (Ioi (g m - g j)) ≤ w m := fun m hm1 hm2 ↦ by
    have hgm_ge : g j ≤ g m := hg0 ▸ hg_ge m hm1.le hm2
    have hgm_pos : 0 < g m := (infoGamma_pos s).trans_le (hg_ge m hm1.le hm2)
    have hw_eq : 1 + (1 / infoN s) * (g m - g j) / (infoGamma s / infoN s) =
        g m / infoGamma s := by
      rw [hg0]; field_simp [(infoN_pos s).ne', (infoGamma_pos s).ne']; ring
    have hcdf := TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero
      (div_pos (infoGamma_pos s) (infoN_pos s)) (one_div_pos.mpr (infoN_pos s)).ne'
      (sub_nonneg.mpr hgm_ge) (by rw [hw_eq]; exact div_pos hgm_pos (infoGamma_pos s))
    have hreal : ν.real (Ioi (g m - g j)) = 1 - cdf ν (g m - g j) := by
      rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    rw [hreal, hcdf, hw_eq, sub_sub_cancel]
    calc (g m / infoGamma s) ^ (-1 / (1 / infoN s))
        = (infoGamma s / g m) ^ infoN s := by
          rw [neg_div, one_div_one_div, Real.rpow_neg (div_pos hgm_pos (infoGamma_pos s)).le,
            ← Real.inv_rpow (div_pos hgm_pos (infoGamma_pos s)).le, inv_div]
      _ ≤ w m := hw m hm1 hm2
  let x := fun k ↦ g k - g j
  let fC : ℝ → ℝ := fun t ↦ U (mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1)
    (infoGamma s + max t 0) (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s)
    (add_pos (infoN_pos s) one_pos) (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _)))
  let fI : ℝ → ℝ := fun t ↦ U (mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1)
    (infoGamma s + max t 0) (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos)
    (add_pos (infoN_pos s) one_pos) (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _)))
  have hsC : Measurable fun t : ℝ ↦ mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1)
      (infoGamma s + max t 0) (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s)
      (add_pos (infoN_pos s) one_pos)
      (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _)) := by
    simp only [mkInfoState_def]
    refine measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk ?_))
    exact Measurable.subtype_mk
      (measurable_const.add (measurable_id.max (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))))
  have hsI : Measurable fun t : ℝ ↦ mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1)
      (infoGamma s + max t 0) (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos)
      (add_pos (infoN_pos s) one_pos)
      (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _)) := by
    simp only [mkInfoState_def]
    refine measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk ?_))
    exact Measurable.subtype_mk
      (measurable_const.add (measurable_id.max (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))))
  have hfC_m : Measurable fC := hUm.comp hsC
  have hfI_m : Measurable fI := hUm.comp hsI
  have hC_int := integral_gp_le_telescoping hfC_m (fun t ↦ hUb _)
    (fun t₁ t₂ _ h2 ↦ hU_mono rfl rfl rfl (by
      simp only [infoGamma_mkInfoState]; linarith [max_le_max_right 0 h2]))
    hj (sub_self (g j)) (fun k h1 h2 ↦ sub_le_sub_right (hg_mono k h1 h2) _)
    (fun k hk1 hk2 ↦ by
      dsimp only [fC]
      have heq : infoGamma s + max (g k - g j) 0 = g k := by
        rw [max_eq_left (sub_nonneg.mpr (hg0 ▸ hg_ge k hk1.le hk2)), hg0]; ring
      convert hbC k hk1 hk2 using 2
      exact infoState_eq_local rfl rfl rfl heq)
    hbC_mono hbC_top hsurv
  have hI_int := integral_gp_le_telescoping hfI_m (fun t ↦ hUb _)
    (fun t₁ t₂ _ h2 ↦ hU_mono rfl rfl rfl (by
      simp only [infoGamma_mkInfoState]; linarith [max_le_max_right 0 h2]))
    hj (sub_self (g j)) (fun k h1 h2 ↦ sub_le_sub_right (hg_mono k h1 h2) _)
    (fun k hk1 hk2 ↦ by
      dsimp only [fI]
      have heq : infoGamma s + max (g k - g j) 0 = g k := by
        rw [max_eq_left (sub_nonneg.mpr (hg0 ▸ hg_ge k hk1.le hk2)), hg0]; ring
      convert hbI k hk1 hk2 using 2
      exact infoState_eq_local rfl rfl rfl heq)
    hbI_mono hbI_top hsurv
  have hsc_eq : (fun t ↦ U (stepCorrect s t)) = fun t ↦ fC (max t 0) := by
    funext t
    exact congrArg U (infoState_eq_local rfl rfl rfl
      (by simp only [infoGamma_stepCorrect, infoGamma_mkInfoState, max_eq_left (le_max_right t 0)]))
  have hsi_eq : (fun t ↦ U (stepIncorrect s t)) = fun t ↦ fI (max t 0) := by
    funext t
    exact congrArg U (infoState_eq_local rfl rfl rfl (by
      simp only [infoGamma_stepIncorrect, infoGamma_mkInfoState, max_eq_left (le_max_right t 0)]))
  rw [dualExpectNext_def, hsc_eq, hsi_eq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hC_int
      (div_nonneg (infoAlpha_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le))
    (mul_le_mul_of_nonneg_left hI_int
      (div_nonneg (infoBeta_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le))

end Telescoping

end Papers.arxiv_2103_03766

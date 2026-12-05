module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2109_02817.Setup

import TauCeti.Probability.Independence.InfinitePi

/-!
# Section 4 Kernel Probability Bounds and Almost-Sure Sample Support Properties

This module establishes probability bounds, `unitInterval`-valued wrappers, measurability for the
Section 4 conditional binomial kernels $p_c^>(t, x)$, $\pi^A(t)$, $\pi^B(t, x)$, $\rho^A(t, x)$,
and $\rho^B(t, x)$, together with almost-sure positivity, pairwise distinctness, and finite-endpoint
support bounds on `sampleMeasure n μF μG p` for Ross Maller, Sidney Resnick, and Soudabeh
Shemehsavar, *Exact and Asymptotic Tests for Sufficient Followup in Censored Survival Data*
(`arXiv:2109.02817`).

## Main declarations

- `Papers.«arxiv-2109.02817».pcGtUnit`, `rhoAUnit`, `rhoBUnit`, `rhoUnit`:
  `unitInterval`-valued binomial success probabilities $p_c^>(t, x)$, $\rho^A(t, x)$,
  $\rho^B(t, x)$, and piecewise $\rho(t, x)$, with `rhoA_eq_div` and `rhoB_eq_div`.
- `Papers.«arxiv-2109.02817».obsPairPiMeasure`: product law of $(T_i, C_i)_{i=1}^n$.
- `Papers.«arxiv-2109.02817».ae_sampleTime_pos`, `ae_sampleTime_pairwise_ne`,
  `ae_sampleMaxTime_le_of_rightEndpoint`, `ae_sampleMaxUncensored_le_of_rightEndpoint`:
  almost-sure sample-space properties and endpoint bounds.

## Source correspondence

- `\label{piA}`, `\label{piB}`, `\label{pctx}`, `\label{rhodef}`: probability bounds and
  `unitInterval` kernels `pcGtUnit`, `rhoAUnit`, `rhoBUnit`, `rhoUnit`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### 1. Kernel Probability Bounds, `unitInterval` Kernels, and Measurability -/

section KernelBounds

/-- `censoredIncrement` is everywhere nonnegative for `p ≤ 1`. -/
theorem censoredIncrement_nonneg (μF μG : Measure ℝ) {p : ℝ} (hp1 : p ≤ 1) (a b : ℝ) :
    0 ≤ censoredIncrement μF μG p a b := by
  rw [censoredIncrement_def]
  exact setIntegral_nonneg measurableSet_Ioc fun z _ ↦ improperSurvival_nonneg hp1 z

/-- `uncensoredIncrement` is everywhere nonnegative for `0 ≤ p`. -/
theorem uncensoredIncrement_nonneg (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 ≤ p) (a b : ℝ) :
    0 ≤ uncensoredIncrement μF μG p a b := by
  rw [uncensoredIncrement_def]
  exact mul_nonneg hp0 (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y)

/-- Integrability of `survivalFun μG` with respect to any finite measure `μF`. -/
theorem integrable_survivalFun_measure (μF μG : Measure ℝ) [IsFiniteMeasure μF] :
    Integrable (survivalFun μG) μF :=
  Integrable.of_bound (measurable_survivalFun μG).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (survivalFun_nonneg μG y)]; exact survivalFun_le_one μG y)

/-- Integrability of `improperSurvival μF p` with respect to any finite measure `μG`. -/
theorem integrable_improperSurvival_measure (μF μG : Measure ℝ) [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Integrable (improperSurvival μF p) μG :=
  Integrable.of_bound (antitone_improperSurvival μF hp0).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (improperSurvival_nonneg hp1 z)]; exact improperSurvival_le_one hp0 z)

/-- When `μF` has zero mass on `(-∞, 0]` and `a ≤ 0 ≤ t`, integrating over `(a, t]` agrees with
integrating over `(0, t]`. -/
theorem uncensoredIncrement_eq_zero_left (μF μG : Measure ℝ) [IsNonnegContinuousProb μF]
    (p : ℝ) {a t : ℝ} (ha : a ≤ 0) (ht : 0 ≤ t) :
    uncensoredIncrement μF μG p a t = uncensoredIncrement μF μG p 0 t := by
  rw [uncensoredIncrement_def, uncensoredIncrement_def]; congr 1
  have hdisj : Disjoint (Set.Ioc a 0) (Set.Ioc 0 t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  have hint1 : IntegrableOn (survivalFun μG) (Set.Ioc a 0) μF :=
    (integrable_survivalFun_measure μF μG).integrableOn
  have hint2 : IntegrableOn (survivalFun μG) (Set.Ioc 0 t) μF :=
    (integrable_survivalFun_measure μF μG).integrableOn
  have hnull : μF (Set.Ioc a 0) = 0 := measure_mono_null (fun _ hy ↦ hy.2) (measure_Iic_zero μF)
  rw [← Set.Ioc_union_Ioc_eq_Ioc ha ht, setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
    Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, zero_add]

/-- For `IsNonnegContinuousProb μF` and `0 ≤ p`, `uncensoredIncrement μF μG p a t` never exceeds
`uncensoredIncrement μF μG p 0 t`. -/
theorem uncensoredIncrement_le_zero_left (μF μG : Measure ℝ) [IsNonnegContinuousProb μF]
    {p : ℝ} (hp0 : 0 ≤ p) (a t : ℝ) :
    uncensoredIncrement μF μG p a t ≤ uncensoredIncrement μF μG p 0 t := by
  rcases le_or_gt t 0 with ht | ht
  · have hnull : μF (Set.Ioc a t) = 0 :=
      measure_mono_null (fun _ (hy : _ ∈ Set.Ioc a t) ↦ hy.2.trans ht) (measure_Iic_zero μF)
    rw [uncensoredIncrement_def, uncensoredIncrement_def, Set.Ioc_eq_empty (not_lt.mpr ht),
      setIntegral_empty, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  · rcases le_or_gt a 0 with ha | ha
    · rw [uncensoredIncrement_eq_zero_left μF μG p ha ht.le]
    · rw [uncensoredIncrement_def, uncensoredIncrement_def]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
          (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_left ha.le))) hp0

/-- For `0 ≤ t`, `uncensoredIncrement μF μG p 0 t ≤ obsCdf μF μG p t`. -/
theorem uncensoredIncrement_le_obsCdf (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    uncensoredIncrement μF μG p 0 t ≤ obsCdf μF μG p t := by
  rw [obsCdf_eq_uncensored_add_censored μF μG hp0 hp1 ht]
  linarith [censoredIncrement_nonneg μF μG hp1 0 t]

/-- `pcGt μF μG p t x` lies in `[0, 1]` for `p ∈ [0, 1]`. -/
theorem pcGt_mem_unitInterval (μF μG : Measure ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    pcGt μF μG p t x ∈ unitInterval := by
  rw [pcGt_def]
  have hc := censoredIncrement_nonneg μF μG hp1 t x
  have hh := obsCdf_nonneg μF μG hp0 t
  exact ⟨div_nonneg hc (add_nonneg hc hh), div_le_one_of_le₀ (le_add_of_nonneg_right hh)
    (add_nonneg hc hh)⟩

/-- `piA μF μG p t` lies in `[0, 1]` for `p ∈ [0, 1]`. -/
theorem piA_mem_unitInterval (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    piA μF μG p t ∈ unitInterval := by
  rw [piA_def]
  rcases le_or_gt t 0 with ht | ht
  · simp [Set.Ioc_eq_empty (not_lt.mpr ht)]
  · have hu : 0 ≤ p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_nonneg μF μG hp0 0 t
    have huh : p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF ≤ obsCdf μF μG p t := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_le_obsCdf μF μG hp0 hp1 ht.le
    exact ⟨div_nonneg hu (obsCdf_nonneg μF μG hp0 t),
      div_le_one_of_le₀ huh (obsCdf_nonneg μF μG hp0 t)⟩

/-- `piB μF μG p t x` lies in `[0, 1]` for `p ∈ [0, 1]`. -/
theorem piB_mem_unitInterval (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    piB μF μG p t x ∈ unitInterval := by
  rw [piB_def]
  rcases le_or_gt t 0 with ht | ht
  · have hnull : μF (Set.Ioc (2 * t - x) t) = 0 :=
      measure_mono_null (fun _ (hy : _ ∈ Set.Ioc (2 * t - x) t) ↦ hy.2.trans ht)
        (measure_Iic_zero μF)
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, mul_zero, zero_div]
    exact ⟨le_rfl, zero_le_one⟩
  · have hu : 0 ≤ p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_nonneg μF μG hp0 (2 * t - x) t
    have hle : p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF ≤
        p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_le_zero_left μF μG hp0 (2 * t - x) t
    have huh : p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF ≤ obsCdf μF μG p t :=
      hle.trans (by
        simpa [uncensoredIncrement_def] using uncensoredIncrement_le_obsCdf μF μG hp0 hp1 ht.le)
    exact ⟨div_nonneg hu (obsCdf_nonneg μF μG hp0 t),
      div_le_one_of_le₀ huh (obsCdf_nonneg μF μG hp0 t)⟩

/-- `rhoA μF μG p t x` lies in `[0, 1]` for `p ∈ [0, 1]`. -/
theorem rhoA_mem_unitInterval (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    rhoA μF μG p t x ∈ unitInterval := by
  rw [rhoA_def]
  have h1 := pcGt_mem_unitInterval μF μG hp0 hp1 t x
  exact unitInterval.mul_mem ⟨sub_nonneg.mpr h1.2, sub_le_self 1 h1.1⟩
    (piA_mem_unitInterval μF μG hp0 hp1 t)

/-- `rhoB μF μG p t x` lies in `[0, 1]` for `p ∈ [0, 1]`. -/
theorem rhoB_mem_unitInterval (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    rhoB μF μG p t x ∈ unitInterval := by
  rw [rhoB_def]
  have h1 := pcGt_mem_unitInterval μF μG hp0 hp1 t x
  exact unitInterval.mul_mem ⟨sub_nonneg.mpr h1.2, sub_le_self 1 h1.1⟩
    (piB_mem_unitInterval μF μG hp0 hp1 t x)

/-- When `2 * t ≤ x` and `0 ≤ t`, `piB μF μG p t x = piA μF μG p t`. -/
theorem piB_eq_piA_of_le (μF μG : Measure ℝ) [IsNonnegContinuousProb μF]
    {p t x : ℝ} (ht : 0 ≤ t) (hle : 2 * t ≤ x) :
    piB μF μG p t x = piA μF μG p t := by
  rw [piB_def, piA_def]
  have h := uncensoredIncrement_eq_zero_left μF μG p (a := 2 * t - x) (by linarith) ht
  simp only [uncensoredIncrement_def] at h; rw [h]

/-- When `2 * t ≤ x` and `0 ≤ t`, `rhoB μF μG p t x = rhoA μF μG p t x`. -/
theorem rhoB_eq_rhoA_of_le (μF μG : Measure ℝ) [IsNonnegContinuousProb μF]
    {p t x : ℝ} (ht : 0 ≤ t) (hle : 2 * t ≤ x) :
    rhoB μF μG p t x = rhoA μF μG p t x := by
  rw [rhoB_def, rhoA_def, piB_eq_piA_of_le μF μG ht hle]

/-- Single-ratio form of `rhoA`. -/
theorem rhoA_eq_div (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t x : ℝ} (ht : 0 ≤ t) :
    rhoA μF μG p t x =
      (p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF) /
        (censoredIncrement μF μG p t x + obsCdf μF μG p t) := by
  rw [rhoA_def, pcGt_def, piA_def]
  have hh := obsCdf_nonneg μF μG hp0 t
  have hc := censoredIncrement_nonneg μF μG hp1 t x
  rcases hh.eq_or_lt with hh0 | hhpos
  · have hle : p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF ≤ obsCdf μF μG p t := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_le_obsCdf μF μG hp0 hp1 ht
    have hge : 0 ≤ p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_nonneg μF μG hp0 0 t
    have hu : p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF = 0 := by linarith
    simp [← hh0, hu]
  · have hden : censoredIncrement μF μG p t x + obsCdf μF μG p t ≠ 0 := by linarith
    field_simp [hhpos.ne', hden]; ring

/-- Single-ratio form of `rhoB`. -/
theorem rhoB_eq_div (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t x : ℝ} (ht : 0 ≤ t) :
    rhoB μF μG p t x =
      (p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF) /
        (censoredIncrement μF μG p t x + obsCdf μF μG p t) := by
  rw [rhoB_def, pcGt_def, piB_def]
  have hh := obsCdf_nonneg μF μG hp0 t
  have hc := censoredIncrement_nonneg μF μG hp1 t x
  rcases hh.eq_or_lt with hh0 | hhpos
  · have h1 : p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF ≤
        p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_le_zero_left μF μG hp0 (2 * t - x) t
    have h2 : p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF ≤ obsCdf μF μG p t := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_le_obsCdf μF μG hp0 hp1 ht
    have hge : 0 ≤ p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF := by
      simpa [uncensoredIncrement_def] using uncensoredIncrement_nonneg μF μG hp0 (2 * t - x) t
    have hu : p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF = 0 := by linarith
    simp [← hh0, hu]
  · have hden : censoredIncrement μF μG p t x + obsCdf μF μG p t ≠ 0 := by linarith
    field_simp [hhpos.ne', hden]; ring

/-- `unitInterval`-valued version of `pcGt μF μG p t x`. -/
def pcGtUnit (μF μG : Measure ℝ) (p t x : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (pcGt μF μG p t x)

/-- Definitional unfolding of `pcGtUnit`. -/
theorem pcGtUnit_def (μF μG : Measure ℝ) (p t x : ℝ) :
    pcGtUnit μF μG p t x = Set.projIcc 0 1 zero_le_one (pcGt μF μG p t x) := rfl

/-- `unitInterval`-valued version of `rhoA μF μG p t x`. -/
def rhoAUnit (μF μG : Measure ℝ) (p t x : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (rhoA μF μG p t x)

/-- Definitional unfolding of `rhoAUnit`. -/
theorem rhoAUnit_def (μF μG : Measure ℝ) (p t x : ℝ) :
    rhoAUnit μF μG p t x = Set.projIcc 0 1 zero_le_one (rhoA μF μG p t x) := rfl

/-- `unitInterval`-valued version of `rhoB μF μG p t x`. -/
def rhoBUnit (μF μG : Measure ℝ) (p t x : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (rhoB μF μG p t x)

/-- Definitional unfolding of `rhoBUnit`. -/
theorem rhoBUnit_def (μF μG : Measure ℝ) (p t x : ℝ) :
    rhoBUnit μF μG p t x = Set.projIcc 0 1 zero_le_one (rhoB μF μG p t x) := rfl

/-- Piecewise `unitInterval` success probability $\rho(t, x)$: equals `rhoAUnit` when
$2t \le x$ and `rhoBUnit` when $x < 2t$. -/
def rhoUnit (μF μG : Measure ℝ) (p t x : ℝ) : unitInterval :=
  if 2 * t ≤ x then rhoAUnit μF μG p t x else rhoBUnit μF μG p t x

/-- Definitional unfolding of `rhoUnit`. -/
theorem rhoUnit_def (μF μG : Measure ℝ) (p t x : ℝ) :
    rhoUnit μF μG p t x = if 2 * t ≤ x then rhoAUnit μF μG p t x else rhoBUnit μF μG p t x := rfl

@[simp] theorem coe_pcGtUnit (μF μG : Measure ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    (pcGtUnit μF μG p t x : ℝ) = pcGt μF μG p t x := by
  rw [pcGtUnit_def, Set.projIcc_of_mem zero_le_one (pcGt_mem_unitInterval μF μG hp0 hp1 t x)]

@[simp] theorem coe_rhoAUnit (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    (rhoAUnit μF μG p t x : ℝ) = rhoA μF μG p t x := by
  rw [rhoAUnit_def, Set.projIcc_of_mem zero_le_one (rhoA_mem_unitInterval μF μG hp0 hp1 t x)]

@[simp] theorem coe_rhoBUnit (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    (rhoBUnit μF μG p t x : ℝ) = rhoB μF μG p t x := by
  rw [rhoBUnit_def, Set.projIcc_of_mem zero_le_one (rhoB_mem_unitInterval μF μG hp0 hp1 t x)]

@[simp] theorem rhoUnit_of_le (μF μG : Measure ℝ) (p : ℝ) {t x : ℝ} (hle : 2 * t ≤ x) :
    rhoUnit μF μG p t x = rhoAUnit μF μG p t x := by rw [rhoUnit_def, ite_eq_left hle]

@[simp] theorem rhoUnit_of_lt (μF μG : Measure ℝ) (p : ℝ) {t x : ℝ} (hlt : x < 2 * t) :
    rhoUnit μF μG p t x = rhoBUnit μF μG p t x := by rw [rhoUnit_def, ite_eq_right hlt.not_ge]

@[simp] theorem coe_rhoUnit (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    (rhoUnit μF μG p t x : ℝ) =
      if 2 * t ≤ x then rhoA μF μG p t x else rhoB μF μG p t x := by
  rw [rhoUnit_def]; split_ifs <;> simp [hp0, hp1]

private lemma measurable_setIntegral_Ioc_pair {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    {a b : ℝ × ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun z : ℝ × ℝ ↦ ∫ x in Set.Ioc (a z) (b z), f x ∂μ := by
  have heq : (fun z : ℝ × ℝ ↦ ∫ x in Set.Ioc (a z) (b z), f x ∂μ) =
      fun z ↦ if a z ≤ b z then
        (∫ x in Set.Iic (b z), f x ∂μ) - (∫ x in Set.Iic (a z), f x ∂μ) else 0 := by
    ext z; split_ifs with hab
    · have hdisj : Disjoint (Set.Iic (a z)) (Set.Ioc (a z) (b z)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
      rw [← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union hdisj measurableSet_Ioc
        hf_int.integrableOn hf_int.integrableOn, add_sub_cancel_left]
    · rw [Set.Ioc_eq_empty (fun hlt ↦ hab hlt.le), setIntegral_empty]
  have hm : Measurable fun t : ℝ ↦ ∫ x in Set.Iic t, f x ∂μ :=
    Monotone.measurable fun _ _ hst ↦ setIntegral_mono_set hf_int.integrableOn
      (ae_of_all _ hf_nn) (Eventually.of_forall (Set.Iic_subset_Iic.mpr hst))
  rw [heq]
  exact Measurable.ite (measurableSet_le ha hb) ((hm.comp hb).sub (hm.comp ha)) measurable_const

@[fun_prop] theorem measurable_censoredIncrement (μF μG : Measure ℝ) [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable fun z : ℝ × ℝ ↦ censoredIncrement μF μG p z.1 z.2 := by
  simp_rw [censoredIncrement_def]
  exact measurable_setIntegral_Ioc_pair (integrable_improperSurvival_measure μF μG hp0 hp1)
    (fun z ↦ improperSurvival_nonneg hp1 z) measurable_fst measurable_snd

@[fun_prop] theorem measurable_obsCdf (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable (obsCdf μF μG p) := (monotone_obsCdf μF μG hp0 hp1).measurable

@[fun_prop] theorem measurable_pcGt (μF μG : Measure ℝ) [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable fun z : ℝ × ℝ ↦ pcGt μF μG p z.1 z.2 := by
  simp_rw [pcGt_def]
  exact (measurable_censoredIncrement μF μG hp0 hp1).div
    ((measurable_censoredIncrement μF μG hp0 hp1).add
      ((measurable_obsCdf μF μG hp0 hp1).comp measurable_fst))

@[fun_prop] theorem measurable_piA (μF μG : Measure ℝ) [IsFiniteMeasure μF] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : Measurable (piA μF μG p) := by
  rw [show piA μF μG p = fun t ↦
      (p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF) / obsCdf μF μG p t from
    funext (piA_def μF μG p)]
  have h1 : Measurable fun t : ℝ ↦ ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF :=
    (measurable_setIntegral_Ioc_pair (integrable_survivalFun_measure μF μG)
      (survivalFun_nonneg μG) (measurable_const (a := (0 : ℝ))) measurable_fst).comp
      (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  exact (measurable_const.mul h1).div (measurable_obsCdf μF μG hp0 hp1)

@[fun_prop] theorem measurable_piB (μF μG : Measure ℝ) [IsFiniteMeasure μF] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : Measurable fun z : ℝ × ℝ ↦ piB μF μG p z.1 z.2 := by
  rw [show (fun z : ℝ × ℝ ↦ piB μF μG p z.1 z.2) = fun z ↦
      (p * ∫ y in Set.Ioc (2 * z.1 - z.2) z.1, survivalFun μG y ∂μF) / obsCdf μF μG p z.1 from
    funext fun z ↦ piB_def μF μG p z.1 z.2]
  have h1 := measurable_setIntegral_Ioc_pair (integrable_survivalFun_measure μF μG)
    (survivalFun_nonneg μG)
    (((measurable_const (a := (2 : ℝ))).mul measurable_fst).sub measurable_snd) measurable_fst
  exact (measurable_const.mul h1).div ((measurable_obsCdf μF μG hp0 hp1).comp measurable_fst)

@[fun_prop] theorem measurable_rhoA (μF μG : Measure ℝ) [IsFiniteMeasure μF] [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measurable fun z : ℝ × ℝ ↦ rhoA μF μG p z.1 z.2 := by
  simp_rw [rhoA_def]
  exact (measurable_const.sub (measurable_pcGt μF μG hp0 hp1)).mul
    ((measurable_piA μF μG hp0 hp1).comp measurable_fst)

@[fun_prop] theorem measurable_rhoB (μF μG : Measure ℝ) [IsFiniteMeasure μF] [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measurable fun z : ℝ × ℝ ↦ rhoB μF μG p z.1 z.2 := by
  simp_rw [rhoB_def]
  exact (measurable_const.sub (measurable_pcGt μF μG hp0 hp1)).mul (measurable_piB μF μG hp0 hp1)

@[fun_prop] theorem measurable_pcGtUnit (μF μG : Measure ℝ) [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable fun z : ℝ × ℝ ↦ pcGtUnit μF μG p z.1 z.2 := by
  simp_rw [pcGtUnit_def]
  exact continuous_projIcc.measurable.comp (measurable_pcGt μF μG hp0 hp1)

@[fun_prop] theorem measurable_rhoAUnit (μF μG : Measure ℝ) [IsFiniteMeasure μF]
    [IsFiniteMeasure μG] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable fun z : ℝ × ℝ ↦ rhoAUnit μF μG p z.1 z.2 := by
  simp_rw [rhoAUnit_def]
  exact continuous_projIcc.measurable.comp (measurable_rhoA μF μG hp0 hp1)

@[fun_prop] theorem measurable_rhoBUnit (μF μG : Measure ℝ) [IsFiniteMeasure μF]
    [IsFiniteMeasure μG] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable fun z : ℝ × ℝ ↦ rhoBUnit μF μG p z.1 z.2 := by
  simp_rw [rhoBUnit_def]
  exact continuous_projIcc.measurable.comp (measurable_rhoB μF μG hp0 hp1)

@[fun_prop] theorem measurable_rhoUnit (μF μG : Measure ℝ) [IsFiniteMeasure μF] [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measurable fun z : ℝ × ℝ ↦ rhoUnit μF μG p z.1 z.2 := by
  simp_rw [rhoUnit_def]
  exact Measurable.ite (measurableSet_le (measurable_const.mul measurable_fst) measurable_snd)
    (measurable_rhoAUnit μF μG hp0 hp1) (measurable_rhoBUnit μF μG hp0 hp1)

@[fun_prop] theorem measurable_jointMaxDensityWeight (μF μG : Measure ℝ) [IsFiniteMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Measurable fun z : ℝ × ℝ ↦ jointMaxDensityWeight μF μG p n z.1 z.2 := by
  simp_rw [jointMaxDensityWeight_def]
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)) ?_ measurable_const
  exact ((measurable_const.mul (((measurable_censoredIncrement μF μG hp0 hp1).add
    ((measurable_obsCdf μF μG hp0 hp1).comp measurable_fst)).pow_const (n - 2))).mul
    ((measurable_survivalFun μG).comp measurable_fst)).mul
    ((antitone_improperSurvival μF hp0).measurable.comp measurable_snd)

/-- Measurability of the binomial probability `(binomial n q).real {k}` as a function of
`q : unitInterval`. -/
theorem measurable_binomial_real_singleton (n k : ℕ) :
    Measurable fun q : unitInterval ↦ (binomial n q).real {k} := by
  have heq : (fun q : unitInterval ↦ (binomial n q).real {k}) =
      fun q : unitInterval ↦ (n.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) :=
    funext fun q ↦ binomial_real_singleton n k q
  rw [heq]
  exact (measurable_const.mul (measurable_subtype_coe.pow_const k)).mul
    ((measurable_const.sub measurable_subtype_coe).pow_const (n - k))

/-- Measurability of the binomial probability `(binomial n q) {k}` in `ℝ≥0∞`. -/
theorem measurable_binomial_singleton (n k : ℕ) :
    Measurable fun q : unitInterval ↦ (binomial n q) {k} := by
  have heq : (fun q : unitInterval ↦ (binomial n q) {k}) =
      fun q ↦ ENNReal.ofReal ((binomial n q).real {k}) :=
    funext fun q ↦ (ofReal_measureReal).symm
  rw [heq]; exact ENNReal.measurable_ofReal.comp (measurable_binomial_real_singleton n k)

end KernelBounds

/-! ### 2. Almost-Sure Sample Properties and Finite-Endpoint Support Bounds -/

section SupportBounds

variable {n : ℕ}

/-- Product law of the `n` observed pairs `(T_i, C_i)` on `Fin n → ℝ × Bool`. -/
def obsPairPiMeasure (n : ℕ) (μF μG : Measure ℝ) (p : ℝ) : Measure (Fin n → ℝ × Bool) :=
  Measure.pi fun _ : Fin n ↦ obsPairMeasure μF μG p

/-- Definitional unfolding of `obsPairPiMeasure`. -/
theorem obsPairPiMeasure_def (n : ℕ) (μF μG : Measure ℝ) (p : ℝ) :
    obsPairPiMeasure n μF μG p = Measure.pi fun _ : Fin n ↦ obsPairMeasure μF μG p := rfl

/-- Marginal of `obsPairMeasure μF μG p` on the first coordinate is `obsMeasure μF μG p`. -/
theorem map_fst_obsPairMeasure (μF μG : Measure ℝ) (p : ℝ) :
    (obsPairMeasure μF μG p).map Prod.fst = obsMeasure μF μG p := by
  rw [obsPairMeasure_def, obsMeasure_def, Measure.map_map measurable_fst measurable_obsPair]; rfl

/-- Pushforward of `sampleMeasure n μF μG p` under `fun ω i ↦ obsPair (ω i)` is
`obsPairPiMeasure n μF μG p`. -/
theorem map_obsPairSample_sampleMeasure (n : ℕ) (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sampleMeasure n μF μG p).map (fun ω i ↦ obsPair (ω i)) = obsPairPiMeasure n μF μG p := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_obsPairMeasure μF μG hp0 hp1
  rw [sampleMeasure_def, obsPairPiMeasure,
    Measure.pi_map_pi (fun _ ↦ measurable_obsPair.aemeasurable)]
  simp only [obsPairMeasure_def]

private lemma map_sampleTime_eval_sampleMeasure (n : ℕ) (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin n) :
    ((sampleMeasure n μF μG p).map fun ω ↦ sampleTime ω i) = obsMeasure μF μG p := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  have hfst : (fun ω : Fin n → (ℝ × Bool) × ℝ ↦ sampleTime ω i) =
      (Prod.fst ∘ obsPair) ∘ Function.eval i := rfl
  rw [hfst, ← Measure.map_map (measurable_fst.comp measurable_obsPair) (measurable_pi_apply i),
    sampleMeasure_def, (measurePreserving_eval _ i).map_eq, obsMeasure_def]; rfl

/-- Almost surely under `sampleMeasure n μF μG p`, all observed times `sampleTime ω i` are
strictly positive. -/
theorem ae_sampleTime_pos (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ᵐ ω ∂(sampleMeasure n μF μG p), ∀ i : Fin n, 0 < sampleTime ω i := by
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  refine ae_all_iff.mpr fun i ↦ ae_iff.mpr ?_
  have hset : {ω : Fin n → (ℝ × Bool) × ℝ | ¬ (0 < sampleTime ω i)} =
      (fun ω ↦ sampleTime ω i) ⁻¹' Set.Iic 0 := by ext ω; simp [sampleTime_def]
  rw [hset, ← Measure.map_apply (measurable_sampleTime i) measurableSet_Iic,
    map_sampleTime_eval_sampleMeasure n μF μG hp0 hp1 i, measure_Iic_zero]

/-- Almost surely under `sampleMeasure n μF μG p`, all observed times `sampleTime ω i` are
pairwise distinct. -/
theorem ae_sampleTime_pairwise_ne (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ᵐ ω ∂(sampleMeasure n μF μG p), ∀ i j : Fin n, i ≠ j → sampleTime ω i ≠ sampleTime ω j := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  have hmap : (sampleMeasure n μF μG p).map (fun ω i ↦ sampleTime ω i) =
      Measure.pi fun _ : Fin n ↦ obsMeasure μF μG p := by
    rw [show (fun (ω : Fin n → (ℝ × Bool) × ℝ) i ↦ sampleTime ω i) =
          (fun ω i ↦ (Prod.fst ∘ obsPair) (ω i)) from rfl,
      sampleMeasure_def, Measure.pi_map_pi (fun _ ↦
        (measurable_fst.comp measurable_obsPair).aemeasurable)]
    simp only [obsMeasure_def]; rfl
  have hae_pi : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ obsMeasure μF μG p),
      ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    · simpa only [Measure.infinitePi_eq_pi] using
        (TauCeti.Probability.ae_eval_ne_eval_infinitePi
          (fun _ : Fin n ↦ obsMeasure μF μG p) hij).mono fun _ hx _ ↦ hx
  rw [← hmap] at hae_pi
  exact ae_of_ae_map (measurable_pi_iff.mpr measurable_sampleTime).aemeasurable hae_pi

/-- If every observed time is at most `M` and `0 ≤ M`, then `sampleMaxTime ω ≤ M`. -/
theorem sampleMaxTime_le_of_forall_le {ω : Fin n → (ℝ × Bool) × ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ i, sampleTime ω i ≤ M) : sampleMaxTime ω ≤ M := by
  rw [sampleMaxTime_def]; split_ifs with hne
  · exact Finset.sup'_le _ _ fun i _ ↦ hle i
  · exact hM

/-- If every observed time is at most `M` and `0 ≤ M`, then `sampleMaxUncensored ω ≤ M`. -/
theorem sampleMaxUncensored_le_of_forall_le {ω : Fin n → (ℝ × Bool) × ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ i, sampleTime ω i ≤ M) : sampleMaxUncensored ω ≤ M := by
  rw [sampleMaxUncensored_def]; split_ifs with hne
  · exact Finset.sup'_le _ _ fun i _ ↦ hle i
  · exact hM

/-- When `rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`, almost surely every observed
survival time satisfies `0 < sampleTime ω i ≤ τH`. -/
theorem ae_sampleTime_mem_Ioc_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n : ℕ) :
    ∀ᵐ ω ∂(sampleMeasure n μF μG p), ∀ i : Fin n, 0 < sampleTime ω i ∧ sampleTime ω i ≤ τH := by
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  have hIoi : obsMeasure μF μG p (Set.Ioi τH) = 0 := by
    rw [← measureReal_eq_zero_iff, ← survivalFun_eq_measureReal_Ioi, survivalFun_def,
      (rightEndpoint_le_coe_iff _).mp hτH.le, sub_self]
  have hle : ∀ᵐ ω ∂(sampleMeasure n μF μG p), ∀ i : Fin n, sampleTime ω i ≤ τH := by
    refine ae_all_iff.mpr fun i ↦ ae_iff.mpr ?_
    have hset : {ω : Fin n → (ℝ × Bool) × ℝ | ¬ (sampleTime ω i ≤ τH)} =
        (fun ω ↦ sampleTime ω i) ⁻¹' Set.Ioi τH := by ext ω; simp [not_le]
    rw [hset, ← Measure.map_apply (measurable_sampleTime i) measurableSet_Ioi,
      map_sampleTime_eval_sampleMeasure n μF μG hp0 hp1 i, hIoi]
  filter_upwards [ae_sampleTime_pos μF μG hp0 hp1 n, hle] with ω h1 h2 i using ⟨h1 i, h2 i⟩

/-- When `rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`, almost surely
`sampleMaxTime ω ≤ τH`. -/
theorem ae_sampleMaxTime_le_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n : ℕ) :
    ∀ᵐ ω ∂(sampleMeasure n μF μG p), sampleMaxTime ω ≤ τH := by
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  have hpos : 0 < τH :=
    realRightEndpoint_eq_of_eq_coe hτH ▸
      realRightEndpoint_pos (obsMeasure μF μG p) (hτH ▸ EReal.coe_ne_top τH)
  filter_upwards [ae_sampleTime_mem_Ioc_of_rightEndpoint μF μG hp0 hp1 hτH n] with ω hω
  exact sampleMaxTime_le_of_forall_le hpos.le fun i ↦ (hω i).2

/-- When `rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`, almost surely
`sampleMaxUncensored ω ≤ τH`. -/
theorem ae_sampleMaxUncensored_le_of_rightEndpoint (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n : ℕ) :
    ∀ᵐ ω ∂(sampleMeasure n μF μG p), sampleMaxUncensored ω ≤ τH := by
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  have hpos : 0 < τH :=
    realRightEndpoint_eq_of_eq_coe hτH ▸
      realRightEndpoint_pos (obsMeasure μF μG p) (hτH ▸ EReal.coe_ne_top τH)
  filter_upwards [ae_sampleTime_mem_Ioc_of_rightEndpoint μF μG hp0 hp1 hτH n] with ω hω
  exact sampleMaxUncensored_le_of_forall_le hpos.le fun i ↦ (hω i).2

end SupportBounds

end Papers.arxiv_2109_02817

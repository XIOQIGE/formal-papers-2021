module

/-
Source paper attribution (adapted work):
Title: Isotonic regression for functionals of elicitation complexity greater than one
Authors: Anja Mühlemann, Johanna F. Ziegel
Copyright © 2021 Anja Mühlemann, Johanna F. Ziegel.
Source: https://arxiv.org/abs/2106.15369 (arXiv:2106.15369v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: This Lean 4 formalization is an AI-generated derivative adapted from the
  source preprint above. Pursuant to CC BY 4.0 §5, the source work is provided as-is without
  warranty of any kind, and no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Statistics.IsotonicRegression.Identification
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Mixture Representation of Consistent Loss Functions (Section 2)

This module formalizes Section 2 of Mühlemann and Ziegel
(`arXiv:2106.15369v1`):

* `elemBayesScore` and `mixtureBregmanLoss`: the elementary second-component score
  `S_{η,2}(x₁, x₂, y) = 1{η ≤ -x₂}(L(x₁, y) + η) - 1{η ≤ 0} η` and two-component mixture loss
  `∫ S_{η,1}(x₁, y) dH₁(η) + ∫ S_{η,2}(x₁, x₂, y) dH₂(η)` of Lemma 2.1.
* `bregmanBayesScore_eq_mixtureBregmanLoss`, `mixtureBregmanLoss_eq_bregmanBayesScore`,
  `integral_mixtureIdLoss_sub_eq`, `mixtureIdLoss_consistent`, `mixtureBregmanLoss_consistent`,
  and `mixtureBregmanLoss_strictlyConsistent`: both directions of Lemma 2.1 via
  Lebesgue–Stieltjes measures and Fubini's theorem, with first-component consistency derived from
  `IsIdentificationFun`.
* `quantileLoss`, `quantileIdFun`, `elemQuantileScore1`, `elemQuantileScore2`,
  `integral_quantileLoss_eq_rockafellarUryasevObj`, and
  `integral_quantileLoss_negValueAtRisk_eq_expectedShortfall`: Example 2.2 for
  `(q_α, ES_α)`.
* `squaredLoss`, `meanIdFun`, `elemMeanScore1`, `elemMeanScore2`,
  `squaredLoss_strictlyConsistent`, and `mixtureBregmanLoss_mean_variance_strictlyConsistent`:
  Example 2.3 for `(𝔼, var)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2106_15369

/-! ### Lemma 2.1: Mixture representation for `(T, L̲)` -/

/-- Elementary second-component scoring function `S_{η,2}(x₁, x₂, y)` from Lemma 2.1
of `arXiv:2106.15369v1`:
`S_{η,2}(x₁, x₂, y) = 1{η ≤ -x₂} (L(x₁, y) + η) - 1{η ≤ 0} η`. -/
@[expose, nolint defsWithUnderscore]
def elemBayesScore (L : ℝ → ℝ → ℝ) (η x₁ x₂ y : ℝ) : ℝ :=
  (if η ≤ -x₂ then L x₁ y + η else 0) - (if η ≤ 0 then η else 0)

theorem elemBayesScore_def (L : ℝ → ℝ → ℝ) (η x₁ x₂ y : ℝ) :
    elemBayesScore L η x₁ x₂ y =
      (if η ≤ -x₂ then L x₁ y + η else 0) - (if η ≤ 0 then η else 0) := rfl

private def elemBayesTailTerm (x₂ η : ℝ) : ℝ :=
  (if η ≤ -x₂ then η else 0) - (if η ≤ 0 then η else 0)

private lemma elemBayesScore_split (L : ℝ → ℝ → ℝ) (η x₁ x₂ y : ℝ) :
    elemBayesScore L η x₁ x₂ y =
      (Iic (-x₂)).indicator (fun _ ↦ L x₁ y) η + elemBayesTailTerm x₂ η := by
  simp only [elemBayesScore, elemBayesTailTerm, indicator, mem_Iic]
  split_ifs <;> ring

private lemma elemBayesTailTerm_eq_Ioc_nonneg {x₂ : ℝ} (hx₂ : 0 ≤ x₂) (η : ℝ) :
    elemBayesTailTerm x₂ η = (Ioc (-x₂) 0).indicator (fun t ↦ -t) η := by
  simp only [elemBayesTailTerm, indicator, mem_Ioc]
  by_cases h1 : η ≤ -x₂
  · have h2 : η ≤ 0 := h1.trans (neg_nonpos.mpr hx₂)
    simp [h1, h2]
  · by_cases h2 : η ≤ 0
    · have hin : -x₂ < η ∧ η ≤ 0 := ⟨not_le.mp h1, h2⟩
      simp [h1, h2, hin]
    · simp [h1, h2]

private lemma elemBayesTailTerm_eq_Ioc_neg {x₂ : ℝ} (hx₂ : x₂ < 0) (η : ℝ) :
    elemBayesTailTerm x₂ η = (Ioc 0 (-x₂)).indicator (fun t ↦ t) η := by
  simp only [elemBayesTailTerm, indicator, mem_Ioc]
  by_cases h2 : η ≤ 0
  · have h1 : η ≤ -x₂ := h2.trans (neg_pos.mpr hx₂).le
    simp [h1, h2]
  · by_cases h1 : η ≤ -x₂
    · have hin : 0 < η ∧ η ≤ -x₂ := ⟨not_le.mp h2, h1⟩
      simp [h1, h2, hin]
    · simp [h1, h2]

private lemma integrable_elemBayesTailTerm (H₂ : Measure ℝ)
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤) (x₂ : ℝ) :
    Integrable (elemBayesTailTerm x₂) H₂ := by
  by_cases hx₂ : 0 ≤ x₂
  · have hfun : elemBayesTailTerm x₂ = (Ioc (-x₂) 0).indicator (fun t ↦ -t) :=
      funext (elemBayesTailTerm_eq_Ioc_nonneg hx₂)
    rw [hfun, integrable_indicator_iff measurableSet_Ioc]
    refine Measure.integrableOn_of_bounded
      (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (hH₂ 0)).ne
      continuous_neg.aestronglyMeasurable (M := x₂) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonpos hη.2]
    linarith [hη.1]
  · push Not at hx₂
    have hfun : elemBayesTailTerm x₂ = (Ioc 0 (-x₂)).indicator (fun t ↦ t) :=
      funext (elemBayesTailTerm_eq_Ioc_neg hx₂)
    rw [hfun, integrable_indicator_iff measurableSet_Ioc]
    refine Measure.integrableOn_of_bounded
      (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (hH₂ (-x₂))).ne
      continuous_id.aestronglyMeasurable (M := -x₂) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    rw [Real.norm_eq_abs, abs_of_pos hη.1]
    exact hη.2

/-- Integrability of `η ↦ elemBayesScore L η x₁ x₂ y` with respect to any Borel measure `H₂`
that is finite on rays `(-∞, r]`. -/
theorem integrable_elemBayesScore (L : ℝ → ℝ → ℝ) (H₂ : Measure ℝ)
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤) (x₁ x₂ y : ℝ) :
    Integrable (fun η ↦ elemBayesScore L η x₁ x₂ y) H₂ := by
  have hfun : (fun η ↦ elemBayesScore L η x₁ x₂ y) =
      fun η ↦ (Iic (-x₂)).indicator (fun _ ↦ L x₁ y) η + elemBayesTailTerm x₂ η :=
    funext fun η ↦ elemBayesScore_split L η x₁ x₂ y
  rw [hfun]
  exact ((integrableOn_const (hs := (hH₂ (-x₂)).ne)).integrable_indicator measurableSet_Iic).add
    (integrable_elemBayesTailTerm H₂ hH₂ x₂)

private lemma integral_elemBayesTailTerm_nonneg (H₂ : Measure ℝ)
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤) {x₂ : ℝ} (hx₂ : 0 ≤ x₂) :
    ∫ η, elemBayesTailTerm x₂ η ∂H₂ =
      (∫ u in (0 : ℝ)..x₂, H₂.real (Iic (-u))) - x₂ * H₂.real (Iic (-x₂)) := by
  have hfun : elemBayesTailTerm x₂ = (Ioc (-x₂) 0).indicator (fun t ↦ -t) :=
    funext (elemBayesTailTerm_eq_Ioc_nonneg hx₂)
  rw [hfun, integral_indicator measurableSet_Ioc]
  have hinner : ∀ η ∈ Ioc (-x₂) 0,
      (-η : ℝ) = ∫ u in Ioc 0 x₂, (if u ≤ -η then (1 : ℝ) else 0) := by
    intro η hη
    have h0η : 0 ≤ -η := neg_nonneg.mpr hη.2
    have hηx : -η ≤ x₂ := by linarith [hη.1]
    have hint_step : ∀ a b : ℝ, IntervalIntegrable
        (fun u ↦ if u ≤ -η then (1 : ℝ) else 0) volume a b := by
      intro a b
      exact (Measure.integrableOn_of_bounded (by simp)
        (measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable
        (M := 1) (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).intervalIntegrable
    rw [← intervalIntegral.integral_of_le hx₂,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_step 0 (-η)) (hint_step (-η) x₂)]
    have hleft : ∫ u in (0 : ℝ)..(-η), (if u ≤ -η then (1 : ℝ) else 0) = -η := by
      rw [intervalIntegral.integral_of_le h0η]
      have hcongr : Set.EqOn (fun u ↦ if u ≤ -η then (1 : ℝ) else 0) (fun _ ↦ (1 : ℝ))
          (Ioc 0 (-η)) := fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
        mul_one, Real.volume_real_Ioc_of_le h0η, sub_zero]
    have hright : ∫ u in (-η)..x₂, (if u ≤ -η then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hηx]
      have hcongr : Set.EqOn (fun u ↦ if u ≤ -η then (1 : ℝ) else 0) (fun _ ↦ (0 : ℝ))
          (Ioc (-η) x₂) := fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu.1)
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
    rw [hleft, hright, add_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner]
  have hfin1 : IsFiniteMeasure (H₂.restrict (Ioc (-x₂) 0)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (hH₂ 0)
  have hfin2 : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) x₂)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (η u : ℝ) ↦ if u ≤ -η then (1 : ℝ) else 0)
      ((H₂.restrict (Ioc (-x₂) 0)).prod (volume.restrict (Ioc 0 x₂))) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ -p.1} :=
      measurableSet_le measurable_snd measurable_fst.neg
    exact (measurable_const.ite hs measurable_const).aestronglyMeasurable
  have hint_prod : Integrable
      (Function.uncurry fun (η u : ℝ) ↦ if u ≤ -η then (1 : ℝ) else 0)
      ((H₂.restrict (Ioc (-x₂) 0)).prod (volume.restrict (Ioc 0 x₂))) := by
    refine Integrable.of_bound hmeas 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry]
    split_ifs <;> norm_num
  rw [integral_integral_swap hint_prod]
  have houter : ∀ u ∈ Ioc (0 : ℝ) x₂,
      (∫ η in Ioc (-x₂) 0, (if u ≤ -η then (1 : ℝ) else 0) ∂H₂) =
        H₂.real (Iic (-u)) - H₂.real (Iic (-x₂)) := by
    intro u hu
    have hset : Ioc (-x₂) 0 ∩ {η : ℝ | u ≤ -η} = Ioc (-x₂) (-u) := by
      ext η
      simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith [hu.1]⟩,
        by linarith⟩⟩
    have hind : (fun η ↦ if u ≤ -η then (1 : ℝ) else 0) =
        {η : ℝ | u ≤ -η}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext η; simp [indicator]
    have hmeas_s : MeasurableSet {η : ℝ | u ≤ -η} :=
      measurableSet_Ici.preimage measurable_neg
    rw [hind, setIntegral_indicator hmeas_s, hset,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hsub : Iic (-x₂) ⊆ Iic (-u) := Iic_subset_Iic.mpr (by linarith [hu.2])
    have hdiff : Ioc (-x₂) (-u) = Iic (-u) \ Iic (-x₂) := by ext z; simp
    rw [hdiff, measure_sdiff hsub nullMeasurableSet_Iic (ne_of_lt (hH₂ (-x₂))),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (ne_of_lt (hH₂ (-u)))]
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioc houter, intervalIntegral.integral_of_le hx₂]
  have hint1 : IntegrableOn (fun u ↦ H₂.real (Iic (-u))) (Ioc 0 x₂) volume := by
    refine Measure.integrableOn_of_bounded (by simp)
      (Antitone.measurable fun a b hab ↦
        measureReal_mono (Iic_subset_Iic.mpr (neg_le_neg hab))
          (ne_of_lt (hH₂ (-a)))).aestronglyMeasurable
      (M := H₂.real (Iic 0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Iic_subset_Iic.mpr (neg_nonpos.mpr hu.1.le)) (ne_of_lt (hH₂ 0))
  rw [integral_sub hint1 (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hx₂, sub_zero]

private lemma integral_elemBayesTailTerm_neg (H₂ : Measure ℝ)
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤) {x₂ : ℝ} (hx₂ : x₂ < 0) :
    ∫ η, elemBayesTailTerm x₂ η ∂H₂ =
      (∫ u in (0 : ℝ)..x₂, H₂.real (Iic (-u))) - x₂ * H₂.real (Iic (-x₂)) := by
  have hfun : elemBayesTailTerm x₂ = (Ioc 0 (-x₂)).indicator (fun t ↦ t) :=
    funext (elemBayesTailTerm_eq_Ioc_neg hx₂)
  rw [hfun, integral_indicator measurableSet_Ioc]
  have hinner : ∀ η ∈ Ioc 0 (-x₂),
      η = ∫ u in Ioc x₂ 0, (if -η < u then (1 : ℝ) else 0) := by
    intro η hη
    have hxη : x₂ ≤ -η := by linarith [hη.2]
    have hη0 : -η ≤ 0 := neg_nonpos.mpr hη.1.le
    have hint_step : ∀ a b : ℝ, IntervalIntegrable
        (fun u ↦ if -η < u then (1 : ℝ) else 0) volume a b := by
      intro a b
      exact (Measure.integrableOn_of_bounded (by simp)
        (measurable_const.ite measurableSet_Ioi measurable_const).aestronglyMeasurable
        (M := 1) (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).intervalIntegrable
    rw [← intervalIntegral.integral_of_le hx₂.le,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_step x₂ (-η)) (hint_step (-η) 0)]
    have hleft : ∫ u in x₂..(-η), (if -η < u then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hxη]
      have hcongr : Set.EqOn (fun u ↦ if -η < u then (1 : ℝ) else 0) (fun _ ↦ (0 : ℝ))
          (Ioc x₂ (-η)) := fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu.2)
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
    have hright : ∫ u in (-η)..(0 : ℝ), (if -η < u then (1 : ℝ) else 0) = η := by
      rw [intervalIntegral.integral_of_le hη0]
      have hcongr : Set.EqOn (fun u ↦ if -η < u then (1 : ℝ) else 0) (fun _ ↦ (1 : ℝ))
          (Ioc (-η) 0) := fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu.1 h
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
        mul_one, Real.volume_real_Ioc_of_le hη0]
      ring
    rw [hleft, hright, zero_add]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner]
  have hfin1 : IsFiniteMeasure (H₂.restrict (Ioc 0 (-x₂))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (hH₂ (-x₂))
  have hfin2 : IsFiniteMeasure (volume.restrict (Ioc x₂ 0)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (η u : ℝ) ↦ if -η < u then (1 : ℝ) else 0)
      ((H₂.restrict (Ioc 0 (-x₂))).prod (volume.restrict (Ioc x₂ 0))) := by
    have hs : MeasurableSet {p : ℝ × ℝ | -p.1 < p.2} :=
      measurableSet_lt measurable_fst.neg measurable_snd
    exact (measurable_const.ite hs measurable_const).aestronglyMeasurable
  have hint_prod : Integrable
      (Function.uncurry fun (η u : ℝ) ↦ if -η < u then (1 : ℝ) else 0)
      ((H₂.restrict (Ioc 0 (-x₂))).prod (volume.restrict (Ioc x₂ 0))) := by
    refine Integrable.of_bound hmeas 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry]
    split_ifs <;> norm_num
  rw [integral_integral_swap hint_prod]
  have houter : ∀ u ∈ Ioc x₂ 0,
      (∫ η in Ioc 0 (-x₂), (if -η < u then (1 : ℝ) else 0) ∂H₂) =
        H₂.real (Iic (-x₂)) - H₂.real (Iic (-u)) := by
    intro u hu
    have hset : Ioc 0 (-x₂) ∩ {η : ℝ | -η < u} = Ioc (-u) (-x₂) := by
      ext η
      simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq]
      refine ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨by linarith, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [hu.2], h2⟩, by linarith⟩⟩
    have hind : (fun η ↦ if -η < u then (1 : ℝ) else 0) =
        {η : ℝ | -η < u}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext η; simp [indicator]
    have hmeas_s : MeasurableSet {η : ℝ | -η < u} :=
      measurableSet_lt measurable_neg measurable_const
    rw [hind, setIntegral_indicator hmeas_s, hset,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hsub : Iic (-u) ⊆ Iic (-x₂) := Iic_subset_Iic.mpr (by linarith [hu.1])
    have hdiff : Ioc (-u) (-x₂) = Iic (-x₂) \ Iic (-u) := by ext z; simp
    rw [hdiff, measure_sdiff hsub nullMeasurableSet_Iic (ne_of_lt (hH₂ (-u))),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (ne_of_lt (hH₂ (-x₂)))]
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioc houter, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le hx₂.le]
  have hint1 : IntegrableOn (fun u ↦ H₂.real (Iic (-u))) (Ioc x₂ 0) volume := by
    refine Measure.integrableOn_of_bounded (by simp)
      (Antitone.measurable fun a b hab ↦
        measureReal_mono (Iic_subset_Iic.mpr (neg_le_neg hab))
          (ne_of_lt (hH₂ (-a)))).aestronglyMeasurable
      (M := H₂.real (Iic (-x₂))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Iic_subset_Iic.mpr (by linarith [hu.1])) (ne_of_lt (hH₂ (-x₂)))
  rw [integral_sub (integrableOn_const (by simp)) hint1, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hx₂.le]
  ring

/-- Integration-by-parts identity for the second elementary score `S_{η,2}`:
`∫ S_{η,2}(x₁, x₂, y) dH₂(η) = H(x₂) + h(x₂)(L(x₁, y) - x₂)`, where `h(u) = H₂((-∞, -u])` and
`H(x₂) = ∫_0^{x₂} h(u) du`. -/
theorem integral_elemBayesScore_eq (L : ℝ → ℝ → ℝ) (H₂ : Measure ℝ)
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤) (x₁ x₂ y : ℝ) :
    ∫ η, elemBayesScore L η x₁ x₂ y ∂H₂ =
      (∫ u in (0 : ℝ)..x₂, H₂.real (Iic (-u))) + H₂.real (Iic (-x₂)) * (L x₁ y - x₂) := by
  have hfun : (fun η ↦ elemBayesScore L η x₁ x₂ y) =
      fun η ↦ (Iic (-x₂)).indicator (fun _ ↦ L x₁ y) η + elemBayesTailTerm x₂ η :=
    funext fun η ↦ elemBayesScore_split L η x₁ x₂ y
  rw [hfun, integral_add
    ((integrableOn_const (hs := (hH₂ (-x₂)).ne)).integrable_indicator measurableSet_Iic)
    (integrable_elemBayesTailTerm H₂ hH₂ x₂),
    integral_indicator_const (L x₁ y) measurableSet_Iic, smul_eq_mul]
  have htail : ∫ η, elemBayesTailTerm x₂ η ∂H₂ =
      (∫ u in (0 : ℝ)..x₂, H₂.real (Iic (-u))) - x₂ * H₂.real (Iic (-x₂)) := by
    by_cases hx₂ : 0 ≤ x₂
    · exact integral_elemBayesTailTerm_nonneg H₂ hH₂ hx₂
    · exact integral_elemBayesTailTerm_neg H₂ hH₂ (not_le.mp hx₂)
  rw [htail]
  change H₂.real (Iic (-x₂)) * L x₁ y +
    ((∫ u in (0 : ℝ)..x₂, H₂.real (Iic (-u))) - x₂ * H₂.real (Iic (-x₂))) = _
  ring

/-- Two-component mixture loss from Lemma 2.1, eq. (5) of `arXiv:2106.15369v1`:
`L̃(x₁, x₂, y) = ∫ S_{η,1}(x₁, y) dH₁(η) + ∫ S_{η,2}(x₁, x₂, y) dH₂(η)`. -/
@[expose, nolint defsWithUnderscore]
def mixtureBregmanLoss (V L : ℝ → ℝ → ℝ) (H₁ H₂ : Measure ℝ)
    (x₁ x₂ y : ℝ) : ℝ :=
  mixtureIdLoss V H₁ x₁ y + ∫ η, elemBayesScore L η x₁ x₂ y ∂H₂

theorem mixtureBregmanLoss_def (V L : ℝ → ℝ → ℝ) (H₁ H₂ : Measure ℝ)
    (x₁ x₂ y : ℝ) :
    mixtureBregmanLoss V L H₁ H₂ x₁ x₂ y =
      mixtureIdLoss V H₁ x₁ y + ∫ η, elemBayesScore L η x₁ x₂ y ∂H₂ := rfl

/-- **Lemma 2.1 (Converse / Bregman Representation)**: Every two-component mixture loss
`mixtureBregmanLoss V L H₁ H₂` equals `bregmanBayesScore (mixtureIdLoss V H₁) L h` with
`h(u) = H₂((-∞, -u])` nonnegative and monotone nonincreasing. -/
theorem mixtureBregmanLoss_eq_bregmanBayesScore (V L : ℝ → ℝ → ℝ) (H₁ H₂ : Measure ℝ)
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤) (x₁ x₂ y : ℝ) :
    mixtureBregmanLoss V L H₁ H₂ x₁ x₂ y =
      bregmanBayesScore (mixtureIdLoss V H₁) L (fun u ↦ H₂.real (Iic (-u))) x₁ x₂ y := by
  rw [mixtureBregmanLoss_def, bregmanBayesScore_apply, integral_elemBayesScore_eq L H₂ hH₂]
  ring

/-- **Lemma 2.1 (Forward Direction)**: Any generalized Bregman loss
`bregmanBayesScore (mixtureIdLoss V H₁) (mixtureIdLoss V H_L) h` with `h : ℝ → ℝ` nonnegative,
monotone nonincreasing, and left-continuous admits the mixture representation
`mixtureBregmanLoss V (mixtureIdLoss V H_L) H₁' H₂` with `H₁' = H₁ + A • H_L`
(`A = inf_{x} h(x) ≥ 0`) and `H₂` generated by `t ↦ h(-t) - A`. -/
theorem bregmanBayesScore_eq_mixtureBregmanLoss {V : ℝ → ℝ → ℝ}
    (hmono : ∀ y, Monotone (fun η ↦ V η y)) (H₁ H_L : Measure ℝ)
    [IsLocallyFiniteMeasure H₁] [IsLocallyFiniteMeasure H_L]
    {h : ℝ → ℝ} (hh_nonneg : ∀ x : ℝ, 0 ≤ h x) (hh_anti : Antitone h)
    (hh_left : ∀ x : ℝ, ContinuousWithinAt h (Iic x) x) :
    ∃ (H₁' H₂ : Measure ℝ), IsLocallyFiniteMeasure H₁' ∧ (∀ r : ℝ, H₂ (Iic r) < ⊤) ∧
      ∀ x₁ x₂ y : ℝ,
        bregmanBayesScore (mixtureIdLoss V H₁) (mixtureIdLoss V H_L) h x₁ x₂ y =
          mixtureBregmanLoss V (mixtureIdLoss V H_L) H₁' H₂ x₁ x₂ y := by
  let A : ℝ := sInf (Set.range h)
  have hbdd : BddBelow (Set.range h) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hh_nonneg x⟩
  have hA_nonneg : 0 ≤ A := Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact hh_nonneg x)
  have hA_le : ∀ x : ℝ, A ≤ h x := fun x ↦ csInf_le hbdd ⟨x, rfl⟩
  have hh_top : Tendsto h atTop (nhds A) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty h) (by linarith : A < A + ε)
    refine ⟨x₀, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hA_le x))]
    linarith [hh_anti hx]
  let f : StieltjesFunction ℝ :=
    { toFun := fun t ↦ h (-t) - A
      mono' := fun a b hab ↦ sub_le_sub_right (hh_anti (neg_le_neg hab)) A
      right_continuous' := fun t ↦
        ((hh_left (-t)).comp continuous_neg.continuousWithinAt fun u hu ↦ neg_le_neg hu).sub
          continuousWithinAt_const }
  have hf_bot : Tendsto f atBot (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ h (-t) - A) atBot (nhds (A - A)) :=
      (hh_top.comp tendsto_neg_atBot_atTop).sub tendsto_const_nhds
    simpa only [sub_self] using h1
  let H₁' : Measure ℝ := H₁ + ENNReal.ofReal A • H_L
  have hH₁'_lf : IsLocallyFiniteMeasure H₁' :=
    ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      ENNReal.add_lt_top.mpr
        ⟨measure_Ioo_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top⟩⟩⟩
  refine ⟨H₁', f.measure, hH₁'_lf, fun r ↦ ?_, fun x₁ x₂ y ↦ ?_⟩
  · rw [f.measure_Iic hf_bot r]
    exact ENNReal.ofReal_lt_top
  · have hH₂_fin : ∀ r : ℝ, f.measure (Iic r) < ⊤ := fun r ↦ by
      rw [f.measure_Iic hf_bot r]; exact ENNReal.ofReal_lt_top
    rw [mixtureBregmanLoss_eq_bregmanBayesScore V (mixtureIdLoss V H_L) H₁' f.measure hH₂_fin]
    have hh_eq : (fun u ↦ f.measure.real (Iic (-u))) = fun u ↦ h u - A := by
      ext u
      rw [Measure.real, f.measure_Iic hf_bot (-u), ENNReal.toReal_ofReal (by
        change 0 ≤ (h (- -u) - A) - 0; rw [neg_neg, sub_zero]; linarith [hA_le u])]
      change (h (- -u) - A) - 0 = h u - A
      rw [neg_neg, sub_zero]
    have hL'_eq : mixtureIdLoss V H₁' x₁ y =
        mixtureIdLoss V H₁ x₁ y + A * mixtureIdLoss V H_L x₁ y := by
      have hint1 := integrable_elemIdScore hmono H₁ x₁ y
      have hintL := integrable_elemIdScore hmono H_L x₁ y
      simp only [mixtureIdLoss_def, H₁']
      rw [integral_add_measure hint1 (hintL.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, ENNReal.toReal_ofReal hA_nonneg, smul_eq_mul]
    rw [hh_eq, bregmanBayesScore_apply, bregmanBayesScore_apply, hL'_eq]
    have hprim_sub : (∫ u in (0 : ℝ)..x₂, (h u - A)) = (∫ u in (0 : ℝ)..x₂, h u) - A * x₂ := by
      rw [intervalIntegral.integral_sub hh_anti.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [hprim_sub]
    ring

private lemma integral_V_nonpos_of_le_sInf {P : Measure ℝ}
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    (hintV : ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    (hneg : ∃ a : ℝ, ∫ y, V a y ∂P < 0)
    {t : ℝ} (ht_upper : t ≤ sInf {x : ℝ | 0 < ∫ y, V x y ∂P})
    {η : ℝ} (hη : η ≤ t) :
    ∫ y, V η y ∂P ≤ 0 := by
  have hmono_int : Monotone (fun x : ℝ ↦ ∫ y, V x y ∂P) := fun a b hab ↦
    integral_mono (hintV a) (hintV b) (fun y ↦ hV.monotone y hab)
  have hbdd : BddBelow {x : ℝ | 0 < ∫ y, V x y ∂P} := by
    obtain ⟨a, ha⟩ := hneg
    refine ⟨a, fun x hx ↦ ?_⟩
    by_contra hlt; push Not at hlt
    linarith [hmono_int hlt.le, show 0 < ∫ y, V x y ∂P from hx]
  have hlt_nonpos : ∀ r : ℝ, r < t → ∫ y, V r y ∂P ≤ 0 := by
    intro r hr
    by_contra hpos; push Not at hpos
    exact not_lt_of_ge (le_trans ht_upper (csInf_le hbdd hpos)) hr
  rcases eq_or_lt_of_le hη with rfl | hlt
  · let u : ℕ → ℝ := fun n ↦ η - 1 / ((n : ℝ) + 1)
    have hu_lt : ∀ n : ℕ, u n < η := fun n ↦ by
      dsimp only [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hu_ge : ∀ n : ℕ, η - 1 ≤ u n := fun n ↦ by
      dsimp only [u]
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hu_lim : Tendsto u atTop (nhds η) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using (tendsto_const_nhds (x := η)).sub hdiv
    have hbound : Integrable (fun y ↦ |V (η - 1) y| + |V η y|) P :=
      (hintV (η - 1)).abs.add (hintV η).abs
    have htend : Tendsto (fun n ↦ ∫ y, V (u n) y ∂P) atTop (nhds (∫ y, V η y ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ |V (η - 1) y| + |V η y|)
        (fun n ↦ (hintV (u n)).aestronglyMeasurable) hbound ?_ ?_
      · intro n
        refine ae_of_all _ fun y ↦ ?_
        have hlo : V (η - 1) y ≤ V (u n) y := hV.monotone y (hu_ge n)
        have hhi : V (u n) y ≤ V η y := hV.monotone y (hu_lt n).le
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [neg_abs_le (V (η - 1) y), abs_nonneg (V η y)]
        · linarith [le_abs_self (V η y), abs_nonneg (V (η - 1) y)]
      · refine ae_of_all _ fun y ↦ ?_
        exact (hV.leftContinuous y η).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
            (Eventually.of_forall fun n ↦ (hu_lt n).le))
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hlt_nonpos (u n) (hu_lt n))
  · exact hlt_nonpos η hlt

private lemma integral_V_nonneg_of_sSup_lt {P : Measure ℝ}
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    (hintV : ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    (hpos : ∃ b : ℝ, 0 < ∫ y, V b y ∂P)
    {t : ℝ} (ht_lower : sSup {x : ℝ | ∫ y, V x y ∂P < 0} ≤ t)
    {η : ℝ} (hη : t < η) :
    0 ≤ ∫ y, V η y ∂P := by
  have hmono_int : Monotone (fun x : ℝ ↦ ∫ y, V x y ∂P) := fun a b hab ↦
    integral_mono (hintV a) (hintV b) (fun y ↦ hV.monotone y hab)
  have hbdd : BddAbove {x : ℝ | ∫ y, V x y ∂P < 0} := by
    obtain ⟨b, hb⟩ := hpos
    refine ⟨b, fun x hx ↦ ?_⟩
    by_contra hlt; push Not at hlt
    linarith [hmono_int hlt.le, show ∫ y, V x y ∂P < 0 from hx]
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge (le_trans (le_csSup hbdd hlt) ht_lower) hη

private lemma integrable_prod_V_restrict_Ioc {P : Measure ℝ}
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    (hintV : ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁] (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ V p.2 p.1) (P.prod (H₁.restrict (Ioc a b))) := by
  let ν : Measure ℝ := H₁.restrict (Ioc a b)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  let approx : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    V (((Int.ceil ((2 : ℝ) ^ n * p.2) : ℤ) - 1 : ℝ) / (2 : ℝ) ^ n) p.1
  have happrox_meas : ∀ n : ℕ, AEStronglyMeasurable (approx n) (P.prod ν) := by
    intro n
    let part : ℕ → ℝ × ℝ → ℝ := fun N p ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Ioc (((k : ℝ) - 1) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n)).indicator
          (fun _ ↦ (1 : ℝ)) p.2 * V (((k : ℝ) - 1) / (2 : ℝ) ^ n) p.1
    have hpart_meas : ∀ N : ℕ, AEStronglyMeasurable (part N) (P.prod ν) := by
      intro N
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦
            (Ioc (((k : ℝ) - 1) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n)).indicator
              (fun _ ↦ (1 : ℝ)) p.2)
          (P.prod ν) :=
        ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ V (((k : ℝ) - 1) / (2 : ℝ) ^ n) p.1) (P.prod ν) :=
        (hintV (((k : ℝ) - 1) / (2 : ℝ) ^ n)).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      exact h1.mul h2
    refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas (ae_of_all _ fun p ↦ ?_)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let k₀ : ℤ := Int.ceil ((2 : ℝ) ^ n * p.2)
    have hk₀_mem : p.2 ∈ Ioc (((k₀ : ℝ) - 1) / (2 : ℝ) ^ n) ((k₀ : ℝ) / (2 : ℝ) ^ n) := by
      rw [mem_Ioc, div_lt_iff₀ hpow_pos, le_div_iff₀ hpow_pos]
      exact ⟨by linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ n * p.2)],
        by linarith [Int.le_ceil ((2 : ℝ) ^ n * p.2)]⟩
    refine tendsto_atTop_of_eventually_const (i₀ := Int.natAbs k₀) fun N hN ↦ ?_
    have hk₀_Icc : k₀ ∈ Finset.Icc (-(N : ℤ)) N := by
      rw [Finset.mem_Icc]
      rcases Int.natAbs_eq k₀ with h | h <;> omega
    dsimp only [part, approx]
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀_mem, Set.indicator_of_mem, one_mul]
      rfl
    · intro k _ hkne
      have hk_not : p.2 ∉ Ioc (((k : ℝ) - 1) / (2 : ℝ) ^ n) ((k : ℝ) / (2 : ℝ) ^ n) := by
        intro hmem
        rw [mem_Ioc, div_lt_iff₀ hpow_pos, le_div_iff₀ hpow_pos, mul_comm p.2] at hmem
        exact hkne (Int.ceil_eq_iff.mpr ⟨by linarith [hmem.1], hmem.2⟩).symm
      simp [hk_not]
    · intro hk_nmem
      exact absurd hk₀_Icc hk_nmem
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ V p.2 p.1) (P.prod ν) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas (ae_of_all _ fun p ↦ ?_)
    have hq_le : ∀ n : ℕ,
        (((Int.ceil ((2 : ℝ) ^ n * p.2) : ℤ) - 1 : ℝ) / (2 : ℝ) ^ n) ≤ p.2 := by
      intro n
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_le_iff₀ hpow_pos]
      linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ n * p.2)]
    have hq_lim : Tendsto
        (fun n : ℕ ↦ (((Int.ceil ((2 : ℝ) ^ n * p.2) : ℤ) - 1 : ℝ) / (2 : ℝ) ^ n))
        atTop (nhds p.2) := by
      have hbound : ∀ n : ℕ,
          |(((Int.ceil ((2 : ℝ) ^ n * p.2) : ℤ) - 1 : ℝ) / (2 : ℝ) ^ n) - p.2| ≤
            1 / (2 : ℝ) ^ n := by
        intro n
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1 : ((Int.ceil ((2 : ℝ) ^ n * p.2) : ℤ) : ℝ) < (2 : ℝ) ^ n * p.2 + 1 :=
          Int.ceil_lt_add_one _
        have h2 : (2 : ℝ) ^ n * p.2 ≤ (Int.ceil ((2 : ℝ) ^ n * p.2) : ℝ) := Int.le_ceil _
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le]
          field_simp
          linarith
        · have hle := hq_le n
          linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]
      have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      rw [Metric.tendsto_atTop] at hzero ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hzero ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hbound n) hNn
    exact (hV.leftContinuous p.1 p.2).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
        (Eventually.of_forall hq_le))
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |V a p.1| + |V b p.1|) (P.prod ν) := by
    have hint1 : Integrable (fun y ↦ |V a y| + |V b y|) P :=
      (hintV a).abs.add (hintV b).abs
    exact hint1.comp_fst ν
  refine Integrable.mono' hdom hmeas ?_
  have hae_ν : ∀ᵐ η ∂ν, η ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(P.prod ν), p.2 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_snd.ae hae_ν
  filter_upwards [hae_prod] with p hp
  have hlo : V a p.1 ≤ V p.2 p.1 := hV.monotone p.1 hp.1.le
  have hhi : V p.2 p.1 ≤ V b p.1 := hV.monotone p.1 hp.2
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (V a p.1), abs_nonneg (V b p.1)]
  · linarith [le_abs_self (V b p.1), abs_nonneg (V a p.1)]

/-- Expected difference of `mixtureIdLoss V H₁` over `x₁ ≤ x₂` via Fubini's theorem. -/
theorem integral_mixtureIdLoss_sub_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁]
    (hintV : ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    (∫ y, (mixtureIdLoss V H₁ x₂ y - mixtureIdLoss V H₁ x₁ y) ∂P) =
      ∫ η in Ioc x₁ x₂, (∫ y, V η y ∂P) ∂H₁ := by
  have hpoint : ∀ y : ℝ,
      mixtureIdLoss V H₁ x₂ y - mixtureIdLoss V H₁ x₁ y =
        ∫ η in Ioc x₁ x₂, V η y ∂H₁ := by
    intro y
    rw [mixtureIdLoss_sub_mixtureIdLoss hV.monotone H₁ x₂ x₁ y,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    by_cases h1 : η ≤ x₁ <;> by_cases h2 : η ≤ x₂
    · have hnot : η ∉ Ioc x₁ x₂ := fun hmem ↦ not_lt_of_ge h1 hmem.1
      simp [h1, h2, hnot]
    · exact absurd (le_trans h1 hle) h2
    · have hmem : η ∈ Ioc x₁ x₂ := ⟨lt_of_not_ge h1, h2⟩
      simp [h1, h2, hmem]
    · have hnot : η ∉ Ioc x₁ x₂ := fun hmem ↦ h2 hmem.2
      simp [h1, h2, hnot]
  simp_rw [hpoint]
  have hint_prod := integrable_prod_V_restrict_Ioc hV hintV H₁ x₁ x₂
  exact integral_integral_swap hint_prod

/-- **Lemma 2.1 (First-Component Consistency)**: For any identification function `V` and
locally finite measure `H₁`, the mixture loss `mixtureIdLoss V H₁` is consistent for every
functional value `t ∈ [T⁻(P), T⁺(P)]`. -/
theorem mixtureIdLoss_consistent {P : Measure ℝ} [IsProbabilityMeasure P]
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁]
    (hintV : ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    (hneg : ∃ a : ℝ, ∫ y, V a y ∂P < 0)
    (hpos : ∃ b : ℝ, 0 < ∫ y, V b y ∂P)
    {t : ℝ}
    (ht_lower : sSup {x : ℝ | ∫ y, V x y ∂P < 0} ≤ t)
    (ht_upper : t ≤ sInf {x : ℝ | 0 < ∫ y, V x y ∂P})
    (hintL' : ∀ x₁ : ℝ, Integrable (fun y ↦ mixtureIdLoss V H₁ x₁ y) P)
    (x₁ : ℝ) :
    ∫ y, mixtureIdLoss V H₁ t y ∂P ≤ ∫ y, mixtureIdLoss V H₁ x₁ y ∂P := by
  rw [← sub_nonpos, ← integral_sub (hintL' t) (hintL' x₁)]
  rcases le_or_gt t x₁ with htx | hxt
  · have heq : (fun y ↦ mixtureIdLoss V H₁ t y - mixtureIdLoss V H₁ x₁ y) =
        fun y ↦ -(mixtureIdLoss V H₁ x₁ y - mixtureIdLoss V H₁ t y) := by
      ext y; ring
    rw [heq, integral_neg, integral_mixtureIdLoss_sub_eq hV H₁ hintV htx, neg_nonpos]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    exact integral_V_nonneg_of_sSup_lt hV hintV hpos ht_lower hη.1
  · rw [integral_mixtureIdLoss_sub_eq hV H₁ hintV hxt.le]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    exact integral_V_nonpos_of_le_sInf hV hintV hneg ht_upper hη.2

/-- **Lemma 2.1 (Consistency of Mixture Losses)**: Any two-component mixture loss
`mixtureBregmanLoss V L H₁ H₂` is consistent for `(T, L̲)`. -/
theorem mixtureBregmanLoss_consistent {P : Measure ℝ} [IsProbabilityMeasure P]
    {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ H₂ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤) {t b : ℝ}
    (hintV : ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    (hneg : ∃ a : ℝ, ∫ y, V a y ∂P < 0)
    (hpos : ∃ b₀ : ℝ, 0 < ∫ y, V b₀ y ∂P)
    (ht_lower : sSup {x : ℝ | ∫ y, V x y ∂P < 0} ≤ t)
    (ht_upper : t ≤ sInf {x : ℝ | 0 < ∫ y, V x y ∂P})
    (hintL' : ∀ x₁ : ℝ, Integrable (fun y ↦ mixtureIdLoss V H₁ x₁ y) P)
    (hintL : ∀ x₁ : ℝ, Integrable (fun y ↦ L x₁ y) P)
    (hb_eq : b = ∫ y, L t y ∂P)
    (hL_cons : ∀ x₁ : ℝ, ∫ y, L t y ∂P ≤ ∫ y, L x₁ y ∂P) (x₁ x₂ : ℝ) :
    ∫ y, mixtureBregmanLoss V L H₁ H₂ t b y ∂P ≤
      ∫ y, mixtureBregmanLoss V L H₁ H₂ x₁ x₂ y ∂P := by
  have hcongr : ∀ a₁ a₂ : ℝ,
      (∫ y, mixtureBregmanLoss V L H₁ H₂ a₁ a₂ y ∂P) =
        ∫ y, bregmanBayesScore (mixtureIdLoss V H₁) L (fun u ↦ H₂.real (Iic (-u)))
          a₁ a₂ y ∂P := fun a₁ a₂ ↦
    integral_congr_ae (ae_of_all _ fun y ↦
      mixtureBregmanLoss_eq_bregmanBayesScore V L H₁ H₂ hH₂ a₁ a₂ y)
  have hL'_cons := mixtureIdLoss_consistent hV H₁ hintV hneg hpos ht_lower ht_upper hintL'
  rw [hcongr, hcongr]
  refine bregmanBayesScore_consistent (fun _ ↦ measureReal_nonneg) ?_ hintL' hintL
    hL'_cons hb_eq hL_cons x₁ x₂
  intro a c hac
  exact measureReal_mono (Iic_subset_Iic.mpr (neg_le_neg hac)) (ne_of_lt (hH₂ (-a)))

/-- **Lemma 2.1 (Strict Consistency of Mixture Losses)**: If `H₂` puts positive mass on every
nonempty open interval and `L` is strictly consistent for `T`, then `mixtureBregmanLoss V L H₁ H₂`
is strictly consistent for `(T, L̲)`. -/
theorem mixtureBregmanLoss_strictlyConsistent {P : Measure ℝ} [IsProbabilityMeasure P]
    {V L : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {H₁ H₂ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤)
    (hH₂_open : ∀ a b : ℝ, a < b → 0 < H₂ (Ioo a b))
    {T : Set ℝ} {t b : ℝ}
    (hintV : ∀ η : ℝ, Integrable (fun y ↦ V η y) P)
    (hneg : ∃ a : ℝ, ∫ y, V a y ∂P < 0)
    (hpos : ∃ b₀ : ℝ, 0 < ∫ y, V b₀ y ∂P)
    (ht_lower : sSup {x : ℝ | ∫ y, V x y ∂P < 0} ≤ t)
    (ht_upper : t ≤ sInf {x : ℝ | 0 < ∫ y, V x y ∂P})
    (hintL' : ∀ x₁ : ℝ, Integrable (fun y ↦ mixtureIdLoss V H₁ x₁ y) P)
    (hintL : ∀ x₁ : ℝ, Integrable (fun y ↦ L x₁ y) P)
    (hb_eq : b = ∫ y, L t y ∂P)
    (hL_cons : ∀ x₁ : ℝ, ∫ y, L t y ∂P ≤ ∫ y, L x₁ y ∂P)
    (hL_strict : ∀ x₁ ∉ T, ∫ y, L t y ∂P < ∫ y, L x₁ y ∂P)
    {x₁ x₂ : ℝ} (hne : x₁ ∉ T ∨ x₂ ≠ b) :
    ∫ y, mixtureBregmanLoss V L H₁ H₂ t b y ∂P <
      ∫ y, mixtureBregmanLoss V L H₁ H₂ x₁ x₂ y ∂P := by
  have hcongr : ∀ a₁ a₂ : ℝ,
      (∫ y, mixtureBregmanLoss V L H₁ H₂ a₁ a₂ y ∂P) =
        ∫ y, bregmanBayesScore (mixtureIdLoss V H₁) L (fun u ↦ H₂.real (Iic (-u)))
          a₁ a₂ y ∂P := fun a₁ a₂ ↦
    integral_congr_ae (ae_of_all _ fun y ↦
      mixtureBregmanLoss_eq_bregmanBayesScore V L H₁ H₂ hH₂ a₁ a₂ y)
  have hL'_cons := mixtureIdLoss_consistent hV H₁ hintV hneg hpos ht_lower ht_upper hintL'
  rw [hcongr, hcongr]
  have hh_pos : ∀ u : ℝ, 0 < H₂.real (Iic (-u)) := by
    intro u
    have hsub : Ioo (-u - 1) (-u) ⊆ Iic (-u) := fun z hz ↦ hz.2.le
    have hpos : 0 < H₂ (Ioo (-u - 1) (-u)) := hH₂_open (-u - 1) (-u) (by linarith)
    have hlt : 0 < H₂ (Iic (-u)) := lt_of_lt_of_le hpos (measure_mono hsub)
    exact ENNReal.toReal_pos (ne_of_gt hlt) (ne_of_lt (hH₂ (-u)))
  have hh_strict : StrictAnti (fun u ↦ H₂.real (Iic (-u))) := by
    intro a c hac
    have hsub_oo : Ioo (-c) (-a) ⊆ Iic (-a) \ Iic (-c) := fun z hz ↦
      ⟨hz.2.le, not_le.mpr hz.1⟩
    have hsub : Iic (-c) ⊆ Iic (-a) := Iic_subset_Iic.mpr (neg_le_neg hac.le)
    have hdiff : H₂ (Iic (-a) \ Iic (-c)) = H₂ (Iic (-a)) - H₂ (Iic (-c)) :=
      measure_sdiff hsub nullMeasurableSet_Iic (ne_of_lt (hH₂ (-c)))
    have hpos_diff : 0 < H₂ (Iic (-a)) - H₂ (Iic (-c)) := by
      rw [← hdiff]
      exact lt_of_lt_of_le (hH₂_open (-c) (-a) (neg_lt_neg hac)) (measure_mono hsub_oo)
    exact (ENNReal.toReal_lt_toReal (ne_of_lt (hH₂ (-c))) (ne_of_lt (hH₂ (-a)))).mpr
      (tsub_pos_iff_lt.mp hpos_diff)
  exact bregmanBayesScore_strictlyConsistent hh_pos hh_strict hintL' hintL
    hL'_cons hb_eq hL_cons hL_strict hne

/-! ### Example 2.2: Quantile and Expected Shortfall `(q_α, ES_α)` -/

/-- Asymmetric piecewise-linear quantile loss `L(x₁, y) = (1/α) 1{y ≤ x₁}(x₁ - y) - x₁` from
Example 2.2 of `arXiv:2106.15369v1`. -/
@[expose, nolint defsWithUnderscore]
def quantileLoss (α x₁ y : ℝ) : ℝ :=
  (1 / α) * (if y ≤ x₁ then (1 : ℝ) else 0) * (x₁ - y) - x₁

theorem quantileLoss_def (α x₁ y : ℝ) :
    quantileLoss α x₁ y = (1 / α) * (if y ≤ x₁ then (1 : ℝ) else 0) * (x₁ - y) - x₁ := rfl

/-- Step identification function `V(x₁, y) = 1{y < x₁} - α` for the `α`-quantile. -/
@[expose, nolint defsWithUnderscore]
def quantileIdFun (α x₁ y : ℝ) : ℝ :=
  (if y < x₁ then (1 : ℝ) else 0) - α

theorem quantileIdFun_def (α x₁ y : ℝ) :
    quantileIdFun α x₁ y = (if y < x₁ then (1 : ℝ) else 0) - α := rfl

/-- First elementary score `S_{η,1}(x₁, y)` for `(q_α, ES_α)` in Example 2.2 of
`arXiv:2106.15369v1`. -/
@[expose, nolint defsWithUnderscore]
def elemQuantileScore1 (α η x₁ y : ℝ) : ℝ :=
  ((if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y then (1 : ℝ) else 0)) *
    ((if y < η then (1 : ℝ) else 0) - α)

/-- Second elementary score `S_{η,2}(x₁, x₂, y)` for `(q_α, ES_α)` in Example 2.2 of
`arXiv:2106.15369v1`. -/
@[expose, nolint defsWithUnderscore]
def elemQuantileScore2 (α η x₁ x₂ y : ℝ) : ℝ :=
  (if η ≤ -x₂ then
    (1 / α) * (if y ≤ x₁ then (1 : ℝ) else 0) * (x₁ - y) - (x₁ - η) else 0) -
    (if η ≤ 0 then η else 0)

theorem elemIdScore_quantileIdFun (α η x₁ y : ℝ) :
    elemIdScore (quantileIdFun α) η x₁ y = elemQuantileScore1 α η x₁ y := rfl

theorem elemBayesScore_quantileLoss (α η x₁ x₂ y : ℝ) :
    elemBayesScore (quantileLoss α) η x₁ x₂ y = elemQuantileScore2 α η x₁ x₂ y := by
  simp only [elemBayesScore, quantileLoss, elemQuantileScore2]
  split_ifs <;> ring_nf

/-- Expected `quantileLoss α x₁ Y` under `P` equals the Rockafellar–Uryasev objective of
`P.map Neg.neg` at level `1 - α` and threshold `-x₁` (Example 2.2). -/
theorem integral_quantileLoss_eq_rockafellarUryasevObj {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : Integrable id P) (α x₁ : ℝ) :
    (∫ y, quantileLoss α x₁ y ∂P) =
      rockafellarUryasevObj (P.map Neg.neg) (1 - α) (-x₁) := by
  have hpoint : (fun y ↦ quantileLoss α x₁ y) =
      fun y ↦ (-x₁) + (1 - (1 - α))⁻¹ * max (-y - (-x₁)) 0 := by
    ext y
    simp only [quantileLoss, sub_sub_cancel, one_div]
    by_cases hyx : y ≤ x₁
    · have hmax : max (-y - -x₁) 0 = x₁ - y := by
        rw [max_eq_left (by linarith : 0 ≤ -y - -x₁)]; ring
      simp only [hyx, ↓reduceIte, hmax, mul_one]
      ring
    · have hmax : max (-y - -x₁) 0 = 0 := max_eq_right (by linarith)
      simp only [hyx, ↓reduceIte, hmax, mul_zero, zero_mul, zero_sub, add_zero]
  have hint_max : Integrable (fun y ↦ (1 - (1 - α))⁻¹ * max (-y - -x₁) 0) P := by
    have hcont : Continuous (fun y : ℝ ↦ max (-y - -x₁) 0) :=
      (continuous_neg.sub continuous_const).max continuous_const
    refine (Integrable.mono' (hP.norm.add (integrable_const |x₁|))
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)).const_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    rcases le_total (-y - -x₁) 0 with hle | hge
    · rw [max_eq_right hle]
      exact add_nonneg (norm_nonneg _) (abs_nonneg _)
    · rw [max_eq_left hge]
      have hy : ‖id y‖ = |y| := Real.norm_eq_abs y
      change -y - -x₁ ≤ ‖id y‖ + |x₁|
      rw [hy]
      linarith [neg_abs_le y, le_abs_self x₁]
  have hmap_int : (∫ z, max (z - -x₁) 0 ∂P.map Neg.neg) = ∫ y, max (-y - -x₁) 0 ∂P :=
    integral_map measurable_neg.aemeasurable
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
  rw [hpoint, integral_add (integrable_const (-x₁)) hint_max, integral_const,
    probReal_univ, one_smul, integral_const_mul, rockafellarUryasevObj_apply, hmap_int]

/-- `quantileLoss α` is consistent for `-valueAtRisk (P.map Neg.neg) (1 - α)` and its minimum
(Bayes risk) equals `expectedShortfall (P.map Neg.neg) (1 - α)` (Example 2.2). -/
theorem integral_quantileLoss_negValueAtRisk_eq_expectedShortfall {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : Integrable id P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∫ y, quantileLoss α (-valueAtRisk (P.map Neg.neg) (1 - α)) y ∂P) =
      expectedShortfall (P.map Neg.neg) (1 - α) ∧
    ∀ x₁ : ℝ, expectedShortfall (P.map Neg.neg) (1 - α) ≤ ∫ y, quantileLoss α x₁ y ∂P := by
  have hmap : Integrable id (P.map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hP.neg
  have hβ : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩
  refine ⟨?_, fun x₁ ↦ ?_⟩
  · rw [integral_quantileLoss_eq_rockafellarUryasevObj hP, neg_neg]
    exact rockafellarUryasevObj_valueAtRisk hmap hβ
  · rw [integral_quantileLoss_eq_rockafellarUryasevObj hP]
    exact expectedShortfall_le_rockafellarUryasevObj hmap hβ (-x₁)

/-! ### Example 2.3: Mean and Variance `(𝔼, var)` -/

/-- Squared error loss `L(x₁, y) = (x₁ - y)^2` from Example 2.3 of `arXiv:2106.15369v1`. -/
@[expose, nolint defsWithUnderscore]
def squaredLoss (x₁ y : ℝ) : ℝ :=
  (x₁ - y) ^ 2

/-- Linear identification function `V(x₁, y) = x₁ - y` for the expectation. -/
@[expose, nolint defsWithUnderscore]
def meanIdFun (x₁ y : ℝ) : ℝ :=
  x₁ - y

/-- First elementary score `S_{η,1}(x₁, y) = (1{η ≤ x₁} - 1{η ≤ y})(η - y)` for `(𝔼, var)` in
Example 2.3 of `arXiv:2106.15369v1`. -/
@[expose, nolint defsWithUnderscore]
def elemMeanScore1 (η x₁ y : ℝ) : ℝ :=
  ((if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y then (1 : ℝ) else 0)) * (η - y)

/-- Second elementary score `S_{η,2}(x₁, x₂, y)` for `(𝔼, var)` in Example 2.3 of
`arXiv:2106.15369v1`. -/
@[expose, nolint defsWithUnderscore]
def elemMeanScore2 (η x₁ x₂ y : ℝ) : ℝ :=
  (if η ≤ -x₂ then (x₁ - y) ^ 2 + η else 0) - (if η ≤ 0 then η else 0)

theorem elemIdScore_meanIdFun (η x₁ y : ℝ) :
    elemIdScore meanIdFun η x₁ y = elemMeanScore1 η x₁ y := rfl

theorem elemBayesScore_squaredLoss (η x₁ x₂ y : ℝ) :
    elemBayesScore squaredLoss η x₁ x₂ y = elemMeanScore2 η x₁ x₂ y := rfl

/-- Bias–variance decomposition `𝔼_P[(x₁ - Y)^2] = (x₁ - 𝔼_P[Y])^2 + Var[Y; P]` showing that
`squaredLoss` strictly elicits `𝔼_P[Y]` with Bayes risk `Var[Y; P]` (Example 2.3). -/
theorem integral_squaredLoss_eq_sq_sub_mean_add_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) (x₁ : ℝ) :
    (∫ ω, squaredLoss x₁ (Y ω) ∂P) = (x₁ - ∫ ω, Y ω ∂P) ^ 2 + variance Y P := by
  have hint1 : Integrable Y P := hY.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hexp : (fun ω ↦ squaredLoss x₁ (Y ω)) =
      fun ω ↦ (x₁ ^ 2 - 2 * x₁ * Y ω) + Y ω ^ 2 := by
    ext ω; dsimp only [squaredLoss]; ring
  have hlin : (∫ ω, (x₁ ^ 2 - 2 * x₁ * Y ω) ∂P) = x₁ ^ 2 - 2 * x₁ * ∫ ω, Y ω ∂P := by
    rw [integral_sub (integrable_const (x₁ ^ 2)) (hint1.const_mul (2 * x₁)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hexp, integral_add (f := fun ω ↦ x₁ ^ 2 - 2 * x₁ * Y ω) (g := fun ω ↦ Y ω ^ 2)
      ((integrable_const (x₁ ^ 2)).sub (hint1.const_mul (2 * x₁))) hint2,
    hlin, variance_eq_sub hY]
  simp only [Pi.pow_apply]
  ring

/-- `squaredLoss` strictly elicits `𝔼_P[Y]` (Example 2.3). -/
theorem squaredLoss_strictlyConsistent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    {x₁ : ℝ} (hne : x₁ ≠ ∫ ω, Y ω ∂P) :
    (∫ ω, squaredLoss (∫ z, Y z ∂P) (Y ω) ∂P) < ∫ ω, squaredLoss x₁ (Y ω) ∂P := by
  rw [integral_squaredLoss_eq_sq_sub_mean_add_variance hY,
    integral_squaredLoss_eq_sq_sub_mean_add_variance hY, sub_self, sq, zero_mul, zero_add]
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- Every mixture loss `mixtureBregmanLoss meanIdFun squaredLoss H₁ H₂` with locally finite `H₁`
and `H₂` charging every nonempty open interval strictly elicits `(𝔼[P], Var[P])` whenever
`mixtureIdLoss meanIdFun H₁` is `P`-integrable (Example 2.3). -/
theorem mixtureBregmanLoss_mean_variance_strictlyConsistent {P : Measure ℝ}
    [IsProbabilityMeasure P] {H₁ H₂ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₂ : ∀ r : ℝ, H₂ (Iic r) < ⊤)
    (hH₂_open : ∀ a b : ℝ, a < b → 0 < H₂ (Ioo a b))
    (hP : MemLp id 2 P)
    (hintL' : ∀ x₁ : ℝ, Integrable (fun y ↦ mixtureIdLoss meanIdFun H₁ x₁ y) P)
    {x₁ x₂ : ℝ} (hne : x₁ ≠ (∫ y, y ∂P) ∨ x₂ ≠ variance id P) :
    ∫ y, mixtureBregmanLoss meanIdFun squaredLoss H₁ H₂ (∫ z, z ∂P) (variance id P) y ∂P <
      ∫ y, mixtureBregmanLoss meanIdFun squaredLoss H₁ H₂ x₁ x₂ y ∂P := by
  have hint1 : Integrable id P := hP.integrable one_le_two
  have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) P := hP.integrable_sq
  have hintV : ∀ η : ℝ, Integrable (fun y ↦ meanIdFun η y) P := fun η ↦
    (integrable_const η).sub hint1
  have hint_mean : ∀ x : ℝ, (∫ y, meanIdFun x y ∂P) = x - ∫ y, y ∂P := by
    intro x
    simp only [meanIdFun]
    rw [integral_sub (integrable_const x) (show Integrable (fun y : ℝ ↦ y) P from hint1),
      integral_const, probReal_univ, one_smul]
  have hneg : ∃ a : ℝ, ∫ y, meanIdFun a y ∂P < 0 :=
    ⟨(∫ y, y ∂P) - 1, by rw [hint_mean]; linarith⟩
  have hpos : ∃ b : ℝ, 0 < ∫ y, meanIdFun b y ∂P :=
    ⟨(∫ y, y ∂P) + 1, by rw [hint_mean]; linarith⟩
  have ht_lower : sSup {x : ℝ | ∫ y, meanIdFun x y ∂P < 0} ≤ ∫ z, z ∂P := by
    refine csSup_le (by obtain ⟨a, ha⟩ := hneg; exact ⟨a, ha⟩) fun x hx ↦ ?_
    change ∫ y, meanIdFun x y ∂P < 0 at hx
    rw [hint_mean] at hx
    linarith
  have ht_upper : (∫ z, z ∂P) ≤ sInf {x : ℝ | 0 < ∫ y, meanIdFun x y ∂P} := by
    refine le_csInf (by obtain ⟨b, hb⟩ := hpos; exact ⟨b, hb⟩) fun x hx ↦ ?_
    change 0 < ∫ y, meanIdFun x y ∂P at hx
    rw [hint_mean] at hx
    linarith
  have hintL : ∀ a : ℝ, Integrable (fun y ↦ squaredLoss a y) P := by
    intro a
    have hexp : (fun y ↦ squaredLoss a y) = fun y ↦ (a ^ 2 - 2 * a * y) + y ^ 2 := by
      ext y; dsimp only [squaredLoss]; ring
    rw [hexp]
    exact ((integrable_const _).sub (hint1.const_mul _)).add hint2
  have hb_eq : variance id P = ∫ y, squaredLoss (∫ z, z ∂P) y ∂P := by
    have h1 := integral_squaredLoss_eq_sq_sub_mean_add_variance hP (∫ z, z ∂P)
    change (∫ y, squaredLoss (∫ z, z ∂P) y ∂P) = ((∫ z, z ∂P) - ∫ y, y ∂P) ^ 2 + variance id P
      at h1
    rw [h1, sub_self, sq, zero_mul, zero_add]
  refine mixtureBregmanLoss_strictlyConsistent IsIdentificationFun.of_linear hH₂ hH₂_open
    (T := {∫ z, z ∂P}) hintV hneg hpos ht_lower ht_upper hintL' hintL hb_eq
    (fun a ↦ ?_) (fun a ha ↦ ?_) ?_
  · by_cases hax : a = ∫ z, z ∂P
    · rw [hax]
    · exact (squaredLoss_strictlyConsistent hP hax).le
  · have hne' : a ≠ ∫ z, z ∂P := Set.mem_singleton_iff.not.mp ha
    exact squaredLoss_strictlyConsistent hP hne'
  · simpa only [Set.mem_singleton_iff] using hne

end Papers.arxiv_2106_15369

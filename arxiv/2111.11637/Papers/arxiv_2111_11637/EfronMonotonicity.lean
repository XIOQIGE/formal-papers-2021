module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.LogConcaveDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Efron's Monotonicity Theorem and Conditional Expectation Decomposition

This module formalizes Remark `decomp2` (`eq:decomp2`, `revised_version_black.tex:755-763`): if
`X_0, ..., X_{n-1}` are independent, `[0, 1]`-supported, log-concave random variables satisfying
`E[X_k] = α_k`, and `S = ∑ k, h_k X_k`, then `W_k = E[X_k | S]` admits a monotone realization
`W_k = g_k(S)` with `0 ≤ g_k(s) ≤ 1`, `E[g_k(S)] = α_k`, `∑ k, h_k g_k(S) = S` a.s., so
`(g_0(S), ..., g_{n-1}(S))` is a comonotonic `(h, α)`-decomposition of `S`.

## Main declarations

* `efron_condExp_monotone`: Efron's monotonicity theorem for the regression maps `g_k(s)`
* `remark_decomp2`: full comonotonic conditional-expectation decomposition (`Remark decomp2`)

## Source correspondence

* Section IV-A, Remark `decomp2` (`revised_version_black.tex:755-763`)
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Conditional Expectation Monotonicity (`Remark decomp2`) -/

private lemma integral_tp2_num_den_le {hk : ℝ} (hhk : 0 ≤ hk) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_supp : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0)
    (hf_int : ∫ x, f x = 1) {q : ℝ → ℝ≥0∞} (hq_meas : Measurable q) (hq_lc : TauCeti.LogConcave q)
    (hq_one : ∫⁻ y, q y = 1) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    (∫ x, x * f x * (q (s₁ - hk * x)).toReal) * (∫ x, f x * (q (s₂ - hk * x)).toReal) ≤
      (∫ x, f x * (q (s₁ - hk * x)).toReal) * (∫ x, x * f x * (q (s₂ - hk * x)).toReal) := by
  have hq_fin : ∀ y, q y ≠ ⊤ := logConcave_ne_top_of_lintegral_eq_one hq_meas hq_lc hq_one
  obtain ⟨M, hM, hq_bdd⟩ := logConcave_bddAbove_of_lintegral_eq_one hq_meas hq_lc hq_one
  have hq_toReal_bdd : ∀ y, |(q y).toReal| ≤ M := fun y ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hq_bdd y)).trans_eq
      (ENNReal.toReal_ofReal hM.le)
  have hf_integ : Integrable f volume := integrable_of_integral_eq_one hf_int
  have hf_mul_integ : ∀ s : ℝ, Integrable (fun x ↦ f x * (q (s - hk * x)).toReal) volume :=
    fun s ↦ (hf_integ.norm.mul_const M).mono
      ((hf_meas.mul (hq_meas.comp (measurable_const.sub (measurable_const.mul
        measurable_id))).ennreal_toReal).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hM.le),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hq_toReal_bdd _) (abs_nonneg _))
  have hxf_mul_integ : ∀ s : ℝ, Integrable (fun x ↦ x * f x * (q (s - hk * x)).toReal) volume :=
    fun s ↦ (hf_integ.norm.mul_const M).mono
      (((measurable_id.mul hf_meas).mul (hq_meas.comp (measurable_const.sub (measurable_const.mul
        measurable_id))).ennreal_toReal).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hM.le), Real.norm_eq_abs]
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · calc |x| * |f x| * |(q (s - hk * x)).toReal|
              ≤ (1 * |f x|) * M := mul_le_mul (mul_le_mul_of_nonneg_right
                  (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) (abs_nonneg _))
                (hq_toReal_bdd _) (abs_nonneg _) (by positivity)
            _ = |f x| * M := by rw [one_mul]
        · rw [hf_supp x hx, abs_zero, mul_zero, zero_mul]
          positivity)
  let t₁ : ℝ × ℝ → ℝ :=
    fun p ↦ (f p.1 * (q (s₁ - hk * p.1)).toReal) * (p.2 * f p.2 * (q (s₂ - hk * p.2)).toReal)
  let t₂ : ℝ × ℝ → ℝ :=
    fun p ↦ (p.1 * f p.1 * (q (s₁ - hk * p.1)).toReal) * (f p.2 * (q (s₂ - hk * p.2)).toReal)
  let t₃ : ℝ × ℝ → ℝ :=
    fun p ↦ (f p.1 * (q (s₂ - hk * p.1)).toReal) * (p.2 * f p.2 * (q (s₁ - hk * p.2)).toReal)
  let t₄ : ℝ × ℝ → ℝ :=
    fun p ↦ (p.1 * f p.1 * (q (s₂ - hk * p.1)).toReal) * (f p.2 * (q (s₁ - hk * p.2)).toReal)
  have ht₁ : Integrable t₁ (volume.prod volume) := (hf_mul_integ s₁).mul_prod (hxf_mul_integ s₂)
  have ht₂ : Integrable t₂ (volume.prod volume) := (hxf_mul_integ s₁).mul_prod (hf_mul_integ s₂)
  have ht₃ : Integrable t₃ (volume.prod volume) := (hf_mul_integ s₂).mul_prod (hxf_mul_integ s₁)
  have ht₄ : Integrable t₄ (volume.prod volume) := (hxf_mul_integ s₂).mul_prod (hf_mul_integ s₁)
  have ht₁₂ : Integrable (fun p ↦ t₁ p - t₂ p) (volume.prod volume) := ht₁.sub ht₂
  have ht₁₂₃ : Integrable (fun p ↦ (t₁ p - t₂ p) - t₃ p) (volume.prod volume) := ht₁₂.sub ht₃
  have hnonneg : ∀ p : ℝ × ℝ, 0 ≤ t₁ p - t₂ p - t₃ p + t₄ p := fun p ↦ by
    have halg : t₁ p - t₂ p - t₃ p + t₄ p = (p.2 - p.1) * f p.1 * f p.2 *
        ((q (s₁ - hk * p.1)).toReal * (q (s₂ - hk * p.2)).toReal -
          (q (s₁ - hk * p.2)).toReal * (q (s₂ - hk * p.1)).toReal) := by
      dsimp [t₁, t₂, t₃, t₄]; ring
    rw [halg]
    rcases le_total p.1 p.2 with h12 | h21
    · have htp := logConcave_tp2 hq_lc hq_fin hhk h12 hs
      exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h12) (hf_nn p.1)) (hf_nn p.2))
        (sub_nonneg.mpr htp)
    · have halg2 : (p.2 - p.1) * f p.1 * f p.2 *
          ((q (s₁ - hk * p.1)).toReal * (q (s₂ - hk * p.2)).toReal -
            (q (s₁ - hk * p.2)).toReal * (q (s₂ - hk * p.1)).toReal) =
          (p.1 - p.2) * f p.1 * f p.2 *
            ((q (s₁ - hk * p.2)).toReal * (q (s₂ - hk * p.1)).toReal -
              (q (s₁ - hk * p.1)).toReal * (q (s₂ - hk * p.2)).toReal) := by ring
      rw [halg2]
      have htp := logConcave_tp2 hq_lc hq_fin hhk h21 hs
      exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h21) (hf_nn p.1)) (hf_nn p.2))
        (sub_nonneg.mpr htp)
  have hint_nn : 0 ≤ ∫ p : ℝ × ℝ, ((t₁ p - t₂ p) - t₃ p) + t₄ p ∂(volume.prod volume) :=
    integral_nonneg hnonneg
  rw [integral_add ht₁₂₃ ht₄, integral_sub ht₁₂ ht₃, integral_sub ht₁ ht₂] at hint_nn
  have hi1 : ∫ p : ℝ × ℝ, t₁ p ∂(volume.prod volume) =
      (∫ x, f x * (q (s₁ - hk * x)).toReal) * (∫ x, x * f x * (q (s₂ - hk * x)).toReal) :=
    integral_prod_mul (fun x ↦ f x * (q (s₁ - hk * x)).toReal)
      (fun x ↦ x * f x * (q (s₂ - hk * x)).toReal)
  have hi2 : ∫ p : ℝ × ℝ, t₂ p ∂(volume.prod volume) =
      (∫ x, x * f x * (q (s₁ - hk * x)).toReal) * (∫ x, f x * (q (s₂ - hk * x)).toReal) :=
    integral_prod_mul (fun x ↦ x * f x * (q (s₁ - hk * x)).toReal)
      (fun x ↦ f x * (q (s₂ - hk * x)).toReal)
  have hi3 : ∫ p : ℝ × ℝ, t₃ p ∂(volume.prod volume) =
      (∫ x, f x * (q (s₂ - hk * x)).toReal) * (∫ x, x * f x * (q (s₁ - hk * x)).toReal) :=
    integral_prod_mul (fun x ↦ f x * (q (s₂ - hk * x)).toReal)
      (fun x ↦ x * f x * (q (s₁ - hk * x)).toReal)
  have hi4 : ∫ p : ℝ × ℝ, t₄ p ∂(volume.prod volume) =
      (∫ x, x * f x * (q (s₂ - hk * x)).toReal) * (∫ x, f x * (q (s₁ - hk * x)).toReal) :=
    integral_prod_mul (fun x ↦ x * f x * (q (s₂ - hk * x)).toReal)
      (fun x ↦ f x * (q (s₁ - hk * x)).toReal)
  rw [hi1, hi2, hi3, hi4] at hint_nn
  linarith

private lemma efron_regression_exists {hk : ℝ} (hhk : 0 ≤ hk) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_supp : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0)
    (hf_int : ∫ x, f x = 1) (hf_lc : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (f x))
    {q : ℝ → ℝ≥0∞} (hq_meas : Measurable q) (hq_lc : TauCeti.LogConcave q)
    (hq_one : ∫⁻ y, q y = 1) :
    let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
    let ρ : Measure ℝ := volume.withDensity q
    let S : ℝ × ℝ → ℝ := fun z ↦ hk * z.1 + z.2
    ∃ g : ℝ → ℝ, Measurable g ∧ Monotone g ∧ (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ B : Set ℝ, MeasurableSet B →
        ∫ z in S ⁻¹' B, z.1 ∂(ν.prod ρ) = ∫ z in S ⁻¹' B, g (S z) ∂(ν.prod ρ) := by
  intro ν ρ S
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hq_one]⟩
  have hq_fin : ∀ y, q y ≠ ⊤ := logConcave_ne_top_of_lintegral_eq_one hq_meas hq_lc hq_one
  obtain ⟨M, hM, hq_bdd⟩ := logConcave_bddAbove_of_lintegral_eq_one hq_meas hq_lc hq_one
  have hf_integ : Integrable f volume := integrable_of_integral_eq_one hf_int
  let q_S : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ x, ENNReal.ofReal (f x) * q (s - hk * x) ∂volume
  have hker_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.2) * q (p.1 - hk * p.2)) :=
    (ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_snd)).mul
      (hq_meas.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))
  have hqS_meas : Measurable q_S := hker_meas.lintegral_prod_right'
  have hqS_lc : TauCeti.LogConcave q_S := by
    let L₁ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
    let L₂ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - hk • LinearMap.snd ℝ ℝ ℝ
    have heq : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.2) * q (p.1 - hk * p.2)) =
        ((fun x ↦ ENNReal.ofReal (f x)) ∘ L₁) * (q ∘ L₂) := by
      ext p; simp [L₁, L₂, smul_eq_mul]
    have hlc :
        TauCeti.LogConcave (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.2) * q (p.1 - hk * p.2)) := by
      rw [heq]
      exact (hf_lc.comp_linearMap L₁).mul (hq_lc.comp_linearMap L₂)
    exact hlc.lintegral_prod_right (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1)
      hker_meas
  have hmaster : ∀ (w : ℝ → ℝ≥0∞) (_hw : Measurable w) (B : Set ℝ) (_hB : MeasurableSet B),
      ∫⁻ z in S ⁻¹' B, w z.1 ∂(ν.prod ρ) =
        ∫⁻ s in B, ∫⁻ x, w x * ENNReal.ofReal (f x) * q (s - hk * x) ∂volume ∂volume :=
    fun w hw B hB ↦ by
      have hS_meas : Measurable S := (measurable_const.mul measurable_fst).add measurable_snd
      rw [← lintegral_indicator (hS_meas hB),
        MeasureTheory.lintegral_prod ((S ⁻¹' B).indicator (fun z : ℝ × ℝ ↦ w z.1))
          (Measurable.indicator (hw.comp measurable_fst) (hS_meas hB)).aemeasurable]
      have hinner : ∀ x : ℝ, (∫⁻ y, (S ⁻¹' B).indicator (fun z : ℝ × ℝ ↦ w z.1) (x, y) ∂ρ) =
          w x * ∫⁻ s, B.indicator (fun s ↦ q (s - hk * x)) s ∂volume := fun x ↦ by
        have hm : MeasurableSet ((fun y : ℝ ↦ hk * x + y) ⁻¹' B) :=
          (measurable_const.add measurable_id) hB
        have heq_f : (fun y : ℝ ↦ (S ⁻¹' B).indicator (fun z : ℝ × ℝ ↦ w z.1) (x, y)) =
            ((fun y : ℝ ↦ hk * x + y) ⁻¹' B).indicator (fun _ ↦ w x) := by
          ext y
          by_cases hy : hk * x + y ∈ B <;> simp [S, hy]
        dsimp only [ρ]
        rw [heq_f, lintegral_indicator hm,
          setLIntegral_const ((fun y : ℝ ↦ hk * x + y) ⁻¹' B) (w x),
          withDensity_apply q hm, ← lintegral_indicator hm]
        congr 1
        have hind2 : ∀ y : ℝ, ((fun y : ℝ ↦ hk * x + y) ⁻¹' B).indicator q y =
            B.indicator (fun s ↦ q (s - hk * x)) (hk * x + y) := fun y ↦ by
          by_cases hy : hk * x + y ∈ B <;> simp [hy, add_sub_cancel_left]
        simp_rw [hind2]
        exact (measurePreserving_add_left volume (hk * x)).lintegral_comp
          (Measurable.indicator (hq_meas.comp (measurable_id.sub measurable_const)) hB)
      simp_rw [hinner]
      have houter_m : Measurable (fun x : ℝ ↦ w x * ∫⁻ s, B.indicator (fun s ↦ q (s - hk * x)) s) :=
        hw.mul ((Measurable.indicator (hq_meas.comp (measurable_snd.sub
          (measurable_const.mul measurable_fst))) (measurable_snd hB)).lintegral_prod_right')
      dsimp only [ν]
      rw [show (fun x ↦ ENNReal.ofReal (f x)) = ENNReal.ofReal ∘ f from rfl,
        lintegral_withDensity_eq_lintegral_mul volume (ENNReal.measurable_ofReal.comp hf_meas)
          houter_m]
      simp only [Pi.mul_apply, Function.comp_apply]
      have hpull : ∀ x : ℝ, ENNReal.ofReal (f x) *
          (w x * ∫⁻ s, B.indicator (fun s ↦ q (s - hk * x)) s ∂volume) =
          ∫⁻ s, B.indicator (fun s ↦ w x * ENNReal.ofReal (f x) * q (s - hk * x)) s ∂volume :=
        fun x ↦ by
          have hm1 : Measurable (B.indicator fun s ↦ q (s - hk * x)) :=
            (hq_meas.comp (measurable_id.sub measurable_const)).indicator hB
          have hm2 : Measurable (fun s ↦ w x * B.indicator (fun s ↦ q (s - hk * x)) s) :=
            measurable_const.mul hm1
          rw [← lintegral_const_mul (w x) hm1, ← lintegral_const_mul (ENNReal.ofReal (f x)) hm2]
          refine lintegral_congr fun s ↦ ?_
          by_cases hs : s ∈ B
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]; ring
          · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero, mul_zero]
      simp_rw [hpull]
      have hswap_m : Measurable (Function.uncurry fun x s : ℝ ↦
          B.indicator (fun s ↦ w x * ENNReal.ofReal (f x) * q (s - hk * x)) s) :=
        Measurable.indicator (((hw.comp measurable_fst).mul
          (ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_fst))).mul
          (hq_meas.comp (measurable_snd.sub (measurable_const.mul measurable_fst))))
          (measurable_snd hB)
      rw [lintegral_lintegral_swap hswap_m.aemeasurable]
      calc ∫⁻ s, ∫⁻ x, B.indicator (fun s ↦ w x * ENNReal.ofReal (f x) * q (s - hk * x)) s
              ∂volume ∂volume
          = ∫⁻ s, B.indicator (fun s ↦ ∫⁻ x, w x * ENNReal.ofReal (f x) * q (s - hk * x)
              ∂volume) s ∂volume := by
            refine lintegral_congr fun s ↦ ?_
            by_cases hs : s ∈ B
            · simp_rw [Set.indicator_of_mem hs]
            · simp_rw [Set.indicator_of_notMem hs]
              rw [lintegral_zero]
        _ = ∫⁻ s in B, ∫⁻ x, w x * ENNReal.ofReal (f x) * q (s - hk * x) ∂volume ∂volume :=
            lintegral_indicator hB _
  have hS_meas : Measurable S := (measurable_const.mul measurable_fst).add measurable_snd
  have hmap_S : (ν.prod ρ).map S = volume.withDensity q_S := by
    ext B hB
    rw [Measure.map_apply hS_meas hB, withDensity_apply _ hB, ← setLIntegral_one (S ⁻¹' B),
      hmaster (fun _ ↦ 1) measurable_const B hB]
    simp [q_S]
  have hqS_one : ∫⁻ s, q_S s = 1 := by
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hmap_S
    rw [Measure.map_apply hS_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    exact h1.symm
  have hqS_fin : ∀ s, q_S s ≠ ⊤ := logConcave_ne_top_of_lintegral_eq_one hqS_meas hqS_lc hqS_one
  let den : ℝ → ℝ := fun s ↦ ∫ x, f x * (q (s - hk * x)).toReal
  let num : ℝ → ℝ := fun s ↦ ∫ x, x * f x * (q (s - hk * x)).toReal
  have hq_toReal_bdd : ∀ y, |(q y).toReal| ≤ M := fun y ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hq_bdd y)).trans_eq
      (ENNReal.toReal_ofReal hM.le)
  have hfq_integ : ∀ s : ℝ, Integrable (fun x ↦ f x * (q (s - hk * x)).toReal) volume :=
    fun s ↦ (hf_integ.norm.mul_const M).mono
      ((hf_meas.mul (hq_meas.comp (measurable_const.sub (measurable_const.mul
        measurable_id))).ennreal_toReal).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hM.le),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hq_toReal_bdd _) (abs_nonneg _))
  have hxfq_integ : ∀ s : ℝ, Integrable (fun x ↦ x * f x * (q (s - hk * x)).toReal) volume :=
    fun s ↦ (hf_integ.norm.mul_const M).mono
      (((measurable_id.mul hf_meas).mul (hq_meas.comp (measurable_const.sub (measurable_const.mul
        measurable_id))).ennreal_toReal).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hM.le), Real.norm_eq_abs]
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · calc |x| * |f x| * |(q (s - hk * x)).toReal|
              ≤ (1 * |f x|) * M := mul_le_mul (mul_le_mul_of_nonneg_right
                  (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) (abs_nonneg _))
                (hq_toReal_bdd _) (abs_nonneg _) (by positivity)
            _ = |f x| * M := by rw [one_mul]
        · rw [hf_supp x hx, abs_zero, mul_zero, zero_mul]; positivity)
  have hden_nn : ∀ s, 0 ≤ den s := fun s ↦
    integral_nonneg fun x ↦ mul_nonneg (hf_nn x) ENNReal.toReal_nonneg
  have hnum_nn : ∀ s, 0 ≤ num s := fun s ↦ integral_nonneg fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact mul_nonneg (mul_nonneg hx.1 (hf_nn x)) ENNReal.toReal_nonneg
    · simp [hf_supp x hx]
  have hnum_le_den : ∀ s, num s ≤ den s := fun s ↦
    integral_mono (hxfq_integ s) (hfq_integ s) fun x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (hf_nn x) hx.2) ENNReal.toReal_nonneg
      · simp [hf_supp x hx]
  have hofReal_den : ∀ s, ENNReal.ofReal (den s) = q_S s := fun s ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hfq_integ s)
      (ae_of_all _ fun x ↦ mul_nonneg (hf_nn x) ENNReal.toReal_nonneg)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (hf_nn x), ENNReal.ofReal_toReal (hq_fin _)]
  have hden_eq_toReal : ∀ s, den s = (q_S s).toReal := fun s ↦ by
    rw [← hofReal_den s, ENNReal.toReal_ofReal (hden_nn s)]
  have hofReal_num : ∀ s, ENNReal.ofReal (num s) =
      ∫⁻ x, ENNReal.ofReal (max x 0) * ENNReal.ofReal (f x) * q (s - hk * x) ∂volume := fun s ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hxfq_integ s) (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · exact mul_nonneg (mul_nonneg hx.1 (hf_nn x)) ENNReal.toReal_nonneg
      · simp [hf_supp x hx])]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx0 : 0 ≤ x
    · rw [max_eq_left hx0, ENNReal.ofReal_mul (mul_nonneg hx0 (hf_nn x)),
        ENNReal.ofReal_mul hx0, ENNReal.ofReal_toReal (hq_fin _)]
    · have hfx : f x = 0 := hf_supp x fun hx ↦ hx0 hx.1
      simp [hfx]
  let I : Set ℝ := {s : ℝ | 0 < den s}
  have hI_supp : I = Function.support q_S := by
    ext s
    simp only [I, Set.mem_ofPred_eq, Function.mem_support, hden_eq_toReal s]
    exact ⟨fun h h0 ↦ by simp [h0] at h,
      fun h0 ↦ ENNReal.toReal_pos h0 (hqS_fin s)⟩
  have hI_conv : Convex ℝ I := by rw [hI_supp]; exact hqS_lc.convex_support
  have hden_meas : Measurable den := by
    have heq : den = fun s ↦ (q_S s).toReal := funext hden_eq_toReal
    rw [heq]; exact hqS_meas.ennreal_toReal
  have hnum_meas : Measurable num := by
    have heq : num = fun s ↦
        (∫⁻ x, ENNReal.ofReal (max x 0) * ENNReal.ofReal (f x) * q (s - hk * x) ∂volume).toReal :=
      funext fun s ↦ by rw [← hofReal_num s, ENNReal.toReal_ofReal (hnum_nn s)]
    rw [heq]
    refine Measurable.ennreal_toReal ?_
    exact (((ENNReal.measurable_ofReal.comp ((measurable_snd.max measurable_const))).mul
      (ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_snd))).mul
      (hq_meas.comp
        (measurable_fst.sub (measurable_const.mul measurable_snd)))).lintegral_prod_right'
  have hI_meas : MeasurableSet I := measurableSet_lt measurable_const hden_meas
  have hR_open : IsOpen {s : ℝ | ∃ t ∈ I, t < s} := by
    have heq : {s : ℝ | ∃ t ∈ I, t < s} = ⋃ t ∈ I, Set.Ioi t := by
      ext s; simp [Set.mem_iUnion]
    rw [heq]
    exact isOpen_biUnion fun _ _ ↦ isOpen_Ioi
  classical
  let g : ℝ → ℝ := fun s ↦ if s ∈ I then num s / den s else if ∃ t ∈ I, t < s then 1 else 0
  have hg_meas : Measurable g :=
    (hnum_meas.div hden_meas).ite hI_meas
      ((measurable_const (a := (1 : ℝ))).ite hR_open.measurableSet measurable_const)
  have hg_range : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
    dsimp [g]
    split_ifs with hsI
    · exact ⟨div_nonneg (hnum_nn s) (hden_nn s),
        (div_le_one hsI).mpr (hnum_le_den s)⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hg_mul : ∀ s, g s * den s = num s := fun s ↦ by
    dsimp [g]
    by_cases hsI : s ∈ I
    · simp [hsI, div_mul_cancel₀ _ (ne_of_gt (show 0 < den s from hsI))]
    · have hd0 : den s = 0 := le_antisymm (not_lt.mp hsI) (hden_nn s)
      have hn0 : num s = 0 := le_antisymm ((hnum_le_den s).trans_eq hd0) (hnum_nn s)
      simp [hd0, hn0]
  have hg_mono_I : MonotoneOn (fun s ↦ num s / den s) I := fun s₁ hs₁ s₂ hs₂ hs ↦ by
    rw [div_le_div_iff₀ hs₁ hs₂]
    dsimp only [num, den]
    exact (integral_tp2_num_den_le hhk hf_meas hf_nn hf_supp hf_int hq_meas hq_lc hq_one
      hs).trans_eq (mul_comm _ _)
  have hg_mono : Monotone g := fun s₁ s₂ hs ↦ by
    by_cases h1 : s₁ ∈ I <;> by_cases h2 : s₂ ∈ I
    · simpa [g, h1, h2] using hg_mono_I h1 h2 hs
    · have hright : ∃ t ∈ I, t < s₂ := ⟨s₁, h1, lt_of_le_of_ne hs (fun h ↦ h2 (h ▸ h1))⟩
      simpa [g, h1, h2, hright] using (div_le_one h1).mpr (hnum_le_den s₁)
    · have hno : ¬ ∃ t ∈ I, t < s₁ := fun ⟨t, htI, hts⟩ ↦
        h1 (hI_conv.ordConnected.out htI h2 ⟨hts.le, hs⟩)
      simpa [g, h1, h2, hno] using div_nonneg (hnum_nn s₂) (hden_nn s₂)
    · by_cases h1r : ∃ t ∈ I, t < s₁
      · rcases h1r with ⟨t, htI, hts⟩
        have h2r : ∃ t' ∈ I, t' < s₂ := ⟨t, htI, hts.trans_le hs⟩
        simp only [g, h1, h2, ↓reduceIte, (⟨t, htI, hts⟩ : ∃ t ∈ I, t < s₁), h2r, le_rfl]
      · simp only [g, h1, h2, ↓reduceIte, h1r]
        split_ifs <;> norm_num
  refine ⟨g, hg_meas, hg_mono, hg_range, fun B hB ↦ ?_⟩
  have hlint : ∫⁻ z in S ⁻¹' B, ENNReal.ofReal (max z.1 0) ∂(ν.prod ρ) =
      ∫⁻ z in S ⁻¹' B, ENNReal.ofReal (g (S z)) ∂(ν.prod ρ) := by
    rw [hmaster (fun x ↦ ENNReal.ofReal (max x 0))
      (ENNReal.measurable_ofReal.comp (measurable_id.max measurable_const)) B hB]
    calc ∫⁻ s in B, ∫⁻ x, ENNReal.ofReal (max x 0) * ENNReal.ofReal (f x) * q (s - hk * x)
            ∂volume ∂volume
        = ∫⁻ s in B, ENNReal.ofReal (num s) ∂volume := by
          refine setLIntegral_congr_fun hB fun s _ ↦ (hofReal_num s).symm
      _ = ∫⁻ s in B, ENNReal.ofReal (g s) * q_S s ∂volume := by
          refine setLIntegral_congr_fun hB fun s _ ↦ ?_
          rw [← hofReal_den s, ← ENNReal.ofReal_mul (hg_range s).1, hg_mul s]
      _ = ∫⁻ s in B, ENNReal.ofReal (g s) ∂((ν.prod ρ).map S) := by
          rw [hmap_S, setLIntegral_withDensity_eq_setLIntegral_mul _ hqS_meas
            (by fun_prop : Measurable fun s ↦ ENNReal.ofReal (g s)) hB]
          refine setLIntegral_congr_fun hB fun s _ ↦ ?_
          change ENNReal.ofReal (g s) * q_S s = q_S s * ENNReal.ofReal (g s)
          exact mul_comm _ _
      _ = ∫⁻ z in S ⁻¹' B, ENNReal.ofReal (g (S z)) ∂(ν.prod ρ) := by
          rw [← lintegral_indicator hB,
            lintegral_map ((by fun_prop : Measurable fun s ↦ ENNReal.ofReal (g s)).indicator hB)
              hS_meas]
          have hind_eq : (fun z ↦ B.indicator (fun s ↦ ENNReal.ofReal (g s)) (S z)) =
              (S ⁻¹' B).indicator (fun z ↦ ENNReal.ofReal (g (S z))) := by
            ext z; by_cases hz : S z ∈ B <;> simp [hz]
          rw [hind_eq, lintegral_indicator (hS_meas hB)]
  have hae_Icc : ∀ᵐ z ∂(ν.prod ρ), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
    have hnull : (ν.prod ρ) (Prod.fst ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
      have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ =
          (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ (Set.univ : Set ℝ) := by
        ext z; simp
      have hν0 : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp (withDensity_ofReal_ae_Icc hf_supp)
      rw [hpre, Measure.prod_prod, hν0, zero_mul]
    exact ae_iff.mpr hnull
  let m := (ν.prod ρ).restrict (S ⁻¹' B)
  have hm_fin : IsFiniteMeasure m := inferInstance
  have hz1_ae : ∀ᵐ z ∂m, z.1 ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_of_ae hae_Icc
  have hz1_integ : Integrable (fun z : ℝ × ℝ ↦ z.1) m :=
    (integrable_const (1 : ℝ)).mono' measurable_fst.aestronglyMeasurable
      (hz1_ae.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  have hgS_integ : Integrable (fun z : ℝ × ℝ ↦ g (S z)) m :=
    (integrable_const (1 : ℝ)).mono' (hg_meas.comp hS_meas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hg_range _).1]; exact (hg_range _).2)
  have h1 : ENNReal.ofReal (∫ z in S ⁻¹' B, z.1 ∂(ν.prod ρ)) =
      ∫⁻ z in S ⁻¹' B, ENNReal.ofReal (max z.1 0) ∂(ν.prod ρ) := by
    change ENNReal.ofReal (∫ z, z.1 ∂m) = ∫⁻ z, ENNReal.ofReal (max z.1 0) ∂m
    rw [ofReal_integral_eq_lintegral_ofReal hz1_integ (hz1_ae.mono fun z hz ↦ hz.1)]
    refine lintegral_congr_ae (hz1_ae.mono fun z hz ↦ ?_)
    dsimp only
    rw [max_eq_left hz.1]
  have h2 : ENNReal.ofReal (∫ z in S ⁻¹' B, g (S z) ∂(ν.prod ρ)) =
      ∫⁻ z in S ⁻¹' B, ENNReal.ofReal (g (S z)) ∂(ν.prod ρ) :=
    ofReal_integral_eq_lintegral_ofReal hgS_integ (ae_of_all _ fun z ↦ (hg_range _).1)
  have hnn1 : 0 ≤ ∫ z in S ⁻¹' B, z.1 ∂(ν.prod ρ) :=
    integral_nonneg_of_ae (hz1_ae.mono fun z hz ↦ hz.1)
  have hnn2 : 0 ≤ ∫ z in S ⁻¹' B, g (S z) ∂(ν.prod ρ) :=
    integral_nonneg fun z ↦ (hg_range _).1
  rw [← h1, ← h2] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hlint

private lemma isProbabilityMeasure_pi_withDensity {n : ℕ} {p : Fin n → ℝ → ℝ}
    (hp_nn : ∀ k x, 0 ≤ p k x) (hp_int : ∀ k, ∫ x, p k x = 1) :
    IsProbabilityMeasure
      (Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)) := by
  have : ∀ j, IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p j x)) :=
    fun j ↦ isProbabilityMeasure_withDensity_ofReal (hp_nn j) (hp_int j)
  infer_instance

private lemma ae_eval_mem_Icc_pi_withDensity {n : ℕ} {p : Fin n → ℝ → ℝ}
    (hp_nn : ∀ k x, 0 ≤ p k x) (hp_supp : ∀ k, ∀ x ∉ Set.Icc (0 : ℝ) 1, p k x = 0)
    (hp_int : ∀ k, ∫ x, p k x = 1) (k : Fin n) :
    ∀ᵐ x ∂(Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)),
      x k ∈ Set.Icc (0 : ℝ) 1 := by
  let ν : Fin n → Measure ℝ := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
  have hν_prob : ∀ j, IsProbabilityMeasure (ν j) :=
    fun j ↦ isProbabilityMeasure_withDensity_ofReal (hp_nn j) (hp_int j)
  have hm : (Measure.pi ν).map (Function.eval k) = ν k := (measurePreserving_eval ν k).map_eq
  have h0 : ∀ᵐ y ∂(ν k), y ∈ Set.Icc (0 : ℝ) 1 := withDensity_ofReal_ae_Icc (hp_supp k)
  rw [← hm] at h0
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Icc).mp h0

private lemma measurable_dot_gain {n : ℕ} (h : Fin n → ℝ) :
    Measurable fun x : Fin n → ℝ ↦ ∑ j, h j * x j :=
  Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma efron_condExp_of_setIntegral {n : ℕ} (h : Fin n → ℝ) {p : Fin n → ℝ → ℝ}
    (hp_nn : ∀ k x, 0 ≤ p k x) (hp_supp : ∀ k, ∀ x ∉ Set.Icc (0 : ℝ) 1, p k x = 0)
    (hp_int : ∀ k, ∫ x, p k x = 1) (k : Fin n) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_range : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1)
    (hreg : ∀ B : Set ℝ, MeasurableSet B →
      ∫ x in (fun x : Fin n → ℝ ↦ ∑ j, h j * x j) ⁻¹' B, x k
        ∂(Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)) =
      ∫ x in (fun x : Fin n → ℝ ↦ ∑ j, h j * x j) ⁻¹' B, g (∑ j, h j * x j)
        ∂(Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x))) :
    let μ := Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
    let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, h j * x j
    μ[fun x ↦ x k | MeasurableSpace.comap S inferInstance] =ᵐ[μ] fun x ↦ g (S x) := by
  intro μ S
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_pi_withDensity hp_nn hp_int
  have hS_meas : Measurable S := measurable_dot_gain h
  have hm_le : MeasurableSpace.comap S inferInstance ≤
      (inferInstance : MeasurableSpace (Fin n → ℝ)) := hS_meas.comap_le
  have : SigmaFinite (μ.trim hm_le) := inferInstance
  have hae_coord : ∀ᵐ x ∂μ, x k ∈ Set.Icc (0 : ℝ) 1 :=
    ae_eval_mem_Icc_pi_withDensity hp_nn hp_supp hp_int k
  have hxk_int : Integrable (fun x : Fin n → ℝ ↦ x k) μ :=
    Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 <|
      hae_coord.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hgS_int : Integrable (fun x ↦ g (S x)) μ :=
    Integrable.of_bound (hg_meas.comp hS_meas).aestronglyMeasurable 1 <|
      ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_range _).1]; exact (hg_range _).2
  have hgS_m : AEStronglyMeasurable[MeasurableSpace.comap S inferInstance]
      (fun x ↦ g (S x)) μ :=
    (hg_meas.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hxk_int
    (fun _ _ _ ↦ hgS_int.integrableOn) (fun A hA _ ↦ ?_) hgS_m).symm
  rcases hA with ⟨B, hB, rfl⟩
  exact (hreg B hB).symm

private lemma efron_setIntegral_eq {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {p : Fin n → ℝ → ℝ} (hp_meas : ∀ k, Measurable (p k)) (hp_nn : ∀ k x, 0 ≤ p k x)
    (hp_supp : ∀ k, ∀ x ∉ Set.Icc (0 : ℝ) 1, p k x = 0) (hp_int : ∀ k, ∫ x, p k x = 1)
    (hp_lc : ∀ k, TauCeti.LogConcave fun x ↦ ENNReal.ofReal (p k x)) (k : Fin n) :
    let μ : Measure (Fin n → ℝ) :=
      Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
    let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, h j * x j
    ∃ g : ℝ → ℝ, Measurable g ∧ Monotone g ∧ (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ B : Set ℝ, MeasurableSet B →
        ∫ x in S ⁻¹' B, x k ∂μ = ∫ x in S ⁻¹' B, g (S x) ∂μ := by
  intro μ S
  let ν : Fin n → Measure ℝ := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
  have hν_prob : ∀ j, IsProbabilityMeasure (ν j) :=
    fun j ↦ isProbabilityMeasure_withDensity_ofReal (hp_nn j) (hp_int j)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_pi_withDensity hp_nn hp_int
  have hS_meas : Measurable S := measurable_dot_gain h
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hh.pos_dim.ne'
  subst hm_eq
  rcases m with rfl | r
  · have h_sum1 : h 0 = 1 := by simpa using hh.sum_eq_one
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    have hS_eq : S = fun x ↦ x 0 := by ext x; simp [S, h_sum1]
    let g : ℝ → ℝ := fun s ↦ max (min s 1) 0
    refine ⟨g, by fun_prop, fun _ _ h12 ↦ max_le_max (min_le_min h12 le_rfl) le_rfl,
      fun s ↦ ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩, fun B hB ↦ ?_⟩
    have hae_coord : ∀ᵐ x ∂μ, x 0 ∈ Set.Icc (0 : ℝ) 1 :=
      ae_eval_mem_Icc_pi_withDensity hp_nn hp_supp hp_int 0
    refine setIntegral_congr_ae (hS_meas hB) ?_
    filter_upwards [hae_coord] with x hx _
    dsimp only [g]
    rw [hS_eq, min_eq_left hx.2, max_eq_left hx.1]
  · let c' : Fin (r + 1) → ℝ := fun j ↦ h (k.succAbove j)
    let p' : Fin (r + 1) → ℝ → ℝ := fun j ↦ p (k.succAbove j)
    obtain ⟨q, hq_meas, hq_lc, hq_one, hq_map⟩ := pi_linearComb_has_logConcave_density c'
      (fun j ↦ hh.pos _) p' (fun j ↦ hp_meas _) (fun j ↦ hp_nn _) (fun j ↦ hp_int _)
      (fun j ↦ hp_lc _)
    obtain ⟨g, hg_meas, hg_mono, hg_range, hreg⟩ := efron_regression_exists (hh.pos k).le
      (hp_meas k) (hp_nn k) (hp_supp k) (hp_int k) (hp_lc k) hq_meas hq_lc hq_one
    refine ⟨g, hg_meas, hg_mono, hg_range, fun B hB ↦ ?_⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1 + 1) ↦ ℝ) k
    have he_mp : MeasurePreserving e μ
        ((ν k).prod (Measure.pi fun j : Fin (r + 1) ↦ ν (k.succAbove j))) :=
      measurePreserving_piFinSuccAbove ν k
    let φ₂ : (Fin (r + 1) → ℝ) → ℝ := fun z ↦ ∑ j : Fin (r + 1), c' j * z j
    have hφ₂_meas : Measurable φ₂ := measurable_dot_gain c'
    let T : ℝ × (Fin (r + 1) → ℝ) → ℝ × ℝ := Prod.map id φ₂
    have hT_meas : Measurable T := measurable_id.prodMap hφ₂_meas
    let Φ : (Fin (r + 1 + 1) → ℝ) → ℝ × ℝ := T ∘ e
    have hΦ_meas : Measurable Φ := hT_meas.comp e.measurable
    let ρ : Measure ℝ := volume.withDensity q
    have hρ_prob : IsProbabilityMeasure ρ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hq_one]⟩
    have hΦ_map : μ.map Φ = (ν k).prod ρ := by
      rw [show Φ = T ∘ e from rfl, ← Measure.map_map hT_meas e.measurable, he_mp.map_eq,
        show T = Prod.map id φ₂ from rfl,
        ← Measure.map_prod_map (ν k) (Measure.pi fun j ↦ ν (k.succAbove j)) measurable_id
          hφ₂_meas,
        Measure.map_id, hq_map]
    let S' : ℝ × ℝ → ℝ := fun z ↦ h k * z.1 + z.2
    have hS'_meas : Measurable S' := (measurable_const.mul measurable_fst).add measurable_snd
    have hΦ1 : ∀ x, (Φ x).1 = x k := fun _ ↦ rfl
    have hS_comp : S' ∘ Φ = S := by
      ext x
      dsimp only [Function.comp_apply, S', Φ, T, Prod.map_apply, id_eq, c', φ₂, S]
      exact (Fin.sum_univ_succAbove (fun i ↦ h i * x i) k).symm
    have hpre : Φ ⁻¹' (S' ⁻¹' B) = S ⁻¹' B := by rw [← Set.preimage_comp, hS_comp]
    have hlhs : ∫ z in S' ⁻¹' B, z.1 ∂((ν k).prod ρ) = ∫ x in S ⁻¹' B, x k ∂μ := by
      rw [← hΦ_map, setIntegral_map (hS'_meas hB) measurable_fst.aestronglyMeasurable
        hΦ_meas.aemeasurable, hpre]
      rfl
    have hrhs : ∫ z in S' ⁻¹' B, g (S' z) ∂((ν k).prod ρ) = ∫ x in S ⁻¹' B, g (S x) ∂μ := by
      rw [← hΦ_map, setIntegral_map (f := fun z ↦ g (S' z)) (hS'_meas hB)
        (hg_meas.comp hS'_meas).aestronglyMeasurable hΦ_meas.aemeasurable, hpre]
      refine setIntegral_congr_fun (hS_meas hB) fun x _ ↦ ?_
      exact congrArg g (congrFun hS_comp x)
    rw [← hlhs, ← hrhs]
    exact hreg B hB

/-- Efron's monotonicity theorem (`Remark decomp2`, `eq:decomp2`,
`revised_version_black.tex:755-763`):
if `X_0, ..., X_{n-1}` are independent, `[0, 1]`-supported random variables with log-concave
densities `p_0, ..., p_{n-1}` and `S = ∑ j, h_j X_j`, then for each `k` there exists a measurable
monotone function `g_k : ℝ → [0, 1]` such that `E[X_k | S] = g_k(S)` almost surely. -/
theorem efron_condExp_monotone {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {p : Fin n → ℝ → ℝ} (hp_meas : ∀ k, Measurable (p k)) (hp_nn : ∀ k x, 0 ≤ p k x)
    (hp_supp : ∀ k, ∀ x ∉ Set.Icc (0 : ℝ) 1, p k x = 0) (hp_int : ∀ k, ∫ x, p k x = 1)
    (hp_lc : ∀ k, TauCeti.LogConcave fun x ↦ ENNReal.ofReal (p k x)) (k : Fin n) :
    let μ : Measure (Fin n → ℝ) :=
      Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
    let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, h j * x j
    ∃ g : ℝ → ℝ, Measurable g ∧ Monotone g ∧ (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) ∧
      μ[fun x ↦ x k | MeasurableSpace.comap S inferInstance] =ᵐ[μ] fun x ↦ g (S x) := by
  intro μ S
  obtain ⟨g, hg_meas, hg_mono, hg_range, hreg⟩ :=
    efron_setIntegral_eq hh hp_meas hp_nn hp_supp hp_int hp_lc k
  exact ⟨g, hg_meas, hg_mono, hg_range,
    efron_condExp_of_setIntegral h hp_nn hp_supp hp_int k hg_meas hg_range hreg⟩

/-- Remark `decomp2` (`eq:decomp2`, `revised_version_black.tex:755-763`): for independent `[0, 1]`-
supported log-concave inputs `X_0, ..., X_{n-1}` with means `α_k` and sum `S = ∑ k, h_k X_k`, the
monotone conditional-expectation regression functions `W_k = g_k(S) = E[X_k | S]` satisfy
`g_k(s) ∈ [0, 1]`, `E[g_k(S)] = α_k`, `∑ k, h_k g_k(S) = S` a.s., form a comonotonic equal-cost
random vector `(W_0, ..., W_{n-1})`, and realize a comonotonic `(h, α)`-decomposition of `S`. -/
theorem remark_decomp2 {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    {p : Fin n → ℝ → ℝ} (hp_meas : ∀ k, Measurable (p k)) (hp_nn : ∀ k x, 0 ≤ p k x)
    (hp_supp : ∀ k, ∀ x ∉ Set.Icc (0 : ℝ) 1, p k x = 0) (hp_int : ∀ k, ∫ x, p k x = 1)
    (hp_mean : ∀ k, ∫ x, x * p k x = α k)
    (hp_lc : ∀ k, TauCeti.LogConcave fun x ↦ ENNReal.ofReal (p k x)) :
    let μ : Measure (Fin n → ℝ) :=
      Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
    let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, h j * x j
    ∃ g : Fin n → ℝ → ℝ,
      (∀ k, Measurable (g k) ∧ Monotone (g k) ∧ ∀ s, g k s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, μ[fun x ↦ x k | MeasurableSpace.comap S inferInstance] =ᵐ[μ] fun x ↦ g k (S x)) ∧
      (∀ k, ∫ x, g k (S x) ∂μ = α k) ∧
      (∀ᵐ x ∂μ, ∑ k, h k * g k (S x) = S x) ∧
      let W : (Fin n → ℝ) → Fin n → ℝ := fun x k ↦ g k (S x)
      IsEqualCostLaw α (μ.map W) ∧ IsComonotonicLaw (μ.map W) ∧
        (μ.map W).map (fun w ↦ ∑ k, h k * w k) = μ.map S ∧
        IsDecomposable h α (μ.map S) ∧ IsComonotoneDecomposable h α (μ.map S) := by
  intro μ S
  let ν : Fin n → Measure ℝ := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_pi_withDensity hp_nn hp_int
  have hS_meas : Measurable S := measurable_dot_gain h
  have hce : ∀ k : Fin n, ∃ g_k : ℝ → ℝ, Measurable g_k ∧ Monotone g_k ∧
      (∀ s, g_k s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ B : Set ℝ, MeasurableSet B → ∫ x in S ⁻¹' B, x k ∂μ = ∫ x in S ⁻¹' B, g_k (S x) ∂μ) ∧
      μ[fun x ↦ x k | MeasurableSpace.comap S inferInstance] =ᵐ[μ] fun x ↦ g_k (S x) := by
    intro k
    obtain ⟨g_k, hg_meas, hg_mono, hg_range, hreg⟩ :=
      efron_setIntegral_eq hh hp_meas hp_nn hp_supp hp_int hp_lc k
    exact ⟨g_k, hg_meas, hg_mono, hg_range, hreg,
      efron_condExp_of_setIntegral h hp_nn hp_supp hp_int k hg_meas hg_range hreg⟩
  choose g hg_meas hg_mono hg_range hreg hce_eq using hce
  have hae_coord : ∀ k, ∀ᵐ x ∂μ, x k ∈ Set.Icc (0 : ℝ) 1 :=
    ae_eval_mem_Icc_pi_withDensity hp_nn hp_supp hp_int
  have hxk_int : ∀ k, Integrable (fun x : Fin n → ℝ ↦ x k) μ := fun k ↦
    Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 <|
      (hae_coord k).mono fun x hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hgS_int : ∀ k, Integrable (fun x ↦ g k (S x)) μ := fun k ↦
    Integrable.of_bound ((hg_meas k).comp hS_meas).aestronglyMeasurable 1 <|
      ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_range k _).1]; exact (hg_range k _).2
  have hmean_x : ∀ k, ∫ x, x k ∂μ = α k := fun k ↦ by
    have hν_prob : ∀ j, IsProbabilityMeasure (ν j) :=
      fun j ↦ isProbabilityMeasure_withDensity_ofReal (hp_nn j) (hp_int j)
    have hm : μ.map (Function.eval k) = ν k := (measurePreserving_eval ν k).map_eq
    have hint := integral_map (μ := μ) (φ := fun x : Fin n → ℝ ↦ x k)
      (f := id) (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id
    change ∫ y : ℝ, y ∂(μ.map (Function.eval k)) = ∫ x, x k ∂μ at hint
    rw [hm] at hint
    rw [← hint]
    change ∫ y : ℝ, y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p k x)) = α k
    rw [show (fun x ↦ ENNReal.ofReal (p k x)) = ENNReal.ofReal ∘ p k from rfl,
      integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp (hp_meas k)) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    calc ∫ y : ℝ, (ENNReal.ofReal (p k y)).toReal • y
        = ∫ y : ℝ, y * p k y := integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn k y), mul_comm])
      _ = α k := hp_mean k
  have hmean_g : ∀ k, ∫ x, g k (S x) ∂μ = α k := fun k ↦ by
    have h := hreg k Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at h
    exact h.symm.trans (hmean_x k)
  have hsum_ae : ∀ᵐ x ∂μ, ∑ k, h k * g k (S x) = S x := by
    have hm_le : MeasurableSpace.comap S inferInstance ≤
        (inferInstance : MeasurableSpace (Fin n → ℝ)) := hS_meas.comap_le
    have : SigmaFinite (μ.trim hm_le) := inferInstance
    have hlhs_int : Integrable (fun x ↦ ∑ k, h k * g k (S x)) μ :=
      integrable_finsetSum _ fun k _ ↦ (hgS_int k).const_mul (h k)
    have hrhs_int : Integrable S μ :=
      integrable_finsetSum _ fun k _ ↦ (hxk_int k).const_mul (h k)
    have hlhs_m : AEStronglyMeasurable[MeasurableSpace.comap S inferInstance]
        (fun x ↦ ∑ k, h k * g k (S x)) μ :=
      (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        ((hg_meas k).comp (Measurable.of_comap_le le_rfl))).aestronglyMeasurable
    have hrhs_m : AEStronglyMeasurable[MeasurableSpace.comap S inferInstance] S μ :=
      (Measurable.of_comap_le le_rfl).aestronglyMeasurable
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm_le
      (fun _ _ _ ↦ hlhs_int.integrableOn) (fun _ _ _ ↦ hrhs_int.integrableOn) ?_ hlhs_m hrhs_m
    rintro A ⟨B, hB, rfl⟩ _
    rw [integral_finsetSum _ fun k _ ↦ (hgS_int k).integrableOn.const_mul (h k)]
    change _ = ∫ x in S ⁻¹' B, ∑ k, h k * x k ∂μ
    rw [integral_finsetSum _ fun k _ ↦ (hxk_int k).integrableOn.const_mul (h k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hreg k B hB]
  let W : (Fin n → ℝ) → Fin n → ℝ := fun x k ↦ g k (S x)
  have hW_meas : Measurable W := measurable_pi_iff.mpr fun k ↦ (hg_meas k).comp hS_meas
  have hW_prob : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hW_unit : MeasurableSet {w : Fin n → ℝ | ∀ k, w k ∈ Set.Icc (0 : ℝ) 1} := by
    rw [show {w : Fin n → ℝ | ∀ k, w k ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 from by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hW_ec : IsEqualCostLaw α (μ.map W) := isEqualCostLaw_iff.mpr ⟨hW_prob,
    (ae_map_iff hW_meas.aemeasurable hW_unit).mpr
      (ae_of_all _ fun x k ↦ hg_range k (S x)),
    fun k ↦ by
      rw [integral_map hW_meas.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      exact hmean_g k⟩
  have hW_comon : IsComonotonicLaw (μ.map W) := by
    have hcomp : μ.map W = (μ.map S).map (fun s k ↦ g k s) := by
      rw [Measure.map_map (measurable_pi_iff.mpr fun k ↦ hg_meas k) hS_meas]
      rfl
    rw [hcomp]
    exact isComonotonicLaw_map_of_monotoneOn (D := Set.univ) (by simp)
      (measurable_pi_iff.mpr fun k ↦ hg_meas k).aemeasurable
      fun k _ _ _ _ h12 ↦ hg_mono k h12
  have hdot_meas : Measurable fun w : Fin n → ℝ ↦ ∑ k, h k * w k :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hW_push : (μ.map W).map (fun w ↦ ∑ k, h k * w k) = μ.map S := by
    rw [Measure.map_map hdot_meas hW_meas]
    exact Measure.map_congr hsum_ae
  have hdec : IsDecomposable h α (μ.map S) := isDecomposable_iff.mpr ⟨μ.map W, hW_ec, hW_push⟩
  have hcd : IsComonotoneDecomposable h α (μ.map S) := by
    rw [isComonotoneDecomposable_iff]
    let marg : Fin n → Measure ℝ := fun k ↦ (μ.map W).map (fun w ↦ w k)
    refine ⟨marg, fun k ↦ ⟨?_, ?_⟩, ?_⟩
    · have hk_prob : IsProbabilityMeasure (marg k) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).mpr hW_prob
      refine isUnitSupportLaw_iff.mpr ⟨hk_prob,
        (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Icc).mpr ?_⟩
      filter_upwards [hW_ec.ae_mem_Icc] with w hw
      exact hw k
    · have hint := integral_map (μ := μ.map W) (φ := fun w : Fin n → ℝ ↦ w k)
        (f := id) (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id
      change ∫ y : ℝ, y ∂marg k = ∫ w : Fin n → ℝ, w k ∂(μ.map W) at hint
      exact hint.trans (hW_ec.integral_eq k)
    · have hq_eq := (isComonotonicLaw_iff_quantile_Ioo (μ.map W)).mp hW_comon
      conv_lhs => rw [← hW_push, hq_eq]
      rw [Measure.map_map hdot_meas
        (Measurable.of_eval fun k ↦ Measure.measurable_quantile _)]
      rfl
  exact ⟨g, fun k ↦ ⟨hg_meas k, hg_mono k, hg_range k⟩, hce_eq, hmean_g, hsum_ae,
    hW_ec, hW_comon, hW_push, hdec, hcd⟩

end Papers.arxiv_2111_11637

end

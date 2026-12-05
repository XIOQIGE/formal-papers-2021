module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iméne Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundational Integral Identities for RIS Phase-Error Analysis

This module establishes the foundational definite and improper integral identities used in
Section 3 of Trigui, Agbogla, Benjillali, Ajib, and Zhu, *Bit Error Rate Analysis for
Reconfigurable Intelligent Surfaces with Phase Errors* (`arXiv:2101.03162v1`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».craig_integral_erfc` and
  `Papers.«arxiv-2101.03162».erf_eq_one_sub_craig_integral` — Craig's finite-interval integral
  formulas for `erfc` and `erf` on $[0, \infty)$ (Eq. (13)).
* `Papers.«arxiv-2101.03162».integral_Ioi_exp_neg_sq_sub_div_sq` — the bilateral
  Gaussian-reciprocal integral $\int_0^\infty \exp(-x^2 - c^2 / x^2)\,\mathrm{d}x
  = \frac{\sqrt{\pi}}{2}\mathrm{e}^{-2c}$ for $c \ge 0$.

## Source correspondence

Formalizes Eq. (13) and the convolution Gaussian integral used in the proof of Proposition 1 in
`RIS_TWCL.tex` (`arXiv:2101.03162v1`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_2101_03162

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by linarith [Real.add_one_le_exp u]) (Real.exp_pos u).le

private lemma ae_mem_Ioo_of_mem_uIoc {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ ψ ∂volume, ψ ∈ Ι 0 b → ψ ∈ Set.Ioo 0 b := by
  rw [uIoc_of_le hb]
  have hdiff : (Set.Ioc (0 : ℝ) b \ Set.Ioo (0 : ℝ) b) ⊆ {b} := fun ψ hψ ↦
    le_antisymm hψ.1.2 (not_lt.mp fun h ↦ hψ.2 ⟨hψ.1.1, h⟩)
  filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hdiff (measure_singleton _))]
    with ψ hψ hmem
  by_contra hnot
  exact hψ ⟨hmem, hnot⟩

private lemma intervalIntegrable_of_meas_bound {f : ℝ → ℝ} (hf : Measurable f)
    {b C : ℝ} (hb : 0 ≤ b) (h1 : ∀ ψ ∈ Set.Ioo 0 b, |f ψ| ≤ C) :
    IntervalIntegrable f volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
  simpa [Real.norm_eq_abs] using h1 ψ hψ

private lemma hasDerivAt_craig_aux {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2))
      (∫ ψ in (0 : ℝ)..(Real.pi / 2),
        -(2 * x / (Real.sin ψ) ^ 2) * Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)) x := by
  let F : ℝ → ℝ → ℝ := fun y ψ ↦ Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2)
  let F' : ℝ → ℝ → ℝ :=
    fun y ψ ↦ -(2 * y / (Real.sin ψ) ^ 2) * Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2)
  have hF_int : IntervalIntegrable (F x) volume 0 (Real.pi / 2) :=
    intervalIntegrable_of_meas_bound (C := 1) (by fun_prop) Real.pi_div_two_pos.le fun ψ _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (sq_nonneg _)
  have hae := ae_mem_Ioo_of_mem_uIoc Real.pi_div_two_pos.le
  have h_bound : ∀ᵐ ψ ∂volume, ψ ∈ Ι 0 (Real.pi / 2) →
      ∀ y ∈ Set.Ioo (x / 2) (x + 1), ‖F' y ψ‖ ≤ 2 * (x + 1) / (x / 2) ^ 2 := by
    filter_upwards [hae] with ψ hψ hmem y hy
    have hsin2 : 0 < (Real.sin ψ) ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (hψ hmem).1
        (by linarith [(hψ hmem).2, Real.pi_pos]))
    have hy0 : 0 < y := by linarith [hy.1]
    have hy1 : y ≤ x + 1 := hy.2.le
    have hx2 : 0 < (x / 2) ^ 2 := by positivity
    have hexp_le : Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2) ≤
        Real.exp (-(x / 2) ^ 2 / (Real.sin ψ) ^ 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by nlinarith [hy.1])) hsin2.le)
    have h_u : (x / 2) ^ 2 / (Real.sin ψ) ^ 2 *
        Real.exp (-(x / 2) ^ 2 / (Real.sin ψ) ^ 2) ≤ 1 := by
      rw [neg_div]
      exact mul_exp_neg_le_one ((x / 2) ^ 2 / (Real.sin ψ) ^ 2)
    have hinv : ((Real.sin ψ) ^ 2)⁻¹ * Real.exp (-(x / 2) ^ 2 / (Real.sin ψ) ^ 2) ≤
        ((x / 2) ^ 2)⁻¹ := by
      rw [show ((Real.sin ψ) ^ 2)⁻¹ = ((x / 2) ^ 2)⁻¹ * ((x / 2) ^ 2 / (Real.sin ψ) ^ 2) by
        field_simp, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h_u (inv_nonneg.mpr hx2.le)).trans_eq (mul_one _)
    have hpos : 0 ≤ (2 * y / (Real.sin ψ) ^ 2) * Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2) := by
      positivity
    rw [Real.norm_eq_abs, show F' y ψ = -((2 * y / (Real.sin ψ) ^ 2) *
      Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2)) by ring, abs_neg, abs_of_nonneg hpos,
      show (2 * y / (Real.sin ψ) ^ 2) * Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2) =
        2 * y * (((Real.sin ψ) ^ 2)⁻¹ * Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2)) by ring]
    have hstep1 : 2 * y * (((Real.sin ψ) ^ 2)⁻¹ * Real.exp (-y ^ 2 / (Real.sin ψ) ^ 2)) ≤
        2 * (x + 1) * (((Real.sin ψ) ^ 2)⁻¹ * Real.exp (-(x / 2) ^ 2 / (Real.sin ψ) ^ 2)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        (by positivity) (by positivity)
    have hstep2 : 2 * (x + 1) *
          (((Real.sin ψ) ^ 2)⁻¹ * Real.exp (-(x / 2) ^ 2 / (Real.sin ψ) ^ 2)) ≤
        2 * (x + 1) * ((x / 2) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    exact (hstep1.trans hstep2).trans_eq (div_eq_mul_inv (2 * (x + 1)) ((x / 2) ^ 2)).symm
  have h_diff : ∀ᵐ ψ ∂volume, ψ ∈ Ι 0 (Real.pi / 2) →
      ∀ y ∈ Set.Ioo (x / 2) (x + 1), HasDerivAt (fun y ↦ F y ψ) (F' y ψ) y := by
    filter_upwards [hae] with ψ _ _ y _
    have h1 := ((hasDerivAt_pow 2 y).neg.div_const ((Real.sin ψ) ^ 2)).exp
    refine h1.congr_deriv ?_
    simp only [F']
    norm_num
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y ↦ (by fun_prop : Measurable (F y)).aestronglyMeasurable)
    hF_int (by fun_prop : Measurable (F' x)).aestronglyMeasurable h_bound
    intervalIntegrable_const h_diff).2

private lemma integral_deriv_craig_aux {x : ℝ} (hx : 0 < x) :
    (∫ ψ in (0 : ℝ)..(Real.pi / 2),
      -(2 * x / (Real.sin ψ) ^ 2) * Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)) =
      -Real.sqrt Real.pi * Real.exp (-x ^ 2) := by
  let f' : ℝ → ℝ := fun ψ ↦ -(2 * x / (Real.sin ψ) ^ 2) * Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)
  let H : ℝ → ℝ := fun ψ ↦
    if ψ = 0 then Real.sqrt Real.pi * Real.exp (-x ^ 2)
    else Real.sqrt Real.pi * Real.exp (-x ^ 2) * TauCeti.Real.erf (x * Real.cos ψ / Real.sin ψ)
  have hH_eq : ∀ {ψ : ℝ}, ψ ≠ 0 → H ψ =
      Real.sqrt Real.pi * Real.exp (-x ^ 2) * TauCeti.Real.erf (x * Real.cos ψ / Real.sin ψ) :=
    fun hψ ↦ ite_eq_right hψ
  have hcont : ContinuousOn H (Set.Icc 0 (Real.pi / 2)) := by
    intro ψ hψ
    rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
    · rw [Metric.continuousWithinAt_iff]
      have hsin_cont : Tendsto Real.sin (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [Real.sin_zero] using Real.continuous_sin.tendsto (0 : ℝ)
      have hsin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sin
          (hsin_cont.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
              exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      have hnum : Tendsto (fun t : ℝ ↦ x * Real.cos t) (𝓝[>] 0) (𝓝 x) := by
        have hcos : Tendsto Real.cos (𝓝 (0 : ℝ)) (𝓝 1) := by
          simpa [Real.cos_zero] using Real.continuous_cos.tendsto (0 : ℝ)
        simpa using (tendsto_const_nhds.mul hcos).mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun t : ℝ ↦ x * Real.cos t / Real.sin t) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv, Function.comp_def] using
          Filter.Tendsto.pos_mul_atTop hx hnum (tendsto_inv_nhdsGT_zero.comp hsin_gt)
      have herf : Tendsto (fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp (-x ^ 2) *
          TauCeti.Real.erf (x * Real.cos t / Real.sin t)) (𝓝[>] 0)
          (𝓝 (Real.sqrt Real.pi * Real.exp (-x ^ 2) * 1)) :=
        tendsto_const_nhds.mul (TauCeti.Real.tendsto_erf_atTop.comp hdiv)
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.1 herf ε hε
      refine ⟨δ, hδ, fun t ht htdist ↦ ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hε
      · have hH0 : H 0 = Real.sqrt Real.pi * Real.exp (-x ^ 2) * 1 := by simp [H]
        rw [hH0, hH_eq (ne_of_gt ht0)]
        exact hball ht0 (by simpa using htdist)
    · have hsin : Real.sin ψ ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [hψ.2, Real.pi_pos])).ne'
      have hcont_g : ContinuousAt (fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp (-x ^ 2) *
          TauCeti.Real.erf (x * Real.cos t / Real.sin t)) ψ :=
        ContinuousAt.mul continuousAt_const (TauCeti.Real.continuous_erf.continuousAt.comp
          ((continuous_const.mul Real.continuous_cos).continuousAt.div
            Real.continuous_sin.continuousAt hsin))
      have heq : (fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp (-x ^ 2) *
          TauCeti.Real.erf (x * Real.cos t / Real.sin t)) =ᶠ[𝓝 ψ] H := by
        filter_upwards [Ioi_mem_nhds hψ0] with t ht
        exact (hH_eq (ne_of_gt ht)).symm
      exact (hcont_g.congr heq).continuousWithinAt
  have hderiv : ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt H (f' ψ) ψ := by
    intro ψ hψ
    have hsin : Real.sin ψ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])).ne'
    have hquot0 := ((hasDerivAt_cos ψ).const_mul x).div (hasDerivAt_sin ψ) hsin
    have hquot : HasDerivAt (fun t : ℝ ↦ x * Real.cos t / Real.sin t)
        (-x / (Real.sin ψ) ^ 2) ψ := by
      refine hquot0.congr_deriv ?_
      have hsc : (Real.sin ψ) ^ 2 + (Real.cos ψ) ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
      field_simp
      linarith
    have hmul0 :=
      ((TauCeti.Real.hasDerivAt_erf (x * Real.cos ψ / Real.sin ψ)).comp ψ hquot).const_mul
        (Real.sqrt Real.pi * Real.exp (-x ^ 2))
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp (-x ^ 2) *
        TauCeti.Real.erf (x * Real.cos t / Real.sin t)) (f' ψ) ψ := by
      refine hmul0.congr_deriv ?_
      have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hexp : Real.exp (-x ^ 2) * Real.exp (-(x * Real.cos ψ / Real.sin ψ) ^ 2) =
          Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        have hsc : (Real.sin ψ) ^ 2 + (Real.cos ψ) ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
        field_simp
        calc -(Real.sin ψ) ^ 2 + -(Real.cos ψ) ^ 2
            = -((Real.sin ψ) ^ 2 + (Real.cos ψ) ^ 2) := by ring
          _ = -1 := by rw [hsc]
      simp only [f']
      calc Real.sqrt Real.pi * Real.exp (-x ^ 2) *
            (2 / Real.sqrt Real.pi * Real.exp (-(x * Real.cos ψ / Real.sin ψ) ^ 2) *
              (-x / (Real.sin ψ) ^ 2))
          = (Real.sqrt Real.pi / Real.sqrt Real.pi) * -(2 * x / (Real.sin ψ) ^ 2) *
              (Real.exp (-x ^ 2) * Real.exp (-(x * Real.cos ψ / Real.sin ψ) ^ 2)) := by ring
        _ = -(2 * x / (Real.sin ψ) ^ 2) * Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2) := by
              rw [div_self hsqrt, hexp, one_mul]
    have heq : (fun t : ℝ ↦ Real.sqrt Real.pi * Real.exp (-x ^ 2) *
        TauCeti.Real.erf (x * Real.cos t / Real.sin t)) =ᶠ[𝓝 ψ] H := by
      filter_upwards [Ioi_mem_nhds hψ.1] with t ht
      exact (hH_eq (ne_of_gt ht)).symm
    exact hmul.congr_of_eventuallyEq heq.symm
  have hint : IntervalIntegrable f' volume 0 (Real.pi / 2) :=
    intervalIntegrable_of_meas_bound (C := 2 * x / x ^ 2) (by fun_prop) Real.pi_div_two_pos.le
      fun ψ hψ ↦ by
        have hsin2 : 0 < (Real.sin ψ) ^ 2 :=
          sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos]))
        have h_u : x ^ 2 / (Real.sin ψ) ^ 2 * Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2) ≤ 1 := by
          rw [neg_div]
          exact mul_exp_neg_le_one (x ^ 2 / (Real.sin ψ) ^ 2)
        have hpos : 0 ≤ (2 * x / (Real.sin ψ) ^ 2) * Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2) := by
          positivity
        rw [show f' ψ = -((2 * x / (Real.sin ψ) ^ 2) *
          Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)) by ring, abs_neg, abs_of_nonneg hpos]
        calc (2 * x / (Real.sin ψ) ^ 2) * Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)
            = (2 * x / x ^ 2) * (x ^ 2 / (Real.sin ψ) ^ 2 *
                Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)) := by field_simp
          _ ≤ (2 * x / x ^ 2) * 1 := mul_le_mul_of_nonneg_left h_u (by positivity)
          _ = 2 * x / x ^ 2 := mul_one _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_div_two_pos.le hcont hderiv hint]
  have hpi2 : H (Real.pi / 2) = 0 := by
    rw [hH_eq Real.pi_div_two_pos.ne']
    simp [Real.cos_pi_div_two]
  have h0 : H 0 = Real.sqrt Real.pi * Real.exp (-x ^ 2) := by simp [H]
  rw [hpi2, h0]
  ring

/-- **Craig's integral formula for `erfc`**: for `z ≥ 0`,
`erfc z = (2 / π) * ∫ ψ in 0..(π / 2), exp (-z ^ 2 / (sin ψ) ^ 2)`. -/
theorem craig_integral_erfc {z : ℝ} (hz : 0 ≤ z) :
    TauCeti.Real.erfc z =
      (2 / Real.pi) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-z ^ 2 / (Real.sin ψ) ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)
  have hF0 : F 0 = Real.pi / 2 := by simp [F]
  rcases eq_or_lt_of_le hz with rfl | hz0
  · change TauCeti.Real.erfc 0 = (2 / Real.pi) * F 0
    rw [TauCeti.Real.erfc_zero, hF0]
    field_simp
  · let g : ℝ → ℝ := fun x ↦ (2 / Real.pi) * F x - TauCeti.Real.erfc x
    have hg0 : g 0 = 0 := by
      simp only [g, hF0, TauCeti.Real.erfc_zero]
      field_simp
      ring
    have hF_cont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
      change Tendsto F (𝓝[Set.Ici 0] 0) (𝓝 (F 0))
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun x ↦
          (by fun_prop : Measurable fun ψ ↦
            Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)).aestronglyMeasurable
      · refine Eventually.of_forall fun x ↦ Eventually.of_forall fun ψ _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (sq_nonneg _)
      · filter_upwards [ae_mem_Ioo_of_mem_uIoc Real.pi_div_two_pos.le] with ψ _ _
        have hcont_at : ContinuousAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / (Real.sin ψ) ^ 2)) 0 :=
          (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const
            ((Real.sin ψ) ^ 2))).continuousAt
        exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have hg_deriv : ∀ x ∈ Set.Ioo 0 z, HasDerivAt g 0 x := by
      intro x hx
      have hF' : HasDerivAt F (-Real.sqrt Real.pi * Real.exp (-x ^ 2)) x := by
        simpa only [integral_deriv_craig_aux hx.1] using hasDerivAt_craig_aux hx.1
      refine ((hF'.const_mul (2 / Real.pi)).sub (TauCeti.Real.hasDerivAt_erfc x)).congr_deriv ?_
      have hsqrt : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      calc 2 / Real.pi * (-Real.sqrt Real.pi * Real.exp (-x ^ 2)) -
            -(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))
          = (-2 * Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) +
              2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := by rw [hsqrt]; ring
        _ = 0 := by field_simp; ring
    have hg_cont : ContinuousOn g (Set.Icc 0 z) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · exact ((hF_cont0.const_mul (2 / Real.pi)).sub
          TauCeti.Real.continuous_erfc.continuousWithinAt).mono Set.Icc_subset_Ici_self
      · have hF' : HasDerivAt F (-Real.sqrt Real.pi * Real.exp (-x ^ 2)) x := by
          simpa only [integral_deriv_craig_aux hx0] using hasDerivAt_craig_aux hx0
        exact ((hF'.continuousAt.const_mul (2 / Real.pi)).sub
          TauCeti.Real.continuous_erfc.continuousAt).continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hz0 hg_cont hg_deriv
    have h1 : g z - g 0 = 0 := by
      simpa using ((eq_div_iff (sub_ne_zero.mpr hz0.ne')).mp hc).symm
    linarith [hg0, show g z = (2 / Real.pi) * F z - TauCeti.Real.erfc z from rfl]

/-- **Craig's integral formula for `erf`**: for `z ≥ 0`,
`erf z = 1 - (2 / π) * ∫ ψ in 0..(π / 2), exp (-z ^ 2 / (sin ψ) ^ 2)`. -/
theorem erf_eq_one_sub_craig_integral {z : ℝ} (hz : 0 ≤ z) :
    TauCeti.Real.erf z =
      1 - (2 / Real.pi) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-z ^ 2 / (Real.sin ψ) ^ 2) := by
  linarith [TauCeti.Real.erfc_def z, craig_integral_erfc hz]

/-- **Bilateral Gaussian-reciprocal integral**: for `c ≥ 0`,
`∫ x in Ioi 0, exp (-x ^ 2 - c ^ 2 / x ^ 2) = (√π / 2) * exp (-2 * c)`. -/
theorem integral_Ioi_exp_neg_sq_sub_div_sq {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 - c ^ 2 / x ^ 2) =
      (Real.sqrt Real.pi / 2) * Real.exp (-2 * c) := by
  rcases eq_or_lt_of_le hc with rfl | hc0
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      mul_zero, Real.exp_zero, mul_one]
    simpa using integral_gaussian_Ioi 1
  · let f : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 - c ^ 2 / x ^ 2)
    have hgauss_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
    have hf_int : IntegrableOn f (Set.Ioi 0) := by
      refine Integrable.mono' hgauss_int (by fun_prop : Measurable f).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      linarith [show 0 ≤ c ^ 2 / x ^ 2 by positivity]
    let φ₁ : ℝ → ℝ := fun y ↦ c / y
    have himg₁ : φ₁ '' Set.Ioi 0 = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioi, φ₁]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ div_pos hc0 hy,
        fun hx ↦ ⟨c / x, div_pos hc0 hx, by field_simp⟩⟩
    have hinj₁ : Set.InjOn φ₁ (Set.Ioi 0) := by
      intro y₁ hy₁ y₂ hy₂ h
      have h1 : c / y₁ = c / y₂ := h
      field_simp [hc0.ne', (Set.mem_Ioi.mp hy₁).ne', (Set.mem_Ioi.mp hy₂).ne'] at h1
      exact h1.symm
    have hderiv₁ : ∀ y ∈ Set.Ioi 0, HasDerivAt φ₁ (-c / y ^ 2) y := fun y hy ↦
      ((hasDerivAt_inv (Set.mem_Ioi.mp hy).ne').const_mul c).congr_deriv (by ring)
    have hinv_eq : ∫ x in Set.Ioi 0, f x = ∫ y in Set.Ioi 0, (c / y ^ 2) * f y := by
      have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun y hy ↦ (hderiv₁ y hy).hasDerivWithinAt) hinj₁ f
      rw [himg₁] at h
      rw [h]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hpos : 0 < c / y ^ 2 := div_pos hc0 (sq_pos_of_pos hy)
      have habs : |-c / y ^ 2| = c / y ^ 2 := by rw [neg_div, abs_neg, abs_of_pos hpos]
      rw [smul_eq_mul, habs]
      congr 1
      simp only [f, φ₁]
      congr 1
      field_simp [hc0.ne', (Set.mem_Ioi.mp hy).ne']
      ring
    have hf2_int : IntegrableOn (fun y : ℝ ↦ (c / y ^ 2) * f y) (Set.Ioi 0) := by
      have hf_img : IntegrableOn f (φ₁ '' Set.Ioi 0) := by rwa [himg₁]
      have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun y hy ↦ (hderiv₁ y hy).hasDerivWithinAt) hinj₁ f).1 hf_img
      refine h.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
      have hpos : 0 < c / y ^ 2 := div_pos hc0 (sq_pos_of_pos hy)
      have habs : |-c / y ^ 2| = c / y ^ 2 := by rw [neg_div, abs_neg, abs_of_pos hpos]
      dsimp only
      rw [smul_eq_mul, habs]
      simp only [f, φ₁]
      congr 2
      field_simp [hc0.ne', (Set.mem_Ioi.mp hy).ne']
      ring
    let φ₂ : ℝ → ℝ := fun x ↦ x - c / x
    have hderiv₂ : ∀ x ∈ Set.Ioi 0, HasDerivAt φ₂ (1 + c / x ^ 2) x := fun x hx ↦
      ((hasDerivAt_id x).sub
        ((hasDerivAt_inv (Set.mem_Ioi.mp hx).ne').const_mul c)).congr_deriv (by ring)
    have hinj₂ : Set.InjOn φ₂ (Set.Ioi 0) := by
      refine (strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (continuousOn_id.sub (continuousOn_const.div continuousOn_id fun x hx ↦
          (Set.mem_Ioi.mp hx).ne')) ?_).injOn
      intro x hx
      rw [interior_Ioi] at hx
      change 0 < deriv φ₂ x
      rw [(hderiv₂ x hx).deriv]
      positivity
    have himg₂ : φ₂ '' Set.Ioi 0 = Set.univ := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true, φ₂]
      let x : ℝ := (u + Real.sqrt (u ^ 2 + 4 * c)) / 2
      have habs : |u| < Real.sqrt (u ^ 2 + 4 * c) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      have hx_pos : 0 < x :=
        div_pos (by linarith [(neg_le_abs u).trans_lt habs]) two_pos
      refine ⟨x, hx_pos, ?_⟩
      have hsq : Real.sqrt (u ^ 2 + 4 * c) ^ 2 = u ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
      have hquad : x ^ 2 - u * x - c = 0 := by
        calc x ^ 2 - u * x - c
            = ((u + Real.sqrt (u ^ 2 + 4 * c)) ^ 2 -
                2 * u * (u + Real.sqrt (u ^ 2 + 4 * c)) - 4 * c) / 4 := by ring
          _ = (Real.sqrt (u ^ 2 + 4 * c) ^ 2 - (u ^ 2 + 4 * c)) / 4 := by ring
          _ = 0 := by rw [hsq, sub_self, zero_div]
      field_simp [hx_pos.ne']
      linarith
    have hgauss_eq : Real.sqrt Real.pi =
        ∫ x in Set.Ioi 0, (1 + c / x ^ 2) * Real.exp (-(x - c / x) ^ 2) := by
      have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x hx ↦ (hderiv₂ x hx).hasDerivWithinAt) hinj₂ (fun u : ℝ ↦ Real.exp (-u ^ 2))
      rw [himg₂, setIntegral_univ, show ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi by
        simpa using integral_gaussian 1] at h
      rw [h]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [smul_eq_mul, abs_of_pos (by positivity)]
    have hsum : 2 * ∫ x in Set.Ioi 0, f x = Real.exp (-2 * c) * Real.sqrt Real.pi := by
      calc 2 * ∫ x in Set.Ioi 0, f x
          = (∫ x in Set.Ioi 0, f x) + (∫ y in Set.Ioi 0, (c / y ^ 2) * f y) := by
            rw [two_mul, hinv_eq]
        _ = ∫ x in Set.Ioi 0, (f x + (c / x ^ 2) * f x) := (integral_add hf_int hf2_int).symm
        _ = ∫ x in Set.Ioi 0, Real.exp (-2 * c) *
              ((1 + c / x ^ 2) * Real.exp (-(x - c / x) ^ 2)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
            have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
            have hexp : f x = Real.exp (-2 * c) * Real.exp (-(x - c / x) ^ 2) := by
              simp only [f, ← Real.exp_add]
              congr 1
              field_simp
              ring
            rw [hexp]
            ring
        _ = Real.exp (-2 * c) * Real.sqrt Real.pi := by rw [integral_const_mul, ← hgauss_eq]
    linarith

end Papers.arxiv_2101_03162

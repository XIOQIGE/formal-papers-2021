module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.ConjugationDefs

import Papers.arxiv_2103_10053.CauchyKernel
import Papers.arxiv_2103_10053.SobolevHolder
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plemelj Jump of $T(\lambda, \lambda_0)$ on $I_-^\circ$ (`Proposition 4.1(3)`)

This module formalizes the boundary-value Plemelj jump
$T_+(\lambda) = T_-(\lambda)(1 - |r(\lambda)|^2)$ on $(-\lambda_0, \lambda_0)$ from
`Proposition 4.1(3)` (`HDE.tex:567–573`) in Lin Deng and Zhenyun Qin, *"Soliton resolution for the
Harry Dym equation with weighted Sobolev initial data"* (`arXiv:2103.10053v1`).
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Filter MeasureTheory Set

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (by rwa [abs_of_nonneg (norm_nonneg z)]))

private lemma ofReal_sub_ne_zero (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) : (s : ℂ) - z ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at him
  exact hz (neg_eq_zero.mp him)

private lemma continuousOn_etaFunc {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    ContinuousOn (etaFunc r lam0) (Icc (-lam0) lam0) := by
  have hden_pos : 0 < 1 - ‖r lam0‖ ^ 2 :=
    one_sub_norm_sq_pos (hr_lt1 lam0 ⟨(neg_lt_self hlam0).le, le_rfl⟩)
  have hnum_cont : ContinuousOn
      (fun s : ℝ ↦ (1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) (Icc (-lam0) lam0) :=
    (continuousOn_const.sub ((continuous_norm.comp_continuousOn hr_cont).pow 2)).div_const _
  have hlog : ContinuousOn
      (fun s : ℝ ↦ Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2))) (Icc (-lam0) lam0) :=
    Real.continuousOn_log.comp hnum_cont fun s hs ↦
      (div_pos (one_sub_norm_sq_pos (hr_lt1 s hs)) hden_pos).ne'
  have heq : etaFunc r lam0 = fun s : ℝ ↦
      -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) := by
    ext s; rw [etaFunc_apply]
  rw [heq]
  exact continuousOn_const.mul hlog

private lemma abs_log_sub_log_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ m⁻¹ * |a - b| := by
  have h_le : ∀ {x y : ℝ}, m ≤ x → x ≤ y → |Real.log y - Real.log x| ≤ m⁻¹ * (y - x) := by
    intro x y hx hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hm hx
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hlog_nn : 0 ≤ Real.log y - Real.log x := by
      rw [← Real.log_div hy_pos.ne' hx_pos.ne']
      exact Real.log_nonneg ((one_le_div hx_pos).mpr hxy)
    rw [abs_of_nonneg hlog_nn, ← Real.log_div hy_pos.ne' hx_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    have h2 : y / x - 1 = (y - x) / x := by rw [sub_div, div_self hx_pos.ne']
    have h3 : (y - x) / x ≤ (y - x) / m :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hm hx
    calc Real.log (y / x) ≤ y / x - 1 := h1
      _ = (y - x) / x := h2
      _ ≤ (y - x) / m := h3
      _ = m⁻¹ * (y - x) := by ring
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.log a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h_le ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h_le hb hba

private lemma etaFunc_halfHolder_of_memWeightedH11 {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_h11 : MemWeightedH11 r) (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1) :
    ∃ C_η : ℝ, 0 < C_η ∧
      ∀ x ∈ Icc (-lam0) lam0, ∀ y ∈ Icc (-lam0) lam0,
        |etaFunc r lam0 x - etaFunc r lam0 y| ≤ C_η * Real.sqrt |x - y| := by
  obtain ⟨C₀, _, hC₀⟩ := reflection_halfHolder_of_memWeightedH11 hlam0.le hr_h11 hr_cont
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hr_holder : ∀ x ∈ Icc (-lam0) lam0, ∀ y ∈ Icc (-lam0) lam0,
      ‖r x - r y‖ ≤ C * Real.sqrt |x - y| := fun x hx y hy ↦
    le_trans (hC₀ x hx y hy) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨lam0, ⟨(neg_lt_self hlam0).le, le_rfl⟩⟩
    (continuousOn_const.sub ((continuous_norm.comp_continuousOn hr_cont).pow 2))
  let m : ℝ := 1 - ‖r s₀‖ ^ 2
  have hm_pos : 0 < m := one_sub_norm_sq_pos (hr_lt1 s₀ hs₀)
  have hden_pos : 0 < 1 - ‖r lam0‖ ^ 2 :=
    one_sub_norm_sq_pos (hr_lt1 lam0 ⟨(neg_lt_self hlam0).le, le_rfl⟩)
  have h2pi_pos : 0 < 1 / (2 * Real.pi) := one_div_pos.mpr (mul_pos two_pos Real.pi_pos)
  refine ⟨(1 / (2 * Real.pi)) * m⁻¹ * (2 * C),
    mul_pos (mul_pos h2pi_pos (inv_pos.mpr hm_pos)) (mul_pos two_pos hC_pos), fun x hx y hy ↦ ?_⟩
  rw [etaFunc_apply, etaFunc_apply]
  have hx_pos : 0 < 1 - ‖r x‖ ^ 2 := one_sub_norm_sq_pos (hr_lt1 x hx)
  have hy_pos : 0 < 1 - ‖r y‖ ^ 2 := one_sub_norm_sq_pos (hr_lt1 y hy)
  have hlog_eq : Real.log ((1 - ‖r x‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) -
      Real.log ((1 - ‖r y‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) =
      Real.log (1 - ‖r x‖ ^ 2) - Real.log (1 - ‖r y‖ ^ 2) := by
    rw [Real.log_div hx_pos.ne' hden_pos.ne', Real.log_div hy_pos.ne' hden_pos.ne']; ring
  have hdiff_eq : -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r x‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) -
      -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r y‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) =
      -(1 / (2 * Real.pi)) * (Real.log (1 - ‖r x‖ ^ 2) - Real.log (1 - ‖r y‖ ^ 2)) := by
    rw [← hlog_eq]; ring
  rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos h2pi_pos]
  have hlog_b := abs_log_sub_log_le hm_pos (hs₀_min hx) (hs₀_min hy)
  have hsq_b : |(1 - ‖r x‖ ^ 2) - (1 - ‖r y‖ ^ 2)| ≤ 2 * C * Real.sqrt |x - y| := by
    rw [show (1 - ‖r x‖ ^ 2) - (1 - ‖r y‖ ^ 2) = (‖r y‖ - ‖r x‖) * (‖r y‖ + ‖r x‖) by ring,
      abs_mul]
    have hsum : |‖r y‖ + ‖r x‖| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc ‖r y‖ + ‖r x‖ ≤ 1 + 1 := add_le_add (hr_lt1 y hy).le (hr_lt1 x hx).le
        _ = 2 := one_add_one_eq_two
    have hsub : |‖r y‖ - ‖r x‖| ≤ C * Real.sqrt |x - y| :=
      le_trans (abs_norm_sub_norm_le _ _) (by rw [norm_sub_rev]; exact hr_holder x hx y hy)
    calc |‖r y‖ - ‖r x‖| * |‖r y‖ + ‖r x‖| ≤ (C * Real.sqrt |x - y|) * 2 :=
          mul_le_mul hsub hsum (abs_nonneg _) (mul_nonneg hC_pos.le (Real.sqrt_nonneg _))
      _ = 2 * C * Real.sqrt |x - y| := by ring
  calc (1 / (2 * Real.pi)) * |Real.log (1 - ‖r x‖ ^ 2) - Real.log (1 - ‖r y‖ ^ 2)|
      ≤ (1 / (2 * Real.pi)) * (m⁻¹ * |(1 - ‖r x‖ ^ 2) - (1 - ‖r y‖ ^ 2)|) :=
        mul_le_mul_of_nonneg_left hlog_b h2pi_pos.le
    _ ≤ (1 / (2 * Real.pi)) * (m⁻¹ * (2 * C * Real.sqrt |x - y|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_b (inv_nonneg.mpr hm_pos.le))
          h2pi_pos.le
    _ = (1 / (2 * Real.pi)) * m⁻¹ * (2 * C) * Real.sqrt |x - y| := by ring

private lemma sqrt_div_self {x : ℝ} (hx : 0 < x) : Real.sqrt x / x = (Real.sqrt x)⁻¹ := by
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hpos : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  calc Real.sqrt x / x = Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [hsq]
    _ = (Real.sqrt x)⁻¹ := by field_simp [hpos]

private lemma intervalIntegrable_inv_sqrt_abs_sub (c a b : ℝ) (hca : a ≤ c) (hcb : c ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt |s - c|)⁻¹) volume a b ∧
      (∫ s in a..b, (Real.sqrt |s - c|)⁻¹) = 2 * Real.sqrt (c - a) + 2 * Real.sqrt (b - c) := by
  have h1_base := abs_rpow_neg_half_intervalIntegrable (sub_nonneg.mpr hca)
  have h2_base := abs_rpow_neg_half_intervalIntegrable (sub_nonneg.mpr hcb)
  have h1_comp : IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (c - s))⁻¹) volume a c := by
    have h := (h1_base.1.comp_sub_left c).symm
    rwa [sub_zero, sub_sub_cancel] at h
  have h2_comp : IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (s - c))⁻¹) volume c b := by
    have h := h2_base.1.comp_sub_right c
    rwa [zero_add, sub_add_cancel] at h
  have h1_ae : (fun s : ℝ ↦ (Real.sqrt (c - s))⁻¹) =ᵐ[volume.restrict (uIoc a c)]
      fun s : ℝ ↦ (Real.sqrt |s - c|)⁻¹ := by
    rw [uIoc_of_le hca]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
  have h2_ae : (fun s : ℝ ↦ (Real.sqrt (s - c))⁻¹) =ᵐ[volume.restrict (uIoc c b)]
      fun s : ℝ ↦ (Real.sqrt |s - c|)⁻¹ := by
    rw [uIoc_of_le hcb]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
  have h1_int : IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt |s - c|)⁻¹) volume a c :=
    h1_comp.congr_ae h1_ae
  have h2_int : IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt |s - c|)⁻¹) volume c b :=
    h2_comp.congr_ae h2_ae
  refine ⟨h1_int.trans h2_int, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int]
  have hi1 : ∫ s in a..c, (Real.sqrt |s - c|)⁻¹ = 2 * Real.sqrt (c - a) := by
    have hcongr : ∫ s in a..c, (Real.sqrt |s - c|)⁻¹ = ∫ s in a..c, (Real.sqrt (c - s))⁻¹ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hca] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (Real.sqrt u)⁻¹) c, sub_self]
    exact h1_base.2
  have hi2 : ∫ s in c..b, (Real.sqrt |s - c|)⁻¹ = 2 * Real.sqrt (b - c) := by
    have hcongr : ∫ s in c..b, (Real.sqrt |s - c|)⁻¹ = ∫ s in c..b, (Real.sqrt (s - c))⁻¹ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hcb] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ (Real.sqrt u)⁻¹) c,
      sub_self]
    exact h2_base.2
  rw [hi1, hi2]

private lemma tendsto_cauchyDiff_of_halfHolder {r : ℝ → ℂ} {lam0 lam : ℝ} (hlam0 : 0 < lam0)
    (hlam : lam ∈ Ioo (-lam0) lam0)
    (heta_cont : ContinuousOn (etaFunc r lam0) (Icc (-lam0) lam0)) {C_η : ℝ} (hC_pos : 0 < C_η)
    (heta_holder : ∀ x ∈ Icc (-lam0) lam0, ∀ y ∈ Icc (-lam0) lam0,
      |etaFunc r lam0 x - etaFunc r lam0 y| ≤ C_η * Real.sqrt |x - y|) :
    Tendsto (fun z : ℂ ↦ ∫ s in (-lam0)..lam0,
        ((etaFunc r lam0 s - etaFunc r lam0 z.re : ℝ) : ℂ) / ((s : ℂ) - z))
      (nhdsWithin (lam : ℂ) {z : ℂ | z.im ≠ 0})
      (nhds (∫ s in (-lam0)..lam0,
        ((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ) / ((s : ℂ) - (lam : ℂ)))) := by
  let F : ℂ → ℝ → ℂ := fun z s ↦
    ((etaFunc r lam0 s - etaFunc r lam0 z.re : ℝ) : ℂ) / ((s : ℂ) - z)
  let g : ℝ → ℂ := fun s ↦
    ((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ) / ((s : ℂ) - (lam : ℂ))
  have hlam_Icc : lam ∈ Icc (-lam0) lam0 := mem_Icc_of_Ioo hlam
  have hg_meas : AEStronglyMeasurable g (volume.restrict (uIoc (-lam0) lam0)) := by
    rw [uIoc_of_le (neg_lt_self hlam0).le]
    have hnum_meas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ))
        (volume.restrict (Ioc (-lam0) lam0)) :=
      (Complex.continuous_ofReal.comp_continuousOn'
        ((heta_cont.mono Ioc_subset_Icc_self).sub continuousOn_const)).aestronglyMeasurable
        measurableSet_Ioc
    have hden_meas : AEStronglyMeasurable (fun s : ℝ ↦ ((s : ℂ) - (lam : ℂ))⁻¹)
        (volume.restrict (Ioc (-lam0) lam0)) :=
      (Complex.continuous_ofReal.sub continuous_const).measurable.inv.aestronglyMeasurable
    have heq : g = fun s : ℝ ↦ ((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ) *
        ((s : ℂ) - (lam : ℂ))⁻¹ := by
      ext s; exact div_eq_mul_inv _ _
    rw [heq]
    exact hnum_meas.mul hden_meas
  have hdom_g := intervalIntegrable_inv_sqrt_abs_sub lam (-lam0) lam0 hlam.1.le hlam.2.le
  have hg_bound : (fun s : ℝ ↦ ‖g s‖) ≤ᵐ[volume.restrict (uIoc (-lam0) lam0)]
      fun s : ℝ ↦ C_η * (Real.sqrt |s - lam|)⁻¹ := by
    rw [uIoc_of_le (neg_lt_self hlam0).le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne s lam with rfl | hsl
    · simp
    · have hsl_pos : 0 < |s - lam| := abs_pos.mpr (sub_ne_zero.mpr hsl)
      calc |etaFunc r lam0 s - etaFunc r lam0 lam| / |s - lam|
          ≤ (C_η * Real.sqrt |s - lam|) / |s - lam| :=
            div_le_div_of_nonneg_right
              (heta_holder s (Ioc_subset_Icc_self hs) lam hlam_Icc) hsl_pos.le
        _ = C_η * (Real.sqrt |s - lam|)⁻¹ := by
            rw [mul_div_assoc, sqrt_div_self hsl_pos]
  have hg_int : IntervalIntegrable g volume (-lam0) lam0 :=
    (hdom_g.1.const_mul C_η).mono_fun' hg_meas hg_bound
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let m₁ : ℝ := min (lam + lam0) (lam0 - lam)
  have hm₁_pos : 0 < m₁ := lt_min (by linarith [hlam.1]) (by linarith [hlam.2])
  let δ : ℝ := min (m₁ / 4) ((ε / (50 * C_η)) ^ 2 / 3)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_m : δ ≤ m₁ / 4 := min_le_left _ _
  have hδ_left : -lam0 < lam - 2 * δ := by
    have : 2 * δ ≤ m₁ / 2 := by linarith
    have : m₁ ≤ lam + lam0 := min_le_left _ _
    linarith
  have hδ_right : lam + 2 * δ < lam0 := by
    have : 2 * δ ≤ m₁ / 2 := by linarith
    have : m₁ ≤ lam0 - lam := min_le_right _ _
    linarith
  have hsqrt_δ : 8 * C_η * Real.sqrt (3 * δ) < ε / 3 := by
    have h3δ : 3 * δ ≤ (ε / (50 * C_η)) ^ 2 := by
      have : δ ≤ (ε / (50 * C_η)) ^ 2 / 3 := min_le_right _ _
      linarith
    have hsq : Real.sqrt (3 * δ) ≤ ε / (50 * C_η) :=
      (Real.sqrt_le_sqrt h3δ).trans_eq (Real.sqrt_sq (by positivity))
    calc 8 * C_η * Real.sqrt (3 * δ)
        ≤ 8 * C_η * (ε / (50 * C_η)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (8 / 50) * ε := by field_simp [hC_pos.ne']
      _ < ε / 3 := by linarith
  let A₁ : ℝ := (ε * δ / (14 * C_η * lam0)) ^ 2
  let A₂ : ℝ := ε * δ ^ 2 / (7 * C_η * lam0 * Real.sqrt (2 * lam0))
  let d : ℝ := min δ (min A₁ A₂)
  have hd_pos : 0 < d := by positivity
  refine ⟨d, hd_pos, fun z hzim hzd ↦ ?_⟩
  have hzim' : z.im ≠ 0 := hzim
  have hd_le_δ : d ≤ δ := min_le_left _ _
  have hz_dist_lt_δ : dist z (lam : ℂ) < δ := lt_of_lt_of_le hzd hd_le_δ
  have hz_re_sub : |z.re - lam| < δ := by
    calc |z.re - lam| = |(z - (lam : ℂ)).re| := by simp
      _ ≤ ‖z - (lam : ℂ)‖ := Complex.abs_re_le_norm _
      _ = dist z (lam : ℂ) := (dist_eq_norm _ _).symm
      _ < δ := hz_dist_lt_δ
  have hz_re_Icc_mid : z.re ∈ Icc (lam - 2 * δ) (lam + 2 * δ) := by
    rw [abs_sub_lt_iff] at hz_re_sub
    constructor <;> linarith
  have hz_re_Icc : z.re ∈ Icc (-lam0) lam0 :=
    ⟨le_trans hδ_left.le hz_re_Icc_mid.1, le_trans hz_re_Icc_mid.2 hδ_right.le⟩
  have hF_cont : ContinuousOn (F z) (Icc (-lam0) lam0) :=
    (Complex.continuous_ofReal.comp_continuousOn' (heta_cont.sub continuousOn_const)).div
      (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
      fun s _ ↦ ofReal_sub_ne_zero s hzim'
  have hF_int_all : IntervalIntegrable (F z) volume (-lam0) lam0 :=
    hF_cont.intervalIntegrable_of_Icc (neg_lt_self hlam0).le
  have hF_int_1 : IntervalIntegrable (F z) volume (-lam0) (lam - 2 * δ) :=
    hF_int_all.mono_set (by
      rw [uIcc_of_le hδ_left.le, uIcc_of_le (neg_lt_self hlam0).le]
      exact fun s hs ↦ ⟨hs.1, le_trans hs.2 (by linarith)⟩)
  have hF_int_2 : IntervalIntegrable (F z) volume (lam - 2 * δ) (lam + 2 * δ) :=
    hF_int_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (neg_lt_self hlam0).le]
      exact fun s hs ↦ ⟨le_trans hδ_left.le hs.1, le_trans hs.2 hδ_right.le⟩)
  have hF_int_3 : IntervalIntegrable (F z) volume (lam + 2 * δ) lam0 :=
    hF_int_all.mono_set (by
      rw [uIcc_of_le hδ_right.le, uIcc_of_le (neg_lt_self hlam0).le]
      exact fun s hs ↦ ⟨le_trans (by linarith) hs.1, hs.2⟩)
  have hg_int_1 : IntervalIntegrable g volume (-lam0) (lam - 2 * δ) :=
    hg_int.mono_set (by
      rw [uIcc_of_le hδ_left.le, uIcc_of_le (neg_lt_self hlam0).le]
      exact fun s hs ↦ ⟨hs.1, le_trans hs.2 (by linarith)⟩)
  have hg_int_2 : IntervalIntegrable g volume (lam - 2 * δ) (lam + 2 * δ) :=
    hg_int.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (neg_lt_self hlam0).le]
      exact fun s hs ↦ ⟨le_trans hδ_left.le hs.1, le_trans hs.2 hδ_right.le⟩)
  have hg_int_3 : IntervalIntegrable g volume (lam + 2 * δ) lam0 :=
    hg_int.mono_set (by
      rw [uIcc_of_le hδ_right.le, uIcc_of_le (neg_lt_self hlam0).le]
      exact fun s hs ↦ ⟨le_trans (by linarith) hs.1, hs.2⟩)
  have hsplit_F : ∫ s in (-lam0)..lam0, F z s =
      (∫ s in (-lam0)..(lam - 2 * δ), F z s) +
        (∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) +
        (∫ s in (lam + 2 * δ)..lam0, F z s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hF_int_1 hF_int_2,
      intervalIntegral.integral_add_adjacent_intervals (hF_int_1.trans hF_int_2) hF_int_3]
  have hsplit_g : ∫ s in (-lam0)..lam0, g s =
      (∫ s in (-lam0)..(lam - 2 * δ), g s) +
        (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s) +
        (∫ s in (lam + 2 * δ)..lam0, g s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hg_int_1 hg_int_2,
      intervalIntegral.integral_add_adjacent_intervals (hg_int_1.trans hg_int_2) hg_int_3]
  have hmid_F : ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s‖ ≤ 4 * C_η * Real.sqrt (3 * δ) := by
    have hdom_z := intervalIntegrable_inv_sqrt_abs_sub z.re (lam - 2 * δ) (lam + 2 * δ)
      hz_re_Icc_mid.1 hz_re_Icc_mid.2
    have hle : ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s‖ ≤
        ∫ s in (lam - 2 * δ)..(lam + 2 * δ), C_η * (Real.sqrt |s - z.re|)⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ (hdom_z.1.const_mul C_η)
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc (-lam0) lam0 :=
        ⟨le_trans hδ_left.le hs.1.le, le_trans hs.2 hδ_right.le⟩
      dsimp [F]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      by_cases hsz : s = z.re
      · subst hsz; simp
      · have hsz_pos : 0 < |s - z.re| := abs_pos.mpr (sub_ne_zero.mpr hsz)
        have hden_pos : 0 < ‖(s : ℂ) - z‖ := norm_pos_iff.mpr (ofReal_sub_ne_zero s hzim')
        have hre_le : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by
          simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((s : ℂ) - z)
        calc |etaFunc r lam0 s - etaFunc r lam0 z.re| / ‖(s : ℂ) - z‖
            ≤ (C_η * Real.sqrt |s - z.re|) / ‖(s : ℂ) - z‖ :=
              div_le_div_of_nonneg_right (heta_holder s hs_Icc z.re hz_re_Icc) hden_pos.le
          _ ≤ (C_η * Real.sqrt |s - z.re|) / |s - z.re| :=
              div_le_div_of_nonneg_left (mul_nonneg hC_pos.le (Real.sqrt_nonneg _)) hsz_pos hre_le
          _ = C_η * (Real.sqrt |s - z.re|)⁻¹ := by
              rw [mul_div_assoc, sqrt_div_self hsz_pos]
    rw [intervalIntegral.integral_const_mul, hdom_z.2] at hle
    have hs1 : Real.sqrt (z.re - (lam - 2 * δ)) ≤ Real.sqrt (3 * δ) :=
      Real.sqrt_le_sqrt (by linarith [abs_sub_lt_iff.mp hz_re_sub])
    have hs2 : Real.sqrt (lam + 2 * δ - z.re) ≤ Real.sqrt (3 * δ) :=
      Real.sqrt_le_sqrt (by linarith [abs_sub_lt_iff.mp hz_re_sub])
    calc ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s‖
        ≤ C_η * (2 * Real.sqrt (z.re - (lam - 2 * δ)) + 2 * Real.sqrt (lam + 2 * δ - z.re)) := hle
      _ ≤ C_η * (2 * Real.sqrt (3 * δ) + 2 * Real.sqrt (3 * δ)) := by
          gcongr
      _ = 4 * C_η * Real.sqrt (3 * δ) := by ring
  have hmid_g : ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s‖ ≤ 4 * C_η * Real.sqrt (3 * δ) := by
    have hdom_l := intervalIntegrable_inv_sqrt_abs_sub lam (lam - 2 * δ) (lam + 2 * δ)
      (by linarith) (by linarith)
    have hle : ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s‖ ≤
        ∫ s in (lam - 2 * δ)..(lam + 2 * δ), C_η * (Real.sqrt |s - lam|)⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ (hdom_l.1.const_mul C_η)
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc (-lam0) lam0 :=
        ⟨le_trans hδ_left.le hs.1.le, le_trans hs.2 hδ_right.le⟩
      dsimp [g]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      rcases eq_or_ne s lam with rfl | hsl
      · simp
      · have hsl_pos : 0 < |s - lam| := abs_pos.mpr (sub_ne_zero.mpr hsl)
        calc |etaFunc r lam0 s - etaFunc r lam0 lam| / |s - lam|
            ≤ (C_η * Real.sqrt |s - lam|) / |s - lam| :=
              div_le_div_of_nonneg_right (heta_holder s hs_Icc lam hlam_Icc) hsl_pos.le
          _ = C_η * (Real.sqrt |s - lam|)⁻¹ := by
              rw [mul_div_assoc, sqrt_div_self hsl_pos]
    rw [intervalIntegral.integral_const_mul, hdom_l.2] at hle
    have heq1 : lam - (lam - 2 * δ) = 2 * δ := by ring
    have heq2 : lam + 2 * δ - lam = 2 * δ := by ring
    rw [heq1, heq2] at hle
    calc ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s‖
        ≤ C_η * (2 * Real.sqrt (2 * δ) + 2 * Real.sqrt (2 * δ)) := hle
      _ ≤ C_η * (2 * Real.sqrt (3 * δ) + 2 * Real.sqrt (3 * δ)) := by
          gcongr; all_goals norm_num
      _ = 4 * C_η * Real.sqrt (3 * δ) := by ring
  have hmid_diff :
      ‖(∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) -
          (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s)‖ < ε / 3 := by
    calc ‖(∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) -
            (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s)‖
        ≤ ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s‖ +
            ‖∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s‖ := norm_sub_le _ _
      _ ≤ 4 * C_η * Real.sqrt (3 * δ) + 4 * C_η * Real.sqrt (3 * δ) := add_le_add hmid_F hmid_g
      _ = 8 * C_η * Real.sqrt (3 * δ) := by ring
      _ < ε / 3 := hsqrt_δ
  let M : ℝ := (C_η * Real.sqrt d) / δ + (C_η * Real.sqrt (2 * lam0)) * (d / (2 * δ ^ 2))
  have hM_bound : M * (2 * lam0) < ε / 3 := by
    have hd_A1 : d ≤ A₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hd_A2 : d ≤ A₂ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq_d : Real.sqrt d ≤ ε * δ / (14 * C_η * lam0) :=
      (Real.sqrt_le_sqrt hd_A1).trans_eq (Real.sqrt_sq (by positivity))
    have ht1 : ((C_η * Real.sqrt d) / δ) * (2 * lam0) ≤ ε / 7 := by
      calc ((C_η * Real.sqrt d) / δ) * (2 * lam0)
          ≤ ((C_η * (ε * δ / (14 * C_η * lam0))) / δ) * (2 * lam0) := by gcongr
        _ = ε / 7 := by field_simp [hC_pos.ne', hδ_pos.ne', hlam0.ne']; norm_num
    have hsqrt2l_pos : 0 < Real.sqrt (2 * lam0) := Real.sqrt_pos.mpr (by positivity)
    have ht2 : ((C_η * Real.sqrt (2 * lam0)) * (d / (2 * δ ^ 2))) * (2 * lam0) ≤ ε / 7 := by
      calc ((C_η * Real.sqrt (2 * lam0)) * (d / (2 * δ ^ 2))) * (2 * lam0)
          ≤ ((C_η * Real.sqrt (2 * lam0)) * (A₂ / (2 * δ ^ 2))) * (2 * lam0) := by gcongr
        _ = ε / 7 := by
            dsimp [A₂]
            field_simp [hC_pos.ne', hδ_pos.ne', hlam0.ne', hsqrt2l_pos.ne']
    calc M * (2 * lam0)
        = ((C_η * Real.sqrt d) / δ) * (2 * lam0) +
            ((C_η * Real.sqrt (2 * lam0)) * (d / (2 * δ ^ 2))) * (2 * lam0) := by dsimp [M]; ring
      _ ≤ ε / 7 + ε / 7 := add_le_add ht1 ht2
      _ < ε / 3 := by linarith
  have houter_pt : ∀ s ∈ Icc (-lam0) lam0, 2 * δ ≤ |s - lam| → ‖F z s - g s‖ ≤ M := by
    intro s hs h2δ
    have hsl_ne : (s : ℂ) - (lam : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      intro h0
      rw [h0, abs_zero] at h2δ
      linarith
    have hsz_ne : (s : ℂ) - z ≠ 0 := ofReal_sub_ne_zero s hzim'
    have hsz_ge : δ ≤ ‖(s : ℂ) - z‖ := by
      have htri : ‖(s : ℂ) - (lam : ℂ)‖ - ‖z - (lam : ℂ)‖ ≤ ‖(s : ℂ) - z‖ := by
        have heq : ((s : ℂ) - (lam : ℂ)) - (z - (lam : ℂ)) = (s : ℂ) - z := by ring
        simpa [heq] using norm_sub_norm_le ((s : ℂ) - (lam : ℂ)) (z - (lam : ℂ))
      have hsl_norm : ‖(s : ℂ) - (lam : ℂ)‖ = |s - lam| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hsl_norm, ← dist_eq_norm] at htri
      linarith
    have halg : F z s - g s =
        ((etaFunc r lam0 lam - etaFunc r lam0 z.re : ℝ) : ℂ) / ((s : ℂ) - z) +
          ((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ) *
            ((z - (lam : ℂ)) / (((s : ℂ) - z) * ((s : ℂ) - (lam : ℂ)))) := by
      dsimp [F, g]
      field_simp [hsz_ne, hsl_ne]
      push_cast
      ring
    rw [halg]
    have ht1 : ‖((etaFunc r lam0 lam - etaFunc r lam0 z.re : ℝ) : ℂ) / ((s : ℂ) - z)‖ ≤
        (C_η * Real.sqrt d) / δ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      have hre_d : |lam - z.re| ≤ d := by
        calc |lam - z.re| = |z.re - lam| := abs_sub_comm _ _
          _ = |(z - (lam : ℂ)).re| := by simp
          _ ≤ ‖z - (lam : ℂ)‖ := Complex.abs_re_le_norm _
          _ = dist z (lam : ℂ) := (dist_eq_norm _ _).symm
          _ ≤ d := hzd.le
      calc |etaFunc r lam0 lam - etaFunc r lam0 z.re| / ‖(s : ℂ) - z‖
          ≤ (C_η * Real.sqrt |lam - z.re|) / ‖(s : ℂ) - z‖ :=
            div_le_div_of_nonneg_right (heta_holder lam hlam_Icc z.re hz_re_Icc) (norm_nonneg _)
        _ ≤ (C_η * Real.sqrt d) / δ :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hre_d) hC_pos.le)
              hδ_pos hsz_ge
    have ht2 : ‖((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ) *
          ((z - (lam : ℂ)) / (((s : ℂ) - z) * ((s : ℂ) - (lam : ℂ))))‖ ≤
        (C_η * Real.sqrt (2 * lam0)) * (d / (2 * δ ^ 2)) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
      have hsl_le : |s - lam| ≤ 2 * lam0 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hlam_Icc.1, hlam_Icc.2]
      have hden_ge : 2 * δ ^ 2 ≤ ‖(s : ℂ) - z‖ * |s - lam| := by
        calc 2 * δ ^ 2 = δ * (2 * δ) := by ring
          _ ≤ ‖(s : ℂ) - z‖ * |s - lam| := mul_le_mul hsz_ge h2δ (by positivity) (norm_nonneg _)
      exact mul_le_mul
        ((heta_holder s hs lam hlam_Icc).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsl_le) hC_pos.le))
        (div_le_div₀ hd_pos.le hzd.le (by positivity) hden_ge)
        (by positivity) (by positivity)
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have hleft_diff :
      ‖(∫ s in (-lam0)..(lam - 2 * δ), F z s) -
          (∫ s in (-lam0)..(lam - 2 * δ), g s)‖ < ε / 3 := by
    rw [← intervalIntegral.integral_sub hF_int_1 hg_int_1]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -lam0) (b := lam - 2 * δ)
      (C := M) (f := fun s ↦ F z s - g s) fun s hs ↦ by
        rw [uIoc_of_le hδ_left.le] at hs
        have hs_Icc : s ∈ Icc (-lam0) lam0 := ⟨hs.1.le, le_trans hs.2 (by linarith)⟩
        have h2δ : 2 * δ ≤ |s - lam| := by
          rw [abs_of_nonpos (by linarith [hs.2])]
          linarith [hs.2]
        exact houter_pt s hs_Icc h2δ
    have hlen : |(lam - 2 * δ) - (-lam0)| ≤ 2 * lam0 := by
      rw [abs_of_nonneg (by linarith [hδ_left])]
      linarith [hδ_right]
    calc ‖∫ s in (-lam0)..(lam - 2 * δ), (F z s - g s)‖
        ≤ M * |(lam - 2 * δ) - (-lam0)| := hle
      _ ≤ M * (2 * lam0) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ < ε / 3 := hM_bound
  have hright_diff :
      ‖(∫ s in (lam + 2 * δ)..lam0, F z s) -
          (∫ s in (lam + 2 * δ)..lam0, g s)‖ < ε / 3 := by
    rw [← intervalIntegral.integral_sub hF_int_3 hg_int_3]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := lam + 2 * δ) (b := lam0)
      (C := M) (f := fun s ↦ F z s - g s) fun s hs ↦ by
        rw [uIoc_of_le hδ_right.le] at hs
        have hs_Icc : s ∈ Icc (-lam0) lam0 := ⟨le_trans (by linarith) hs.1.le, hs.2⟩
        have h2δ : 2 * δ ≤ |s - lam| := by
          rw [abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.1]
        exact houter_pt s hs_Icc h2δ
    have hlen : |lam0 - (lam + 2 * δ)| ≤ 2 * lam0 := by
      rw [abs_of_nonneg (by linarith [hδ_right])]
      linarith [hδ_left]
    calc ‖∫ s in (lam + 2 * δ)..lam0, (F z s - g s)‖
        ≤ M * |lam0 - (lam + 2 * δ)| := hle
      _ ≤ M * (2 * lam0) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ < ε / 3 := hM_bound
  rw [dist_eq_norm, hsplit_F, hsplit_g]
  have heq_sum :
      ((∫ s in (-lam0)..(lam - 2 * δ), F z s) + (∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) +
          (∫ s in (lam + 2 * δ)..lam0, F z s)) -
        ((∫ s in (-lam0)..(lam - 2 * δ), g s) + (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s) +
          (∫ s in (lam + 2 * δ)..lam0, g s)) =
      ((∫ s in (-lam0)..(lam - 2 * δ), F z s) - (∫ s in (-lam0)..(lam - 2 * δ), g s)) +
        ((∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) -
          (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s)) +
        ((∫ s in (lam + 2 * δ)..lam0, F z s) - (∫ s in (lam + 2 * δ)..lam0, g s)) := by
    ring
  rw [heq_sum]
  calc ‖((∫ s in (-lam0)..(lam - 2 * δ), F z s) - (∫ s in (-lam0)..(lam - 2 * δ), g s)) +
          ((∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) -
            (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s)) +
          ((∫ s in (lam + 2 * δ)..lam0, F z s) - (∫ s in (lam + 2 * δ)..lam0, g s))‖
      ≤ ‖((∫ s in (-lam0)..(lam - 2 * δ), F z s) - (∫ s in (-lam0)..(lam - 2 * δ), g s)) +
            ((∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) -
              (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s))‖ +
          ‖(∫ s in (lam + 2 * δ)..lam0, F z s) - (∫ s in (lam + 2 * δ)..lam0, g s)‖ :=
        norm_add_le _ _
    _ ≤ ‖(∫ s in (-lam0)..(lam - 2 * δ), F z s) - (∫ s in (-lam0)..(lam - 2 * δ), g s)‖ +
          ‖(∫ s in (lam - 2 * δ)..(lam + 2 * δ), F z s) -
            (∫ s in (lam - 2 * δ)..(lam + 2 * δ), g s)‖ +
          ‖(∫ s in (lam + 2 * δ)..lam0, F z s) - (∫ s in (lam + 2 * δ)..lam0, g s)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hleft_diff hmid_diff) hright_diff
    _ = ε := by ring

private lemma tendsto_cpow_jumps {lam0 lam : ℝ} (hlam0 : 0 < lam0)
    (hlam : lam ∈ Ioo (-lam0) lam0) (ν : ℝ) :
    let w₀ : ℝ := (lam - lam0) / (lam + lam0)
    Tendsto (fun z : ℂ ↦ ((z - (lam0 : ℂ)) / (z + (lam0 : ℂ))) ^ (I * (ν : ℂ)))
        (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im})
        (nhds (Complex.exp ((Real.log |w₀| + Real.pi * I) * (I * (ν : ℂ))))) ∧
      Tendsto (fun z : ℂ ↦ ((z - (lam0 : ℂ)) / (z + (lam0 : ℂ))) ^ (I * (ν : ℂ)))
        (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0})
        (nhds (Complex.exp ((Real.log |w₀| - Real.pi * I) * (I * (ν : ℂ))))) := by
  intro w₀
  let w : ℂ → ℂ := fun z ↦ (z - (lam0 : ℂ)) / (z + (lam0 : ℂ))
  have hden_pos : 0 < lam + lam0 := by rw [← sub_neg_eq_add]; exact sub_pos.mpr hlam.1
  have hw₀_neg : w₀ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlam.2) hden_pos
  have hden_C : (lam : ℂ) + (lam0 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hw_cont : ContinuousAt w (lam : ℂ) :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hden_C
  have hw_at : w (lam : ℂ) = (w₀ : ℂ) := by simp only [w, w₀]; push_cast; rfl
  have hden_ev : ∀ᶠ z : ℂ in nhds (lam : ℂ), z + (lam0 : ℂ) ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne hden_C
  have hw_ne_ev : ∀ᶠ z : ℂ in nhds (lam : ℂ), w z ≠ 0 :=
    hw_cont.eventually_ne (hw_at ▸ Complex.ofReal_ne_zero.mpr hw₀_neg.ne)
  have hw_im : ∀ z : ℂ, z + (lam0 : ℂ) ≠ 0 →
      (w z).im = 2 * lam0 * z.im * (Complex.normSq (z + (lam0 : ℂ)))⁻¹ := by
    intro z _
    simp only [w, div_eq_mul_inv, Complex.inv_def, Complex.mul_im, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply, sub_zero,
      add_zero]
    ring
  have hw_lim : Tendsto w (nhds (lam : ℂ)) (nhds (w₀ : ℂ)) := by
    simpa [hw_at] using hw_cont.tendsto
  refine ⟨?_, ?_⟩
  · have hw_nhds : Tendsto w (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im})
        (nhdsWithin (w₀ : ℂ) {z : ℂ | 0 ≤ z.im}) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_lim.mono_left nhdsWithin_le_nhds, by
        filter_upwards [nhdsWithin_le_nhds hden_ev, self_mem_nhdsWithin] with z hzd hzim
        have hzim' : 0 < z.im := hzim
        change 0 ≤ (w z).im
        rw [hw_im z hzd]
        exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam0.le) hzim'.le)
          (inv_nonneg.mpr (Complex.normSq_nonneg _))⟩
    have hlog := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := (w₀ : ℂ)) (by simpa using hw₀_neg) (by simp)).comp hw_nhds
    have hlog' : Tendsto (Complex.log ∘ w) (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im})
        (nhds ((Real.log |w₀| : ℂ) + Real.pi * I)) := by
      rw [Complex.norm_real, Real.norm_eq_abs] at hlog
      exact hlog
    refine ((hlog'.mul tendsto_const_nhds).cexp).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hw_ne_ev] with z hwz
    exact (Complex.cpow_def_of_ne_zero hwz _).symm
  · have hw_nhds : Tendsto w (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0})
        (nhdsWithin (w₀ : ℂ) {z : ℂ | z.im < 0}) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_lim.mono_left nhdsWithin_le_nhds, by
        filter_upwards [nhdsWithin_le_nhds hden_ev, self_mem_nhdsWithin] with z hzd hzim
        have hzim' : z.im < 0 := hzim
        change (w z).im < 0
        rw [hw_im z hzd]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos hlam0) hzim')
          (inv_pos.mpr (Complex.normSq_pos.mpr hzd))⟩
    have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := (w₀ : ℂ)) (by simpa using hw₀_neg) (by simp)).comp hw_nhds
    have hlog' : Tendsto (Complex.log ∘ w) (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0})
        (nhds ((Real.log |w₀| : ℂ) - Real.pi * I)) := by
      rw [Complex.norm_real, Real.norm_eq_abs] at hlog
      exact hlog
    refine ((hlog'.mul tendsto_const_nhds).cexp).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hw_ne_ev] with z hwz
    exact (Complex.cpow_def_of_ne_zero hwz _).symm

private lemma tendsto_cauchyKernel_jumps {lam0 lam : ℝ} (hlam : lam ∈ Ioo (-lam0) lam0) :
    let R₀ : ℝ := Real.log (lam0 - lam) - Real.log (lam + lam0)
    Tendsto (fun z : ℂ ↦ ∫ s in (-lam0)..lam0, ((s : ℂ) - z)⁻¹)
        (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im}) (nhds ((R₀ : ℂ) + (Real.pi : ℂ) * I)) ∧
      Tendsto (fun z : ℂ ↦ ∫ s in (-lam0)..lam0, ((s : ℂ) - z)⁻¹)
        (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0}) (nhds ((R₀ : ℂ) - (Real.pi : ℂ) * I)) := by
  intro R₀
  have hsub_neg : lam - lam0 < 0 := sub_neg.mpr hlam.2
  have hadd_pos : 0 < lam + lam0 := by rw [← sub_neg_eq_add]; exact sub_pos.mpr hlam.1
  have hnorm_sub : ‖((lam - lam0 : ℝ) : ℂ)‖ = lam0 - lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hsub_neg, neg_sub]
  have hadd_slit : ((lam + lam0 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hadd_pos))
  have hlog_add_val : Complex.log ((lam + lam0 : ℝ) : ℂ) = (Real.log (lam + lam0) : ℂ) :=
    (Complex.ofReal_log hadd_pos.le).symm
  have hlog_add_t : Tendsto (fun z : ℂ ↦ Complex.log (z + (lam0 : ℂ)))
      (nhds (lam : ℂ)) (nhds (Real.log (lam + lam0) : ℂ)) := by
    rw [← hlog_add_val]
    refine (continuousAt_clog hadd_slit).tendsto.comp ?_
    rw [Complex.ofReal_add]
    exact (continuousAt_id.add_const (lam0 : ℂ)).tendsto
  have hsub_t : Tendsto (fun z : ℂ ↦ z - (lam0 : ℂ)) (nhds (lam : ℂ))
      (nhds ((lam - lam0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub]
    exact continuousAt_id.tendsto.sub_const (lam0 : ℂ)
  refine ⟨?_, ?_⟩
  · have hsub_nhds : Tendsto (fun z : ℂ ↦ z - (lam0 : ℂ))
        (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im})
        (nhdsWithin ((lam - lam0 : ℝ) : ℂ) {z : ℂ | 0 ≤ z.im}) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub_t.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : 0 < z.im := hz
        change 0 ≤ (z - (lam0 : ℂ)).im
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hz'.le⟩
    have hlog_sub_t := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := ((lam - lam0 : ℝ) : ℂ)) (by simpa using hsub_neg) (by simp)).comp hsub_nhds
    rw [hnorm_sub] at hlog_sub_t
    have hlim : Tendsto (fun z : ℂ ↦ Complex.log (z - (lam0 : ℂ)) - Complex.log (z + (lam0 : ℂ)))
        (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im}) (nhds ((R₀ : ℂ) + (Real.pi : ℂ) * I)) := by
      rw [show (R₀ : ℂ) + (Real.pi : ℂ) * I =
        ((Real.log (lam0 - lam) : ℂ) + (Real.pi : ℂ) * I) - (Real.log (lam + lam0) : ℂ) by
          dsimp [R₀]; push_cast; ring]
      exact hlog_sub_t.sub (hlog_add_t.mono_left nhdsWithin_le_nhds)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (cauchyKernel_intervalIntegral hz.ne' lam0).symm
  · have hsub_nhds : Tendsto (fun z : ℂ ↦ z - (lam0 : ℂ))
        (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0})
        (nhdsWithin ((lam - lam0 : ℝ) : ℂ) {z : ℂ | z.im < 0}) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub_t.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z.im < 0 := hz
        change (z - (lam0 : ℂ)).im < 0
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hz'⟩
    have hlog_sub_t := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := ((lam - lam0 : ℝ) : ℂ)) (by simpa using hsub_neg) (by simp)).comp hsub_nhds
    rw [hnorm_sub] at hlog_sub_t
    have hlim : Tendsto (fun z : ℂ ↦ Complex.log (z - (lam0 : ℂ)) - Complex.log (z + (lam0 : ℂ)))
        (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0}) (nhds ((R₀ : ℂ) - (Real.pi : ℂ) * I)) := by
      rw [show (R₀ : ℂ) - (Real.pi : ℂ) * I =
        ((Real.log (lam0 - lam) : ℂ) - (Real.pi : ℂ) * I) - (Real.log (lam + lam0) : ℂ) by
          dsimp [R₀]; push_cast; ring]
      exact hlog_sub_t.sub (hlog_add_t.mono_left nhdsWithin_le_nhds)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (cauchyKernel_intervalIntegral hz.ne lam0).symm

private lemma tendsto_cauchyIntegral_jumps {r : ℝ → ℂ} {lam0 lam : ℝ} (hlam0 : 0 < lam0)
    (hlam : lam ∈ Ioo (-lam0) lam0)
    (heta_cont : ContinuousOn (etaFunc r lam0) (Icc (-lam0) lam0)) {C_η : ℝ} (hC_pos : 0 < C_η)
    (heta_holder : ∀ x ∈ Icc (-lam0) lam0, ∀ y ∈ Icc (-lam0) lam0,
      |etaFunc r lam0 x - etaFunc r lam0 y| ≤ C_η * Real.sqrt |x - y|) :
    let w₀ : ℝ := (lam - lam0) / (lam + lam0)
    let R₀ : ℝ := Real.log (lam0 - lam) - Real.log (lam + lam0)
    let I_rest : ℂ := ∫ s in (-lam0)..lam0,
      ((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ) / ((s : ℂ) - (lam : ℂ))
    Tendsto (deltaConjugation r lam0) (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im})
        (nhds (Complex.exp ((Real.log |w₀| + Real.pi * I) * (I * (nuParam r lam0 : ℂ))) *
          Complex.exp (I * (((etaFunc r lam0 lam : ℝ) : ℂ) *
            ((R₀ : ℂ) + (Real.pi : ℂ) * I) + I_rest)))) ∧
      Tendsto (deltaConjugation r lam0) (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0})
        (nhds (Complex.exp ((Real.log |w₀| - Real.pi * I) * (I * (nuParam r lam0 : ℂ))) *
          Complex.exp (I * (((etaFunc r lam0 lam : ℝ) : ℂ) *
            ((R₀ : ℂ) - (Real.pi : ℂ) * I) + I_rest)))) := by
  intro w₀ R₀ I_rest
  obtain ⟨hcpow_pos, hcpow_neg⟩ := tendsto_cpow_jumps hlam0 hlam (nuParam r lam0)
  obtain ⟨hkern_pos, hkern_neg⟩ := tendsto_cauchyKernel_jumps hlam
  have hdiff_t := tendsto_cauchyDiff_of_halfHolder hlam0 hlam heta_cont hC_pos heta_holder
  have hre_lim : Tendsto Complex.re (nhds (lam : ℂ)) (nhds lam) :=
    (Complex.ofReal_re lam) ▸ Complex.continuous_re.tendsto (lam : ℂ)
  have heta_t : Tendsto (fun z : ℂ ↦ ((etaFunc r lam0 z.re : ℝ) : ℂ))
      (nhds (lam : ℂ)) (nhds ((etaFunc r lam0 lam : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((heta_cont.continuousAt (Icc_mem_nhds hlam.1 hlam.2)).tendsto.comp hre_lim)
  have hJ_eq : ∀ z : ℂ, z.im ≠ 0 →
      (∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - z)) =
        ((etaFunc r lam0 z.re : ℝ) : ℂ) * (∫ s in (-lam0)..lam0, ((s : ℂ) - z)⁻¹) +
          ∫ s in (-lam0)..lam0,
            ((etaFunc r lam0 s - etaFunc r lam0 z.re : ℝ) : ℂ) / ((s : ℂ) - z) := by
    intro z hz_ne
    have hc1 : IntervalIntegrable (fun s : ℝ ↦ ((etaFunc r lam0 z.re : ℝ) : ℂ) *
        ((s : ℂ) - z)⁻¹) volume (-lam0) lam0 :=
      (Continuous.const_mul (Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const)
        fun s ↦ ofReal_sub_ne_zero s hz_ne) _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun s : ℝ ↦
        ((etaFunc r lam0 s - etaFunc r lam0 z.re : ℝ) : ℂ) / ((s : ℂ) - z))
        volume (-lam0) lam0 :=
      (ContinuousOn.intervalIntegrable_of_Icc (neg_lt_self hlam0).le <|
        (Complex.continuous_ofReal.comp_continuousOn' (heta_cont.sub continuousOn_const)).div
          (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
          fun s _ ↦ ofReal_sub_ne_zero s hz_ne)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hc1 hc2]
    congr 1; ext s; push_cast; ring
  refine ⟨?_, ?_⟩
  · have hJ := (((heta_t.mono_left nhdsWithin_le_nhds).mul hkern_pos).add
      (hdiff_t.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) ↦ hz.ne'))).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (hJ_eq z hz.ne').symm)
    exact (hcpow_pos.mul (tendsto_const_nhds.mul hJ).cexp).congr fun z ↦
      (deltaConjugation_apply r lam0 z).symm
  · have hJ := (((heta_t.mono_left nhdsWithin_le_nhds).mul hkern_neg).add
      (hdiff_t.mono_left (nhdsWithin_mono _ fun z (hz : z.im < 0) ↦ hz.ne))).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (hJ_eq z hz.ne).symm)
    exact (hcpow_neg.mul (tendsto_const_nhds.mul hJ).cexp).congr fun z ↦
      (deltaConjugation_apply r lam0 z).symm

/-- Plemelj jump on the interior of the branch cut $I_-^\circ = (-\lambda_0, \lambda_0)$
under $r \in H^{1,1}(\mathbb{R})$ and continuity on $[-\lambda_0, \lambda_0]$
(`Proposition 4.1(3)`, `HDE.tex:315, 571`). -/
theorem prop4_1_item3_jump_Iminus {poles : Finset ℂ}
    (hpoles : ∀ z ∈ poles, 0 < z.im) {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hr_h11 : MemWeightedH11 r) (hr_cont : ContinuousOn r (Icc (-lam0) lam0))
    (hr_lt1 : ∀ s ∈ Icc (-lam0) lam0, ‖r s‖ < 1)
    {lam : ℝ} (hlam : lam ∈ Ioo (-lam0) lam0) :
    ∃ TPlus TMinus : ℂ,
      Tendsto (conjugationT poles r lam0) (nhdsWithin (lam : ℂ) {z : ℂ | 0 < z.im})
          (nhds TPlus) ∧
        Tendsto (conjugationT poles r lam0) (nhdsWithin (lam : ℂ) {z : ℂ | z.im < 0})
          (nhds TMinus) ∧
        TPlus = TMinus * (((1 - ‖r lam‖ ^ 2 : ℝ) : ℂ)) := by
  classical
  obtain ⟨C_η, hC_pos, heta_holder⟩ :=
    etaFunc_halfHolder_of_memWeightedH11 hlam0 hr_h11 hr_cont hr_lt1
  have heta_cont := continuousOn_etaFunc hlam0 hr_cont hr_lt1
  let S : Finset ℂ := poles.filter (fun p ↦ ‖p‖ < lam0)
  let B₀ : ℂ := ∏ p ∈ S, blaschkeFactor p (lam : ℂ)
  have hB_t : Tendsto (fun z : ℂ ↦ ∏ p ∈ S, blaschkeFactor p z) (nhds (lam : ℂ)) (nhds B₀) := by
    refine tendsto_finsetProd S fun p hp ↦ ?_
    have hp_ne : (lam : ℂ) - p ≠ 0 := sub_ne_zero.mpr fun hEq ↦ by
      have him := congrArg Complex.im hEq
      simp only [Complex.ofReal_im] at him
      exact (hpoles p (Finset.mem_filter.mp hp).1).ne him
    simp only [blaschkeFactor_apply]
    exact ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hp_ne).tendsto
  obtain ⟨hd_pos, hd_neg⟩ :=
    tendsto_cauchyIntegral_jumps hlam0 hlam heta_cont hC_pos heta_holder
  let w₀ : ℝ := (lam - lam0) / (lam + lam0)
  let R₀ : ℝ := Real.log (lam0 - lam) - Real.log (lam + lam0)
  let I_rest : ℂ := ∫ s in (-lam0)..lam0,
    ((etaFunc r lam0 s - etaFunc r lam0 lam : ℝ) : ℂ) / ((s : ℂ) - (lam : ℂ))
  let JPlus : ℂ := ((etaFunc r lam0 lam : ℝ) : ℂ) * ((R₀ : ℂ) + (Real.pi : ℂ) * I) + I_rest
  let JMinus : ℂ := ((etaFunc r lam0 lam : ℝ) : ℂ) * ((R₀ : ℂ) - (Real.pi : ℂ) * I) + I_rest
  let cPlus : ℂ := Complex.exp ((Real.log |w₀| + Real.pi * I) * (I * (nuParam r lam0 : ℂ)))
  let cMinus : ℂ := Complex.exp ((Real.log |w₀| - Real.pi * I) * (I * (nuParam r lam0 : ℂ)))
  refine ⟨B₀ * (cPlus * Complex.exp (I * JPlus)),
    B₀ * (cMinus * Complex.exp (I * JMinus)), ?_, ?_, ?_⟩
  · exact ((hB_t.mono_left nhdsWithin_le_nhds).mul hd_pos).congr fun z ↦
      (conjugationT_apply poles r lam0 z).symm
  · exact ((hB_t.mono_left nhdsWithin_le_nhds).mul hd_neg).congr fun z ↦
      (conjugationT_apply poles r lam0 z).symm
  · have hpos_lam : 0 < 1 - ‖r lam‖ ^ 2 :=
      one_sub_norm_sq_pos (hr_lt1 lam (mem_Icc_of_Ioo hlam))
    have hpos_lam0 : 0 < 1 - ‖r lam0‖ ^ 2 :=
      one_sub_norm_sq_pos (hr_lt1 lam0 ⟨(neg_lt_self hlam0).le, le_rfl⟩)
    have hjump_exp : Complex.exp (((-(2 * Real.pi * (nuParam r lam0 +
      etaFunc r lam0 lam))) : ℝ) : ℂ) =
        ((1 - ‖r lam‖ ^ 2 : ℝ) : ℂ) := by
      have hsum : -(2 * Real.pi * (nuParam r lam0 + etaFunc r lam0 lam)) =
          Real.log (1 - ‖r lam‖ ^ 2) := by
        rw [nuParam_apply, etaFunc_apply, Real.log_div hpos_lam.ne' hpos_lam0.ne']
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        calc -(2 * Real.pi * (-(1 / (2 * Real.pi)) * Real.log (1 - ‖r lam0‖ ^ 2) +
              -(1 / (2 * Real.pi)) *
                (Real.log (1 - ‖r lam‖ ^ 2) - Real.log (1 - ‖r lam0‖ ^ 2))))
            = (2 * Real.pi * (1 / (2 * Real.pi))) * Real.log (1 - ‖r lam‖ ^ 2) := by ring
          _ = Real.log (1 - ‖r lam‖ ^ 2) := by rw [mul_one_div_cancel h2pi, one_mul]
      rw [hsum, ← Complex.ofReal_exp, Real.exp_log hpos_lam]
    rw [← hjump_exp]
    calc B₀ * (cPlus * Complex.exp (I * JPlus))
        = B₀ * Complex.exp ((Real.log |w₀| + Real.pi * I) * (I * (nuParam r lam0 : ℂ)) +
            I * JPlus) := by dsimp [cPlus]; rw [← Complex.exp_add]
      _ = B₀ * Complex.exp ((Real.log |w₀| - Real.pi * I) * (I * (nuParam r lam0 : ℂ)) +
            I * JMinus + (((-(2 * Real.pi * (nuParam r lam0 + etaFunc r lam0 lam))) : ℝ) : ℂ)) := by
          congr 2
          have hJdiff : I * JPlus - I * JMinus =
              -(2 * (Real.pi : ℂ) * ((etaFunc r lam0 lam : ℝ) : ℂ)) := by
            dsimp [JPlus, JMinus]
            calc I * (((etaFunc r lam0 lam : ℝ) : ℂ) * ((R₀ : ℂ) + (Real.pi : ℂ) * I) + I_rest) -
                  I * (((etaFunc r lam0 lam : ℝ) : ℂ) * ((R₀ : ℂ) - (Real.pi : ℂ) * I) + I_rest)
                = 2 * (Real.pi : ℂ) * ((etaFunc r lam0 lam : ℝ) : ℂ) * (I * I) := by ring
              _ = -(2 * (Real.pi : ℂ) * ((etaFunc r lam0 lam : ℝ) : ℂ)) := by
                  rw [Complex.I_mul_I]; ring
          have hCdiff : (Real.log |w₀| + Real.pi * I) * (I * (nuParam r lam0 : ℂ)) -
                (Real.log |w₀| - Real.pi * I) * (I * (nuParam r lam0 : ℂ)) =
              -(2 * (Real.pi : ℂ) * (nuParam r lam0 : ℂ)) := by
            calc (Real.log |w₀| + Real.pi * I) * (I * (nuParam r lam0 : ℂ)) -
                  (Real.log |w₀| - Real.pi * I) * (I * (nuParam r lam0 : ℂ))
                = 2 * (Real.pi : ℂ) * (nuParam r lam0 : ℂ) * (I * I) := by ring
              _ = -(2 * (Real.pi : ℂ) * (nuParam r lam0 : ℂ)) := by
                  rw [Complex.I_mul_I]; ring
          rw [← sub_eq_zero]
          calc ((Real.log |w₀| + Real.pi * I) * (I * (nuParam r lam0 : ℂ)) + I * JPlus) -
                ((Real.log |w₀| - Real.pi * I) * (I * (nuParam r lam0 : ℂ)) + I * JMinus +
                  (((-(2 * Real.pi * (nuParam r lam0 + etaFunc r lam0 lam))) : ℝ) : ℂ))
              = ((Real.log |w₀| + Real.pi * I) * (I * (nuParam r lam0 : ℂ)) -
                    (Real.log |w₀| - Real.pi * I) * (I * (nuParam r lam0 : ℂ))) +
                  (I * JPlus - I * JMinus) -
                  (((-(2 * Real.pi * (nuParam r lam0 + etaFunc r lam0 lam))) : ℝ) : ℂ) := by ring
            _ = 0 := by rw [hCdiff, hJdiff]; push_cast; ring
      _ = (B₀ * (cMinus * Complex.exp (I * JMinus))) *
            Complex.exp (((-(2 * Real.pi * (nuParam r lam0 + etaFunc r lam0 lam))) : ℝ) : ℂ) := by
          dsimp [cMinus]; rw [Complex.exp_add, Complex.exp_add]; ring

end Papers.arxiv_2103_10053

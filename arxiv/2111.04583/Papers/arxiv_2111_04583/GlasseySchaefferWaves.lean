module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.FieldDerivativeEstimates

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moving-Boundary Cone Differentiation and Boundary Reflection (Section 5.1, Part II)

This module formalizes moving-boundary cone differentiation of the reflected characteristic wave
formulas for $P_\pm = r(E_\theta \pm B)$ across the light-cone corners $r = t + r_1$ and
$r = r_2 - t$, together with the boundary reflection identity eliminating $\partial_t B^b$ at
$\partial\Omega$ via $P_+(s, r_i) + P_-(s, r_i) = 2 r_i E_\theta^b(s, r_i)$ for Jang, Strain,
and Wong (`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».deriv_charPlus_step_bound`,
  `Papers.«arxiv-2111.04583».deriv_charMinus_step_bound`:
  pointwise radial derivative bounds for $P_+$ and $P_-$ across light-cone corners.
- `Papers.«arxiv-2111.04583».boundary_reflection_char_eq`:
  exact boundary reflection identity expressing outgoing/incoming normal boundary flux in terms of
  $\partial_t E_\theta^b$ and incoming/outgoing radial traces.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`),
  Section 5.1 (`\label{partialrP+}`, `\label{Q}`, `\label{splittingop}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Moving-boundary cone differentiation and boundary reflection -/

private lemma le_zero_on_Icc_of_interior_ne {a b c : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hbd : ∀ r ∈ Ioo a b, r ≠ c → g r ≤ 0) :
    ∀ r ∈ Icc a b, g r ≤ 0 := by
  have hint : ∀ r ∈ Ioo a b, g r ≤ 0 := fun r hr_oo ↦ by
    by_cases hrc : r = c
    · subst hrc
      have hlim : Tendsto g (𝓝[>] r) (𝓝 (g r)) :=
        (hg r ⟨hr_oo.1.le, hr_oo.2.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGT hr_oo.2)
            fun s hs ↦ ⟨hr_oo.1.le.trans hs.1, hs.2⟩)
      exact isClosed_Iic.mem_of_tendsto hlim
        (Filter.Eventually.mono (Ioo_mem_nhdsGT hr_oo.2)
          fun s hs ↦ hbd s ⟨hr_oo.1.trans hs.1, hs.2⟩ hs.1.ne')
    · exact hbd r hr_oo hrc
  intro r hr_mem
  rcases eq_or_lt_of_le hr_mem.1 with rfl | ha_lt
  · exact isClosed_Iic.mem_of_tendsto
      ((hg a hr_mem).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab))
      (Filter.Eventually.mono (Ioo_mem_nhdsGT hab) fun s hs ↦ hint s hs)
  · rcases eq_or_lt_of_le hr_mem.2 with rfl | hb_lt
    · exact isClosed_Iic.mem_of_tendsto
        ((hg r hr_mem).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hab))
        (Filter.Eventually.mono (Ioo_mem_nhdsLT hab) fun s hs ↦ hint s hs)
    · exact hint r ⟨ha_lt, hb_lt⟩

private lemma hasDerivAt_moving_lower_cone {r₁ r₂ T : ℝ} (hr : r₁ < r₂)
    {F Fd : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hFd : ContinuousOn (uncurry Fd) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hdF : ∀ τ ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂, HasDerivWithinAt (F τ) (Fd τ b) (Icc r₁ r₂) b)
    {t : ℝ} (ht : t ∈ Icc 0 T) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo r₁ r₂) (hlt : s₀ < t + r₁) :
    HasDerivAt (fun s ↦ ∫ τ in (t - s + r₁)..t, F τ (s - t + τ))
      (F (t - s₀ + r₁) r₁ + ∫ τ in (t - s₀ + r₁)..t, Fd τ (s₀ - t + τ)) s₀ := by
  have hcomp : IsCompact (Icc 0 T ×ˢ Icc r₁ r₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Md₀, hMd₀⟩ := hcomp.exists_bound_of_continuousOn hFd
  set Md : ℝ := max Md₀ 0 + 1
  have hMd_pos : 0 < Md := by dsimp [Md]; positivity
  have hFd_bd : ∀ τ ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂, |Fd τ b| ≤ Md := fun τ hτ b hb ↦ by
    rw [← Real.norm_eq_abs]
    exact (hMd₀ (τ, b) ⟨hτ, hb⟩).trans ((le_max_left _ _).trans (by dsimp [Md]; linarith))
  have huc_F := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hF)
  have huc_Fd := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hFd)
  set η₀ : ℝ := min (min (s₀ - r₁) (r₂ - s₀)) (t + r₁ - s₀) / 2
  have hη₀ : 0 < η₀ :=
    half_pos (lt_min (lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2)) (sub_pos.mpr hlt))
  have ht1_mem : t - s₀ + r₁ ∈ Icc 0 T := ⟨by linarith [hlt], by linarith [hs₀.1, ht.2]⟩
  have hts₀_le : t - s₀ + r₁ ≤ t := by linarith [hs₀.1]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set L_t : ℝ := t - (t - s₀ + r₁) + 1
  have hLt_pos : 0 < L_t := by dsimp [L_t]; linarith
  set ε₁ : ℝ := ε / (3 * L_t)
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc_Fd ε₁ hε₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc_F (ε / 3) (by positivity)
  set δ₃ : ℝ := ε / (3 * Md)
  set δ : ℝ := min η₀ (min δ₁ (min (δ₂ / 2) δ₃))
  have hδ : 0 < δ :=
    lt_min hη₀ (lt_min hδ₁_pos (lt_min (half_pos hδ₂_pos) (by dsimp [δ₃]; positivity)))
  filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs_ball
  rw [Metric.mem_ball, Real.dist_eq] at hs_ball
  have hs_η : |s - s₀| < η₀ := hs_ball.trans_le (min_le_left _ _)
  have hs_δ₁ : |s - s₀| < δ₁ := hs_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_δ₂ : |s - s₀| < δ₂ / 2 :=
    hs_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_δ₃ : |s - s₀| < δ₃ :=
    hs_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h1_η : η₀ ≤ (s₀ - r₁) / 2 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
  have h2_η : η₀ ≤ (r₂ - s₀) / 2 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
  have h3_η : η₀ ≤ (t + r₁ - s₀) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hs_abs := abs_lt.mp hs_η
  have hs_oo : s ∈ Ioo r₁ r₂ := ⟨by linarith [hs_abs.1], by linarith [hs_abs.2]⟩
  have hts_mem : t - s + r₁ ∈ Icc 0 T := ⟨by linarith [hs_abs.2], by linarith [hs_oo.1, ht.2]⟩
  have hts_le : t - s + r₁ ≤ t := by linarith [hs_oo.1]
  let G : ℝ → ℝ → ℝ := fun u τ ↦ F τ (projIcc r₁ r₂ hr.le (u - t + τ))
  have hG_cont : ∀ u : ℝ, ContinuousOn (G u) (Icc 0 T) := fun u ↦
    hF.comp (continuousOn_id.prodMk
      ((continuous_subtype_val.comp (continuous_projIcc (h := hr.le))).comp
        (((continuous_const (y := u)).sub (continuous_const (y := t))).add
          continuous_id)).continuousOn) fun τ hτ ↦ ⟨hτ, (projIcc r₁ r₂ hr.le _).2⟩
  have hint_s : (∫ τ in (t - s + r₁)..t, F τ (s - t + τ)) = ∫ τ in (t - s + r₁)..t, G s τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hts_le] at hτ
      dsimp [G]; rw [projIcc_of_mem hr.le ⟨by linarith [hτ.1], by linarith [hs_oo.2, hτ.2]⟩]
  have hint_s₀ :
      (∫ τ in (t - s₀ + r₁)..t, F τ (s₀ - t + τ)) = ∫ τ in (t - s₀ + r₁)..t, G s₀ τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hts₀_le] at hτ
      dsimp [G]; rw [projIcc_of_mem hr.le ⟨by linarith [hτ.1], by linarith [hs₀.2, hτ.2]⟩]
  have hi_Fd : IntervalIntegrable (fun τ ↦ Fd τ (s₀ - t + τ)) volume (t - s₀ + r₁) t :=
    (hFd.comp (Continuous.continuousOn
      (continuous_id.prodMk (((continuous_const (y := s₀)).sub
        (continuous_const (y := t))).add continuous_id)))
      fun τ (hτ : τ ∈ Icc (t - s₀ + r₁) t) ↦ ⟨⟨ht1_mem.1.trans hτ.1, hτ.2.trans ht.2⟩,
        by dsimp only [id_eq, Pi.add_apply, Pi.sub_apply]; linarith [hτ.1],
        by dsimp only [id_eq, Pi.add_apply, Pi.sub_apply]; linarith [hs₀.2, hτ.2]⟩)
      |>.intervalIntegrable_of_Icc hts₀_le
  set s_m : ℝ := min s s₀
  set τ_c : ℝ := t - s_m + r₁
  have hs_m_oo : s_m ∈ Ioo r₁ r₂ := ⟨lt_min hs_oo.1 hs₀.1, (min_le_right _ _).trans_lt hs₀.2⟩
  have hτ_c_mem : τ_c ∈ Icc 0 T := ⟨by dsimp [τ_c, s_m]; linarith [min_le_right s s₀],
    by dsimp [τ_c]; linarith [hs_m_oo.1, ht.2]⟩
  have hτ_c_le : τ_c ≤ t := by dsimp [τ_c]; linarith [hs_m_oo.1]
  have hts_le_c : t - s + r₁ ≤ τ_c := by dsimp [τ_c, s_m]; linarith [min_le_left s s₀]
  have hts₀_le_c : t - s₀ + r₁ ≤ τ_c := by dsimp [τ_c, s_m]; linarith [min_le_right s s₀]
  have hi_Gs_1 : IntervalIntegrable (G s) volume (t - s + r₁) τ_c :=
    ((hG_cont s).mono (uIcc_subset_Icc hts_mem hτ_c_mem)).intervalIntegrable
  have hi_Gs_c : IntervalIntegrable (G s) volume τ_c t :=
    ((hG_cont s).mono (uIcc_subset_Icc hτ_c_mem ht)).intervalIntegrable
  have hi_Gs₀_1 : IntervalIntegrable (G s₀) volume (t - s₀ + r₁) τ_c :=
    ((hG_cont s₀).mono (uIcc_subset_Icc ht1_mem hτ_c_mem)).intervalIntegrable
  have hi_Gs₀_c : IntervalIntegrable (G s₀) volume τ_c t :=
    ((hG_cont s₀).mono (uIcc_subset_Icc hτ_c_mem ht)).intervalIntegrable
  have hdecomp : (∫ τ in (t - s + r₁)..t, F τ (s - t + τ)) -
      (∫ τ in (t - s₀ + r₁)..t, F τ (s₀ - t + τ)) -
      (s - s₀) • (F (t - s₀ + r₁) r₁ + ∫ τ in (t - s₀ + r₁)..t, Fd τ (s₀ - t + τ)) =
      ((∫ τ in (t - s + r₁)..τ_c, (G s τ - F (t - s₀ + r₁) r₁)) -
        (∫ τ in (t - s₀ + r₁)..τ_c, (G s₀ τ - F (t - s₀ + r₁) r₁))) +
      (∫ τ in τ_c..t, (G s τ - G s₀ τ - (s - s₀) * Fd τ (s₀ - t + τ))) -
      (s - s₀) * ∫ τ in (t - s₀ + r₁)..τ_c, Fd τ (s₀ - t + τ) := by
    have hadj_s := (intervalIntegral.integral_add_adjacent_intervals hi_Gs_1 hi_Gs_c).symm
    have hadj_s₀ := (intervalIntegral.integral_add_adjacent_intervals hi_Gs₀_1 hi_Gs₀_c).symm
    have hi_Fd_1 := hi_Fd.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hts₀_le]; exact ⟨hts₀_le_c, hτ_c_le⟩))
    have hi_Fd_c := hi_Fd.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hts₀_le]; exact ⟨hts₀_le_c, hτ_c_le⟩) right_mem_uIcc)
    have hadj_Fd := (intervalIntegral.integral_add_adjacent_intervals hi_Fd_1 hi_Fd_c).symm
    rw [hint_s, hint_s₀, hadj_s, hadj_s₀, hadj_Fd,
      intervalIntegral.integral_sub hi_Gs_1 intervalIntegrable_const,
      intervalIntegral.integral_sub hi_Gs₀_1 intervalIntegrable_const,
      intervalIntegral.integral_sub (hi_Gs_c.sub hi_Gs₀_c) (hi_Fd_c.const_mul (s - s₀)),
      intervalIntegral.integral_sub hi_Gs_c hi_Gs₀_c,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hcorner_bd : ‖(∫ τ in (t - s + r₁)..τ_c, (G s τ - F (t - s₀ + r₁) r₁)) -
      (∫ τ in (t - s₀ + r₁)..τ_c, (G s₀ τ - F (t - s₀ + r₁) r₁))‖ ≤ (ε / 3) * |s - s₀| := by
    have hs₂ := abs_lt.mp hs_δ₂
    rcases le_total s s₀ with hle | hge
    · rw [show τ_c = t - s + r₁ by dsimp [τ_c, s_m]; rw [min_eq_left hle],
        intervalIntegral.integral_same, zero_sub, norm_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) fun τ hτ ↦ ?_).trans
        (by rw [show t - s + r₁ - (t - s₀ + r₁) = s₀ - s by ring, abs_sub_comm])
      have hτ_Icc := uIcc_of_le (by linarith : t - s₀ + r₁ ≤ t - s + r₁) ▸ uIoc_subset_uIcc hτ
      have hm : s₀ - t + τ ∈ Icc r₁ r₂ :=
        ⟨by linarith [hτ_Icc.1], by linarith [hs₀.2, hτ_Icc.2, hs_oo.1]⟩
      dsimp only [G]; rw [projIcc_of_mem hr.le hm, ← dist_eq_norm]
      refine (hδ₂ (τ, s₀ - t + τ) ⟨⟨ht1_mem.1.trans hτ_Icc.1, hτ_Icc.2.trans hts_mem.2⟩, hm⟩
        (t - s₀ + r₁, r₁) ⟨ht1_mem, left_mem_Icc.mpr hr.le⟩ ?_).le
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by rw [abs_of_nonneg (by linarith [hτ_Icc.1])]; linarith [hτ_Icc.2, hs₂.1])
        (by rw [abs_of_nonneg (by linarith [hm.1])]; linarith [hτ_Icc.2, hs₂.1])
    · rw [show τ_c = t - s₀ + r₁ by dsimp [τ_c, s_m]; rw [min_eq_right hge],
        intervalIntegral.integral_same, sub_zero]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) fun τ hτ ↦ ?_).trans
        (by rw [show t - s₀ + r₁ - (t - s + r₁) = s - s₀ by ring])
      have hτ_Icc := uIcc_of_le (by linarith : t - s + r₁ ≤ t - s₀ + r₁) ▸ uIoc_subset_uIcc hτ
      have hm : s - t + τ ∈ Icc r₁ r₂ :=
        ⟨by linarith [hτ_Icc.1], by linarith [hs_oo.2, hτ_Icc.2, hs₀.1]⟩
      dsimp only [G]; rw [projIcc_of_mem hr.le hm, ← dist_eq_norm]
      refine (hδ₂ (τ, s - t + τ) ⟨⟨hts_mem.1.trans hτ_Icc.1, hτ_Icc.2.trans ht1_mem.2⟩, hm⟩
        (t - s₀ + r₁, r₁) ⟨ht1_mem, left_mem_Icc.mpr hr.le⟩ ?_).le
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by rw [abs_of_nonpos (by linarith [hτ_Icc.2])]; linarith [hτ_Icc.1, hs₂.2])
        (by rw [abs_of_nonneg (by linarith [hm.1])]; linarith [hτ_Icc.2, hs₂.2])
  have hmid_bd : ‖∫ τ in τ_c..t, (G s τ - G s₀ τ - (s - s₀) * Fd τ (s₀ - t + τ))‖ ≤
      (ε / 3) * |s - s₀| := by
    have hpt : ∀ τ ∈ uIoc τ_c t,
        ‖G s τ - G s₀ τ - (s - s₀) * Fd τ (s₀ - t + τ)‖ ≤ ε₁ * |s - s₀| := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Icc τ_c t := uIcc_of_le hτ_c_le ▸ uIoc_subset_uIcc hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ_c_mem.1.trans hτ_Icc.1, hτ_Icc.2.trans ht.2⟩
      have hb_s : s - t + τ ∈ Icc r₁ r₂ :=
        ⟨by linarith [hts_le_c, hτ_Icc.1], by linarith [hs_oo.2, hτ_Icc.2]⟩
      have hb_s₀ : s₀ - t + τ ∈ Icc r₁ r₂ :=
        ⟨by linarith [hts₀_le_c, hτ_Icc.1], by linarith [hs₀.2, hτ_Icc.2]⟩
      dsimp [G]; rw [projIcc_of_mem hr.le hb_s, projIcc_of_mem hr.le hb_s₀]
      set b₀ : ℝ := s₀ - t + τ; set b₁ : ℝ := s - t + τ
      have hsub_u : uIcc b₀ b₁ ⊆ Icc r₁ r₂ := uIcc_subset_Icc hb_s₀ hb_s
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u ↦ F τ u - (u - b₀) * Fd τ b₀) (f' := fun u ↦ Fd τ u - Fd τ b₀)
        (fun u hu ↦ ((hdF τ hτT u (hsub_u hu)).mono hsub_u).sub
          ((((hasDerivWithinAt_id u (uIcc b₀ b₁)).sub_const b₀).mul_const
            (Fd τ b₀)).congr_deriv (one_mul _)))
        (fun u hu ↦ by
          rw [← dist_eq_norm]
          refine (hδ₁ (τ, u) ⟨hτT, hsub_u hu⟩ (τ, b₀) ⟨hτT, hb_s₀⟩ ?_).le
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hu).trans_lt
            (by simpa [b₀, b₁, sub_sub_sub_cancel_right] using hs_δ₁))
        (convex_uIcc b₀ b₁) left_mem_uIcc right_mem_uIcc
      rw [show (F τ b₁ - (b₁ - b₀) * Fd τ b₀) - (F τ b₀ - (b₀ - b₀) * Fd τ b₀) =
          F τ b₁ - F τ b₀ - (s - s₀) * Fd τ b₀ by dsimp [b₀, b₁]; ring,
        Real.norm_eq_abs, show b₁ - b₀ = s - s₀ by dsimp [b₀, b₁]; ring] at hmvt
      exact hmvt
    have hlen : |t - τ_c| ≤ L_t := by
      rw [abs_of_nonneg (sub_nonneg.mpr hτ_c_le)]; dsimp [L_t]; linarith [hts₀_le_c]
    calc ‖∫ τ in τ_c..t, (G s τ - G s₀ τ - (s - s₀) * Fd τ (s₀ - t + τ))‖
        ≤ (ε₁ * |s - s₀|) * |t - τ_c| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (ε₁ * |s - s₀|) * L_t :=
          mul_le_mul_of_nonneg_left hlen (mul_nonneg hε₁.le (abs_nonneg _))
      _ = (ε / 3) * |s - s₀| := by dsimp [ε₁]; field_simp [hLt_pos.ne']
  have htail_bd :
      ‖(s - s₀) * ∫ τ in (t - s₀ + r₁)..τ_c, Fd τ (s₀ - t + τ)‖ ≤ (ε / 3) * |s - s₀| := by
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (∫ _ in _.._, _)]
    have h1 : ‖∫ τ in (t - s₀ + r₁)..τ_c, Fd τ (s₀ - t + τ)‖ ≤ Md * |τ_c - (t - s₀ + r₁)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        have hτ_Icc := uIcc_of_le hts₀_le_c ▸ uIoc_subset_uIcc hτ
        rw [Real.norm_eq_abs]
        exact hFd_bd τ ⟨ht1_mem.1.trans hτ_Icc.1, hτ_Icc.2.trans hτ_c_mem.2⟩ _
          ⟨by linarith [hτ_Icc.1], by linarith [hs₀.2, hτ_Icc.2, hτ_c_le]⟩
    have hlen_c : |τ_c - (t - s₀ + r₁)| ≤ |s - s₀| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hts₀_le_c)]
      rcases le_total s s₀ with hle | hge
      · rw [show τ_c - (t - s₀ + r₁) = s₀ - s by dsimp [τ_c, s_m]; rw [min_eq_left hle]; ring,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [show τ_c - (t - s₀ + r₁) = 0 by dsimp [τ_c, s_m]; rw [min_eq_right hge]; ring]
        exact abs_nonneg _
    have h2 : Md * |τ_c - (t - s₀ + r₁)| ≤ ε / 3 := by
      calc Md * |τ_c - (t - s₀ + r₁)| ≤ Md * |s - s₀| := mul_le_mul_of_nonneg_left hlen_c hMd_pos.le
        _ ≤ Md * δ₃ := mul_le_mul_of_nonneg_left hs_δ₃.le hMd_pos.le
        _ = ε / 3 := by dsimp [δ₃]; field_simp [hMd_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg (s - s₀))]
  rw [hdecomp, Real.norm_eq_abs (s - s₀)]
  linarith [norm_sub_le
      (((∫ τ in (t - s + r₁)..τ_c, (G s τ - F (t - s₀ + r₁) r₁)) -
        (∫ τ in (t - s₀ + r₁)..τ_c, (G s₀ τ - F (t - s₀ + r₁) r₁))) +
        (∫ τ in τ_c..t, (G s τ - G s₀ τ - (s - s₀) * Fd τ (s₀ - t + τ))))
      ((s - s₀) * ∫ τ in (t - s₀ + r₁)..τ_c, Fd τ (s₀ - t + τ)),
    norm_add_le
      ((∫ τ in (t - s + r₁)..τ_c, (G s τ - F (t - s₀ + r₁) r₁)) -
        (∫ τ in (t - s₀ + r₁)..τ_c, (G s₀ τ - F (t - s₀ + r₁) r₁)))
      (∫ τ in τ_c..t, (G s τ - G s₀ τ - (s - s₀) * Fd τ (s₀ - t + τ)))]

private lemma hasDerivAt_moving_lower_cone_minus {r₁ r₂ T : ℝ} (hr : r₁ < r₂)
    {F Fd : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hFd : ContinuousOn (uncurry Fd) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hdF : ∀ τ ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂, HasDerivWithinAt (F τ) (Fd τ b) (Icc r₁ r₂) b)
    {t : ℝ} (ht : t ∈ Icc 0 T) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo r₁ r₂) (hgt : r₂ - t < s₀) :
    HasDerivAt (fun s ↦ ∫ τ in (t - r₂ + s)..t, F τ (s + t - τ))
      (-F (t - r₂ + s₀) r₂ + ∫ τ in (t - r₂ + s₀)..t, Fd τ (s₀ + t - τ)) s₀ := by
  let F_rev : ℝ → ℝ → ℝ := fun τ u ↦ F τ (r₁ + r₂ - u)
  let Fd_rev : ℝ → ℝ → ℝ := fun τ u ↦ -Fd τ (r₁ + r₂ - u)
  have hflip : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, r₁ + r₂ - p.2)) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd)
  have hflip_m : MapsTo (fun p : ℝ × ℝ ↦ (p.1, r₁ + r₂ - p.2))
      (Icc 0 T ×ˢ Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun _ hp ↦ ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hdFr : ∀ τ ∈ Icc 0 T, ∀ u ∈ Icc r₁ r₂,
      HasDerivWithinAt (F_rev τ) (Fd_rev τ u) (Icc r₁ r₂) u := fun τ hτ u hu ↦ by
    have hin := ((hasDerivWithinAt_const u (Icc r₁ r₂) (r₁ + r₂)).sub
      (hasDerivWithinAt_id u (Icc r₁ r₂))).congr_deriv (show (0 : ℝ) - 1 = -1 by norm_num)
    exact ((hdF τ hτ (r₁ + r₂ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp u hin
      fun v hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩).congr_deriv
      (by dsimp [Fd_rev]; ring)
  have hd_u := hasDerivAt_moving_lower_cone hr (F := F_rev) (Fd := Fd_rev)
    (hF.comp hflip hflip_m) (hFd.comp hflip hflip_m).neg hdFr ht
    (s₀ := r₁ + r₂ - s₀) ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩ (by linarith [hgt])
  have hneg_s₀ : HasDerivAt (fun s ↦ r₁ + r₂ - s) (-1) s₀ :=
    ((hasDerivAt_const s₀ (r₁ + r₂)).sub (hasDerivAt_id s₀)).congr_deriv
      (show (0 : ℝ) - 1 = -1 by norm_num)
  have hcomp : HasDerivAt ((fun s ↦ ∫ τ in (t - s + r₁)..t, F_rev τ (s - t + τ)) ∘
      fun s ↦ r₁ + r₂ - s)
      (-F (t - r₂ + s₀) r₂ + ∫ τ in (t - r₂ + s₀)..t, Fd τ (s₀ + t - τ)) s₀ :=
    (hd_u.comp s₀ hneg_s₀).congr_deriv (by
      have h1 : t - (r₁ + r₂ - s₀) + r₁ = t - r₂ + s₀ := by ring
      have h2 : r₁ + r₂ - r₁ = r₂ := by ring
      have h3 : ∀ τ, r₁ + r₂ - (r₁ + r₂ - s₀ - t + τ) = s₀ + t - τ := fun _ ↦ by ring
      dsimp only [F_rev, Fd_rev]; simp_rw [h1, h2, h3]; rw [intervalIntegral.integral_neg]; ring)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply, F_rev]
  simp_rw [show t - (r₁ + r₂ - s) + r₁ = t - r₂ + s by ring,
    show ∀ τ, r₁ + r₂ - ((r₁ + r₂ - s) - t + τ) = s + t - τ by intro; ring]

private lemma continuousOn_source_azimuthal {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) :
    ContinuousOn (fun q : ℝ × ℝ ↦ B q.1 q.2 - q.2 * angularCurrent f q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
  rw [isAzimuthalMaxwellOn_def] at hm
  have hjθ : ContinuousOn (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    ((continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hm.1).neg.sub
      (continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hm.2.1)).congr
      fun ⟨t, r⟩ ⟨ht, hr_m⟩ ↦ by
        simp only [Pi.sub_apply, Pi.neg_apply]; linarith [hm.2.2.1 t ht r hr_m]
  exact hm.2.1.continuousOn.sub (continuousOn_snd.fun_mul hjθ)

private lemma continuousOn_deriv_Fsrc {r₁ r₂ T Rp : ℝ} (hr : r₁ < r₂) (hT : 0 < T)
    (hRp : 0 ≤ Rp) {f : ℝ → ℝ → Vec2 → ℝ} {B : ℝ → ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hsupp : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0) :
    let F_src : ℝ → ℝ → ℝ := fun τ s ↦ B τ s - s * angularCurrent f τ s
    (∀ τ ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂,
      HasDerivWithinAt (F_src τ) (derivWithin (F_src τ) (Icc r₁ r₂) b) (Icc r₁ r₂) b) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (F_src q.1) (Icc r₁ r₂) q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
  intro F_src
  have hd_F : ∀ τ ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂,
      HasDerivWithinAt (F_src τ)
        (derivWithin (B τ) (Icc r₁ r₂) b - angularCurrent f τ b -
          b * ∫ p : Vec2, relVelTheta p * derivWithin (fun s ↦ f τ s p) (Icc r₁ r₂) b)
        (Icc r₁ r₂) b := fun τ hτ b hb ↦ by
    have hslice : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f τ z.1 z.2) (Icc r₁ r₂ ×ˢ univ) :=
      hf_c1.comp (contDiffOn_const.prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
        fun _ hz ↦ ⟨hτ, hz.1, hz.2⟩
    have hdj := (hasDerivWithinAt_integral_vec2_of_support hr contDiff_relVelTheta.continuous
      hslice hRp (fun s hs p hp ↦ hsupp τ hτ s hs p hp) hb).congr
      (fun s _ ↦ angularCurrent_apply f τ s) (angularCurrent_apply f τ b)
    exact ((hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hB_c1 hτ hb).sub
      ((hasDerivWithinAt_id b (Icc r₁ r₂)).fun_mul hdj)).congr_deriv
      (by dsimp only [id_eq]; ring)
  refine ⟨fun τ hτ b hb ↦ (hd_F τ hτ b hb).congr_deriv
      ((hd_F τ hτ b hb).derivWithin (uniqueDiffOn_Icc hr b hb)).symm, ?_⟩
  have h1 := continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hB_c1
  have h2 := continuousOn_integral_vec2_param (H := fun a b p ↦ relVelTheta p * f a b p)
    ((contDiff_relVelTheta.continuous.comp continuous_snd.snd).continuousOn.fun_mul
      hf_c1.continuousOn) hRp fun a ha b hb p hp ↦ by rw [hsupp a ha b hb p hp, mul_zero]
  have h3 := continuousOn_integral_vec2_param
    (H := fun a b p ↦ relVelTheta p * derivWithin (fun s ↦ f a s p) (Icc r₁ r₂) b)
    ((contDiff_relVelTheta.continuous.comp continuous_snd.snd).continuousOn.fun_mul
      (continuousOn_derivWithin_radius_phase hr hT hf_c1)) hRp
    fun a ha b hb p hp ↦ by
      have hd0 : derivWithin (fun s ↦ f a s p) (Icc r₁ r₂) b = 0 :=
        ((hasDerivWithinAt_const b (Icc r₁ r₂) (0 : ℝ)).congr
          (fun s hs ↦ hsupp a ha s hs p hp) (hsupp a ha b hb p hp)).derivWithin
          (uniqueDiffOn_Icc hr b hb)
      rw [hd0, mul_zero]
  exact ((h1.sub h2).sub (continuousOn_snd.fun_mul h3)).congr fun q hq ↦ by
    dsimp only [Pi.sub_apply]
    exact (hd_F q.1 hq.1 q.2 hq.2).derivWithin (uniqueDiffOn_Icc hr q.2 hq.2) |>.trans
      (by rw [angularCurrent_apply])

private lemma continuousOn_char_D_rhs {r₁ r₂ T t σ C_head : ℝ}
    (hr : r₁ < r₂) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {Eθ B : ℝ → ℝ → ℝ}
    (hEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    {t_hit : ℝ → ℝ} (ht_hit_cont : ContinuousOn t_hit (Icc r₁ r₂))
    (ht_hit_mem : ∀ s ∈ Icc r₁ r₂, t_hit s ∈ Icc 0 t)
    (hray_mem : ∀ {s τ : ℝ}, s ∈ Icc r₁ r₂ → τ ∈ Icc (t_hit s) t →
      s + σ * (τ - t) ∈ Icc r₁ r₂) :
    ContinuousOn (fun s ↦ C_head + ∫ τ in t_hit s..t, (1 / (2 * r₁)) *
      (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (s + σ * (τ - t))| +
        |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (s + σ * (τ - t))|)) (Icc r₁ r₂) := by
  let G_int : ℝ → ℝ → ℝ := fun τ s ↦ (1 / (2 * r₁)) *
    (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (projIcc r₁ r₂ hr.le (s + σ * (τ - t)))| +
      |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (projIcc r₁ r₂ hr.le (s + σ * (τ - t)))|)
  have hPp_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charPlus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hEθ_c1).add (contDiffOn_snd.mul hB_c1)
  have hPm_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charMinus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hEθ_c1).sub (contDiffOn_snd.mul hB_c1)
  have hray_cont : Continuous (fun p : ℝ × ℝ ↦ p.2 + σ * (p.1 - t)) :=
    continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const))
  have hmap : ContinuousOn
      (fun p : ℝ × ℝ ↦ (p.1, (projIcc r₁ r₂ hr.le (p.2 + σ * (p.1 - t)) : ℝ)))
      (Icc 0 t ×ˢ Icc r₁ r₂) :=
    continuousOn_fst.prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp hray_cont).continuousOn
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, (projIcc r₁ r₂ hr.le (p.2 + σ * (p.1 - t)) : ℝ)))
      (Icc 0 t ×ˢ Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans ht.2⟩, (projIcc r₁ r₂ hr.le _).2⟩
  have hG_cont : ContinuousOn (uncurry G_int) (Icc 0 t ×ˢ Icc r₁ r₂) :=
    continuousOn_const.fun_mul
      ((continuous_abs.comp_continuousOn ((continuousOn_derivWithin_snd_of_contDiffOn_prod
          hT hr hPp_c1).comp hmap hmaps)).add
        (continuous_abs.comp_continuousOn ((continuousOn_derivWithin_snd_of_contDiffOn_prod
          hT hr hPm_c1).comp hmap hmaps)))
  have hint_c := intervalIntegral.continuousOn_integral_of_continuousOn hG_cont
    ht_hit_cont continuousOn_const ht_hit_mem (fun _ _ ↦ ⟨ht.1, le_rfl⟩)
  refine ((continuousOn_const (c := C_head)).add hint_c).congr fun s hs ↦ ?_
  dsimp only [Pi.add_apply]; congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le (ht_hit_mem s hs).2] at hτ
  dsimp only [G_int]
  rw [projIcc_of_mem hr.le (hray_mem hs hτ)]

private lemma deriv_char_init_branch {r₁ r₂ T Rp C_ker Mf ME_in MB_in df dE_in dB_in M_EB
    M_init M_bdy σ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp) (hC : 0 ≤ C_ker)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in)
    (hdf : 0 ≤ df) (hdE : 0 ≤ dE_in) (hdB : 0 ≤ dB_in) (hM_EB : 0 ≤ M_EB)
    (hσ_sq : σ ^ 2 = 1) {K : Vec2 → ℝ} (hK_smooth : ContDiff ℝ ∞ K)
    (hK_cancel : ∀ p : Vec2, K p * (σ - relVelR p) = σ * relVelTheta p)
    (hker : ∀ p : Vec2, ‖p‖ ≤ Rp → |K p| ≤ C_ker ∧
      ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2),
        |fderiv ℝ K p v| ≤ C_ker ∧ |fderiv ℝ (fun q ↦ K q * relVelTheta q) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ K q * (-relVelR q)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ K q * (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ K q *
          (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker)
    {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hv₁ : IsVlasovSolutionOn r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B)
    (hv₂ : IsVlasovSolutionOn r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T (fun t r p ↦ f₁ t r p - f₂ t r p) Eθ B)
    (hsupp₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hbd_f₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf)
    (hbd_df : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df)
    (hbd_E₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in)
    (hbd_B₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in)
    (hbd_dE : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in)
    (hbd_dB : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in)
    (hEB_bd : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |Eθ t r| ≤ M_EB ∧ |B t r| ≤ M_EB)
    {P_fn : ℝ → ℝ → ℝ}
    (hP_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ P_fn q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    {t s₀ r_lo r_hi : ℝ} (ht : t ∈ Icc 0 T) (hs₀_oo : s₀ ∈ Ioo r₁ r₂)
    (hlo_lt : r_lo < s₀) (hlt_hi : s₀ < r_hi)
    (hbox : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r_lo r_hi, s + σ * (τ - t) ∈ Icc r₁ r₂)
    (hinit_bd_pt : |derivWithin (P_fn 0) (Icc r₁ r₂) (s₀ - σ * t)| ≤ M_init)
    (hM_bdy : M_init ≤ max M_init M_bdy)
    (hform : ∀ s ∈ Icc r_lo r_hi,
      P_fn t s = P_fn 0 (s - σ * t) +
        ∫ τ in (0 : ℝ)..t, (B τ (s + σ * (τ - t)) -
          (s + σ * (τ - t)) * angularCurrent (fun a b p ↦ f₁ a b p - f₂ a b p) τ
            (s + σ * (τ - t)))) :
    |derivWithin (P_fn t) (Icc r₁ r₂) s₀| ≤
      max M_init M_bdy + 2 * M_EB + 2 * r₂ * (2 * (Rp + 1)) ^ 2 * C_ker * df +
        t * (M_EB / r₁ + (2 * (Rp + 1)) ^ 2 * (C_ker + 2) * df +
          r₂ * (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
            (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) +
        ∫ τ in (0 : ℝ)..t, (1 / (2 * r₁)) *
          (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (s₀ + σ * (τ - t))| +
            |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (s₀ + σ * (τ - t))|) := by
  let f_diff : ℝ → ℝ → Vec2 → ℝ := fun a b p ↦ f₁ a b p - f₂ a b p
  have hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f_diff z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ) :=
    (isVlasovSolutionOn_def r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B ▸ hv₁).1.sub
      (isVlasovSolutionOn_def r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B ▸ hv₂).1
  have hsupp_d : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f_diff a b p = 0 :=
    fun a ha b hb p hp ↦ by
      dsimp [f_diff]; rw [hsupp₁ a ha b hb p hp, hsupp₂ a ha b hb p hp, sub_self]
  let F_src : ℝ → ℝ → ℝ := fun τ s ↦ B τ s - s * angularCurrent f_diff τ s
  have hFsrc_cont := continuousOn_source_azimuthal hr hT hm
  have hm_raw := isAzimuthalMaxwellOn_def r₁ r₂ T f_diff Eθ B ▸ hm
  obtain ⟨hd_Fsrc, hFsrc_dcont⟩ :=
    continuousOn_deriv_Fsrc (f := f_diff) hr hT hRp hf_c1 hm_raw.2.1 hsupp_d
  let G : ℝ → ℝ → ℝ := fun τ s ↦ F_src τ (s + σ * (τ - t))
  let Gt : ℝ → ℝ → ℝ := fun τ s ↦ derivWithin (F_src τ) (Icc r₁ r₂) (s + σ * (τ - t))
  have hG_cont : ContinuousOn (uncurry G) (Icc 0 t ×ˢ Icc r_lo r_hi) :=
    hFsrc_cont.comp (continuousOn_fst.prodMk
      (continuousOn_snd.add (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))))
      fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans ht.2⟩, hbox p.1 hp.1 p.2 hp.2⟩
  have hGt_cont : ContinuousOn (uncurry Gt) (Icc 0 t ×ˢ Icc r_lo r_hi) :=
    hFsrc_dcont.comp (continuousOn_fst.prodMk
      (continuousOn_snd.add (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))))
      fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans ht.2⟩, hbox p.1 hp.1 p.2 hp.2⟩
  have hr_sub : s₀ ∈ Icc r_lo r_hi := ⟨hlo_lt.le, hlt_hi.le⟩
  have hG_deriv : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r_lo r_hi,
      HasDerivWithinAt (fun u ↦ G τ u) (Gt τ s) (Icc r_lo r_hi) s := fun τ hτ s hs ↦ by
    have hin : HasDerivWithinAt (fun u : ℝ ↦ u + σ * (τ - t)) 1 (Icc r_lo r_hi) s := by
      simpa [id_eq] using (hasDerivWithinAt_id s (Icc r_lo r_hi)).add_const (σ * (τ - t))
    exact ((hd_Fsrc τ ⟨hτ.1, hτ.2.trans ht.2⟩ (s + σ * (τ - t)) (hbox τ hτ s hs)).comp s
      hin (fun u hu ↦ hbox τ hτ u hu)).congr_deriv (mul_one _)
  have hd_int := (intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hG_cont hGt_cont hG_deriv ⟨le_rfl, ht.1⟩ hr_sub
    (Eventually.of_forall fun _ ↦ ⟨ht.1, le_rfl⟩)
    (hasDerivWithinAt_const s₀ (Icc r_lo r_hi) t)).congr_deriv (by rw [mul_zero, zero_add])
  have hd_init : HasDerivWithinAt (fun s ↦ P_fn 0 (s - σ * t))
      (derivWithin (P_fn 0) (Icc r₁ r₂) (s₀ - σ * t)) (Icc r_lo r_hi) s₀ := by
    have hγ₂ : HasDerivWithinAt (fun s : ℝ ↦ s - σ * t) 1 (Icc r_lo r_hi) s₀ := by
      simpa [id_eq] using (hasDerivWithinAt_id s₀ (Icc r_lo r_hi)).sub_const (σ * t)
    exact (hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hP_c1
      (fun s hs ↦ ⟨⟨le_rfl, hT.le⟩, by simpa [sub_eq_add_neg] using hbox 0 ⟨le_rfl, ht.1⟩ s hs⟩)
      hr_sub (hasDerivWithinAt_const s₀ (Icc r_lo r_hi) 0) hγ₂).congr_deriv
      (by simp only [zero_mul, zero_add, one_mul])
  have hd_full : HasDerivAt (P_fn t) (derivWithin (P_fn t) (Icc r₁ r₂) s₀) s₀ :=
    (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hP_c1 ht
      ⟨hs₀_oo.1.le, hs₀_oo.2.le⟩).hasDerivAt (Icc_mem_nhds hs₀_oo.1 hs₀_oo.2)
  have hdr_eq : derivWithin (P_fn t) (Icc r₁ r₂) s₀ =
      derivWithin (P_fn 0) (Icc r₁ r₂) (s₀ - σ * t) + ∫ τ in (0 : ℝ)..t, Gt τ s₀ :=
    hd_full.unique (((hd_init.add hd_int).congr hform (hform s₀ hr_sub)).hasDerivAt
      (Icc_mem_nhds hlo_lt hlt_hi))
  have hb_est := glassey_bulk_ray_bound hr₁ hr hT hRp hC hMf hME hMB hdf hdE hdB
    hK_smooth hσ_sq hK_cancel hker hv₁ hv₂ hm hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂
    hbd_dE hbd_dB ht ⟨le_rfl, ht.1⟩ (fun τ hτ ↦ hbox τ hτ s₀ hr_sub) hM_EB
    (fun τ hτ ↦ (hEB_bd τ ⟨hτ.1, hτ.2.trans ht.2⟩ _ (hbox τ hτ s₀ hr_sub)).1)
  dsimp only at hb_est; rw [sub_zero] at hb_est
  have hQ_est : |derivWithin (P_fn 0) (Icc r₁ r₂) (s₀ - σ * t)| ≤ max M_init M_bdy :=
    hinit_bd_pt.trans hM_bdy
  rw [hdr_eq]
  linarith [abs_add_le (derivWithin (P_fn 0) (Icc r₁ r₂) (s₀ - σ * t))
    (∫ τ in (0 : ℝ)..t, Gt τ s₀)]

/-- Radial derivative bound for $P_+(t, r)$ across the outgoing light-cone corner $r = t + r_1$:
differentiating `charPlus_eq_charFormula_of_azimuthal` at interior points $r \in (r_{\min}, r_2)
\setminus \{t + r_1\}$, bounding the bulk cone integral via `glassey_bulk_ray_bound` ($\sigma =
+1$), and extending across $r \in \{r_{\min}, t + r_1, r_2\}$ by continuity. -/
theorem deriv_charPlus_step_bound {r₁ r₂ T Rp C_ker Mf ME_in MB_in df dE_in dB_in M_EB
    M_init M_bdy_plus : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp) (hC : 0 ≤ C_ker)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in)
    (hdf : 0 ≤ df) (hdE : 0 ≤ dE_in) (hdB : 0 ≤ dB_in) (hM_EB : 0 ≤ M_EB)
    (hker : ∀ p : Vec2, ‖p‖ ≤ Rp →
      |glasseyKernelPlus p| ≤ C_ker ∧
      ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2),
        |fderiv ℝ glasseyKernelPlus p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q * relVelTheta q) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q * (-relVelR q)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
          (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelPlus q *
          (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker)
    {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hv₁ : IsVlasovSolutionOn r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B)
    (hv₂ : IsVlasovSolutionOn r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T (fun t r p ↦ f₁ t r p - f₂ t r p) Eθ B)
    (hsupp₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hbd_f₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf)
    (hbd_df : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df)
    (hbd_E₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in)
    (hbd_B₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in)
    (hbd_dE : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in)
    (hbd_dB : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in)
    (hEB_bd : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |Eθ t r| ≤ M_EB ∧ |B t r| ≤ M_EB)
    (hinit_bd : ∀ s ∈ Icc r₁ r₂, |derivWithin (charPlus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init)
    {t : ℝ} (ht : t ∈ Icc 0 T) {r_min : ℝ} (hr_min : r₁ ≤ r_min) (hr_min₂ : r_min < r₂)
    (hbdy_bd : ∀ s ∈ Icc 0 (min t (max 0 (t - r_min + r₁))),
      |-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T) s +
        (B s r₁ - r₁ * angularCurrent (fun a b p ↦ f₁ a b p - f₂ a b p) s r₁)| ≤ M_bdy_plus) :
    ∀ r ∈ Icc r_min r₂,
      |derivWithin (charPlus Eθ B t) (Icc r₁ r₂) r| ≤
        max M_init M_bdy_plus +
          2 * M_EB + 2 * r₂ * (2 * (Rp + 1)) ^ 2 * C_ker * df +
          t * (M_EB / r₁ + (2 * (Rp + 1)) ^ 2 * (C_ker + 2) * df +
            r₂ * (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
              (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) +
          ∫ τ in charHitTimeLeft r₁ t r..t, (1 / (2 * r₁)) *
            (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (r - t + τ)| +
              |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (r - t + τ)|) := by
  have hchar_eq := charPlus_eq_charFormula_of_azimuthal hr₁ hr hT hm
  have hFsrc_cont := continuousOn_source_azimuthal hr hT hm
  have hv₁_r := hv₁; have hv₂_r := hv₂; have hm_r := hm
  rw [isVlasovSolutionOn_def] at hv₁_r hv₂_r; rw [isAzimuthalMaxwellOn_def] at hm_r
  have hP_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charPlus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm_r.1).add (contDiffOn_snd.mul hm_r.2.1)
  let f_diff : ℝ → ℝ → Vec2 → ℝ := fun a b p ↦ f₁ a b p - f₂ a b p
  let F_src : ℝ → ℝ → ℝ := fun τ s ↦ B τ s - s * angularCurrent f_diff τ s
  obtain ⟨hd_Fsrc, hFsrc_dcont⟩ := continuousOn_deriv_Fsrc (f := f_diff) hr hT hRp
    (hv₁_r.1.sub hv₂_r.1) hm_r.2.1
    fun a ha b hb p hp ↦ by
      dsimp [f_diff]; rw [hsupp₁ a ha b hb p hp, hsupp₂ a ha b hb p hp, sub_self]
  have hr₂_pos : 0 < r₂ := hr₁.trans hr
  set K_const : ℝ := M_EB / r₁ + (2 * (Rp + 1)) ^ 2 * (C_ker + 2) * df +
    r₂ * (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
      (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))
  have hK_nn : 0 ≤ K_const := by dsimp [K_const]; positivity
  set C_head : ℝ := max M_init M_bdy_plus +
    2 * M_EB + 2 * r₂ * (2 * (Rp + 1)) ^ 2 * C_ker * df + t * K_const
  let RHS : ℝ → ℝ := fun s ↦ C_head + ∫ τ in charHitTimeLeft r₁ t s..t, (1 / (2 * r₁)) *
    (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (s - t + τ)| +
      |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (s - t + τ)|)
  have hdrP_cont : ContinuousOn (derivWithin (charPlus Eθ B t) (Icc r₁ r₂)) (Icc r₁ r₂) :=
    (continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hP_c1).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
  have hRHS_cont : ContinuousOn RHS (Icc r₁ r₂) := by
    have ht1_cont : ContinuousOn (charHitTimeLeft r₁ t) (Icc r₁ r₂) := by
      rw [charHitTimeLeft_def]
      exact (continuous_const.max ((continuous_const.sub continuous_id).add
        continuous_const)).continuousOn
    simpa only [RHS,
      show ∀ s τ : ℝ, s + 1 * (τ - t) = s - t + τ from fun _ _ ↦ by ring] using
      continuousOn_char_D_rhs (σ := 1) (C_head := C_head) hr hT ht hm_r.1 hm_r.2.1 ht1_cont
        (fun s hs ↦ charHitTimeLeft_mem_Icc ht.1 hs.1)
        (fun {s τ} hs hτ ↦ by
          rw [show s + 1 * (τ - t) = s - t + τ by ring]
          exact radius_along_left_mem_Icc hs hτ)
  suffices hdiff_le : ∀ s ∈ Ioo r_min r₂, s ≠ t + r₁ →
      |derivWithin (charPlus Eθ B t) (Icc r₁ r₂) s| - RHS s ≤ 0 by
    intro s hs_m
    have h0 := le_zero_on_Icc_of_interior_ne hr_min₂
      (((continuous_abs.comp_continuousOn hdrP_cont).sub hRHS_cont).mono
        (Icc_subset_Icc_left hr_min)) hdiff_le s hs_m
    dsimp only [RHS, C_head, Pi.sub_apply, Function.comp_apply] at h0; linarith
  intro s₀ hs₀_sub hne
  have hs₀_oo : s₀ ∈ Ioo r₁ r₂ := ⟨hr_min.trans_lt hs₀_sub.1, hs₀_sub.2⟩
  have hs₀_m : s₀ ∈ Icc r₁ r₂ := ⟨hs₀_oo.1.le, hs₀_oo.2.le⟩
  have hK_cancel : ∀ p : Vec2, glasseyKernelPlus p * (1 - relVelR p) = 1 * relVelTheta p :=
    fun p ↦ by
      rw [glasseyKernelPlus_apply, div_mul_cancel₀ _ (one_sub_relVelR_pos p).ne', one_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd_int := hasDerivAt_moving_lower_cone hr (F := F_src)
      (Fd := fun τ s ↦ derivWithin (F_src τ) (Icc r₁ r₂) s) hFsrc_cont hFsrc_dcont hd_Fsrc
      ht hs₀_oo hlt
    have hd_bdy : HasDerivAt (fun s ↦ charPlus Eθ B (t - s + r₁) r₁)
        (-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T) (t - s₀ + r₁)) s₀ := by
      set r_lo : ℝ := (r₁ + s₀) / 2
      set r_hi : ℝ := min r₂ ((s₀ + (t + r₁)) / 2)
      have hlo_lt : r_lo < s₀ := by dsimp [r_lo]; linarith [hs₀_oo.1]
      have hlt_hi : s₀ < r_hi := lt_min hs₀_oo.2 (by linarith)
      have hhi_cone : r_hi < t + r₁ := (min_le_right _ _).trans_lt (by linarith)
      have hcurve : MapsTo (fun s ↦ (t - s + r₁, r₁)) (Icc r_lo r_hi) (Icc 0 T ×ˢ Icc r₁ r₂) :=
        fun s hs ↦ ⟨⟨by linarith [hs.2, hhi_cone], by dsimp [r_lo] at hs; linarith [hs.1,
          hs₀_oo.1, ht.2]⟩, left_mem_Icc.mpr hr.le⟩
      have hγ₁ : HasDerivWithinAt (fun s : ℝ ↦ t - s + r₁) (-1) (Icc r_lo r_hi) s₀ := by
        simpa [id_eq] using (((hasDerivWithinAt_const s₀ (Icc r_lo r_hi) t).sub
          (hasDerivWithinAt_id s₀ (Icc r_lo r_hi))).add_const r₁).congr_deriv
          (show (0 : ℝ) - 1 = -1 by ring)
      exact ((hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hP_c1 hcurve ⟨hlo_lt.le, hlt_hi.le⟩
        hγ₁ (hasDerivWithinAt_const s₀ (Icc r_lo r_hi) r₁)).congr_deriv
        (by simp only [zero_mul, add_zero, neg_one_mul])).hasDerivAt
        (Icc_mem_nhds hlo_lt hlt_hi)
    have hev_eq : charPlus Eθ B t =ᶠ[𝓝 s₀] fun s ↦
        charPlus Eθ B (t - s + r₁) r₁ + ∫ τ in (t - s + r₁)..t, F_src τ (s - t + τ) := by
      filter_upwards [Ioo_mem_nhds hs₀_oo.1 (lt_min hs₀_oo.2 hlt)] with s hs
      have hf := hchar_eq t ht s ⟨hs.1.le, (hs.2.trans_le (min_le_left _ _)).le⟩
      rw [show charHitTimeLeft r₁ t s = t - s + r₁ by
          rw [charHitTimeLeft_apply, max_eq_right (by linarith [hs.2, min_le_right r₂ (t + r₁)])],
        show s - t + (t - s + r₁) = r₁ by ring] at hf
      exact hf
    have hd_full : HasDerivAt (charPlus Eθ B t)
        (derivWithin (charPlus Eθ B t) (Icc r₁ r₂) s₀) s₀ :=
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hP_c1 ht hs₀_m).hasDerivAt
        (Icc_mem_nhds hs₀_oo.1 hs₀_oo.2)
    have hdr_eq : derivWithin (charPlus Eθ B t) (Icc r₁ r₂) s₀ =
        (-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T) (t - s₀ + r₁) +
          F_src (t - s₀ + r₁) r₁) +
          ∫ τ in (t - s₀ + r₁)..t, derivWithin (F_src τ) (Icc r₁ r₂) (s₀ - t + τ) :=
      hd_full.unique (((hd_bdy.add hd_int).congr_of_eventuallyEq hev_eq).congr_deriv (by ring))
    have ht1_r : charHitTimeLeft r₁ t s₀ = t - s₀ + r₁ := by
      rw [charHitTimeLeft_apply, max_eq_right (by linarith)]
    have ht1_mem : t - s₀ + r₁ ∈ Icc 0 t := ⟨by linarith, by linarith [hs₀_oo.1]⟩
    have ht1_win : t - s₀ + r₁ ∈ Icc 0 (min t (max 0 (t - r_min + r₁))) :=
      ⟨ht1_mem.1, le_min ht1_mem.2
        (le_trans (by linarith [hs₀_sub.1]) (le_max_right 0 (t - r_min + r₁)))⟩
    have hcone_r : ∀ τ ∈ Icc (t - s₀ + r₁) t, s₀ + 1 * (τ - t) ∈ Icc r₁ r₂ := fun τ hτ ↦ by
      rw [show s₀ + 1 * (τ - t) = s₀ - t + τ by ring]
      exact radius_along_left_mem_Icc hs₀_m ⟨by rw [ht1_r]; exact hτ.1, hτ.2⟩
    have hb_est := glassey_bulk_ray_bound hr₁ hr hT hRp hC hMf hME hMB hdf hdE hdB
      contDiff_glasseyKernelPlus (by norm_num : (1 : ℝ) ^ 2 = 1) hK_cancel hker hv₁ hv₂ hm
      hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB ht ht1_mem hcone_r hM_EB
      (fun τ hτ ↦ (hEB_bd τ ⟨ht1_mem.1.trans hτ.1, hτ.2.trans ht.2⟩ _ (hcone_r τ hτ)).1)
    dsimp only at hb_est
    simp_rw [show ∀ τ, s₀ + 1 * (τ - t) = s₀ - t + τ by intro; ring] at hb_est
    have hQ_est : |-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T) (t - s₀ + r₁) +
        F_src (t - s₀ + r₁) r₁| ≤ max M_init M_bdy_plus :=
      (hbdy_bd (t - s₀ + r₁) ht1_win).trans (le_max_right _ _)
    have hlen_le : (t - (t - s₀ + r₁)) * K_const ≤ t * K_const :=
      mul_le_mul_of_nonneg_right (by linarith [ht1_mem.1]) hK_nn
    dsimp only [RHS, C_head]
    rw [hdr_eq, ht1_r]
    linarith [abs_add_le
      (-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T) (t - s₀ + r₁) +
        F_src (t - s₀ + r₁) r₁)
      (∫ τ in (t - s₀ + r₁)..t, derivWithin (F_src τ) (Icc r₁ r₂) (s₀ - t + τ))]
  · set r_lo : ℝ := max r₁ ((s₀ + (t + r₁)) / 2)
    have hr_gt_lo : r_lo < s₀ := max_lt hs₀_oo.1 (by linarith)
    have hcone_lt_lo : t + r₁ < r_lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hsub_Icc : Icc r_lo r₂ ⊆ Icc r₁ r₂ := Icc_subset_Icc_left (le_max_left _ _)
    have hbox : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r_lo r₂, s + (1 : ℝ) * (τ - t) ∈ Icc r₁ r₂ :=
      fun τ hτ s hs ↦ ⟨by linarith [hs.1, hcone_lt_lo, hτ.1], by linarith [hs.2, hτ.2]⟩
    have hinit_s₀ : s₀ - 1 * t ∈ Icc r₁ r₂ := ⟨by linarith [hgt], by linarith [hs₀_m.2, ht.1]⟩
    have hinit_s₀' : s₀ - t ∈ Icc r₁ r₂ := by simpa only [one_mul] using hinit_s₀
    have hbr := deriv_char_init_branch (M_bdy := M_bdy_plus) hr₁ hr hT hRp hC hMf hME hMB hdf hdE
      hdB hM_EB (by norm_num : (1 : ℝ) ^ 2 = 1) contDiff_glasseyKernelPlus hK_cancel hker hv₁ hv₂ hm
      hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB hEB_bd hP_c1 ht hs₀_oo hr_gt_lo
      hs₀_oo.2 hbox (by simpa only [one_mul] using hinit_bd (s₀ - t) hinit_s₀')
      (le_max_left _ _) fun s hs ↦ by
        have hf := hchar_eq t ht s (hsub_Icc hs)
        have ht1_eq : charHitTimeLeft r₁ t s = 0 := by
          rw [charHitTimeLeft_apply, max_eq_left (by linarith [hs.1, hcone_lt_lo])]
        rw [ht1_eq, add_zero] at hf
        simp_rw [one_mul, show ∀ τ, s + (τ - t) = s - t + τ by intro; ring]
        exact hf
    have ht1_r : charHitTimeLeft r₁ t s₀ = 0 := by
      rw [charHitTimeLeft_apply, max_eq_left (by linarith)]
    dsimp only [RHS, C_head, K_const]
    rw [ht1_r]
    simp_rw [show ∀ τ, s₀ + 1 * (τ - t) = s₀ - t + τ by intro; ring] at hbr
    exact sub_nonpos.mpr hbr

/-- Radial derivative bound for $P_-(t, r)$ across the incoming light-cone corner $r = r_2 - t$:
differentiating `charMinus_eq_charFormula_of_azimuthal` at interior points $r \in (r_1, r_{\max})
\setminus \{r_2 - t\}$, bounding the bulk cone integral via `glassey_bulk_ray_bound` ($\sigma =
-1$), and extending across endpoints and corners by continuity. -/
theorem deriv_charMinus_step_bound {r₁ r₂ T Rp C_ker Mf ME_in MB_in df dE_in dB_in M_EB
    M_init M_bdy_minus : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T) (hRp : 0 ≤ Rp) (hC : 0 ≤ C_ker)
    (hMf : 0 ≤ Mf) (hME : 0 ≤ ME_in) (hMB : 0 ≤ MB_in)
    (hdf : 0 ≤ df) (hdE : 0 ≤ dE_in) (hdB : 0 ≤ dB_in) (hM_EB : 0 ≤ M_EB)
    (hker : ∀ p : Vec2, ‖p‖ ≤ Rp →
      |glasseyKernelMinus p| ≤ C_ker ∧
      ∀ v ∈ ({vec2 1 0, vec2 0 1} : Set Vec2),
        |fderiv ℝ glasseyKernelMinus p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q * relVelTheta q) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q * (-relVelR q)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
          (MeasureTheory.lorentzFactor q * relVelTheta q ^ 2)) p v| ≤ C_ker ∧
        |fderiv ℝ (fun q ↦ glasseyKernelMinus q *
          (-(MeasureTheory.lorentzFactor q * relVelR q * relVelTheta q))) p v| ≤ C_ker)
    {Bext f₁_Er f₁_Eθ f₁_B f₂_Er f₂_Eθ f₂_B Eθ B : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → Vec2 → ℝ}
    (hv₁ : IsVlasovSolutionOn r₁ r₂ T Bext f₁ f₁_Er f₁_Eθ f₁_B)
    (hv₂ : IsVlasovSolutionOn r₁ r₂ T Bext f₂ f₂_Er f₂_Eθ f₂_B)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T (fun t r p ↦ f₁ t r p - f₂ t r p) Eθ B)
    (hsupp₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₁ t r p = 0)
    (hsupp₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f₂ t r p = 0)
    (hbd_f₁ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p| ≤ Mf)
    (hbd_df : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f₁ t r p - f₂ t r p| ≤ df)
    (hbd_E₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_Er t r| ≤ ME_in ∧ |f₂_Eθ t r| ≤ ME_in)
    (hbd_B₂ : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₂_B t r + Bext t r| ≤ MB_in)
    (hbd_dE : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      |f₁_Er t r - f₂_Er t r| ≤ dE_in ∧ |f₁_Eθ t r - f₂_Eθ t r| ≤ dE_in)
    (hbd_dB : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |f₁_B t r - f₂_B t r| ≤ dB_in)
    (hEB_bd : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |Eθ t r| ≤ M_EB ∧ |B t r| ≤ M_EB)
    (hinit_bd : ∀ s ∈ Icc r₁ r₂, |derivWithin (charMinus Eθ B 0) (Icc r₁ r₂) s| ≤ M_init)
    {t : ℝ} (ht : t ∈ Icc 0 T) {r_max : ℝ} (hr_max₁ : r₁ < r_max) (hr_max : r_max ≤ r₂)
    (hbdy_bd : ∀ s ∈ Icc 0 (min t (max 0 (t - r₂ + r_max))),
      |derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T) s -
        (B s r₂ - r₂ * angularCurrent (fun a b p ↦ f₁ a b p - f₂ a b p) s r₂)| ≤ M_bdy_minus) :
    ∀ r ∈ Icc r₁ r_max,
      |derivWithin (charMinus Eθ B t) (Icc r₁ r₂) r| ≤
        max M_init M_bdy_minus +
          2 * M_EB + 2 * r₂ * (2 * (Rp + 1)) ^ 2 * C_ker * df +
          t * (M_EB / r₁ + (2 * (Rp + 1)) ^ 2 * (C_ker + 2) * df +
            r₂ * (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
              (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))) +
          ∫ τ in charHitTimeRight r₂ t r..t, (1 / (2 * r₁)) *
            (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (r + t - τ)| +
              |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (r + t - τ)|) := by
  have hchar_eq := charMinus_eq_charFormula_of_azimuthal hr₁ hr hT hm
  have hFsrc_cont := continuousOn_source_azimuthal hr hT hm
  have hv₁_r := hv₁; have hv₂_r := hv₂; have hm_r := hm
  rw [isVlasovSolutionOn_def] at hv₁_r hv₂_r; rw [isAzimuthalMaxwellOn_def] at hm_r
  have hPm_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charMinus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm_r.1).sub (contDiffOn_snd.mul hm_r.2.1)
  let f_diff : ℝ → ℝ → Vec2 → ℝ := fun a b p ↦ f₁ a b p - f₂ a b p
  let F_src : ℝ → ℝ → ℝ := fun τ s ↦ B τ s - s * angularCurrent f_diff τ s
  obtain ⟨hd_Fsrc, hFsrc_dcont⟩ := continuousOn_deriv_Fsrc (f := f_diff) hr hT hRp
    (hv₁_r.1.sub hv₂_r.1) hm_r.2.1
    fun a ha b hb p hp ↦ by
      dsimp [f_diff]; rw [hsupp₁ a ha b hb p hp, hsupp₂ a ha b hb p hp, sub_self]
  have hr₂_pos : 0 < r₂ := hr₁.trans hr
  set K_const : ℝ := M_EB / r₁ + (2 * (Rp + 1)) ^ 2 * (C_ker + 2) * df +
    r₂ * (2 * (Rp + 1)) ^ 2 * (2 * C_ker *
      (Mf * (dE_in + dB_in) + (ME_in + MB_in + 1 / r₁) * df))
  have hK_nn : 0 ≤ K_const := by dsimp [K_const]; positivity
  set C_head : ℝ := max M_init M_bdy_minus +
    2 * M_EB + 2 * r₂ * (2 * (Rp + 1)) ^ 2 * C_ker * df + t * K_const
  let RHS : ℝ → ℝ := fun s ↦ C_head + ∫ τ in charHitTimeRight r₂ t s..t, (1 / (2 * r₁)) *
    (|derivWithin (charPlus Eθ B τ) (Icc r₁ r₂) (s + t - τ)| +
      |derivWithin (charMinus Eθ B τ) (Icc r₁ r₂) (s + t - τ)|)
  have hdrPm_cont : ContinuousOn (derivWithin (charMinus Eθ B t) (Icc r₁ r₂)) (Icc r₁ r₂) :=
    (continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hPm_c1).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
  have hRHS_cont : ContinuousOn RHS (Icc r₁ r₂) := by
    have ht2_cont : ContinuousOn (charHitTimeRight r₂ t) (Icc r₁ r₂) := by
      rw [charHitTimeRight_def]
      exact (continuous_const.max ((continuous_const.sub continuous_const).add
        continuous_id)).continuousOn
    simpa only [RHS, neg_one_mul, neg_sub, show ∀ s τ : ℝ, s + (t - τ) = s + t - τ from
        fun _ _ ↦ by ring] using
      continuousOn_char_D_rhs (σ := -1) (C_head := C_head) hr hT ht hm_r.1 hm_r.2.1 ht2_cont
        (fun s hs ↦ charHitTimeRight_mem_Icc ht.1 hs.2)
        (fun {s τ} hs hτ ↦ by
          rw [show s + (-1) * (τ - t) = s + t - τ by ring]
          exact radius_along_right_mem_Icc hs hτ)
  suffices hdiff_le : ∀ s ∈ Ioo r₁ r_max, s ≠ r₂ - t →
      |derivWithin (charMinus Eθ B t) (Icc r₁ r₂) s| - RHS s ≤ 0 by
    intro s hs_m
    have h0 := le_zero_on_Icc_of_interior_ne hr_max₁
      (((continuous_abs.comp_continuousOn hdrPm_cont).sub hRHS_cont).mono
        (Icc_subset_Icc_right hr_max)) hdiff_le s hs_m
    dsimp only [RHS, C_head, Pi.sub_apply, Function.comp_apply] at h0; linarith
  intro s₀ hs₀_sub hne
  have hs₀_oo : s₀ ∈ Ioo r₁ r₂ := ⟨hs₀_sub.1, hs₀_sub.2.trans_le hr_max⟩
  have hs₀_m : s₀ ∈ Icc r₁ r₂ := ⟨hs₀_oo.1.le, hs₀_oo.2.le⟩
  have hK_cancel : ∀ p : Vec2, glasseyKernelMinus p * (-1 - relVelR p) = (-1) * relVelTheta p :=
    fun p ↦ by
      rw [glasseyKernelMinus_apply, show -1 - relVelR p = -(1 + relVelR p) by ring,
        mul_neg, div_mul_cancel₀ _ (one_add_relVelR_pos p).ne']; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set r_hi : ℝ := min r₂ ((s₀ + (r₂ - t)) / 2)
    have hr_lt_hi : s₀ < r_hi := lt_min hs₀_oo.2 (by linarith)
    have hhi_lt_cone : r_hi < r₂ - t := (min_le_right _ _).trans_lt (by linarith)
    have hsub_Icc : Icc r₁ r_hi ⊆ Icc r₁ r₂ := Icc_subset_Icc_right (min_le_left _ _)
    have hbox : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r₁ r_hi, s + (-1 : ℝ) * (τ - t) ∈ Icc r₁ r₂ :=
      fun τ hτ s hs ↦ ⟨by linarith [hs.1, hτ.2], by linarith [hs.2, hhi_lt_cone, hτ.1]⟩
    have hinit_s₀ : s₀ - (-1 : ℝ) * t ∈ Icc r₁ r₂ :=
      ⟨by linarith [hs₀_m.1, ht.1], by linarith [hlt]⟩
    have hbr := deriv_char_init_branch (M_bdy := M_bdy_minus) hr₁ hr hT hRp hC hMf hME hMB hdf hdE
      hdB hM_EB (by norm_num : (-1 : ℝ) ^ 2 = 1) contDiff_glasseyKernelMinus hK_cancel hker hv₁ hv₂
      hm hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB hEB_bd hPm_c1 ht hs₀_oo hs₀_oo.1
      hr_lt_hi hbox
      (by simpa [neg_one_mul, sub_neg_eq_add] using hinit_bd (s₀ + t) (by simpa using hinit_s₀))
      (le_max_left _ _) fun s hs ↦ by
        have hf := hchar_eq t ht s (hsub_Icc hs)
        have ht2_eq : charHitTimeRight r₂ t s = 0 := by
          rw [charHitTimeRight_apply, max_eq_left (by linarith [hs.2, hhi_lt_cone])]
        rw [ht2_eq, sub_zero] at hf
        simpa [neg_one_mul, sub_neg_eq_add, add_sub_assoc] using hf
    have ht2_r : charHitTimeRight r₂ t s₀ = 0 := by
      rw [charHitTimeRight_apply, max_eq_left (by linarith)]
    dsimp only [RHS, C_head, K_const]
    rw [ht2_r]
    simpa [neg_one_mul, neg_sub, show ∀ τ : ℝ, s₀ + (t - τ) = s₀ + t - τ from fun _ ↦ by ring]
      using hbr
  · have hd_int := hasDerivAt_moving_lower_cone_minus hr (F := F_src)
      (Fd := fun τ s ↦ derivWithin (F_src τ) (Icc r₁ r₂) s) hFsrc_cont hFsrc_dcont hd_Fsrc
      ht hs₀_oo hgt
    have hd_bdy : HasDerivAt (fun s ↦ charMinus Eθ B (t - r₂ + s) r₂)
        (derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T) (t - r₂ + s₀)) s₀ := by
      set r_lo : ℝ := max r₁ ((s₀ + (r₂ - t)) / 2)
      set r_hi : ℝ := (s₀ + r₂) / 2
      have hlo_lt : r_lo < s₀ := max_lt hs₀_oo.1 (by linarith)
      have hlt_hi : s₀ < r_hi := by dsimp [r_hi]; linarith [hs₀_oo.2]
      have hlo_cone : r₂ - t < r_lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hcurve : MapsTo (fun s ↦ (t - r₂ + s, r₂)) (Icc r_lo r_hi) (Icc 0 T ×ˢ Icc r₁ r₂) :=
        fun s hs ↦ ⟨⟨by linarith [hs.1, hlo_cone], by dsimp [r_hi] at hs; linarith [hs.2,
          hs₀_oo.2, ht.2]⟩, right_mem_Icc.mpr hr.le⟩
      have hγ₁ : HasDerivWithinAt (fun s : ℝ ↦ t - r₂ + s) 1 (Icc r_lo r_hi) s₀ :=
        (((hasDerivWithinAt_const s₀ (Icc r_lo r_hi) (t - r₂)).add
          (hasDerivWithinAt_id s₀ (Icc r_lo r_hi))).congr_deriv (zero_add 1)).congr
          (fun _ _ ↦ rfl) rfl
      exact ((hasDerivWithinAt_comp_of_contDiffOn_prod hT hr hPm_c1 hcurve ⟨hlo_lt.le, hlt_hi.le⟩
        hγ₁ (hasDerivWithinAt_const s₀ (Icc r_lo r_hi) r₂)).congr_deriv
        (by simp only [zero_mul, add_zero, one_mul])).hasDerivAt
        (Icc_mem_nhds hlo_lt hlt_hi)
    have hev_eq : charMinus Eθ B t =ᶠ[𝓝 s₀] fun s ↦
        charMinus Eθ B (t - r₂ + s) r₂ + ∫ τ in (t - r₂ + s)..t, F_src τ (s + t - τ) := by
      filter_upwards [Ioo_mem_nhds (max_lt hs₀_oo.1 hgt) hs₀_oo.2] with s hs
      have hf := hchar_eq t ht s ⟨((le_max_left _ _).trans_lt hs.1).le, hs.2.le⟩
      rw [show charHitTimeRight r₂ t s = t - r₂ + s by
          rw [charHitTimeRight_apply, max_eq_right (by linarith [hs.1, le_max_right r₁ (r₂ - t)])],
        show s + t - (t - r₂ + s) = r₂ by ring] at hf
      exact hf
    have hd_full : HasDerivAt (charMinus Eθ B t)
        (derivWithin (charMinus Eθ B t) (Icc r₁ r₂) s₀) s₀ :=
      (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hPm_c1 ht hs₀_m).hasDerivAt
        (Icc_mem_nhds hs₀_oo.1 hs₀_oo.2)
    have hdr_eq : derivWithin (charMinus Eθ B t) (Icc r₁ r₂) s₀ =
        (derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T) (t - r₂ + s₀) -
          F_src (t - r₂ + s₀) r₂) +
          ∫ τ in (t - r₂ + s₀)..t, derivWithin (F_src τ) (Icc r₁ r₂) (s₀ + t - τ) :=
      hd_full.unique (((hd_bdy.add hd_int).congr_of_eventuallyEq hev_eq).congr_deriv (by ring))
    have ht2_r : charHitTimeRight r₂ t s₀ = t - r₂ + s₀ := by
      rw [charHitTimeRight_apply, max_eq_right (by linarith)]
    have ht2_mem : t - r₂ + s₀ ∈ Icc 0 t := ⟨by linarith, by linarith [hs₀_oo.2]⟩
    have ht2_win : t - r₂ + s₀ ∈ Icc 0 (min t (max 0 (t - r₂ + r_max))) :=
      ⟨ht2_mem.1, le_min ht2_mem.2
        (le_trans (by linarith [hs₀_sub.2]) (le_max_right 0 (t - r₂ + r_max)))⟩
    have hcone_r : ∀ τ ∈ Icc (t - r₂ + s₀) t, s₀ + (-1) * (τ - t) ∈ Icc r₁ r₂ := fun τ hτ ↦ by
      rw [show s₀ + (-1) * (τ - t) = s₀ + t - τ by ring]
      exact radius_along_right_mem_Icc hs₀_m ⟨by rw [ht2_r]; exact hτ.1, hτ.2⟩
    have hb_est := glassey_bulk_ray_bound hr₁ hr hT hRp hC hMf hME hMB hdf hdE hdB
      contDiff_glasseyKernelMinus (by norm_num : (-1 : ℝ) ^ 2 = 1) hK_cancel hker hv₁ hv₂ hm
      hsupp₁ hsupp₂ hbd_f₁ hbd_df hbd_E₂ hbd_B₂ hbd_dE hbd_dB ht ht2_mem hcone_r hM_EB
      (fun τ hτ ↦ (hEB_bd τ ⟨ht2_mem.1.trans hτ.1, hτ.2.trans ht.2⟩ _ (hcone_r τ hτ)).1)
    dsimp only at hb_est
    simp_rw [show ∀ τ, s₀ + (-1) * (τ - t) = s₀ + t - τ by intro; ring] at hb_est
    have hQ_est : |derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T) (t - r₂ + s₀) -
        F_src (t - r₂ + s₀) r₂| ≤ max M_init M_bdy_minus :=
      (hbdy_bd (t - r₂ + s₀) ht2_win).trans (le_max_right _ _)
    have hlen_le : (t - (t - r₂ + s₀)) * K_const ≤ t * K_const :=
      mul_le_mul_of_nonneg_right (by linarith [ht2_mem.1]) hK_nn
    dsimp only [RHS, C_head]
    rw [hdr_eq, ht2_r]
    linarith [abs_add_le
      (derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T) (t - r₂ + s₀) -
        F_src (t - r₂ + s₀) r₂)
      (∫ τ in (t - r₂ + s₀)..t, derivWithin (F_src τ) (Icc r₁ r₂) (s₀ + t - τ))]

/-- Boundary reflection identity eliminating $\partial_t B^b$ at $r_1$ and $r_2$ via
$P_+(s, r_i) + P_-(s, r_i) = 2 r_i E_\theta(s, r_i)$ and the azimuthal transport equations. -/
theorem boundary_reflection_char_eq {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hm : IsAzimuthalMaxwellOn r₁ r₂ T f Eθ B) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (-derivWithin (fun τ ↦ charPlus Eθ B τ r₁) (Icc 0 T) s +
        (B s r₁ - r₁ * angularCurrent f s r₁) =
      -2 * r₁ * derivWithin (fun τ ↦ Eθ τ r₁) (Icc 0 T) s +
        2 * (B s r₁ - r₁ * angularCurrent f s r₁) +
        derivWithin (charMinus Eθ B s) (Icc r₁ r₂) r₁) ∧
    (derivWithin (fun τ ↦ charMinus Eθ B τ r₂) (Icc 0 T) s -
        (B s r₂ - r₂ * angularCurrent f s r₂) =
      2 * r₂ * derivWithin (fun τ ↦ Eθ τ r₂) (Icc 0 T) s -
        2 * (B s r₂ - r₂ * angularCurrent f s r₂) +
        derivWithin (charPlus Eθ B s) (Icc r₁ r₂) r₂) := by
  have htr_m := charMinus_transport_eq_of_azimuthal hr₁ hr hT hm s hs r₁ (left_mem_Icc.mpr hr.le)
  have htr_p := charPlus_transport_eq_of_azimuthal hr₁ hr hT hm s hs r₂ (right_mem_Icc.mpr hr.le)
  rw [isAzimuthalMaxwellOn_def] at hm
  have hPp_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charPlus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm.1).add (contDiffOn_snd.mul hm.2.1)
  have hPm_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ charMinus Eθ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (contDiffOn_snd.mul hm.1).sub (contDiffOn_snd.mul hm.2.1)
  have hsum_dt : ∀ b ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ charPlus Eθ B τ b) (Icc 0 T) s +
        derivWithin (fun τ ↦ charMinus Eθ B τ b) (Icc 0 T) s =
        2 * b * derivWithin (fun τ ↦ Eθ τ b) (Icc 0 T) s := fun b hb ↦ by
    have hd_sum : HasDerivWithinAt (fun τ ↦ (2 * b) * Eθ τ b)
        (derivWithin (fun τ ↦ charPlus Eθ B τ b) (Icc 0 T) s +
          derivWithin (fun τ ↦ charMinus Eθ B τ b) (Icc 0 T) s) (Icc 0 T) s :=
      ((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hPp_c1 hs hb).add
        (hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hPm_c1 hs hb)).congr
        (fun τ _ ↦ ((charPlus_add_charMinus Eθ B τ b).trans (by ring)).symm)
        (((charPlus_add_charMinus Eθ B s b).trans (by ring)).symm)
    exact (hd_sum.derivWithin (uniqueDiffOn_Icc hT s hs)).symm.trans
      (((hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hm.1 hs hb).const_mul
        (2 * b)).derivWithin (uniqueDiffOn_Icc hT s hs))
  have h1 := hsum_dt r₁ (left_mem_Icc.mpr hr.le)
  have h2 := hsum_dt r₂ (right_mem_Icc.mpr hr.le)
  exact ⟨by linarith, by linarith⟩


end Papers.arxiv_2111_04583

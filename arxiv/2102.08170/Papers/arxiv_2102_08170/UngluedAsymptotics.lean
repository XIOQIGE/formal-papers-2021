module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08170.ShellClosure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Divergence and Non-Flatness of Unglued Exterior Solutions

Formalizes the Section 2 asymptotic non-flatness properties (`arXiv:2102.08170v1`, lines 187–188)
of the unglued `(k = 0, l = 1 / 2, E₀ = 1)` global exterior shell solution
`(shellMuSol M₀ L₀, shellMassSol M₀ L₀, shellLamSol M₀ L₀)` for `0 ≤ M₀` and `L₀ > 27 M₀²`:

- `tendsto_shellMuSol_atTop`: `shellMuSol M₀ L₀ r → ∞` as `r → ∞`.
- `not_exists_eventually_vacuum_unglued`: without Schwarzschild exterior gluing, the matter density
  cannot remain identically zero on `[R₂, ∞)` for any `R₂ ≥ R₀`.
- `not_isAsymptoticallyFlat_unglued`: no constant gauge shift `μ(r) - c` of the unglued solution is
  asymptotically flat.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Section 2, lines 187–188).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section UngluedNonFlatness

private theorem pos_of_gt_crit' {M₀ L₀ : ℝ}
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) : 0 < L₀ := by
  rw [criticalAngularMomentum_def] at hL₀
  nlinarith [sq_nonneg M₀]

private theorem continuousOn_polytropicRhoZeroHalf_Icc {L₀ a b : ℝ} (hL₀ : 0 < L₀)
    (ha : 0 < a) {μ : ℝ → ℝ} (hμ : ContinuousOn μ (Icc a b)) :
    ContinuousOn (polytropicRhoZeroHalf 1 L₀ μ) (Icc a b) := by
  let τ : ℝ → ℝ := fun s ↦ s * 1 * Real.exp (-μ s) / Real.sqrt L₀
  have hτ : ContinuousOn τ (Icc a b) :=
    ((continuousOn_id.mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn hμ.neg)).div_const _
  have hden : ∀ s ∈ Icc a b, 60 * τ s ^ 5 ≠ 0 := fun s hs ↦ by
    have hτp : 0 < τ s := div_pos
      (mul_pos (mul_pos (lt_of_lt_of_le ha hs.1) zero_lt_one) (Real.exp_pos _))
      (Real.sqrt_pos.mpr hL₀)
    positivity
  have h1 : ContinuousOn (fun s ↦ Real.pi ^ 2 * 1 ^ 5 * s * Real.exp (-5 * μ s)) (Icc a b) :=
    (continuousOn_const.mul continuousOn_id).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hμ))
  have h2 : ContinuousOn (fun s ↦ (max (τ s - 1) 0) ^ 2) (Icc a b) :=
    ((hτ.sub continuousOn_const).sup continuousOn_const).pow 2
  have h3 : ContinuousOn
      (fun s ↦ 4 * (3 * τ s ^ 3 + 6 * τ s ^ 2 + 4 * τ s + 2) / (60 * τ s ^ 5)) (Icc a b) :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      4 * (3 * y ^ 3 + 6 * y ^ 2 + 4 * y + 2)).comp_continuousOn hτ).div
      (continuousOn_const.mul (hτ.pow 5)) hden
  refine (h1.mul (h2.mul h3)).congr fun s hs ↦ ?_
  have hs_pos := lt_of_lt_of_le ha hs.1
  dsimp only [Pi.mul_apply, τ]
  rw [polytropicRhoZeroHalf_eq_separable zero_lt_one hL₀ μ hs_pos]
  ring

private theorem intervalIntegrable_r2_rho {M₀ L₀ a b c : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (ha : innerShellRadius M₀ L₀ ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    IntervalIntegrable (fun s ↦ s ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s)
      volume a b := by
  have hL₀_pos := pos_of_gt_crit' hL₀
  have hR₀_pos := innerShellRadius_pos hM₀ hL₀
  have hρ_cont := continuousOn_polytropicRhoZeroHalf_Icc hL₀_pos hR₀_pos
    ((continuousOn_shellMuSol hM₀ hL₀).mono fun _ h ↦ h.1 :
      ContinuousOn _ (Icc (innerShellRadius M₀ L₀) c))
  exact ((continuousOn_pow 2).mul
    (hρ_cont.mono (Icc_subset_Icc ha hbc))).intervalIntegrable_of_Icc hab

/-- Section 2 (lines 187–188): for any `0 ≤ M₀` and `L₀ > 27 M₀²`, the unglued global solution
`shellMuSol M₀ L₀ r → ∞` as `r → ∞`. -/
theorem tendsto_shellMuSol_atTop {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    Tendsto (shellMuSol M₀ L₀) atTop atTop := by
  set R₀ := innerShellRadius M₀ L₀
  have hL₀_pos := pos_of_gt_crit' hL₀
  have hR₀_pos := innerShellRadius_pos hM₀ hL₀
  rw [tendsto_atTop_atTop]
  by_contra! h_not
  obtain ⟨B, hB⟩ := h_not
  have hμ_le : ∀ r ≥ R₀, shellMuSol M₀ L₀ r ≤ B := fun r hr ↦ by
    obtain ⟨r', hr'_ge, hr'_lt⟩ := hB (max r R₀)
    linarith [monotoneOn_shellMuSol hM₀ hL₀ hr (hr.trans ((le_max_left r R₀).trans hr'_ge))
      ((le_max_left r R₀).trans hr'_ge)]
  set c₀ := Real.exp (-B) / Real.sqrt L₀
  have hc₀_pos : 0 < c₀ := by positivity
  set r_cut := max R₀ (2 / c₀)
  have hr_cut_ge : R₀ ≤ r_cut := le_max_left _ _
  have hr_cut_pos : 0 < r_cut := lt_of_lt_of_le hR₀_pos hr_cut_ge
  set C := 4 * Real.pi * (Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20)
  have hC_pos : 0 < C := by positivity
  have h_rho_ge : ∀ r ≥ r_cut,
      (Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * r ≤
        polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hr_cut_pos hr
    have ht_ge_cr : c₀ * r ≤ r * 1 * Real.exp (-shellMuSol M₀ L₀ r) / Real.sqrt L₀ := by
      have hexp := Real.exp_le_exp.mpr (neg_le_neg (hμ_le r (hr_cut_ge.trans hr)))
      calc c₀ * r = (r * Real.exp (-B)) / Real.sqrt L₀ := by
            dsimp only [c₀]
            ring
        _ ≤ _ := by
            gcongr
            linarith [mul_one r]
    have ht_ge2 : 2 ≤ r * 1 * Real.exp (-shellMuSol M₀ L₀ r) / Real.sqrt L₀ := by
      have h2 := (div_le_iff₀ hc₀_pos).mp ((le_max_right _ _).trans hr)
      linarith
    have hnot : ¬ r * 1 * Real.exp (-shellMuSol M₀ L₀ r) ≤ Real.sqrt L₀ := fun hle ↦ by
      linarith [(div_le_one (Real.sqrt_pos.mpr hL₀_pos)).mpr hle]
    rw [polytropicRhoZeroHalf_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    set t := r * 1 * Real.exp (-shellMuSol M₀ L₀ r) / Real.sqrt L₀
    have h1 : t ^ 2 / 4 ≤ (t - 1) ^ 2 := by nlinarith
    have h2 : t ^ 3 / 5 ≤ (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15 := by linarith [sq_nonneg t]
    have hpow : r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) = (Real.sqrt L₀) ^ 5 / r ^ 4 := by
      have hL1 : L₀ ^ ((5 : ℝ) / 2) = (Real.sqrt L₀) ^ 5 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L₀ ^ ((1 : ℝ) / 2)) 5,
          ← Real.rpow_mul hL₀_pos.le]
        norm_num
      have hL2 : (r ^ 2) ^ ((5 : ℝ) / 2) = r ^ 5 := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 5]
        norm_num
      rw [Real.div_rpow hL₀_pos.le (sq_nonneg r), hL1, hL2]
      field_simp [hr_pos.ne']
    rw [mul_assoc (Real.pi ^ 2) r, hpow]
    have hfac_ge : (c₀ * r) ^ 5 / 20 ≤
        (t - 1) ^ 2 * ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15) :=
      calc (c₀ * r) ^ 5 / 20 ≤ t ^ 5 / 20 := by gcongr
        _ = (t ^ 2 / 4) * (t ^ 3 / 5) := by ring
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * r
        = Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / r ^ 4) * ((c₀ * r) ^ 5 / 20) := by
          field_simp [hr_pos.ne']
      _ ≤ Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / r ^ 4) *
            ((t - 1) ^ 2 * ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15)) := by gcongr
      _ = _ := by ring
  set R_big := max (2 * r_cut) (max 1 (8 / C))
  have h2r_le : 2 * r_cut ≤ R_big := le_max_left _ _
  have hR_half_ge : r_cut ≤ R_big / 2 := by linarith
  have hR0_half_le : R₀ ≤ R_big / 2 := hr_cut_ge.trans hR_half_ge
  have hR_big_ge : R_big / 2 ≤ R_big := by linarith
  have hR_big_pos : 0 < R_big := by linarith
  have hm_eq := shellMassSol_eq_hawkingMass hM₀ hL₀ (hR0_half_le.trans hR_big_ge)
  rw [hawkingMass_def] at hm_eq
  have hint1 := intervalIntegrable_r2_rho hM₀ hL₀ le_rfl hR0_half_le hR_big_ge
  have hint2 := intervalIntegrable_r2_rho hM₀ hL₀ hR0_half_le hR_big_ge le_rfl
  have hint1_nn : 0 ≤ ∫ s in R₀..(R_big / 2),
      s ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s :=
    intervalIntegral.integral_nonneg hR0_half_le fun s hs ↦ mul_nonneg (sq_nonneg s)
      (polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le _ (lt_of_lt_of_le hR₀_pos hs.1).le)
  have hint2_ge : (R_big / 2) *
      ((Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * (R_big / 2) ^ 3) ≤
      ∫ s in (R_big / 2)..R_big, s ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s := by
    have hconst : ∫ _ in (R_big / 2)..R_big,
        (Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * (R_big / 2) ^ 3 =
        (R_big / 2) * ((Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * (R_big / 2) ^ 3) := by
      simp [intervalIntegral.integral_const]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hR_big_ge intervalIntegrable_const hint2
      fun s hs ↦ ?_
    have h1 := h_rho_ge s (hR_half_ge.trans hs.1)
    have hs3 : (R_big / 2) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by positivity) hs.1 3
    calc (Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * (R_big / 2) ^ 3
        ≤ (Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * s ^ 3 := by gcongr
      _ = s ^ 2 * ((Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
  have hm_ge : (C / 16) * R_big ^ 4 ≤ shellMassSol M₀ L₀ R_big := by
    rw [hm_eq, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hprod : (C / 16) * R_big ^ 4 = 4 * Real.pi * ((R_big / 2) *
        ((Real.pi ^ 2 * (Real.sqrt L₀) ^ 5 * c₀ ^ 5 / 20) * (R_big / 2) ^ 3)) := by
      dsimp only [C]
      ring
    linarith [mul_le_mul_of_nonneg_left hint2_ge (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hint1_nn]
  have hcomp_ge : 1 ≤ 2 * shellMassSol M₀ L₀ R_big / R_big := by
    have h1_le : 1 ≤ R_big := le_trans (le_max_left _ _) (le_max_right _ _)
    have h8_le : 8 / C ≤ R_big := le_trans (le_max_right _ _) (le_max_right _ _)
    have hR3 : R_big ≤ R_big ^ 3 := by
      have : 1 ≤ R_big ^ 2 := one_le_pow₀ h1_le
      nlinarith
    have hC8 : 8 ≤ C * R_big ^ 3 := by
      have hmul : 8 ≤ R_big * C := (div_le_iff₀ hC_pos).mp h8_le
      nlinarith [mul_le_mul_of_nonneg_left hR3 hC_pos.le]
    have hge1 : R_big / 2 ≤ shellMassSol M₀ L₀ R_big := by nlinarith
    rw [one_le_div hR_big_pos]
    linarith
  linarith [shellMassSol_compactness_lt hM₀ hL₀ R_big (hR0_half_le.trans hR_big_ge)]

/-- Section 2 (lines 187–188): without Schwarzschild gluing at `R₁`, matter cannot remain
identically zero on `[R₂, ∞)` for any `R₂ ≥ R₀`. -/
theorem not_exists_eventually_vacuum_unglued {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    ¬ ∃ R₂ ≥ innerShellRadius M₀ L₀,
      ∀ r ≥ R₂, polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r = 0 := by
  rintro ⟨R₂, hR₂_ge, hzero⟩
  set R₀ := innerShellRadius M₀ L₀
  have hL₀_pos := pos_of_gt_crit' hL₀
  have hR₀_pos := innerShellRadius_pos hM₀ hL₀
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₀_pos hR₂_ge
  have hμ_le_B : ∀ r ≥ R₂, shellMuSol M₀ L₀ r ≤ shellMuSol M₀ L₀ R₂ + 4 := fun r hr ↦ by
    have hm_R₂_nn := le_trans hM₀ (shellMassSol_ge_M₀ hM₀ hL₀ hR₂_ge)
    have hcomp_R₂ := shellMassSol_compactness_lt hM₀ hL₀ R₂ hR₂_ge
    have hderiv_le : ∀ s ∈ Ioo R₂ r,
        deriv (shellMuSol M₀ L₀) s ≤ 9 * shellMassSol M₀ L₀ R₂ / s ^ 2 := fun s hs ↦ by
      have hs_ge_R₀ : R₀ ≤ s := hR₂_ge.trans hs.1.le
      have hs_pos : 0 < s := lt_trans hR₂_pos hs.1
      have hms : shellMassSol M₀ L₀ s = shellMassSol M₀ L₀ R₂ := by
        have hm1 := shellMassSol_eq_hawkingMass hM₀ hL₀ hR₂_ge
        have hm2 := shellMassSol_eq_hawkingMass hM₀ hL₀ hs_ge_R₀
        have hint1 := intervalIntegrable_r2_rho hM₀ hL₀ le_rfl hR₂_ge hs.1.le
        have hint2 := intervalIntegrable_r2_rho hM₀ hL₀ hR₂_ge hs.1.le le_rfl
        have hint2_z :
            ∫ t in R₂..s, t ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) t = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ by
            rw [uIcc_of_le hs.1.le] at ht
            rw [hzero t ht.1, mul_zero]]
          exact intervalIntegral.integral_zero
        rw [hm2, hm1, hawkingMass_def, hawkingMass_def,
          ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hint2_z, add_zero]
      have hp_zero : polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s = 0 := by
        have hρ0 := hzero s hs.1.le
        rw [polytropicRhoZeroHalf_def] at hρ0
        split_ifs at hρ0 with hle
        · exact polytropicPressZeroHalf_eq_zero_of_le hle
        · exfalso
          have ht_gt1 := (one_lt_div (Real.sqrt_pos.mpr hL₀_pos)).mpr (lt_of_not_ge hle)
          have hLpos : 0 < (L₀ / s ^ 2) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
          have ht1 := sub_pos.mpr ht_gt1
          set t := s * 1 * Real.exp (-shellMuSol M₀ L₀ s) / Real.sqrt L₀
          have ht_pos : 0 < t := by linarith
          linarith [show 0 < Real.pi ^ 2 * s * (L₀ / s ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 2 *
            ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15) by positivity]
      have hden_ge : 1 / 9 < 1 - 2 * shellMassSol M₀ L₀ R₂ / s := by
        have h1 := div_le_div_of_nonneg_left hm_R₂_nn hR₂_pos hs.1.le
        linarith [show 2 * (shellMassSol M₀ L₀ R₂ / R₂) = 2 * shellMassSol M₀ L₀ R₂ / R₂ by ring,
          show 2 * (shellMassSol M₀ L₀ R₂ / s) = 2 * shellMassSol M₀ L₀ R₂ / s by ring]
      rw [(hasDerivAt_shellMuSol hM₀ hL₀ (lt_of_le_of_lt hR₂_ge hs.1)).deriv, hp_zero, mul_zero,
        add_zero, hms, div_le_iff₀ (by linarith)]
      have h0 : 0 ≤ shellMassSol M₀ L₀ R₂ / s ^ 2 := by positivity
      linarith [show (9 * shellMassSol M₀ L₀ R₂ / s ^ 2) * (1 - 2 * shellMassSol M₀ L₀ R₂ / s) =
        9 * (1 - 2 * shellMassSol M₀ L₀ R₂ / s) * (shellMassSol M₀ L₀ R₂ / s ^ 2) by ring,
        mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 9 * (1 - 2 * shellMassSol M₀ L₀ R₂ / s)) h0]
    rcases eq_or_lt_of_le hr with rfl | hgt
    · linarith
    · let F : ℝ → ℝ := fun t ↦ shellMuSol M₀ L₀ t + 9 * shellMassSol M₀ L₀ R₂ / t
      have hF_cont : ContinuousOn F (Icc R₂ r) :=
        ((continuousOn_shellMuSol hM₀ hL₀).mono fun _ (h : _ ∈ Icc R₂ r) ↦ hR₂_ge.trans h.1).add
          (continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le hR₂_pos ht.1).ne')
      have hd_F : ∀ s ∈ Ioo R₂ r, HasDerivAt F
          (deriv (shellMuSol M₀ L₀) s + 9 * shellMassSol M₀ L₀ R₂ * (-(s ^ 2)⁻¹)) s :=
        fun s hs ↦ by
          have hs_pos : 0 < s := lt_trans hR₂_pos hs.1
          have hμ_d := hasDerivAt_shellMuSol hM₀ hL₀ (lt_of_le_of_lt hR₂_ge hs.1)
          convert hμ_d.differentiableAt.hasDerivAt.add
            ((hasDerivAt_inv hs_pos.ne').const_mul (9 * shellMassSol M₀ L₀ R₂)) using 1
          ext t
          simp [F, div_eq_mul_inv]
      have hF_le : F r ≤ F R₂ := antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv F)
        (convex_Icc R₂ r) hF_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hd_F s hs).deriv]
          exact (hd_F s hs).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hd_F s hs).deriv]
          linarith [hderiv_le s hs, show 9 * shellMassSol M₀ L₀ R₂ * (-(s ^ 2)⁻¹) =
            -(9 * shellMassSol M₀ L₀ R₂ / s ^ 2) by ring])
        (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
      dsimp only [F] at hF_le
      have hr_pos : 0 < r := lt_trans hR₂_pos hgt
      have h1 : 9 * shellMassSol M₀ L₀ R₂ / R₂ - 9 * shellMassSol M₀ L₀ R₂ / r ≤
          9 * shellMassSol M₀ L₀ R₂ / R₂ :=
        sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) hm_R₂_nn) hr_pos.le)
      have h92 :
          9 * shellMassSol M₀ L₀ R₂ / R₂ = (9 / 2) * (2 * shellMassSol M₀ L₀ R₂ / R₂) := by ring
      linarith
  obtain ⟨r, hr⟩ := tendsto_atTop_atTop.mp (tendsto_shellMuSol_atTop hM₀ hL₀)
    (shellMuSol M₀ L₀ R₂ + 5)
  linarith [hμ_le_B (max r R₂) (le_max_right _ _), hr (max r R₂) (le_max_left _ _)]

/-- Section 2 (lines 187–188): no constant shift `μ(r) - c` of the unglued solution is
asymptotically flat. -/
theorem not_isAsymptoticallyFlat_unglued {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (c : ℝ) :
    ¬ IsAsymptoticallyFlat (fun r ↦ shellMuSol M₀ L₀ r - c) (shellLamSol M₀ L₀) := by
  intro hflat
  rw [isAsymptoticallyFlat_iff] at hflat
  have h2 : Tendsto (shellMuSol M₀ L₀) atTop (𝓝 c) := by simpa using hflat.2.add_const c
  obtain ⟨r, hr⟩ := ((h2.eventually (eventually_lt_nhds (by linarith : c < c + 1))).and
    ((tendsto_shellMuSol_atTop hM₀ hL₀).eventually (eventually_ge_atTop (c + 2)))).exists
  linarith [hr.1, hr.2]

end UngluedNonFlatness

end Papers.arxiv_2102_08170

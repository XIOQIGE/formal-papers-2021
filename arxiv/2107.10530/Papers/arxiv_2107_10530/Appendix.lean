module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.AppendixAlphaLt
public import Papers.arxiv_2107_10530.ConvexitySufficiency
public import Papers.arxiv_2107_10530.ExamplesOtherGlobal

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix Counterexamples, Convex-Concave Sharp Profiles, and A Posteriori Threshold Remarks

Completes Appendix A of Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection
reaction equations with sign-changing diffusivity and bistable reaction term*
(`arXiv:2107.10530v1`), verified under standard Lean axioms:

1. **Counterexamples to Proposition A.1 `(c)` (`L1939–1948`) and Remark A.1 (`L2145`)**:
   `prop_reg_alpha_lt_printed_swap_counterexample` and
   `prop_reg_alpha_lt_extremal_beta_counterexample`.
2. **Corollary A.1 (``, `L2119–2137`)**: `cor_slope_alpha`,
   `cor_slope_alpha_of_differentiableAt`, and `cor_slope_alpha_witness`.
3. **Remark A.1 (`L2140–2149`)**: `rem_appendix_thresholds_of_infinite_slopes`,
   `rem_appendix_exOtherGlobal_thresholds_eq_zero`, and
   `rem_appendix_example1_critSpeedC11_eq_zero`.

## Formalization notes

See `Papers/arxiv_2107_10530/README.md` (`## Formalization Notes`) for full documentation of the
`L1933`/`L1939–1948` and `L2145` discrepancies witnessed and repaired here.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Counterexamples for Proposition A.1 `(c)` and Remark A.1 -/

section CounterexamplesAlphaLtGamma

private lemma redSol_apply_gamma_le_betaLeft {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hc31 : (c : EReal) < critSpeedC31 f D g α γ)
    (hz : IsFirstOrderRedSol f D g α c z) (hzγ_pos : 0 < z γ) :
    z γ ≤ betaLeft f D g α γ c := by
  obtain ⟨_, hfam⟩ := (lem_c6_left hs hαγ).2 hc31
  have hz_mid : IsProblem6LeftSol f D g α γ c z := isProblem6LeftSol_iff.mpr
    ⟨hz.1.mono (Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le),
      fun _ h ↦ hz.2.2.1 _ ⟨h.1, h.2.trans hs.reaction.gamma_lt_one⟩, hz.2.2.2.2.1,
      fun t ht ↦ hz.2.2.2.2.2.2 t ⟨⟨hs.diffusivity.alpha_pos.trans ht.1,
        ht.2.trans hs.reaction.gamma_lt_one⟩, ht.1.ne'⟩⟩
  refine (hfam (z γ) hzγ_pos).mp ⟨z, hz_mid, rfl, fun w hw hwγ ↦ ?_⟩
  have hq₁p := Dg_pos_mid_lt hs
  have h := ODE.eqOn_Icc_of_right_eq
    ((neg_negSol_iff hαγ).mpr ⟨(isProblem6LeftSol_iff.mp hw).1,
      (isProblem6LeftSol_iff.mp hw).2.1, (isProblem6LeftSol_iff.mp hw).2.2.2⟩)
    ((neg_negSol_iff hαγ).mpr ⟨(isProblem6LeftSol_iff.mp hz_mid).1,
      (isProblem6LeftSol_iff.mp hz_mid).2.1, (isProblem6LeftSol_iff.mp hz_mid).2.2.2⟩)
    (fun _ hp ↦ (hq₁p _ hp).le) (by simp [hwγ])
  exact fun x hx ↦ by have hpt := h hx; dsimp at hpt; linarith

/-- **Counterexample to the printed `φ'(ξ_α^+)` / `φ'(ξ_α^-)` swap in Proposition A.1 `(c)(iii)`
(`L1939–1942`)**: an explicit polynomial-reaction system with `α = 1/3 < γ = 2/3` and `c = 0`
satisfying `0 = critSpeedC11 < critSpeedC31`, where every wavefront `φ` at speed `0` with reduced
profile `z` satisfies `φ'(ξ_α^+) = -1/3 < -2/9 = φ'(ξ_α^-)`, the opposite of the printed ordering
`φ'(ξ_α^+) > φ'(ξ_α^-)`. -/
theorem prop_reg_alpha_lt_printed_swap_counterexample :
    let α : ℝ := 1 / 3
    let γ : ℝ := 2 / 3
    let D : ℝ → ℝ := fun φ ↦ 1 / 3 - φ
    let g : ℝ → ℝ := fun φ ↦ φ * (1 - φ) * (φ - 2 / 3)
    let h : ℝ → ℝ := fun φ ↦
      if φ ≤ 1 / 3 then (2 * φ - 1 / 3) - (1 - φ) * (φ - 2 / 3)
      else (1 / 3) * (4 / 3 - 2 * φ) - 3 * φ * (φ - 2 / 3)
    let f : ℝ → ℝ := fun φ ↦ ∫ s in (0 : ℝ)..φ, h s
    IsSignChangingBistableSystem f D g α γ ∧
      critSpeedC11 f D g α γ = 0 ∧
      (0 : EReal) < critSpeedC31 f D g α γ ∧
      ∃ φ : ℝ → ℝ, ∃ ξ_α : ℝ,
        IsWavefront f D g 0 φ ∧ φ ξ_α = α ∧
        HasDerivWithinAt φ (-1 / 3) (Ici ξ_α) ξ_α ∧
        HasDerivWithinAt φ (-2 / 9) (Iic ξ_α) ξ_α ∧
        (-1 / 3 : ℝ) < -2 / 9 := by
  intro α γ D g h f
  have hh_cont : Continuous h := by
    refine Continuous.if_le (by continuity) (by continuity) continuous_id continuous_const ?_
    intro φ hφ; subst hφ; norm_num
  obtain ⟨hf_flux, hdw⟩ := isConvectionFlux_of_integral hh_cont.continuousOn
  have hs : IsSignChangingBistableSystem f D g α γ :=
    ⟨hf_flux,
      isSignChangingDiffusivity_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
        (contDiff_const.sub contDiff_id).contDiffOn,
        fun _ hp ↦ by dsimp [D, α] at *; linarith [hp.2],
        fun _ hp ↦ by dsimp [D, α] at *; linarith [hp.1]⟩,
      isBistableReaction_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
        (by continuity : Continuous g).continuousOn,
        fun _ hp ↦ mul_neg_of_pos_of_neg
          (mul_pos hp.1 (by dsimp [γ] at hp; linarith [hp.2]))
          (by dsimp [γ] at hp; linarith [hp.2]),
        fun _ hp ↦ mul_pos
          (mul_pos (by dsimp [γ] at hp; linarith [hp.1]) (by linarith [hp.2]))
          (by dsimp [γ] at hp; linarith [hp.1]),
        by dsimp [g]; ring, by dsimp [g, γ]; ring, by dsimp [g]; ring⟩⟩
  let z : ℝ → ℝ := fun φ ↦ if φ ≤ 1 / 3 then φ * (φ - 1 / 3) else (1 / 3) * (φ - 1 / 3) * (1 - φ)
  have hz_cont : Continuous z := Continuous.if_le (by continuity) (by continuity) continuous_id
    continuous_const fun φ hφ ↦ by subst hφ; norm_num
  have hz_sol : IsFirstOrderRedSol f D g α 0 z := by
    refine isFirstOrderRedSol_iff.mpr ⟨hz_cont.continuousOn, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_,
      by dsimp [z]; norm_num, by dsimp [z, α]; norm_num, by dsimp [z]; norm_num, fun φ hφ ↦ ?_⟩
    · dsimp [z]; rw [ite_eq_left hφ.2.le]
      exact mul_neg_of_pos_of_neg hφ.1 (by dsimp [α] at hφ; linarith [hφ.2])
    · dsimp [z]; rw [ite_eq_right (not_le.mpr hφ.1)]
      exact mul_pos (mul_pos (by norm_num) (by dsimp [α] at hφ; linarith [hφ.1]))
        (sub_pos.mpr hφ.2)
    · obtain ⟨h01, hne⟩ := hφ
      rw [hdw φ (Ioo_subset_Icc_self h01), sub_zero]
      rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
      · have hev : z =ᶠ[𝓝 φ] fun t ↦ t * (t - 1 / 3) :=
          eventually_of_mem (Iio_mem_nhds hlt) fun t (ht : t < 1 / 3) ↦ by
            dsimp only [z]; exact ite_eq_left ht.le
        have hd : HasDerivAt (fun t : ℝ ↦ t * (t - 1 / 3)) (2 * φ - 1 / 3) φ :=
          ((hasDerivAt_id' φ).mul ((hasDerivAt_id' φ).sub_const (1 / 3))).congr_deriv (by ring)
        refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
        dsimp only [h, z, D, g]
        have hlt' : φ ≤ 1 / 3 := by dsimp [α] at hlt; linarith
        rw [ite_eq_left hlt', ite_eq_left hlt',
          show (1 / 3 - φ) * (φ * (1 - φ) * (φ - 2 / 3)) / (φ * (φ - 1 / 3)) =
            -(1 - φ) * (φ - 2 / 3) by
            rw [div_eq_iff (mul_ne_zero h01.1.ne' (by dsimp [α] at hlt; linarith))]; ring]
        ring
      · have hev : z =ᶠ[𝓝 φ] fun t ↦ (1 / 3) * (t - 1 / 3) * (1 - t) :=
          eventually_of_mem (Ioi_mem_nhds hgt) fun t (ht : 1 / 3 < t) ↦ by
            dsimp only [z]; exact ite_eq_right (not_le.mpr ht)
        have hd : HasDerivAt (fun t : ℝ ↦ (1 / 3) * (t - 1 / 3) * (1 - t))
            ((1 / 3) * (4 / 3 - 2 * φ)) φ :=
          ((((hasDerivAt_id' φ).sub_const (1 / 3)).const_mul (1 / 3)).mul
            ((hasDerivAt_id' φ).const_sub 1)).congr_deriv (by ring)
        refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
        dsimp only [h, z, D, g]
        have hgt' : ¬ φ ≤ 1 / 3 := by dsimp [α] at hgt; linarith
        rw [ite_eq_right hgt', ite_eq_right hgt',
          show (1 / 3 - φ) * (φ * (1 - φ) * (φ - 2 / 3)) / ((1 / 3) * (φ - 1 / 3) * (1 - φ)) =
            -3 * φ * (φ - 2 / 3) by
            rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num)
              (by dsimp [α] at hgt; linarith)) (sub_pos.mpr h01.2).ne')]; ring]
        ring
  have hαγ : α < γ := by dsimp [α, γ]; norm_num
  have hnec := prop3_necessity hs hαγ hz_sol
  have hc11_ge : (0 : EReal) ≤ critSpeedC11 f D g α γ := hnec.2.trans (min_le_left _ _)
  have hc31_ge : (0 : EReal) ≤ critSpeedC31 f D g α γ := hnec.2.trans (min_le_right _ _)
  have hhα : derivWithin f (Icc 0 1) α = 5 / 9 := by
    rw [hdw α ⟨by dsimp [α]; norm_num, by dsimp [α]; norm_num⟩]; dsimp [h, α]; norm_num
  have hdD : deriv D α = -1 :=
    (((hasDerivAt_const α (1 / 3 : ℝ)).sub (hasDerivAt_id α)).congr_deriv (by ring)).deriv
  have hgα : g α = -2 / 27 := by dsimp [g, α]; norm_num
  have hs_plus : charRootAlphaPlus f D g α 0 = 1 / 3 := by
    rw [charRootAlphaPlus_apply, hhα, hdD, hgα, sub_zero,
      show (5 / 9 : ℝ) ^ 2 - 4 * -1 * (-2 / 27) = (1 / 9) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hs_minus : charRootAlphaMinus f D g α 0 = 2 / 9 := by
    rw [charRootAlphaMinus_apply, hhα, hdD, hgα, sub_zero,
      show (5 / 9 : ℝ) ^ 2 - 4 * -1 * (-2 / 27) = (1 / 9) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hz_left_lim : Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[<] α) (𝓝 (1 / 3)) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[<] α) (𝓝 (1 / 3)) := by
      dsimp [α]; exact continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < α)
    have hle : ρ ≤ 1 / 3 := hρ.le
    dsimp [z, α]; rw [ite_eq_left hle, mul_div_cancel_right₀ _ (sub_neg.mpr hρ).ne]
  have hz_right_lim : Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[>] α) (𝓝 (2 / 9)) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ (1 / 3) * (1 - ρ)) (𝓝[>] α) (𝓝 (2 / 9)) := by
      have hc : Continuous (fun ρ : ℝ ↦ (1 / 3) * (1 - ρ)) := by continuity
      exact ((hc.tendsto α).mono_left nhdsWithin_le_nhds).trans_eq (by dsimp [α]; norm_num)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : α < ρ)
    dsimp only [z, α] at hρ ⊢
    rw [ite_eq_right (not_le.mpr hρ), eq_div_iff (sub_pos.mpr hρ).ne']
    ring
  have hc11_eq : critSpeedC11 f D g α γ = 0 := by
    rcases lt_or_eq_of_le hc11_ge with hlt | heq
    · exfalso
      have hlim := (leftBranch_tendsto_div_sub_of_le hs hαγ.le
        (redSol_extract_left hs hz_sol)).1 hlt
      rw [hs_minus] at hlim
      have heq_lim := tendsto_nhds_unique hz_left_lim hlim
      norm_num at heq_lim
    · exact heq.symm
  obtain ⟨φ, hwf, hflux⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne hz_sol
  obtain ⟨ξ_α, hξ_α, huniq⟩ := existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf
  have hz_prime := hz_sol.toPrime hs.reaction.gamma_mem hαγ.le
  have hL_sl_direct : Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal))
      (𝓝[<] ξ_α) (𝓝 ((-2 / 9 : ℝ) : EReal)) := by
    have hD_lim : Tendsto (fun ρ ↦ D ρ / (ρ - α)) (𝓝[>] α) (𝓝 (-1)) := by
      rw [← hdD]
      exact (tendsto_D_div_sub_punctured hs.diffusivity).mono_left
        (nhdsWithin_mono α fun _ h ↦ (mem_Ioi.mp h).ne')
    have hq := hz_right_lim.div hD_lim (by norm_num)
    rw [show (2 / 9 : ℝ) / -1 = -2 / 9 by norm_num] at hq
    have hdiv_D : Tendsto (fun ρ ↦ z ρ / D ρ) (𝓝[>] α) (𝓝 (-2 / 9)) :=
      hq.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hs.diffusivity.alpha_lt_one] with ρ hρ
        exact div_div_div_cancel_right₀ (sub_pos.mpr hρ.1).ne' (z ρ) (D ρ))
    have hstrict_gt : ∀ ξ < ξ_α, α < φ ξ := fun ξ hξ ↦
      lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
        hξ.ne ((huniq ξ h.symm).trans (huniq ξ_α hξ_α).symm)
    exact wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt
      (tendsto_coe_ereal_iff_nhds.mpr hdiv_D)
  have hc31_gt : (0 : EReal) < critSpeedC31 f D g α γ := by
    rcases lt_or_eq_of_le hc31_ge with hlt | heq
    · exact hlt
    · exfalso
      have hL_sl := (wavefront_left_slope_alpha_lt hs hαγ hwf hξ_α hz_prime hflux).2 (Or.inl heq)
      rw [degenSlopeVal_of_lt (by rw [hdD]; norm_num), hgα, hs_minus,
        show (-2 / 27 : ℝ) / (2 / 9) = -1 / 3 by norm_num] at hL_sl
      have heq_sl := EReal.coe_eq_coe_iff.mp (tendsto_nhds_unique hL_sl hL_sl_direct)
      norm_num at heq_sl
  have hz_lt_β : z γ < betaLeft f D g α γ 0 := by
    have hzγ_pos : 0 < z γ := by dsimp [z, γ]; norm_num
    rcases lt_or_eq_of_le (redSol_apply_gamma_le_betaLeft hs hαγ hc31_gt hz_sol hzγ_pos) with
      hlt | heq_β
    · exact hlt
    · exfalso
      have hL_sl := (wavefront_left_slope_alpha_lt hs hαγ hwf hξ_α hz_prime hflux).2
        (Or.inr ⟨hc31_gt, heq_β⟩)
      rw [degenSlopeVal_of_lt (by rw [hdD]; norm_num), hgα, hs_minus,
        show (-2 / 27 : ℝ) / (2 / 9) = -1 / 3 by norm_num] at hL_sl
      have heq_sl := EReal.coe_eq_coe_iff.mp (tendsto_nhds_unique hL_sl hL_sl_direct)
      norm_num at heq_sl
  have hR_sl := (wavefront_right_slope_alpha_lt hs hαγ hwf hξ_α).2 hc11_eq.symm
  rw [degenSlopeVal_of_lt (by rw [hdD]; norm_num), hgα, hs_minus,
    show (-2 / 27 : ℝ) / (2 / 9) = -1 / 3 by norm_num, tendsto_ereal_slope_nhdsGT_coe_iff] at hR_sl
  have hL_sl := ((wavefront_left_slope_alpha_lt hs hαγ hwf hξ_α hz_prime hflux).1 hc31_gt
    hz_lt_β).1
  rw [hgα, hs_plus, show (-2 / 27 : ℝ) / (1 / 3) = -2 / 9 by norm_num] at hL_sl
  exact ⟨hs, hc11_eq, hc31_gt, φ, ξ_α, hwf, hξ_α, hR_sl, hL_sl, by norm_num⟩

/-- **Counterexample to the `z(γ) = β₁(c)` omission in Proposition A.1 `(c)(iii)` (`L1939–1942`)
and Remark A.1 (`L2145`)**: in the global Example 6.3 system (`exOther2Global*`) at `α = 7/16`,
`γ = 1/2`, `σ = 1/2`, and speed `c = 0`, the wavefront `φ` satisfies `φ'(ξ_α^±) = -∞`,
`critSpeedC11 = 0`, `1/8 ≤ critSpeedC31` (`0 = c = critSpeedC11 < critSpeedC31`), and
`z γ = betaLeft ... 0`. -/
theorem prop_reg_alpha_lt_extremal_beta_counterexample :
    let σ : ℝ := 1 / 2
    let α : ℝ := 7 / 16
    let γ : ℝ := 1 / 2
    let f := exOther2Globalf σ α γ
    let D := exQuadDegD α
    let g := exOther2Globalg σ α γ
    let z := exOther2Globalz α
    IsSignChangingBistableSystem f D g α γ ∧
      critSpeedC11 f D g α γ = 0 ∧
      ((1 / 8 : ℝ) : EReal) ≤ critSpeedC31 f D g α γ ∧
      (0 : EReal) < critSpeedC31 f D g α γ ∧
      z γ = betaLeft f D g α γ 0 ∧
      ∃ φ : ℝ → ℝ, ∃ ξ_α : ℝ,
        IsWavefront f D g 0 φ ∧ φ ξ_α = α ∧
        Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
          (𝓝 (⊥ : EReal)) ∧
        Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
          (𝓝 (⊥ : EReal)) := by
  intro σ α γ f D g z
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hαγ : α < γ := by dsimp [α, γ]; norm_num
  have hs := exOther2Global_isSignChangingBistableSystem hσ hα hγ hαγ
  have hz := exOther2Global_isFirstOrderRedSol hσ hα hγ hαγ
  obtain ⟨φ, hwf, hflux⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne hz
  obtain ⟨ξ_α, hξ_α, huniq⟩ := existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf
  have hstrict_lt : ∀ ξ > ξ_α, φ ξ < α := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne' ((huniq ξ h).trans (huniq ξ_α hξ_α).symm)
  have hstrict_gt : ∀ ξ < ξ_α, α < φ ξ := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne ((huniq ξ h.symm).trans (huniq ξ_α hξ_α).symm)
  have hbot_L : Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[<] α) (𝓝 (⊥ : EReal)) := by
    rw [tendsto_coe_ereal_iff_atBot]
    have h1 : Tendsto (fun ρ : ℝ ↦ exOther2GlobalLam α * ρ / (ρ - α)) (𝓝[<] α) atBot := by
      have hnum : Tendsto (fun ρ : ℝ ↦ exOther2GlobalLam α * ρ) (𝓝[<] α)
          (𝓝 (exOther2GlobalLam α * α)) :=
        ((continuous_const.mul continuous_id).tendsto α).mono_left nhdsWithin_le_nhds
      have hpos : 0 < exOther2GlobalLam α * α := by
        dsimp [α]; rw [exOther2GlobalLam_apply]; norm_num
      have hden : Tendsto (fun ρ : ℝ ↦ α - ρ) (𝓝[<] α) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.sub continuous_id).tendsto α).mono_left nhdsWithin_le_nhds
            |>.trans_eq (congrArg nhds (sub_self α)))
          (eventually_of_mem self_mem_nhdsWithin fun ρ (hρ : ρ < α) ↦ sub_pos.mpr hρ)
      have hinv := tendsto_inv_nhdsGT_zero.comp hden
      refine tendsto_atBot.2 fun M ↦ ?_
      filter_upwards [hnum.eventually (Ioi_mem_nhds (half_lt_self hpos)),
        hinv.eventually (eventually_gt_atTop (max (-M) 0 / (exOther2GlobalLam α * α / 2))),
        self_mem_nhdsWithin] with ρ hnum_gt hinv_gt (hρ : ρ < α)
      dsimp only [Function.comp_apply] at hinv_gt
      have hm := mul_lt_mul'' hnum_gt hinv_gt (by positivity) (by positivity)
      rw [show (exOther2GlobalLam α * α / 2) *
          (max (-M) 0 / (exOther2GlobalLam α * α / 2)) = max (-M) 0 from
        mul_div_cancel₀ _ (half_pos hpos).ne'] at hm
      rw [show exOther2GlobalLam α * ρ / (ρ - α) = -(exOther2GlobalLam α * ρ * (α - ρ)⁻¹) by
        rw [div_eq_mul_inv, show ρ - α = -(α - ρ) by ring, inv_neg, mul_neg]]
      linarith [le_max_left (-M) 0]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < α)
    dsimp [z, D]; simp only [exOther2Globalz_apply, exQuadDegD_apply, hρ.le, ↓reduceIte]
    field_simp [(sub_neg.mpr hρ).ne]
  have hbot_R : Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[>] α) (𝓝 (⊥ : EReal)) := by
    rw [tendsto_coe_ereal_iff_atBot]
    have h1 : Tendsto (fun ρ : ℝ ↦ -(1 - ρ) / (ρ - α)) (𝓝[>] α) atBot := by
      have hnum : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[>] α) (𝓝 (1 - α)) :=
        ((continuous_const.sub continuous_id).tendsto α).mono_left nhdsWithin_le_nhds
      have hpos : 0 < 1 - α := by dsimp [α]; norm_num
      have hden : Tendsto (fun ρ : ℝ ↦ ρ - α) (𝓝[>] α) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.sub continuous_const).tendsto α).mono_left nhdsWithin_le_nhds
            |>.trans_eq (congrArg nhds (sub_self α)))
          (eventually_of_mem self_mem_nhdsWithin fun ρ (hρ : α < ρ) ↦ sub_pos.mpr hρ)
      have hinv := tendsto_inv_nhdsGT_zero.comp hden
      refine tendsto_atBot.2 fun M ↦ ?_
      filter_upwards [hnum.eventually (Ioi_mem_nhds (half_lt_self hpos)),
        hinv.eventually (eventually_gt_atTop (max (-M) 0 / ((1 - α) / 2)))] with ρ hnum_gt hinv_gt
      dsimp only [Function.comp_apply] at hinv_gt
      have hm := mul_lt_mul'' hnum_gt hinv_gt (by positivity) (by positivity)
      rw [show ((1 - α) / 2) * (max (-M) 0 / ((1 - α) / 2)) = max (-M) 0 by
        field_simp [hpos.ne']] at hm
      rw [neg_div, div_eq_mul_inv]
      linarith [le_max_left (-M) 0]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : α < ρ)
    dsimp [z, D]; simp only [exOther2Globalz_apply, exQuadDegD_apply, not_le.mpr hρ, ↓reduceIte]
    field_simp [(sub_pos.mpr hρ).ne']
  have hR_sl := wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt hbot_L
  have hL_sl := wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt hbot_R
  have hc11_ge : (0 : EReal) ≤ critSpeedC11 f D g α γ :=
    (prop3_necessity hs hαγ hz).2.trans (min_le_left _ _)
  have hc11_eq : critSpeedC11 f D g α γ = 0 := by
    rcases lt_or_eq_of_le hc11_ge with hlt | heq
    · exfalso
      have hfin := ((wavefront_right_slope_alpha_lt hs hαγ hwf hξ_α).1 hlt).2
      exact EReal.coe_ne_bot _ (tendsto_nhds_unique hfin hR_sl)
    · exact heq.symm
  have hc31_ge_eighth : ((1 / 8 : ℝ) : EReal) ≤ critSpeedC31 f D g α γ := by
    rw [coe_le_critSpeedC31_iff]
    have hsub_mid := Icc_subset_Icc hα.1.le hγ.2.le
    have hh₁ : ContinuousOn (-derivWithin f (Icc 0 1)) (Icc α γ) :=
      (hs.convection.continuousOn_derivWithin.mono hsub_mid).neg
    have hq₁ : ContinuousOn (fun φ ↦ D φ * g φ) (Icc α γ) :=
      (continuousOn_mul_Dg hs).mono hsub_mid
    have hq₁p := Dg_pos_mid_lt hs
    have hdw' : ∀ φ ∈ Ioo α γ, derivWithin f (Icc 0 1) φ = exOther2Globalh σ α γ φ := by
      intro φ hφ
      have hh_c : ContinuousOn (exOther2Globalh σ α γ) (Icc 0 1) := by
        rw [exOther2Globalh_def]
        refine (Continuous.if_le
          ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).sub
            ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))
          ((continuous_const.sub (continuous_const.mul continuous_id)).sub
            ((continuous_id.sub continuous_const).mul
              ((signedRpow_continuous hσ.1).comp (continuous_id.sub continuous_const))))
          continuous_id continuous_const fun u hu ↦ ?_).continuousOn
        subst hu; dsimp [α]
        rw [sub_self, mul_zero, zero_div, sub_zero, zero_mul, sub_zero, exOther2GlobalLam_apply]
        norm_num
      rw [show f = fun u ↦ ∫ s in (0 : ℝ)..u, exOther2Globalh σ α γ s from
        exOther2Globalf_def σ α γ]
      exact (isConvectionFlux_of_integral hh_c).2 φ (hsub_mid (Ioo_subset_Icc_self hφ))
    let y : ℝ → ℝ := fun φ ↦ -(1 / 8 : ℝ) * (φ - α)
    have hζ := ODE.isSingularFirstOrderNegSol_rightZeroSol hαγ hh₁ hq₁ hq₁p (-1 / 8)
    have hbar := hζ.le_on_Icc_of_barrier_right (y := y) (y' := fun _ ↦ -(1 / 8 : ℝ))
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (fun φ hφ ↦ mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hφ.1))
      (fun φ _ ↦ (((hasDerivAt_id' φ).sub_const α).const_mul (-(1 / 8 : ℝ))).congr_deriv (by ring))
      (fun φ hφ ↦ (hq₁p φ hφ).le)
      (fun φ hφ ↦ by
        rw [Pi.neg_apply, hdw' φ hφ]
        dsimp [D, g, y]
        simp only [exOther2Globalh_apply, exQuadDegD_apply, exOther2Globalg_apply,
          not_le.mpr hφ.1, ↓reduceIte, signedRpow_eq_ite hσ.1,
          ite_eq_left (sub_nonpos.mpr hφ.2.le), neg_sub]
        have hs_ne : φ - α ≠ 0 := (sub_pos.mpr hφ.1).ne'
        have hr_le : (γ - φ) ^ σ ≤ 1 / 4 := by
          dsimp [σ]
          rw [← Real.sqrt_eq_rpow,
            show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
              rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by dsimp [α, γ] at hφ; linarith [hφ.1])
        have hr_nn : 0 ≤ (γ - φ) ^ σ := Real.rpow_nonneg (sub_pos.mpr hφ.2).le σ
        have hdiv_eq : -((φ - α) ^ 2) * (-((γ - φ) ^ σ) * (1 - φ)) / (-(1 / 8 : ℝ) * (φ - α)) =
            -8 * (φ - α) * (γ - φ) ^ σ * (1 - φ) := by field_simp [hs_ne]
        rw [hdiv_eq]
        have h1φ_le : 1 - φ ≤ 1 := by dsimp [α] at hφ; linarith [hφ.1]
        have h1φ_nn : 0 ≤ 1 - φ := by dsimp [γ] at hφ; linarith [hφ.2]
        have hφα_le : φ - α ≤ 1 / 16 := by dsimp [α, γ] at hφ ⊢; linarith [hφ.2]
        have hφα_nn : 0 ≤ φ - α := (sub_pos.mpr hφ.1).le
        have hprod1 : (φ - α) * (γ - φ) ^ σ ≤ (1 / 16) * (1 / 4) :=
          mul_le_mul hφα_le hr_le hr_nn (by norm_num)
        have hprod2 : (φ - α) * (γ - φ) ^ σ * (1 - φ) ≤ (1 / 16) * (1 / 4) * 1 :=
          mul_le_mul hprod1 h1φ_le h1φ_nn (by norm_num)
        have hnn1 : 0 ≤ (φ - α) * (γ - φ) ^ σ := mul_nonneg hφα_nn hr_nn
        rw [mul_neg]
        dsimp [α, γ] at hφ hprod2 hnn1 ⊢; linarith)
      (by rw [ODE.rightZeroSol_right]; dsimp [y, α, γ]; norm_num) α (left_mem_Icc.mpr hαγ.le)
    have hz0 : ODE.rightZeroSol (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ (-1 / 8) α =
        0 := le_antisymm (ODE.rightZeroSol_left_nonpos _ _ _ _ _) (by simpa [y] using hbar)
    simpa [show ((-1 / 8 : ℝ) : EReal) = -((1 / 8 : ℝ) : EReal) by norm_num] using
      (ODE.rightZeroSol_left_eq_zero_iff_shootingThreshold_le hαγ hh₁ hq₁ hq₁p).mp hz0
  have hc31_pos : (0 : EReal) < critSpeedC31 f D g α γ :=
    (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 1 / 8)).trans_le hc31_ge_eighth
  have hz_prime := hz.toPrime hγ hαγ.le
  have hz_eq_β : z γ = betaLeft f D g α γ 0 := by
    have hzγ_pos : 0 < z γ := by
      dsimp [z, α, γ]; simp only [exOther2Globalz_apply]; norm_num
    rcases lt_or_eq_of_le (redSol_apply_gamma_le_betaLeft hs hαγ hc31_pos hz hzγ_pos) with
      hlt | heq
    · exfalso
      have hfin := ((wavefront_left_slope_alpha_lt hs hαγ hwf hξ_α hz_prime hflux).1
        hc31_pos hlt).2
      exact EReal.coe_ne_bot _ (tendsto_nhds_unique hfin hL_sl)
    · exact heq
  exact ⟨hs, hc11_eq, hc31_ge_eighth, hc31_pos, hz_eq_β, φ, ξ_α, hwf, hξ_α, hR_sl, hL_sl⟩

end CounterexamplesAlphaLtGamma

/-! ### 2. Corollary A.1 (``, `L2119–2137`) -/

section CorollarySlopeAlpha

/-- **Corollary A.1 (``, `L2119–2137`)**: if `γ < α`, `f` is convex on
`[γ, α]` and strictly concave on `[0, γ]` and `[α, 1]`, `deriv D α = 0`, and the difference-quotient
bounds `(2.8)` (`\eqref{sufficient condition1}`) and `(A.3)` (`\eqref{e:cor alpha}`) hold, then
`(1.1)` admits a wavefront (unique up to shifts, at speed `critSpeedC1 f D g α γ < h(α)`), and
every wavefront has infinite slope `φ'(ξ_α^±) = -∞` (`IsSharpTWAt`) at its unique `α`-crossing. -/
theorem cor_slope_alpha {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hf_conv : ConvexOn ℝ (Icc γ α) f)
    (hf_conc0 : StrictConcaveOn ℝ (Icc 0 γ) f)
    (hf_conc1 : StrictConcaveOn ℝ (Icc α 1) f)
    (hd0 : deriv D α = 0)
    (hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))
    (hbddγ_left : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))
    (hbddγ_mid : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α))
    (hcond1 : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
      deriv f γ - (f 1 - f α) / (1 - α))
    (hcond_alpha : 2 * Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α)) ≤
      derivWithin f (Icc 0 1) α - (f α - f γ) / (α - γ)) :
    admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
      critSpeedC1 f D g α γ < derivWithin f (Icc 0 1) α ∧
      (∃ φ : ℝ → ℝ, IsWavefront f D g (critSpeedC1 f D g α γ) φ) ∧
      (∀ c₁ c₂ : ℝ, ∀ φ₁ φ₂ : ℝ → ℝ,
        IsWavefront f D g c₁ φ₁ → IsWavefront f D g c₂ φ₂ →
          c₁ = critSpeedC1 f D g α γ ∧ c₂ = critSpeedC1 f D g α γ ∧ IsUniqueUpToShift φ₁ φ₂) ∧
      ∀ c : ℝ, ∀ φ : ℝ → ℝ, IsWavefront f D g c φ →
        (∃! ξ_α : ℝ, φ ξ_α = α) ∧
        ∀ ξ_α : ℝ, φ ξ_α = α →
          Tendsto (slope φ ξ_α) (𝓝[≠] ξ_α) atBot ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
              (𝓝 (⊥ : EReal)) ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
              (𝓝 (⊥ : EReal)) ∧
            IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α := by
  have hα := hs.diffusivity.alpha_mem
  have hγ := hs.reaction.gamma_mem
  have hsub_mid : Icc γ α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hγ.1.le hα.2.le
  -- 1. `critSpeedC11 ≤ h(γ) < critSpeedC12`
  obtain ⟨h1γ, hhL, hqL, hqLp⟩ := max_reflPt_of_ge hαγ.le ▸ leftMaxData hs
  have hc11_le_hγ : critSpeedC11 f D g α γ ≤ ((derivWithin f (Icc 0 1) γ : ℝ) : EReal) := by
    rw [critSpeedC11_apply, max_reflPt_of_ge hαγ.le, EReal.neg_le]
    have h := ODE.coe_apply_left_le_shootingThreshold h1γ hhL hqL hqLp
    rwa [negReflFun_apply, sub_sub_cancel, EReal.coe_neg] at h
  have hdw_mid_eq : ∀ x ∈ Icc γ α, derivWithin f (Icc γ α) x = derivWithin f (Icc 0 1) x := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hγ.1.trans_le hx.1, hx.2.trans_lt hα.2⟩
    exact (hs.convection.hasDerivAt hx01).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hαγ x hx)
  have hh_mono_mid : MonotoneOn (derivWithin f (Icc 0 1)) (Icc γ α) := by
    have hm := hf_conv.monotoneOn_derivWithin
      ((hs.convection.contDiffOn.differentiableOn one_ne_zero).mono hsub_mid)
    exact fun x hx y hy hxy ↦ hdw_mid_eq x hx ▸ hdw_mid_eq y hy ▸ hm hx hy hxy
  have hhγ_lt_c12 : ((derivWithin f (Icc 0 1) γ : ℝ) : EReal) < critSpeedC12 f D g α γ := by
    rw [critSpeedC12_apply]
    refine ODE.coe_apply_left_lt_shootingThreshold_of_ge hαγ
      (hs.convection.continuousOn_derivWithin.mono hsub_mid)
      ((continuousOn_mul_Dg hs).mono hsub_mid) (Dg_pos_mid_gt hs)
      ⟨α - γ, sub_pos.mpr hαγ, fun φ hφ ↦ hh_mono_mid (left_mem_Icc.mpr hαγ.le)
        ⟨hφ.1.le, by linarith [hφ.2]⟩ hφ.1.le⟩
  have hlt12 : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ := hc11_le_hγ.trans_lt hhγ_lt_c12
  -- 2. `critSpeedC32 ≤ critSpeedC11` from strict concavity on `[0, γ]` & `[α, 1]` and `(2.8)`
  let Sq1 := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)
  let SqγL := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ)
  have hSq1_nn : 0 ≤ Sq1 := by
    let ρ₁ := (α + 1) / 2
    have h1 : 0 < diffQuotient (fun ρ ↦ D ρ * g ρ) 1 ρ₁ := by
      rw [diffQuotient_apply, hs.reaction.map_one, mul_zero, sub_zero]
      exact div_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (hs.diffusivity.neg_right ⟨by dsimp [ρ₁]; linarith [hα.2],
          by dsimp [ρ₁]; linarith [hα.2]⟩)
          (hs.reaction.pos_right ⟨by dsimp [ρ₁]; linarith [hαγ, hα.2],
            by dsimp [ρ₁]; linarith [hα.2]⟩))
        (by dsimp [ρ₁]; linarith [hα.2])
    exact h1.le.trans (le_csSup hbdd1 (mem_image_of_mem _ (x := ρ₁)
      ⟨by dsimp [ρ₁]; linarith [hα.2], by dsimp [ρ₁]; linarith [hα.2]⟩))
  have hSqγL_nn : 0 ≤ SqγL := by
    let ρ₀ := γ / 2
    have h1 : 0 < diffQuotient (fun ρ ↦ D ρ * g ρ) γ ρ₀ := by
      rw [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero]
      exact div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (hs.diffusivity.pos_left ⟨half_pos hγ.1,
          (half_lt_self hγ.1).trans hαγ⟩) (hs.reaction.neg_left ⟨half_pos hγ.1, half_lt_self hγ.1⟩))
        (by dsimp [ρ₀]; linarith [hγ.1])
    exact h1.le.trans (le_csSup hbddγ_left (mem_image_of_mem _ (x := ρ₀)
      ⟨(half_pos hγ.1).le, half_lt_self hγ.1⟩))
  have hc11_ge : ((deriv f γ - 2 * Real.sqrt SqγL : ℝ) : EReal) ≤ critSpeedC11 f D g α γ := by
    rw [coe_le_critSpeedC11_iff, max_reflPt_of_ge hαγ.le,
      show -(deriv f γ - 2 * Real.sqrt SqγL) = -deriv f γ + 2 * Real.sqrt SqγL by ring]
    refine ODE.shootingThreshold_le_of_slope_le h1γ hhL hqL hqLp (fun ψ hψ ↦ ?_) hSqγL_nn
      (fun ψ hψ ↦ ?_)
    · have hφ : 1 - ψ ∈ Ico (0 : ℝ) γ := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
      have hsub0 : uIcc (1 - ψ) γ ⊆ Icc (0 : ℝ) 1 := by
        rw [uIcc_of_le hφ.2.le]; exact Icc_subset_Icc hφ.1 hγ.2.le
      have hint : ∫ t in (1 - γ)..ψ, negReflFun (derivWithin f (Icc 0 1)) t = f (1 - ψ) - f γ := by
        rw [show (fun t ↦ negReflFun (derivWithin f (Icc 0 1)) t) =
            fun t ↦ -derivWithin f (Icc 0 1) (1 - t) from rfl, intervalIntegral.integral_neg,
          show ∫ t in (1 - γ)..ψ, derivWithin f (Icc 0 1) (1 - t) =
            ∫ s in (1 - ψ)..γ, derivWithin f (Icc 0 1) s by
            simpa only [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
              (derivWithin f (Icc 0 1)) (1 : ℝ) (a := 1 - γ) (b := ψ),
          intervalIntegral.integral_eq_sub_of_hasDeriv_right (hs.convection.continuousOn.mono hsub0)
            (fun t ht ↦ by
              rw [min_eq_left hφ.2.le, max_eq_right hφ.2.le] at ht
              exact (hs.convection.hasDerivAt ⟨hφ.1.trans_lt ht.1,
                ht.2.trans hγ.2⟩).hasDerivWithinAt)
            ((hs.convection.continuousOn_derivWithin.mono hsub0).intervalIntegrable), neg_sub]
      have hlt_sl := hf_conc0.lt_slope_of_hasDerivAt ⟨hφ.1, hφ.2.le⟩ (right_mem_Icc.mpr hγ.1.le)
        hφ.2 (hs.convection.hasDerivAt hγ |>.congr_deriv (hs.convection.hasDerivAt hγ).deriv.symm)
      rw [slope_comm, slope_def_field] at hlt_sl
      rw [hint, show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg]
      exact neg_le_neg hlt_sl.le
    · have hle := le_csSup hbddγ_left
        (mem_image_of_mem _ (x := 1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
      rw [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero] at hle
      rwa [negReflFun_apply, show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg, neg_div, neg_neg]
  have hc32_le : critSpeedC32 f D g α γ ≤
      (((f 1 - f α) / (1 - α) + 2 * Real.sqrt Sq1 : ℝ) : EReal) := by
    obtain ⟨h0, hhR, hqR, hqRp⟩ := min_reflPt_of_ge hαγ.le ▸ rightMinData hs
    rw [critSpeedC32_apply, min_reflPt_of_ge hαγ.le]
    refine ODE.shootingThreshold_le_of_slope_le h0 hhR hqR hqRp (fun ψ hψ ↦ ?_) hSq1_nn
      (fun ψ hψ ↦ ?_)
    · have hφ : 1 - ψ ∈ Ico α 1 := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
      have hsub1 : uIcc (1 - ψ) 1 ⊆ Icc (0 : ℝ) 1 := by
        rw [uIcc_of_le hφ.2.le]; exact Icc_subset_Icc (hα.1.le.trans hφ.1) le_rfl
      have hint : ∫ t in (0 : ℝ)..ψ, reflFun (derivWithin f (Icc 0 1)) t = f 1 - f (1 - ψ) := by
        rw [show (fun t ↦ reflFun (derivWithin f (Icc 0 1)) t) =
            fun t ↦ derivWithin f (Icc 0 1) (1 - t) from rfl,
          show ∫ t in (0 : ℝ)..ψ, derivWithin f (Icc 0 1) (1 - t) =
            ∫ s in (1 - ψ)..1, derivWithin f (Icc 0 1) s by
            simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
              (derivWithin f (Icc 0 1)) (1 : ℝ) (a := 0) (b := ψ),
          intervalIntegral.integral_eq_sub_of_hasDeriv_right (hs.convection.continuousOn.mono hsub1)
            (fun t ht ↦ by
              rw [min_eq_left hφ.2.le, max_eq_right hφ.2.le] at ht
              exact (hs.convection.hasDerivAt ⟨(hα.1.le.trans hφ.1).trans_lt ht.1,
                ht.2⟩).hasDerivWithinAt)
            ((hs.convection.continuousOn_derivWithin.mono hsub1).intervalIntegrable)]
      rw [hint, sub_zero]
      rcases eq_or_lt_of_le hφ.1 with heq_α | hgt_α
      · rw [← heq_α, show ψ = 1 - α by linarith]
      · have hadj := hf_conc1.slope_anti_adjacent (left_mem_Icc.mpr hα.2.le)
          (right_mem_Icc.mpr hα.2.le) hgt_α hφ.2
        have hp1 : 0 < 1 - (1 - ψ) := by linarith [hψ.1]
        have hp2 : 0 < (1 - ψ) - α := sub_pos.mpr hgt_α
        have hp3 : 0 < 1 - α := sub_pos.mpr hα.2
        rw [div_lt_div_iff₀ hp1 hp2] at hadj
        rw [div_le_div_iff₀ hψ.1 hp3]
        nlinarith
    · have hle := le_csSup hbdd1
        (mem_image_of_mem _ (x := 1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
      rw [diffQuotient_apply, hs.reaction.map_one, mul_zero, sub_zero,
        show 1 - ψ - 1 = -ψ by ring, div_neg] at hle
      simpa [negReflFun_apply, sub_zero, neg_div] using hle
  have hc32_le_c11 : critSpeedC32 f D g α γ ≤ critSpeedC11 f D g α γ :=
    (hc32_le.trans (EReal.coe_le_coe_iff.mpr (by linarith))).trans hc11_ge
  obtain ⟨hc1_gt_11, hc1_lt_12⟩ := critSpeedC1_between hs hαγ hlt12
  have hc32_le_c1 : critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) :=
    hc32_le_c11.trans hc1_gt_11.le
  -- 3. `critSpeedC12 ≤ h(α)` from convexity on `[γ, α]` and `(A.3)`
  let SqγM := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α)
  have hSqγM_nn : 0 ≤ SqγM := by
    let ρ_m := (γ + α) / 2
    have hm : ρ_m ∈ Ioo γ α := ⟨by dsimp [ρ_m]; linarith, by dsimp [ρ_m]; linarith⟩
    have h1 : 0 < diffQuotient (fun ρ ↦ D ρ * g ρ) γ ρ_m := by
      rw [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero]
      exact div_pos (Dg_pos_mid_gt hs ρ_m hm) (sub_pos.mpr hm.1)
    exact h1.le.trans (le_csSup hbddγ_mid (mem_image_of_mem _ (Ioo_subset_Ioc_self hm)))
  have hc12_le_hα : critSpeedC12 f D g α γ ≤ ((derivWithin f (Icc 0 1) α : ℝ) : EReal) := by
    have hupp : critSpeedC12 f D g α γ ≤
        (((f α - f γ) / (α - γ) + 2 * Real.sqrt SqγM : ℝ) : EReal) := by
      rw [critSpeedC12_apply]
      refine ODE.shootingThreshold_le_of_slope_le hαγ
        (hs.convection.continuousOn_derivWithin.mono hsub_mid)
        ((continuousOn_mul_Dg hs).mono hsub_mid) (Dg_pos_mid_gt hs)
        (fun φ hφ ↦ ?_) hSqγM_nn (fun φ hφ ↦ ?_)
      · have hsub_φ : uIcc γ φ ⊆ Icc (0 : ℝ) 1 := by
          rw [uIcc_of_le hφ.1.le]; exact Icc_subset_Icc hγ.1.le (hφ.2.trans hα.2.le)
        rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (hs.convection.continuousOn.mono hsub_φ)
          (fun t ht ↦ by
            rw [min_eq_left hφ.1.le, max_eq_right hφ.1.le] at ht
            exact (hs.convection.hasDerivAt ⟨hγ.1.trans ht.1,
              ht.2.trans_le (hφ.2.trans hα.2.le)⟩).hasDerivWithinAt)
          ((hs.convection.continuousOn_derivWithin.mono hsub_φ).intervalIntegrable)]
        rcases eq_or_lt_of_le hφ.2 with rfl | hlt_α
        · exact le_rfl
        · have hadj := hf_conv.slope_mono_adjacent (left_mem_Icc.mpr hαγ.le)
            (right_mem_Icc.mpr hαγ.le) hφ.1 hlt_α
          have hp1 : 0 < φ - γ := sub_pos.mpr hφ.1
          have hp2 : 0 < α - φ := sub_pos.mpr hlt_α
          have hp3 : 0 < α - γ := sub_pos.mpr hαγ
          rw [div_le_div_iff₀ hp1 hp2] at hadj
          rw [div_le_div_iff₀ hp1 hp3]
          nlinarith
      · have hle := le_csSup hbddγ_mid (mem_image_of_mem _ hφ)
        rwa [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero] at hle
    exact hupp.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hc1_lt_hα : critSpeedC1 f D g α γ < derivWithin f (Icc 0 1) α :=
    EReal.coe_lt_coe_iff.mp (hc1_lt_12.trans_le hc12_le_hα)
  -- 4. Conclude existence, shift-uniqueness, and infinite slope at `α`
  have hmult := th_multiplicity_gt hs hαγ
  have hset : admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} := by
    ext s; rw [mem_admissibleSpeedSet_iff_of_gt hs hαγ, mem_singleton_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hlt12, hc32_le_c1, h⟩⟩
  have hc1_mem : critSpeedC1 f D g α γ ∈ admissibleSpeedSet f D g := by simp [hset]
  refine ⟨hset, hc1_lt_hα, mem_admissibleSpeedSet.mp hc1_mem,
    fun c₁ c₂ φ₁ φ₂ hwf₁ hwf₂ ↦ ?_, fun c φ hwf ↦ ?_⟩
  · have hm₁ : c₁ = critSpeedC1 f D g α γ := by
      have : c₁ ∈ admissibleSpeedSet f D g := mem_admissibleSpeedSet.mpr ⟨φ₁, hwf₁⟩
      rwa [hset, mem_singleton_iff] at this
    have hm₂ : c₂ = critSpeedC1 f D g α γ := by
      have : c₂ ∈ admissibleSpeedSet f D g := mem_admissibleSpeedSet.mpr ⟨φ₂, hwf₂⟩
      rwa [hset, mem_singleton_iff] at this
    subst hm₁ hm₂
    exact ⟨rfl, rfl, hmult.2.1 _ φ₁ φ₂ hwf₁ hwf₂⟩
  · have hc_eq : c = critSpeedC1 f D g α γ := by
      have : c ∈ admissibleSpeedSet f D g := mem_admissibleSpeedSet.mpr ⟨φ, hwf⟩
      rwa [hset, mem_singleton_iff] at this
    obtain ⟨hexu, hsl⟩ := prop_reg_alpha_gt hs hαγ hwf
    refine ⟨hexu, fun ξ_α hξ_α ↦ ?_⟩
    obtain ⟨hpunc, hR, hL, hsharp, _⟩ := (hsl ξ_α hξ_α).2 ⟨hd0, hc_eq ▸ hc1_lt_hα.le⟩
    exact ⟨hpunc, hR, hL, hsharp⟩

/-- Specialization of `cor_slope_alpha` when `g` is differentiable at `γ`, discharging boundedness
of the left- and right-hand difference quotients of `D * g` at `γ` automatically. -/
theorem cor_slope_alpha_of_differentiableAt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hf_conv : ConvexOn ℝ (Icc γ α) f)
    (hf_conc0 : StrictConcaveOn ℝ (Icc 0 γ) f)
    (hf_conc1 : StrictConcaveOn ℝ (Icc α 1) f)
    (hd0 : deriv D α = 0) (hg_diff : DifferentiableAt ℝ g γ)
    (hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))
    (hcond1 : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
      deriv f γ - (f 1 - f α) / (1 - α))
    (hcond_alpha : 2 * Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α)) ≤
      derivWithin f (Icc 0 1) α - (f α - f γ) / (α - γ)) :
    admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
      critSpeedC1 f D g α γ < derivWithin f (Icc 0 1) α ∧
      (∃ φ : ℝ → ℝ, IsWavefront f D g (critSpeedC1 f D g α γ) φ) ∧
      ∀ c : ℝ, ∀ φ : ℝ → ℝ, IsWavefront f D g c φ →
        (∃! ξ_α : ℝ, φ ξ_α = α) ∧
        ∀ ξ_α : ℝ, φ ξ_α = α →
          Tendsto (slope φ ξ_α) (𝓝[≠] ξ_α) atBot ∧
            IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α := by
  have hγ := hs.reaction.gamma_mem
  have hD_diff : DifferentiableAt ℝ D γ :=
    (hs.diffusivity.contDiffOn.differentiableOn one_ne_zero γ
      (Ioo_subset_Icc_self hγ)).differentiableAt (Icc_mem_nhds hγ.1 hγ.2)
  have hd_Dg : HasDerivAt (fun ρ ↦ D ρ * g ρ) (deriv D γ * g γ + D γ * deriv g γ) γ :=
    HasDerivAt.mul hD_diff.hasDerivAt hg_diff.hasDerivAt
  have hbdd_mid : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α) := by
    let G : ℝ → ℝ := fun x ↦
      if x = γ then deriv D γ * g γ + D γ * deriv g γ else diffQuotient (fun ρ ↦ D ρ * g ρ) γ x
    have hG_cont : ContinuousOn G (Icc γ α) := fun x hx ↦ by
      rcases eq_or_ne x γ with hx_eq | hne
      · subst hx_eq
        have hslope := hasDerivAt_iff_tendsto_slope.mp hd_Dg
        rw [ContinuousWithinAt]
        have hins : Icc x α = insert x (Icc x α \ {x}) := by
          ext y; simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
          exact ⟨fun h ↦ if e : y = x then Or.inl e else Or.inr ⟨h, e⟩,
            by rintro (rfl | ⟨h, _⟩); exacts [hx, h]⟩
        rw [hins, nhdsWithin_insert]
        refine (tendsto_pure_nhds G x).sup ?_
        have ht : Tendsto G (𝓝[Icc x α \ {x}] x) (𝓝 (deriv D x * g x + D x * deriv g x)) :=
          (hslope.mono_left (nhdsWithin_mono x (s := Icc x α \ {x}) (t := {x}ᶜ)
            fun _ hy ↦ hy.2)).congr'
            (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
              have hne' : y ≠ x := hy.2
              simp [G, hne', slope_def_field])
        simpa [G] using ht
      · have hcont_q : ContinuousWithinAt (diffQuotient (fun ρ ↦ D ρ * g ρ) γ) (Icc γ α) x :=
          ((((continuousOn_mul_Dg hs).mono (Icc_subset_Icc hγ.1.le hs.diffusivity.alpha_lt_one.le))
            x hx).sub continuousWithinAt_const).div
            (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hne)
        exact hcont_q.congr_of_eventuallyEq
          (eventually_of_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)) fun y hy ↦ by
            have hy' : y ≠ γ := hy; simp [G, hy']) (by simp [G, hne])
    refine (isCompact_Icc.image_of_continuousOn hG_cont).bddAbove.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Ioc_subset_Icc_self hx, by simp [G, hx.1.ne']⟩
  have hmain := cor_slope_alpha hs hαγ hf_conv hf_conc0 hf_conc1 hd0 hbdd1
    (bddAbove_diffQuotient_Dg_gamma_of_differentiableAt hs hg_diff) hbdd_mid hcond1 hcond_alpha
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun c φ hwf ↦
    let ⟨hexu, hsl⟩ := hmain.2.2.2.2 c φ hwf
    ⟨hexu, fun ξ_α hξ_α ↦ ⟨(hsl ξ_α hξ_α).1, (hsl ξ_α hξ_α).2.2.2⟩⟩⟩

private lemma convexOn_shifted_sq {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ} (c₀ c₁ K x₀ : ℝ)
    (hK : 0 ≤ K) (heq : ∀ ρ ∈ S, f ρ = c₀ + c₁ * (ρ - x₀) + K * (ρ - x₀) ^ 2) :
    ConvexOn ℝ S f := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ∈ S := hS hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [heq x hx, heq y hy, heq (a * x + b * y) hxy]
  have hident :
      a * (c₀ + c₁ * (x - x₀) + K * (x - x₀) ^ 2) +
          b * (c₀ + c₁ * (y - x₀) + K * (y - x₀) ^ 2) -
          (c₀ + c₁ * (a * x + b * y - x₀) + K * (a * x + b * y - x₀) ^ 2) =
        K * a * b * (x - y) ^ 2 := by
    calc
      a * (c₀ + c₁ * (x - x₀) + K * (x - x₀) ^ 2) +
            b * (c₀ + c₁ * (y - x₀) + K * (y - x₀) ^ 2) -
            (c₀ + c₁ * (a * x + b * y - x₀) + K * (a * x + b * y - x₀) ^ 2)
          = (a + b) * c₀ + c₁ * (a * x + b * y - (a + b) * x₀) +
              K * (a * (x - x₀) ^ 2 + b * (y - x₀) ^ 2) -
              (c₀ + c₁ * (a * x + b * y - x₀) + K * (a * x + b * y - x₀) ^ 2) := by ring
      _ = K * ((a + b) * (a * (x - x₀) ^ 2 + b * (y - x₀) ^ 2) -
            (a * x + b * y - (a + b) * x₀) ^ 2) := by rw [hab]; ring
      _ = K * a * b * (x - y) ^ 2 := by ring
  have : 0 ≤ K * a * b * (x - y) ^ 2 := by positivity
  linarith

private lemma strictConcaveOn_shifted_neg_sq {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (c₀ c₁ K x₀ : ℝ) (hK : 0 < K)
    (heq : ∀ ρ ∈ S, f ρ = c₀ + c₁ * (ρ - x₀) - K * (ρ - x₀) ^ 2) :
    StrictConcaveOn ℝ S f := by
  refine ⟨hS, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a * x + b * y ∈ S := hS hx hy ha.le hb.le hab
  simp only [smul_eq_mul]
  rw [heq x hx, heq y hy, heq (a * x + b * y) hmem]
  have hident :
      (c₀ + c₁ * (a * x + b * y - x₀) - K * (a * x + b * y - x₀) ^ 2) -
          (a * (c₀ + c₁ * (x - x₀) - K * (x - x₀) ^ 2) +
            b * (c₀ + c₁ * (y - x₀) - K * (y - x₀) ^ 2)) =
        K * a * b * (x - y) ^ 2 := by
    calc
      (c₀ + c₁ * (a * x + b * y - x₀) - K * (a * x + b * y - x₀) ^ 2) -
            (a * (c₀ + c₁ * (x - x₀) - K * (x - x₀) ^ 2) +
              b * (c₀ + c₁ * (y - x₀) - K * (y - x₀) ^ 2))
          = (c₀ + c₁ * (a * x + b * y - x₀) - K * (a * x + b * y - x₀) ^ 2) -
              ((a + b) * c₀ + c₁ * (a * x + b * y - (a + b) * x₀) -
                K * (a * (x - x₀) ^ 2 + b * (y - x₀) ^ 2)) := by ring
      _ = K * ((a + b) * (a * (x - x₀) ^ 2 + b * (y - x₀) ^ 2) -
            (a * x + b * y - (a + b) * x₀) ^ 2) := by rw [hab]; ring
      _ = K * a * b * (x - y) ^ 2 := by ring
  linarith [mul_pos (mul_pos (mul_pos hK ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]

private lemma mul_le_one_of_nonneg_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)

private lemma witness_Dg_diffQuotient_gamma_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρα : ρ ≤ 2 / 3)
    (hne : ρ ≠ 1 / 3) :
    diffQuotient (fun t ↦ (2 / 3 - t) ^ 3 * (t * (t - 1 / 3) * (1 - t))) (1 / 3) ρ ≤ 1 := by
  have hsub_ne : ρ - 1 / 3 ≠ 0 := sub_ne_zero.mpr hne
  rw [show diffQuotient (fun t ↦ (2 / 3 - t) ^ 3 * (t * (t - 1 / 3) * (1 - t))) (1 / 3) ρ =
      (2 / 3 - ρ) ^ 3 * ρ * (1 - ρ) by
    rw [diffQuotient_apply, div_eq_iff hsub_ne]; ring]
  have h1 : 0 ≤ 2 / 3 - ρ := sub_nonneg.mpr hρα
  have h2 : 2 / 3 - ρ ≤ 1 := by linarith
  have h3 : (2 / 3 - ρ) ^ 3 ≤ 1 := pow_le_one₀ h1 h2
  have h4 : ρ ≤ 1 := by linarith
  have h5 : 0 ≤ 1 - ρ := by linarith
  have h6 : 1 - ρ ≤ 1 := by linarith
  exact mul_le_one_of_nonneg_le_one (mul_le_one_of_nonneg_le_one h3 hρ0 h4) h5 h6

private lemma witness_Dg_diffQuotient_one_le_one {ρ : ℝ} (hρα : 2 / 3 ≤ ρ) (hρ1 : ρ < 1) :
    diffQuotient (fun t ↦ (2 / 3 - t) ^ 3 * (t * (t - 1 / 3) * (1 - t))) 1 ρ ≤ 1 := by
  have hsub_ne : ρ - 1 ≠ 0 := (sub_neg.mpr hρ1).ne
  rw [show diffQuotient (fun t ↦ (2 / 3 - t) ^ 3 * (t * (t - 1 / 3) * (1 - t))) 1 ρ =
      (ρ - 2 / 3) ^ 3 * ρ * (ρ - 1 / 3) by
    rw [diffQuotient_apply, div_eq_iff hsub_ne]; ring]
  have h1 : 0 ≤ ρ - 2 / 3 := sub_nonneg.mpr hρα
  have h2 : ρ - 2 / 3 ≤ 1 := by linarith
  have h3 : (ρ - 2 / 3) ^ 3 ≤ 1 := pow_le_one₀ h1 h2
  have h4 : 0 ≤ ρ := by linarith
  have h5 : 0 ≤ ρ - 1 / 3 := by linarith
  have h6 : ρ - 1 / 3 ≤ 1 := by linarith
  exact mul_le_one_of_nonneg_le_one (mul_le_one_of_nonneg_le_one h3 h4 hρ1.le) h5 h6

/-- Concrete piecewise-quadratic `C¹` flux, degenerate cubic diffusivity, and cubic bistable
reaction witness instantiating `cor_slope_alpha_of_differentiableAt` (and `cor_slope_alpha`) at
`γ = 1/3 < α = 2/3`. -/
theorem cor_slope_alpha_witness :
    let α : ℝ := 2 / 3
    let γ : ℝ := 1 / 3
    let f : ℝ → ℝ := fun ρ ↦
      if ρ ≤ 1 / 3 then 10 * ρ - 15 * ρ ^ 2
      else if ρ ≤ 2 / 3 then 5 / 3 + 15 * (ρ - 1 / 3) ^ 2
      else 10 / 3 + 10 * (ρ - 2 / 3) - 60 * (ρ - 2 / 3) ^ 2
    let D : ℝ → ℝ := fun ρ ↦ (2 / 3 - ρ) ^ 3
    let g : ℝ → ℝ := fun ρ ↦ ρ * (ρ - 1 / 3) * (1 - ρ)
    IsSignChangingBistableSystem f D g α γ ∧ γ < α ∧
      ConvexOn ℝ (Icc γ α) f ∧ StrictConcaveOn ℝ (Icc 0 γ) f ∧
      StrictConcaveOn ℝ (Icc α 1) f ∧ deriv D α = 0 ∧ DifferentiableAt ℝ g γ ∧
      admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
      critSpeedC1 f D g α γ < derivWithin f (Icc 0 1) α ∧
      (∃ φ : ℝ → ℝ, IsWavefront f D g (critSpeedC1 f D g α γ) φ) ∧
      ∀ c : ℝ, ∀ φ : ℝ → ℝ, IsWavefront f D g c φ →
        (∃! ξ_α : ℝ, φ ξ_α = α) ∧
        ∀ ξ_α : ℝ, φ ξ_α = α →
          Tendsto (slope φ ξ_α) (𝓝[≠] ξ_α) atBot ∧
            IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α := by
  intro α γ f D g
  let f₁ : ℝ → ℝ := fun ρ ↦ 10 * ρ - 15 * ρ ^ 2
  let f₂ : ℝ → ℝ := fun ρ ↦ 5 / 3 + 15 * (ρ - 1 / 3) ^ 2
  let f₃ : ℝ → ℝ := fun ρ ↦ 10 / 3 + 10 * (ρ - 2 / 3) - 60 * (ρ - 2 / 3) ^ 2
  let f₂₃ : ℝ → ℝ := fun ρ ↦ if ρ ≤ 2 / 3 then f₂ ρ else f₃ ρ
  let f₁' : ℝ → ℝ := fun ρ ↦ 10 - 30 * ρ
  let f₂' : ℝ → ℝ := fun ρ ↦ 30 * (ρ - 1 / 3)
  let f₃' : ℝ → ℝ := fun ρ ↦ 10 - 120 * (ρ - 2 / 3)
  let f₂₃' : ℝ → ℝ := fun ρ ↦ if ρ ≤ 2 / 3 then f₂' ρ else f₃' ρ
  let f' : ℝ → ℝ := fun ρ ↦ if ρ ≤ 1 / 3 then f₁' ρ else f₂₃' ρ
  have hf₁ : ∀ x, HasDerivAt f₁ (f₁' x) x := fun x ↦
    (((hasDerivAt_id' x).const_mul 10).sub
      (((hasDerivAt_id' x).pow 2).const_mul 15)).congr_deriv (by dsimp [f₁']; ring)
  have hf₂ : ∀ x, HasDerivAt f₂ (f₂' x) x := fun x ↦
    ((hasDerivAt_const x (5 / 3 : ℝ)).add
      ((((hasDerivAt_id' x).sub_const (1 / 3)).pow 2).const_mul 15)).congr_deriv
      (by dsimp [f₂']; ring)
  have hf₃ : ∀ x, HasDerivAt f₃ (f₃' x) x := fun x ↦
    (((hasDerivAt_const x (10 / 3 : ℝ)).add
        (((hasDerivAt_id' x).sub_const (2 / 3)).const_mul 10)).sub
      ((((hasDerivAt_id' x).sub_const (2 / 3)).pow 2).const_mul 60)).congr_deriv
      (by dsimp [f₃']; ring)
  have hf₂₃ : ∀ x, HasDerivAt f₂₃ (f₂₃' x) x :=
    hasDerivAt_if_le hf₂ hf₃ (by dsimp [f₂, f₃]; norm_num) (by dsimp [f₂', f₃']; norm_num)
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x :=
    hasDerivAt_if_le hf₁ hf₂₃ (by norm_num [f₁, f₂₃, f₂]) (by norm_num [f₁', f₂₃', f₂'])
  have hf₂₃'_cont : Continuous f₂₃' :=
    Continuous.if_le (by continuity) (by continuity) continuous_id continuous_const fun x hx ↦ by
      subst hx; dsimp [f₂', f₃']; norm_num
  have hf'_cont : Continuous f' :=
    Continuous.if_le (by continuity) hf₂₃'_cont continuous_id continuous_const fun x hx ↦ by
      subst hx; norm_num [f₁', f₂₃', f₂']
  have hdw : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) x = f' x := fun x hx ↦
    (hf_deriv x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hf_flux : IsConvectionFlux f := by
    refine isConvectionFlux_iff.mpr
      ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
        ⟨fun x _ ↦ (hf_deriv x).hasDerivWithinAt.differentiableWithinAt,
          hf'_cont.continuousOn.congr fun x hx ↦ hdw x hx⟩, ?_⟩
    norm_num [f]
  have hD_deriv : ∀ x, HasDerivAt D (-3 * (2 / 3 - x) ^ 2) x := fun x ↦
    (((hasDerivAt_const x (2 / 3 : ℝ)).sub (hasDerivAt_id' x)).pow 3).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hd0 : deriv D α = 0 := by rw [(hD_deriv α).deriv]; norm_num [α]
  have hD_sys : IsSignChangingDiffusivity D α := by
    refine isSignChangingDiffusivity_iff.mpr ⟨⟨by norm_num [α], by norm_num [α]⟩,
      ((contDiff_const.sub contDiff_id).pow 3).contDiffOn,
      fun ρ hρ ↦ pow_pos (by dsimp [α] at hρ; linarith [hρ.2]) 3, fun ρ hρ ↦ ?_⟩
    have hlt : 2 / 3 - ρ < 0 := by dsimp [α] at hρ; linarith [hρ.1]
    rw [show D ρ = (2 / 3 - ρ) ^ 3 from rfl, pow_succ]
    exact mul_neg_of_pos_of_neg (sq_pos_of_neg hlt) hlt
  have hg_bist : IsBistableReaction g γ := isBistableReaction_iff.mpr
    ⟨⟨by norm_num [γ], by norm_num [γ]⟩, (by continuity : Continuous g).continuousOn,
      fun ρ hρ ↦ mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hρ.1 (by dsimp [γ] at hρ; linarith [hρ.2]))
        (by dsimp [γ] at hρ; linarith [hρ.2]),
      fun ρ hρ ↦ mul_pos
        (mul_pos (by dsimp [γ] at hρ; linarith [hρ.1]) (by dsimp [γ] at hρ; linarith [hρ.1]))
        (sub_pos.mpr hρ.2),
      by dsimp [g]; ring, by dsimp [g, γ]; ring, by dsimp [g]; ring⟩
  have hg_diff : DifferentiableAt ℝ g γ :=
    ((differentiableAt_id.mul (differentiableAt_id.sub_const _)).mul
      ((differentiableAt_const _).sub differentiableAt_id))
  have hs : IsSignChangingBistableSystem f D g α γ := ⟨hf_flux, hD_sys, hg_bist⟩
  have hαγ : γ < α := by norm_num [α, γ]
  have hf_conv : ConvexOn ℝ (Icc γ α) f := by
    refine convexOn_shifted_sq (convex_Icc γ α) (5 / 3) 0 15 (1 / 3) (by norm_num) fun ρ hρ ↦ ?_
    have hle2 : ρ ≤ 2 / 3 := hρ.2
    by_cases h1 : ρ ≤ 1 / 3
    · have hρeq : ρ = 1 / 3 := le_antisymm h1 hρ.1
      subst hρeq; norm_num [f]
    · simp only [f, h1, hle2, ↓reduceIte]; ring
  have hf_conc0 : StrictConcaveOn ℝ (Icc 0 γ) f := by
    refine strictConcaveOn_shifted_neg_sq (convex_Icc 0 γ) 0 10 15 0 (by norm_num) fun ρ hρ ↦ ?_
    have hle1 : ρ ≤ 1 / 3 := hρ.2
    simp only [f, hle1, ↓reduceIte]; ring
  have hf_conc1 : StrictConcaveOn ℝ (Icc α 1) f := by
    refine strictConcaveOn_shifted_neg_sq (convex_Icc α 1) (10 / 3) 10 60 (2 / 3) (by norm_num)
      fun ρ hρ ↦ ?_
    have hgt1 : ¬ ρ ≤ 1 / 3 := by dsimp [α] at hρ; linarith [hρ.1]
    by_cases h2 : ρ ≤ 2 / 3
    · have hρeq : ρ = 2 / 3 := le_antisymm h2 hρ.1
      subst hρeq; norm_num [f]
    · simp only [f, hgt1, h2, ↓reduceIte]
  have hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1) :=
    ⟨1, fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ witness_Dg_diffQuotient_one_le_one hρ.1 hρ.2⟩
  have hSq1_le : sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1) ≤ 1 :=
    csSup_le ⟨_, mem_image_of_mem _ (x := α) ⟨le_rfl, by norm_num [α]⟩⟩
      fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ witness_Dg_diffQuotient_one_le_one hρ.1 hρ.2
  have hSqγL_le : sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ) ≤ 1 :=
    csSup_le ⟨_, mem_image_of_mem _ (x := 0) ⟨le_rfl, by norm_num [γ]⟩⟩
      fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ witness_Dg_diffQuotient_gamma_le_one hρ.1
        (by dsimp [γ] at hρ; linarith [hρ.2]) hρ.2.ne
  have hSqγM_le : sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α) ≤ 1 :=
    csSup_le ⟨_, mem_image_of_mem _ (x := α) ⟨by norm_num [α, γ], le_rfl⟩⟩
      fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ witness_Dg_diffQuotient_gamma_le_one
        (by dsimp [γ] at hρ; linarith [hρ.1]) hρ.2 hρ.1.ne'
  have hfγ : f γ = 5 / 3 := by norm_num [f, γ]
  have hfα : f α = 10 / 3 := by norm_num [f, α]
  have hf1 : f 1 = 0 := by norm_num [f]
  have hcond1 :
      2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
        Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
        deriv f γ - (f 1 - f α) / (1 - α) := by
    have hsqrt1 : Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) ≤ 1 :=
      (Real.sqrt_le_sqrt hSq1_le).trans_eq Real.sqrt_one
    have hsqrt2 : Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ)) ≤ 1 :=
      (Real.sqrt_le_sqrt hSqγL_le).trans_eq Real.sqrt_one
    have hdγ : deriv f γ = 0 := by
      rw [(hf_deriv γ).deriv]; norm_num [f', f₁', γ]
    rw [hdγ, hf1, hfα]; dsimp [α]; linarith
  have hcond_alpha :
      2 * Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α)) ≤
        derivWithin f (Icc 0 1) α - (f α - f γ) / (α - γ) := by
    have hsqrtM : Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ioc γ α)) ≤ 1 :=
      (Real.sqrt_le_sqrt hSqγM_le).trans_eq Real.sqrt_one
    have hdα : derivWithin f (Icc 0 1) α = 10 := by
      rw [hdw α ⟨by norm_num [α], by norm_num [α]⟩]
      norm_num [f', f₂₃', f₂', α]
    rw [hdα, hfα, hfγ]; dsimp [α, γ]; linarith
  have hmain := cor_slope_alpha_of_differentiableAt hs hαγ hf_conv hf_conc0 hf_conc1 hd0 hg_diff
    hbdd1 hcond1 hcond_alpha
  exact ⟨hs, hαγ, hf_conv, hf_conc0, hf_conc1, hd0, hg_diff, hmain⟩

end CorollarySlopeAlpha

/-! ### 3. Remark A.1 (`L2140–2149`): A Posteriori Threshold Deductions -/

section RemarkAppendix

/-- **Remark A.1, part 1 (repaired, `L2145`)**: when `α < γ` and a wavefront `φ` with speed `c`
has infinite one-sided slopes `φ'(ξ_α^±) = -∞` at `ξ_α`, necessarily `deriv D α = 0` and
`(c : EReal) = critSpeedC11 f D g α γ`; moreover, either `(c : EReal) = critSpeedC31 f D g α γ` or
(`(c : EReal) < critSpeedC31` and `z γ = betaLeft f D g α γ c`). In particular, whenever
`z γ < betaLeft f D g α γ c` (e.g. whenever `IsZeroSlopeAtGamma γ φ`), `(c : EReal) = critSpeedC31`
follows as well. -/
theorem rem_appendix_thresholds_of_infinite_slopes {f D g z : ℝ → ℝ} {α γ c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ) (hξ_α : φ ξ_α = α)
    (hz : IsFirstOrderRedSolPrime f D g α γ c z)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ)
    (hR_bot : Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
      (𝓝 (⊥ : EReal)))
    (hL_bot : Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
      (𝓝 (⊥ : EReal))) :
    deriv D α = 0 ∧
      (c : EReal) = critSpeedC11 f D g α γ ∧
      ((c : EReal) = critSpeedC31 f D g α γ ∨
        ((c : EReal) < critSpeedC31 f D g α γ ∧ z γ = betaLeft f D g α γ c)) ∧
      (z γ < betaLeft f D g α γ c → (c : EReal) = critSpeedC31 f D g α γ) ∧
      (IsZeroSlopeAtGamma γ φ → (c : EReal) = critSpeedC31 f D g α γ) := by
  have hbd := ((rem_problem0prime hs hαγ).1 c).mp ⟨z, hz⟩
  have hc11_le : (c : EReal) ≤ critSpeedC11 f D g α γ := hbd.2.trans (min_le_left _ _)
  have hc31_le : (c : EReal) ≤ critSpeedC31 f D g α γ := hbd.2.trans (min_le_right _ _)
  obtain ⟨hR_lt, hR_eq⟩ := wavefront_right_slope_alpha_lt hs hαγ hwf hξ_α
  obtain ⟨hL_lt, _⟩ := wavefront_left_slope_alpha_lt hs hαγ hwf hξ_α hz hflux
  have hc11_eq : (c : EReal) = critSpeedC11 f D g α γ := by
    rcases lt_or_eq_of_le hc11_le with hlt | heq
    · exact absurd (tendsto_nhds_unique (hR_lt hlt).2 hR_bot) (EReal.coe_ne_bot _)
    · exact heq
  have hd0 : deriv D α = 0 := by
    rcases lt_or_eq_of_le hs.diffusivity.deriv_alpha_nonpos with hd_lt | hd_eq
    · have hfin := hR_eq hc11_eq
      rw [degenSlopeVal_of_lt hd_lt] at hfin
      exact absurd (tendsto_nhds_unique hfin hR_bot) (EReal.coe_ne_bot _)
    · exact hd_eq
  have h31_dichot : (c : EReal) = critSpeedC31 f D g α γ ∨
      ((c : EReal) < critSpeedC31 f D g α γ ∧ z γ = betaLeft f D g α γ c) := by
    rcases lt_or_eq_of_le hc31_le with hlt | heq
    · right; refine ⟨hlt, ?_⟩
      by_cases hz0 : z γ = 0
      · have hβ_pos := ((lem_c6_left hs hαγ).2 hlt).1
        exact absurd (tendsto_nhds_unique (hL_lt hlt (hz0 ▸ hβ_pos)).2 hL_bot) (EReal.coe_ne_bot _)
      · obtain ⟨hzγ_pos, hz_red⟩ := hz.to_redSol_of_ne_zero hs hαγ hz0
        rcases lt_or_eq_of_le (redSol_apply_gamma_le_betaLeft hs hαγ hlt hz_red hzγ_pos) with
          hlt_β | heq_β
        · exact absurd (tendsto_nhds_unique (hL_lt hlt hlt_β).2 hL_bot) (EReal.coe_ne_bot _)
        · exact heq_β
    · exact Or.inl heq
  refine ⟨hd0, hc11_eq, h31_dichot,
    fun hlt_β ↦ h31_dichot.elim id fun ⟨_, heq_β⟩ ↦ absurd heq_β hlt_β.ne,
    fun hzero ↦ h31_dichot.elim id fun ⟨hlt, heq_β⟩ ↦ ?_⟩
  have hz0 := (isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero hs hαγ hwf hflux).mp hzero
  linarith [((lem_c6_left hs hαγ).2 hlt).1]

/-- Application of `rem_appendix_thresholds_of_infinite_slopes` to the global zero-slope plateau
example `exOtherGlobal*` (``): since `z γ = 0` and `φ'(ξ_α^±) = -∞` at speed `c = 0`,
both `critSpeedC11` and `critSpeedC31` equal `0`. -/
theorem rem_appendix_exOtherGlobal_thresholds_eq_zero {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    critSpeedC11 (exOtherGlobalf σ α γ) (exQuadDegD α) (exOtherGlobalg σ α γ) α γ = 0 ∧
      critSpeedC31 (exOtherGlobalf σ α γ) (exQuadDegD α) (exOtherGlobalg σ α γ) α γ = 0 := by
  have hs := exOtherGlobal_isSignChangingBistableSystem hσ hα hγ hαγ
  have hsteep := exOtherGlobal_isIntegrableSteepAtGamma hσ hγ hαγ
  obtain ⟨hz, hzγ⟩ := exOtherGlobal_isFirstOrderRedSolPrime hσ hα hγ hαγ
  obtain ⟨φ, hwf, hflux, _, hd0_γ⟩ :=
    wavefront_of_firstOrderRedSolPrime_zero hs hαγ hsteep hz hzγ
  obtain ⟨ξ_α, hξ_α, huniq⟩ := existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf
  have hstrict_lt : ∀ ξ > ξ_α, φ ξ < α := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne' ((huniq ξ h).trans (huniq ξ_α hξ_α).symm)
  have hstrict_gt : ∀ ξ < ξ_α, α < φ ξ := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne ((huniq ξ h.symm).trans (huniq ξ_α hξ_α).symm)
  have hbot_L : Tendsto (fun ρ ↦ ((exOtherGlobalz σ α γ ρ / exQuadDegD α ρ : ℝ) : EReal))
      (𝓝[<] α) (𝓝 (⊥ : EReal)) := by
    have hlam_pos : 0 < exOtherGlobalLam σ α γ := by
      rw [exOtherGlobalLam_apply]
      exact div_pos (mul_pos (sub_pos.mpr hα.2) (Real.rpow_pos_of_pos (sub_pos.mpr hαγ) _)) hα.1
    have hz_sub : Tendsto (fun ρ ↦ exOtherGlobalz σ α γ ρ / (ρ - α)) (𝓝[<] α)
        (𝓝 (exOtherGlobalLam σ α γ * α)) := by
      have h1 : Tendsto (fun ρ ↦ exOtherGlobalLam σ α γ * ρ) (𝓝[<] α)
          (𝓝 (exOtherGlobalLam σ α γ * α)) :=
        ((continuous_const.mul continuous_id).tendsto α).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < α)
      simp only [exOtherGlobalz_apply, hρ.le, ↓reduceIte]
      exact (mul_div_cancel_right₀ _ (sub_neg.mpr hρ).ne).symm
    have hlim := (tendsto_flux_div_D_degenSlopeVal_of_pos hs.diffusivity
      (mul_pos hlam_pos hα.1)).1 hz_sub
    rwa [degenSlopeVal_of_eq_zero (exQuadDegD_deriv_alpha α)] at hlim
  have hbot_R : Tendsto (fun ρ ↦ ((exOtherGlobalz σ α γ ρ / exQuadDegD α ρ : ℝ) : EReal))
      (𝓝[>] α) (𝓝 (⊥ : EReal)) := by
    have hz_sub : Tendsto (fun ρ ↦ exOtherGlobalz σ α γ ρ / (ρ - α)) (𝓝[>] α)
        (𝓝 (|α - γ| ^ ((σ + 1) / 2) * (1 - α))) := by
      have hc : Continuous (fun ρ : ℝ ↦ |ρ - γ| ^ ((σ + 1) / 2) * (1 - ρ)) :=
        ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ ↦ Or.inr (by linarith [hσ.1])).mul (continuous_const.sub continuous_id)
      refine (hc.tendsto α |>.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : α < ρ)
      simp only [exOtherGlobalz_apply, not_le.mpr hρ, ↓reduceIte]
      field_simp [(sub_pos.mpr hρ).ne']
    have hS_pos : 0 < |α - γ| ^ ((σ + 1) / 2) * (1 - α) :=
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (sub_neg.mpr hαγ).ne) _) (sub_pos.mpr hα.2)
    have hlim := (tendsto_flux_div_D_degenSlopeVal_of_pos hs.diffusivity hS_pos).2 hz_sub
    rwa [degenSlopeVal_of_eq_zero (exQuadDegD_deriv_alpha α)] at hlim
  have hR_sl := wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt hbot_L
  have hL_sl := wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt hbot_R
  have hrem := rem_appendix_thresholds_of_infinite_slopes hs hαγ hwf hξ_α hz hflux hR_sl hL_sl
  have hzero : IsZeroSlopeAtGamma γ φ := isZeroSlopeAtGamma_iff.mpr fun ξ hξ ↦ (hd0_γ ξ hξ).deriv
  exact ⟨hrem.2.1.symm, (hrem.2.2.2.2 hzero).symm⟩

/-- **Remark A.1, part 2 (`L2147`)**: in Example 2.1 (``) when `α = γ ∈ (0, 1)`,
the explicit wavefront `φ(ξ) = (e^ξ + 1)⁻¹` has speed `c = 0`, strictly negative derivative at
`α`, and `h(α) = α(1 - α) > 0`, so Proposition A.1 `(b)` (`prop_reg_alpha_eq`) forces
`critSpeedC11 = 0`. -/
theorem rem_appendix_example1_critSpeedC11_eq_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let f : ℝ → ℝ := fun φ ↦ -φ ^ 3 + ((2 * α + 1) / 2) * φ ^ 2 + (α - α) * φ
    let D : ℝ → ℝ := fun φ ↦ α - φ
    let g : ℝ → ℝ := fun φ ↦ φ * (1 - φ) * (φ - α)
    0 < derivWithin f (Icc 0 1) α ∧ critSpeedC11 f D g α α = 0 := by
  intro f D g
  have hs := example1_isSignChangingBistableSystem hα hα
  obtain ⟨hwf, hcls, _, hd_neg⟩ := example1_isWavefront hα hα
  have hhα : derivWithin f (Icc 0 1) α = α * (1 - α) := by
    have hd : HasDerivAt f (-3 * α ^ 2 + (2 * α + 1) * α + (α - α)) α :=
      ((((hasDerivAt_id' α).pow 3).neg.add
        (((hasDerivAt_id' α).pow 2).const_mul ((2 * α + 1) / 2))).add
        ((hasDerivAt_id' α).const_mul (α - α))).congr_deriv (by ring)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hα.1 hα.2), hd.deriv]; ring
  have hhα_pos : 0 < derivWithin f (Icc 0 1) α := by
    rw [hhα]; exact mul_pos hα.1 (sub_pos.mpr hα.2)
  have hc11_ge : (0 : EReal) ≤ critSpeedC11 f D g α α := (nec_bounds hs le_rfl hwf).2.1
  refine ⟨hhα_pos, ?_⟩
  rcases lt_or_eq_of_le hc11_ge with hlt | heq
  · exfalso
    let ξ₂ := alphaPlateauRight (fun ξ ↦ (Real.exp ξ + 1)⁻¹) α
    have hd0 := ((prop_reg_alpha_eq hs rfl hwf).2.2.2.2.1 hlt).1
    have hdiff := (hcls.2.1 ξ₂ (mem_univ ξ₂)).hasDerivAt.hasDerivWithinAt (s := Ici ξ₂)
    have heq1 := hd0.derivWithin (uniqueDiffWithinAt_Ici ξ₂)
    have heq2 := hdiff.derivWithin (uniqueDiffWithinAt_Ici ξ₂)
    exact (hd_neg ξ₂).ne (heq2.symm.trans heq1)
  · exact heq.symm

end RemarkAppendix

end Papers.arxiv_2107_10530

end

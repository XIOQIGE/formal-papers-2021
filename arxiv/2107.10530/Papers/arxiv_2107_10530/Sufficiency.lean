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

public import Papers.arxiv_2107_10530.InverseProfile

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sufficiency of the First-Order Reduction and Zero-Slope Characterization at `γ`

Constructs wavefront profiles from solutions of the singular first-order problems `(3.6)` and
`(3.7)` (Proposition 3.2) and characterizes zero-slope crossings at `γ` when `α < γ` for
Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term* (`arXiv:2107.10530v1`, Sections 3 and 5).

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Wavefront level bounds & sufficiency (``)**:
  `wavefront_level_bounds_eq`, `wavefront_exists_eq`,
  `wavefront_of_firstOrderRedSol_of_integrable`, `wavefront_of_firstOrderRedSol_ne`,
  `wavefront_of_firstOrderRedSol_eq`, `wavefront_of_firstOrderRedSolPrime_zero`, `prop_suff`.
* **Zero-slope predicate & derivative at `γ`**:
  `IsZeroSlopeAtGamma`, `wavefront_hasDerivAt_at_gamma_of_lt`,
  `redSol_apply_gamma_eq_zero_iff_exists_deriv_eq_zero`,
  `isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero`,
  `existsUnique_eq_gamma_and_deriv_eq_div_neg_of_redSol_pos`.

## Source correspondence (`BCM3_21_07_21.tex`, `arXiv:2107.10530v1`)

* Section 3 (``, L884–897) & Section 5 (L1484–1603):
  `wavefront_of_firstOrderRedSol_ne`, `wavefront_of_firstOrderRedSol_eq`,
  `wavefront_of_firstOrderRedSolPrime_zero`, `prop_suff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Branch Endpoint Calculus, Plateau Helpers, and Sufficiency -/

section Sufficiency

theorem wavefront_level_bounds_eq {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsWavefront f D g c φ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, a ≤ b ∧
      (∀ ξ < a, u < φ ξ) ∧ (∀ ξ ∈ Icc a b, φ ξ = u) ∧ (∀ ξ > b, φ ξ < u) := by
  obtain ⟨ξL, hξL⟩ := (hwf.tendsto_atBot.eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨ξR, hξR⟩ := (hwf.tendsto_atTop.eventually (gt_mem_nhds hu.1)).exists
  have hLR : ξL < ξR := by by_contra h; linarith [hwf.antitone (not_lt.mp h), hu.1, hu.2]
  obtain ⟨ξ₀, _, hφξ₀⟩ :=
    intermediate_value_Icc' hLR.le hwf.continuous.continuousOn ⟨hξR.le, hξL.le⟩
  let S_le : Set ℝ := φ ⁻¹' Iic u; let S_ge : Set ℝ := φ ⁻¹' Ici u
  have hSle : BddBelow S_le := ⟨ξL, fun ξ hξ ↦ by
    by_contra h; linarith [hwf.antitone (not_le.mp h).le, show φ ξ ≤ u from hξ]⟩
  have hSge : BddAbove S_ge := ⟨ξR, fun ξ hξ ↦ by
    by_contra h; linarith [hwf.antitone (not_le.mp h).le, show u ≤ φ ξ from hξ]⟩
  let a := sInf S_le; let b := sSup S_ge
  have ha_mem : φ a ≤ u := (isClosed_Iic.preimage hwf.continuous).csInf_mem ⟨ξ₀, hφξ₀.le⟩ hSle
  have hb_mem : u ≤ φ b := (isClosed_Ici.preimage hwf.continuous).csSup_mem ⟨ξ₀, hφξ₀.ge⟩ hSge
  have hlt_a : ∀ ξ < a, u < φ ξ := fun ξ hξ ↦ not_le.mp fun hm ↦ hξ.not_ge (csInf_le hSle hm)
  have hgt_b : ∀ ξ > b, φ ξ < u := fun ξ hξ ↦ not_le.mp fun hm ↦ hξ.not_ge (le_csSup hSge hm)
  have hφa : φ a = u :=
    have : (𝓝[<] a).NeBot := nhdsLT_neBot a
    le_antisymm ha_mem (ge_of_tendsto (hwf.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (eventually_of_mem (self_mem_nhdsWithin (s := Iio a))
        fun t ht ↦ (hlt_a t ht).le))
  have hφb : φ b = u :=
    have : (𝓝[>] b).NeBot := nhdsGT_neBot b
    le_antisymm (le_of_tendsto (hwf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (self_mem_nhdsWithin (s := Ioi b)) fun t ht ↦ (hgt_b t ht).le)) hb_mem
  exact ⟨a, b, (csInf_le hSle hφξ₀.le).trans (le_csSup hSge hφξ₀.ge), hlt_a,
    fun ξ hξ ↦ le_antisymm (hφa ▸ hwf.antitone hξ.1) (hφb ▸ hwf.antitone hξ.2), hgt_b⟩

theorem wavefront_exists_eq {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsWavefront f D g c φ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ ξ : ℝ, φ ξ = u :=
  let ⟨a, _, hab, _, hIcc, _⟩ := wavefront_level_bounds_eq hwf hu; ⟨a, hIcc a ⟨le_rfl, hab⟩⟩

private lemma exists_real_of_branchLeftBound_ne_bot {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD : ContinuousOn D (Ioo a b)) (hz : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hne : branchLeftBound D z a b ≠ ⊥) :
    ∃ l : ℝ, l < 0 ∧ branchLeftBound D z a b = (l : EReal) := by
  have hlt := branchLeftBound_neg hab hD hz hz_ne hneg
  lift branchLeftBound D z a b to ℝ using ⟨(hlt.trans (EReal.coe_lt_top 0)).ne, hne⟩ with l
  exact ⟨l, EReal.coe_lt_coe_iff.mp hlt, rfl⟩

private lemma exists_real_of_branchRightBound_ne_top {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD : ContinuousOn D (Ioo a b)) (hz : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hne : branchRightBound D z a b ≠ ⊤) :
    ∃ r : ℝ, 0 < r ∧ branchRightBound D z a b = (r : EReal) := by
  have hgt := branchRightBound_pos hab hD hz hz_ne hneg
  lift branchRightBound D z a b to ℝ using ⟨hne, (EReal.bot_lt_coe 0 |>.trans hgt).ne'⟩ with r
  exact ⟨r, EReal.coe_lt_coe_iff.mp hgt, rfl⟩

private lemma continuous_antitone_if_le (f₁ f₂ : ℝ → ℝ) (x₀ : ℝ)
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (ha₁ : Antitone f₁) (ha₂ : Antitone f₂) (heq : f₁ x₀ = f₂ x₀) :
    Continuous (fun ξ ↦ if ξ ≤ x₀ then f₁ ξ else f₂ ξ) ∧
      Antitone (fun ξ ↦ if ξ ≤ x₀ then f₁ ξ else f₂ ξ) := by
  refine ⟨Continuous.if_le hc₁ hc₂ continuous_id continuous_const fun _ hx ↦ hx ▸ heq,
    fun x y hxy ↦ ?_⟩
  rcases le_or_gt x x₀ with hx | hx <;> rcases le_or_gt y x₀ with hy | hy
  · simpa [hx, hy] using ha₁ hxy
  · simpa [hx, hy.not_ge] using (ha₂ hy.le).trans (heq ▸ ha₁ hx)
  · exfalso; linarith
  · simpa [hx.not_ge, hy.not_ge] using ha₂ hxy

private lemma hasDerivAt_zero_of_const_left {ψ ψ' : ℝ → ℝ} {x₀ y δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcont : Continuous ψ) (hconst : ∀ t ≤ x₀, ψ t = y)
    (hd : ∀ s ∈ Ioo x₀ (x₀ + δ₀), HasDerivAt ψ (ψ' s) s)
    (htend : Tendsto ψ' (𝓝 x₀) (𝓝 0)) : HasDerivAt ψ 0 x₀ := by
  have hL : HasDerivWithinAt ψ 0 (Iic x₀) x₀ :=
    (hasDerivAt_const x₀ y).hasDerivWithinAt.congr (fun _ ht ↦ hconst _ ht) (hconst x₀ le_rfl)
  have hR : HasDerivWithinAt ψ 0 (Ici x₀) x₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    refine ⟨min δ δ₀, lt_min hδ hδ₀, fun t ht hdist ↦ ?_⟩
    have hlt : x₀ < t := lt_of_le_of_ne ht.1 (Ne.symm (by simpa using ht.2))
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] at hdist
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont.continuousOn
      fun s hs ↦ hd s ⟨hs.1, hs.2.trans (by linarith [min_le_right δ δ₀])⟩
    rw [slope_def_field, ← hc_eq]; refine hball ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    exact lt_of_lt_of_le (by linarith [hc.2]) (hdist.le.trans (min_le_left δ δ₀))
  simpa [Iic_union_Ici] using hL.union hR

private lemma branchProfile_hasDerivAt_leftBound {D z : ℝ → ℝ} {a b l : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Icc a b)) (hDb : D b ≠ 0)
    (hz_cont : ContinuousOn z (Icc a b)) (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hzb : z b = 0)
    (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) (hl : branchLeftBound D z a b = (l : EReal))
    (hderiv : ∀ ξ ∈ branchDomain D z a b, HasDerivAt (branchProfile D z a b)
      (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ) :
    HasDerivAt (branchProfile D z a b) 0 l := by
  have hD_oo := hD_cont.mono Ioo_subset_Icc_self; have hz_oo := hz_cont.mono Ioo_subset_Icc_self
  have hl_neg : l < 0 := EReal.coe_lt_coe_iff.mp
    (hl ▸ branchLeftBound_neg hab hD_oo hz_oo hz_ne hneg)
  have hψ_cont := branchProfile_continuous hab hD_oo hz_oo hz_ne hneg
  refine hasDerivAt_zero_of_const_left (neg_pos.mpr hl_neg) hψ_cont
    (fun _ ht ↦ branchProfile_eq_left_of_le hD_oo hz_oo hz_ne hneg
      (hl ▸ EReal.coe_le_coe_iff.mpr ht))
    (fun s hs ↦ hderiv s <| by
      rw [mem_branchDomain, hl]
      exact ⟨EReal.coe_lt_coe_iff.mpr hs.1, (EReal.coe_lt_coe_iff.mpr (by linarith [hs.2])).trans
        (branchRightBound_pos hab hD_oo hz_oo hz_ne hneg)⟩) ?_
  have hψl : Tendsto (branchProfile D z a b) (𝓝 l) (𝓝 b) := by
    have ht : Tendsto (branchProfile D z a b) (𝓝 l) (𝓝 (branchProfile D z a b l)) :=
      hψ_cont.continuousAt.tendsto
    rwa [branchProfile_eq_left_of_le hD_oo hz_oo hz_ne hneg hl.symm.le] at ht
  rw [← show z b / D b = 0 by rw [hzb, zero_div]]
  exact ((hz_cont b (right_mem_Icc.mpr hab.le)).div
    (hD_cont b (right_mem_Icc.mpr hab.le)) hDb).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψl
      (Eventually.of_forall fun t ↦ branchProfile_mem_Icc hab t))

private lemma branchProfile_hasDerivAt_rightBound {D z : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Icc a b)) (hDa : D a ≠ 0)
    (hz_cont : ContinuousOn z (Icc a b)) (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hza : z a = 0)
    (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) (hr : branchRightBound D z a b = (r : EReal))
    (hderiv : ∀ ξ ∈ branchDomain D z a b, HasDerivAt (branchProfile D z a b)
      (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ) :
    HasDerivAt (branchProfile D z a b) 0 r := by
  have hD_oo := hD_cont.mono Ioo_subset_Icc_self; have hz_oo := hz_cont.mono Ioo_subset_Icc_self
  have hr_pos : 0 < r := EReal.coe_lt_coe_iff.mp
    (hr ▸ branchRightBound_pos hab hD_oo hz_oo hz_ne hneg)
  have hψ_cont := branchProfile_continuous hab hD_oo hz_oo hz_ne hneg
  have hneg_d : HasDerivAt (fun t ↦ branchProfile D z a b (-t)) 0 (-r) := by
    refine hasDerivAt_zero_of_const_left hr_pos (hψ_cont.comp continuous_neg)
      (fun _ ht ↦ branchProfile_eq_right_of_le hab hD_oo hz_oo hz_ne hneg
        (hr ▸ EReal.coe_le_coe_iff.mpr (by linarith)))
      (fun s hs ↦ ((hderiv (-s) <| by
        rw [mem_branchDomain, hr]
        exact ⟨(branchLeftBound_neg hab hD_oo hz_oo hz_ne hneg).trans
          (EReal.coe_lt_coe_iff.mpr (by linarith [hs.2])),
          EReal.coe_lt_coe_iff.mpr (by linarith [hs.1])⟩).comp s (hasDerivAt_neg s))) ?_
    have hψr : Tendsto (fun t ↦ branchProfile D z a b (-t)) (𝓝 (-r)) (𝓝 a) := by
      have ht : Tendsto (fun t ↦ branchProfile D z a b (-t)) (𝓝 (-r))
          (𝓝 (branchProfile D z a b (- -r))) :=
        (hψ_cont.comp continuous_neg).continuousAt.tendsto
      rwa [neg_neg, branchProfile_eq_right_of_le hab hD_oo hz_oo hz_ne hneg hr.le] at ht
    have hcomp : Tendsto (fun t ↦ z (branchProfile D z a b (-t)) / D (branchProfile D z a b (-t)))
        (𝓝 (-r)) (𝓝 0) := by
      rw [← show z a / D a = 0 by rw [hza, zero_div]]
      exact ((hz_cont a (left_mem_Icc.mpr hab.le)).div
        (hD_cont a (left_mem_Icc.mpr hab.le)) hDa).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψr
          (Eventually.of_forall fun t ↦ branchProfile_mem_Icc hab (-t)))
    simpa using hcomp.mul_const (-1 : ℝ)
  exact ((hneg_d.comp r (hasDerivAt_neg r)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ show branchProfile D z a b x = branchProfile D z a b (- -x) by
      rw [neg_neg])).congr_deriv (by ring)

private lemma branch_rightSide_piece {f D g z : ℝ → ℝ} {α γ a b c r : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hD_ne : ∀ t ∈ Ioo a b, D t ≠ 0) (hz_cont : ContinuousOn z (Icc a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hz_ode : ∀ t ∈ Ioo a b, HasDerivAt z (derivWithin f (Icc 0 1) t - c - D t * g t / z t) t)
    (hgb : g b = 0) (hzb : z b = 0) (hr : branchRightBound D z a b = (r : EReal)) :
    IsTravelingWave f D g (Iio r) c (branchProfile D z a b) ∧
      (∀ ξ < r, z (branchProfile D z a b ξ) =
        D (branchProfile D z a b ξ) * deriv (branchProfile D z a b) ξ) ∧
      (∀ ξ ∈ branchDomain D z a b, HasDerivAt (branchProfile D z a b)
        (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ) ∧
      branchProfile D z a b r = a ∧ Continuous (branchProfile D z a b) ∧
      Antitone (branchProfile D z a b) ∧ Tendsto (branchProfile D z a b) atBot (𝓝 b) := by
  have hD_cc := hs.diffusivity.continuousOn.mono (Icc_subset_Icc ha0 hb1)
  have hD_oo := hD_cc.mono Ioo_subset_Icc_self; have hz_oo := hz_cont.mono Ioo_subset_Icc_self
  obtain ⟨hcls, hpts, hψ_cont, hψ_anti⟩ :=
    branchProfile_isClassicalTWOn hs ha0 hab hb1 hD_ne hz_oo hz_ne hneg hz_ode
  have hderiv : ∀ ξ ∈ branchDomain D z a b, HasDerivAt (branchProfile D z a b)
      (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ := fun ξ hξ ↦ (hpts ξ hξ).2.1
  have hflux : ∀ ξ < r, z (branchProfile D z a b ξ) =
      D (branchProfile D z a b ξ) * deriv (branchProfile D z a b) ξ := fun ξ hξr ↦ by
    by_cases hdom : ξ ∈ branchDomain D z a b
    · rw [(hderiv ξ hdom).deriv, mul_div_cancel₀ _
        (hD_ne _ (branchProfile_mem_Ioo_and_time hD_oo hz_oo hz_ne hneg hdom).1)]
    · have hnotL : (ξ : EReal) ≤ branchLeftBound D z a b :=
        not_lt.mp fun h ↦ hdom ⟨h, hr ▸ EReal.coe_lt_coe_iff.mpr hξr⟩
      obtain ⟨l, _, hl⟩ := exists_real_of_branchLeftBound_ne_bot hab hD_oo hz_oo hz_ne hneg
        fun hb ↦ (EReal.bot_lt_coe ξ).not_ge (hb ▸ hnotL)
      rcases lt_or_eq_of_le (EReal.coe_le_coe_iff.mp (hl ▸ hnotL)) with hlt | rfl
      · have hev : branchProfile D z a b =ᶠ[𝓝 ξ] fun _ ↦ b :=
          eventually_of_mem (Iio_mem_nhds hlt) fun _ ht ↦
            branchProfile_eq_left_of_le hD_oo hz_oo hz_ne hneg
              (hl ▸ EReal.coe_le_coe_iff.mpr ht.le)
        rw [hev.eq_of_nhds, hev.deriv_eq, deriv_const, mul_zero, hzb]
      · rw [branchProfile_eq_left_of_le hD_oo hz_oo hz_ne hneg (hl ▸ le_rfl), hzb]
        by_cases hDb : D b = 0
        · rw [hDb, zero_mul]
        · rw [(branchProfile_hasDerivAt_leftBound hab hD_cc hDb hz_cont hz_ne hzb hneg hl
            hderiv).deriv, mul_zero]
  have htw : IsTravelingWave f D g (Iio r) c (branchProfile D z a b) := by
    by_cases hbot : branchLeftBound D z a b = ⊥
    · rw [show Iio r = branchDomain D z a b by
        ext ξ; simp [mem_branchDomain, hbot, hr, EReal.bot_lt_coe, EReal.coe_lt_coe_iff]]
      exact hcls.1
    · obtain ⟨l, _, hl⟩ := exists_real_of_branchLeftBound_ne_bot hab hD_oo hz_oo hz_ne hneg hbot
      let S : Finset ℝ := {l}
      have htw_off : IsTravelingWave f D g (Iio r \ (S : Set ℝ)) c (branchProfile D z a b) := by
        rw [show Iio r \ (S : Set ℝ) = Iio l ∪ branchDomain D z a b by
          ext ξ; simp only [S, Finset.coe_singleton, Set.mem_sdiff, mem_Iio, mem_singleton_iff,
            mem_union, mem_branchDomain, hl, hr, EReal.coe_lt_coe_iff]
          have h12 := EReal.coe_lt_coe_iff.mp ((hl ▸ branchLeftBound_neg hab hD_oo hz_oo hz_ne hneg)
            |>.trans (hr ▸ branchRightBound_pos hab hD_oo hz_oo hz_ne hneg))
          exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne h2).imp id fun h ↦ ⟨h, h1⟩,
            fun h ↦ h.elim (fun h ↦ ⟨h.trans h12, h.ne⟩) fun h ↦ ⟨h.2, h.1.ne'⟩⟩]
        exact ((isTravelingWave_const isOpen_Iio c ⟨ha0.trans hab.le, hb1⟩ hgb).congr_on
          fun _ hξ ↦ (branchProfile_eq_left_of_le hD_oo hz_oo hz_ne hneg
            (hl ▸ EReal.coe_le_coe_iff.mpr hξ.le)).symm).disjoint_union
          hs.convection.continuousOn hs.reaction.continuousOn hcls.1
          (disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge (EReal.coe_lt_coe_iff.mp (hl ▸ h2.1)).le)
      exact isTravelingWave_of_piecewise_classical hs.convection.continuousOn
        hs.diffusivity.continuousOn hs.reaction.continuousOn isOpen_Iio hψ_cont.continuousOn
        (fun ξ _ ↦ ⟨ha0.trans (branchProfile_mem_Icc hab ξ).1,
          (branchProfile_mem_Icc hab ξ).2.trans hb1⟩) htw_off
        (hz_cont.comp hψ_cont.continuousOn fun ξ _ ↦ branchProfile_mem_Icc hab ξ)
        (ae_restrict_of_forall_mem (isOpen_Iio.sdiff S.finite_toSet.isClosed).measurableSet
          fun ξ hξ ↦ hflux ξ hξ.1)
  exact ⟨htw, hflux, hderiv, branchProfile_eq_right_of_le hab hD_oo hz_oo hz_ne hneg
    (hr ▸ le_rfl), hψ_cont, hψ_anti, branchProfile_tendsto_atBot hab hD_oo hz_oo hz_ne hneg⟩

private lemma branch_leftSide_piece {f D g z : ℝ → ℝ} {α γ a b c l : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hD_ne : ∀ t ∈ Ioo a b, D t ≠ 0) (hz_cont : ContinuousOn z (Icc a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hz_ode : ∀ t ∈ Ioo a b, HasDerivAt z (derivWithin f (Icc 0 1) t - c - D t * g t / z t) t)
    (hga : g a = 0) (hza : z a = 0) (hl : branchLeftBound D z a b = (l : EReal)) :
    IsTravelingWave f D g (Ioi l) c (branchProfile D z a b) ∧
      (∀ ξ > l, z (branchProfile D z a b ξ) =
        D (branchProfile D z a b ξ) * deriv (branchProfile D z a b) ξ) ∧
      (∀ ξ ∈ branchDomain D z a b, HasDerivAt (branchProfile D z a b)
        (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ) ∧
      branchProfile D z a b l = b ∧ Continuous (branchProfile D z a b) ∧
      Antitone (branchProfile D z a b) ∧ Tendsto (branchProfile D z a b) atTop (𝓝 a) := by
  have hD_cc := hs.diffusivity.continuousOn.mono (Icc_subset_Icc ha0 hb1)
  have hD_oo := hD_cc.mono Ioo_subset_Icc_self; have hz_oo := hz_cont.mono Ioo_subset_Icc_self
  obtain ⟨hcls, hpts, hψ_cont, hψ_anti⟩ :=
    branchProfile_isClassicalTWOn hs ha0 hab hb1 hD_ne hz_oo hz_ne hneg hz_ode
  have hderiv : ∀ ξ ∈ branchDomain D z a b, HasDerivAt (branchProfile D z a b)
      (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ := fun ξ hξ ↦ (hpts ξ hξ).2.1
  have hflux : ∀ ξ > l, z (branchProfile D z a b ξ) =
      D (branchProfile D z a b ξ) * deriv (branchProfile D z a b) ξ := fun ξ hξl ↦ by
    by_cases hdom : ξ ∈ branchDomain D z a b
    · rw [(hderiv ξ hdom).deriv, mul_div_cancel₀ _
        (hD_ne _ (branchProfile_mem_Ioo_and_time hD_oo hz_oo hz_ne hneg hdom).1)]
    · have hnotR : branchRightBound D z a b ≤ (ξ : EReal) :=
        not_lt.mp fun h ↦ hdom ⟨hl ▸ EReal.coe_lt_coe_iff.mpr hξl, h⟩
      obtain ⟨r, _, hr⟩ := exists_real_of_branchRightBound_ne_top hab hD_oo hz_oo hz_ne hneg
        fun ht ↦ (EReal.coe_lt_top ξ).not_ge (ht ▸ hnotR)
      rcases lt_or_eq_of_le (EReal.coe_le_coe_iff.mp (hr ▸ hnotR)) with hgt | rfl
      · have hev : branchProfile D z a b =ᶠ[𝓝 ξ] fun _ ↦ a :=
          eventually_of_mem (Ioi_mem_nhds hgt) fun _ ht ↦
            branchProfile_eq_right_of_le hab hD_oo hz_oo hz_ne hneg
              (hr ▸ EReal.coe_le_coe_iff.mpr ht.le)
        rw [hev.eq_of_nhds, hev.deriv_eq, deriv_const, mul_zero, hza]
      · rw [branchProfile_eq_right_of_le hab hD_oo hz_oo hz_ne hneg (hr ▸ le_rfl), hza]
        by_cases hDa : D a = 0
        · rw [hDa, zero_mul]
        · rw [(branchProfile_hasDerivAt_rightBound hab hD_cc hDa hz_cont hz_ne hza hneg hr
            hderiv).deriv, mul_zero]
  have htw : IsTravelingWave f D g (Ioi l) c (branchProfile D z a b) := by
    by_cases htop : branchRightBound D z a b = ⊤
    · rw [show Ioi l = branchDomain D z a b by
        ext ξ; simp [mem_branchDomain, hl, htop, EReal.coe_lt_top, EReal.coe_lt_coe_iff]]
      exact hcls.1
    · obtain ⟨r, _, hr⟩ := exists_real_of_branchRightBound_ne_top hab hD_oo hz_oo hz_ne hneg htop
      let S : Finset ℝ := {r}
      have htw_off : IsTravelingWave f D g (Ioi l \ (S : Set ℝ)) c (branchProfile D z a b) := by
        rw [show Ioi l \ (S : Set ℝ) = branchDomain D z a b ∪ Ioi r by
          ext ξ; simp only [S, Finset.coe_singleton, Set.mem_sdiff, mem_Ioi, mem_singleton_iff,
            mem_union, mem_branchDomain, hl, hr, EReal.coe_lt_coe_iff]
          have h12 := EReal.coe_lt_coe_iff.mp ((hl ▸ branchLeftBound_neg hab hD_oo hz_oo hz_ne hneg)
            |>.trans (hr ▸ branchRightBound_pos hab hD_oo hz_oo hz_ne hneg))
          exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne h2).imp (fun h ↦ ⟨h1, h⟩) id,
            fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.ne⟩) fun h ↦ ⟨h12.trans h, h.ne'⟩⟩]
        exact hcls.1.disjoint_union hs.convection.continuousOn hs.reaction.continuousOn
          ((isTravelingWave_const isOpen_Ioi c ⟨ha0, hab.le.trans hb1⟩ hga).congr_on fun _ hξ ↦
            (branchProfile_eq_right_of_le hab hD_oo hz_oo hz_ne hneg
              (hr ▸ EReal.coe_le_coe_iff.mpr hξ.le)).symm)
          (disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge (EReal.coe_lt_coe_iff.mp (hr ▸ h1.2)).le)
      exact isTravelingWave_of_piecewise_classical hs.convection.continuousOn
        hs.diffusivity.continuousOn hs.reaction.continuousOn isOpen_Ioi hψ_cont.continuousOn
        (fun ξ _ ↦ ⟨ha0.trans (branchProfile_mem_Icc hab ξ).1,
          (branchProfile_mem_Icc hab ξ).2.trans hb1⟩) htw_off
        (hz_cont.comp hψ_cont.continuousOn fun ξ _ ↦ branchProfile_mem_Icc hab ξ)
        (ae_restrict_of_forall_mem (isOpen_Ioi.sdiff S.finite_toSet.isClosed).measurableSet
          fun ξ hξ ↦ hflux ξ hξ.1)
  exact ⟨htw, hflux, hderiv, branchProfile_eq_left_of_le hD_oo hz_oo hz_ne hneg (hl ▸ le_rfl),
    hψ_cont, hψ_anti, branchProfile_tendsto_atTop hab hD_oo hz_oo hz_ne hneg⟩

theorem wavefront_of_firstOrderRedSol_of_integrable {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hz : IsFirstOrderRedSol f D g α c z)
    (hintL : IntervalIntegrable (fun s ↦ D s / z s) volume (α / 2) α)
    (hintR : IntervalIntegrable (fun s ↦ D s / z s) volume α ((α + 1) / 2)) :
    ∃ φ : ℝ → ℝ, IsWavefront f D g c φ ∧
      (∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) ∧ φ 0 = α := by
  have hα := hs.diffusivity.alpha_mem
  have hD_L := hs.diffusivity.continuousOn.mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hα.2.le))
  have hD_R := hs.diffusivity.continuousOn.mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hα.1.le))
  have hz_L := hz.1.mono (Icc_subset_Icc_right hα.2.le)
  have hz_R := hz.1.mono (Icc_subset_Icc_left hα.1.le)
  have hzL_ne : ∀ t ∈ Ioo 0 α, z t ≠ 0 := fun _ h ↦ (hz.2.1 _ h).ne
  have hzR_ne : ∀ t ∈ Ioo α 1, z t ≠ 0 := fun _ h ↦ (hz.2.2.1 _ h).ne'
  have hnegL : ∀ t ∈ Ioo 0 α, z t / D t < 0 :=
    fun _ h ↦ div_neg_of_neg_of_pos (hz.2.1 _ h) (hs.diffusivity.pos_left h)
  have hnegR : ∀ t ∈ Ioo α 1, z t / D t < 0 :=
    fun _ h ↦ div_neg_of_pos_of_neg (hz.2.2.1 _ h) (hs.diffusivity.neg_right h)
  obtain ⟨rR, _, hrR⟩ := exists_real_of_branchRightBound_ne_top hα.2 hD_R
    (hz_R.mono Ioo_subset_Icc_self) hzR_ne hnegR
    ((branchRightBound_ne_top_iff hα.2 hD_R (hz_R.mono Ioo_subset_Icc_self)
      hzR_ne hnegR).mpr hintR).1
  obtain ⟨lL, _, hlL⟩ := exists_real_of_branchLeftBound_ne_bot hα.1 hD_L
    (hz_L.mono Ioo_subset_Icc_self) hzL_ne hnegL
    ((branchLeftBound_ne_bot_iff hα.1 hD_L (hz_L.mono Ioo_subset_Icc_self) hzL_ne hnegL).mpr
      (by simpa only [zero_add] using hintL)).1
  obtain ⟨htwR, hfluxR, _, hψR_0, hψR_cont, hψR_anti, hψR_bot⟩ := branch_rightSide_piece hs
    hα.1.le hα.2 le_rfl (fun _ ht ↦ (hs.diffusivity.neg_right ht).ne) hz_R hzR_ne hnegR
    (fun t ht ↦ hz.2.2.2.2.2.2 t ⟨⟨hα.1.trans ht.1, ht.2⟩, ht.1.ne'⟩) hs.reaction.map_one
    hz.2.2.2.2.2.1 hrR
  obtain ⟨htwL, hfluxL, _, hψL_0, hψL_cont, hψL_anti, hψL_top⟩ := branch_leftSide_piece hs
    le_rfl hα.1 hα.2.le (fun _ ht ↦ (hs.diffusivity.pos_left ht).ne') hz_L hzL_ne hnegL
    (fun t ht ↦ hz.2.2.2.2.2.2 t ⟨⟨ht.1, ht.2.trans hα.2⟩, ht.2.ne⟩) hs.reaction.map_zero
    hz.2.2.2.1 hlL
  let φ : ℝ → ℝ :=
    fun ξ ↦ if ξ ≤ 0 then branchProfile D z α 1 (ξ + rR) else branchProfile D z 0 α (ξ + lL)
  have hφL : ∀ {ξ}, ξ ≤ 0 → φ ξ = branchProfile D z α 1 (ξ + rR) :=
    fun h ↦ ite_eq_left_iff.mpr fun h1 ↦ absurd h h1
  have hφR : ∀ {ξ}, 0 < ξ → φ ξ = branchProfile D z 0 α (ξ + lL) :=
    fun h ↦ ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h.not_ge
  have hφ_0 : φ 0 = α := by rw [hφL le_rfl, zero_add, hψR_0]
  obtain ⟨hφ_cont, hφ_anti⟩ := continuous_antitone_if_le
    (fun ξ ↦ branchProfile D z α 1 (ξ + rR)) (fun ξ ↦ branchProfile D z 0 α (ξ + lL)) 0
    (hψR_cont.comp (continuous_id.add_const rR)) (hψL_cont.comp (continuous_id.add_const lL))
    (fun _ _ hxy ↦ hψR_anti (by linarith)) (fun _ _ hxy ↦ hψL_anti (by linarith))
    (by rw [zero_add, zero_add, hψR_0, hψL_0])
  have hφ_mem : ∀ ξ, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ ↦ (le_or_gt ξ 0).elim
    (fun h ↦ let hm := branchProfile_mem_Icc (D := D) (z := z) hα.2 (ξ + rR)
      hφL h ▸ ⟨hα.1.le.trans hm.1, hm.2⟩)
    fun h ↦ let hm := branchProfile_mem_Icc (D := D) (z := z) hα.1 (ξ + lL)
      hφR h ▸ ⟨hm.1, hm.2.trans hα.2.le⟩
  let S : Finset ℝ := {0}
  have htw_off : IsTravelingWave f D g (univ \ (S : Set ℝ)) c φ := by
    rw [show univ \ (S : Set ℝ) = Iio 0 ∪ Ioi 0 by ext ξ; simp [S]]
    have hR' := htwR.translate_open rR; have hL' := htwL.translate_open lL
    rw [show (fun ξ : ℝ ↦ ξ + rR) ⁻¹' Iio rR = Iio 0 by ext; simp] at hR'
    rw [show (fun ξ : ℝ ↦ ξ + lL) ⁻¹' Ioi lL = Ioi 0 by ext; simp] at hL'
    exact (hR'.congr_on fun _ (hξ : _ < 0) ↦ (hφL hξ.le).symm).disjoint_union
      hs.convection.continuousOn hs.reaction.continuousOn
      (hL'.congr_on fun _ (hξ : 0 < _) ↦ (hφR hξ).symm)
      (disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2)
  have hflux_ne0 : ∀ ξ : ℝ, ξ ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ := fun ξ hξ ↦ by
    rcases lt_or_gt_of_ne hξ with hlt | hgt
    · have hev : φ =ᶠ[𝓝 ξ] fun t ↦ branchProfile D z α 1 (t + rR) :=
        eventually_of_mem (Iio_mem_nhds hlt) fun _ ht ↦ hφL ht.le
      rw [hφL hlt.le, hev.deriv_eq, deriv_comp_add_const]; exact hfluxR (ξ + rR) (by linarith)
    · have hev : φ =ᶠ[𝓝 ξ] fun t ↦ branchProfile D z 0 α (t + lL) :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun _ ht ↦ hφR ht
      rw [hφR hgt, hev.deriv_eq, deriv_comp_add_const]; exact hfluxL (ξ + lL) (by linarith)
  exact ⟨φ, ⟨isGlobalTW_of_piecewise_classical hs.convection.continuousOn
    hs.diffusivity.continuousOn hs.reaction.continuousOn hφ_cont hφ_mem htw_off
    (hz.1.comp_continuous hφ_cont hφ_mem) ((ae_iff.mpr (by simp) :
      ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0).mono fun ξ hξ ↦ hflux_ne0 ξ hξ),
    hφ_anti, (hψR_bot.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := rR)))).congr'
      (eventually_lt_atBot (0 : ℝ) |>.mono fun _ hξ ↦ (hφL hξ.le).symm),
    (hψL_top.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := lL)))).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hξ ↦ (hφR hξ).symm)⟩,
    fun ξ hDξ ↦ hflux_ne0 ξ fun h0 ↦ hDξ (by rw [h0, hφ_0, hs.diffusivity.apply_alpha]), hφ_0⟩

/-- **Wavefront builder from the singular first-order reduction when `α ≠ γ`**:
given a sign-changing bistable system with `α ≠ γ` and a reduced solution `z`, constructs a
wavefront `φ` with speed `c` realizing `z(φ ξ) = D(φ ξ) * deriv φ ξ` wherever `D(φ ξ) ≠ 0`. -/
theorem wavefront_of_firstOrderRedSol_ne {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hne : α ≠ γ)
    (hz : IsFirstOrderRedSol f D g α c z) :
    ∃ φ : ℝ → ℝ, IsWavefront f D g c φ ∧
      (∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) :=
  let ⟨hL, hR⟩ := intervalIntegrable_div_alpha_of_ne_gamma hs hne hz
  let ⟨φ, hwf, hflux, _⟩ := wavefront_of_firstOrderRedSol_of_integrable hs hz hL hR
  ⟨φ, hwf, hflux⟩

/-- **Wavefront builder from the singular first-order reduction when `α = γ`**:
given a sign-changing bistable system with `α = γ`, steepness at `γ`, and a reduced solution `z`,
constructs a wavefront `φ` with speed `c` attaining `γ` and realizing
`z(φ ξ) = D(φ ξ) * deriv φ ξ` wherever `D(φ ξ) ≠ 0`. -/
theorem wavefront_of_firstOrderRedSol_eq {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hsteep : IsIntegrableSteepAtGamma g γ) (hz : IsFirstOrderRedSol f D g α c z) :
    ∃ φ : ℝ → ℝ, IsWavefront f D g c φ ∧
      (∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) ∧ ∃ ξ_γ : ℝ, φ ξ_γ = γ :=
  let ⟨hL, hR⟩ := intervalIntegrable_div_alpha_of_eq_gamma hs hαγ hsteep hz
  let ⟨φ, hwf, hflux, h0⟩ := wavefront_of_firstOrderRedSol_of_integrable hs hz hL hR
  ⟨φ, hwf, hflux, 0, hαγ ▸ h0⟩

/-- **Wavefront builder from the weakened singular first-order reduction at `z γ = 0`**:
when `α < γ`, steepness at `γ` holds, and `z` solves the weakened problem with `z γ = 0`,
constructs a three-branch glued wavefront `φ` with speed `c` realizing
`z(φ ξ) = D(φ ξ) * deriv φ ξ` wherever `D(φ ξ) ≠ 0`, attaining `γ`, and having zero derivative
everywhere on `{φ = γ}`. -/
theorem wavefront_of_firstOrderRedSolPrime_zero {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsteep : IsIntegrableSteepAtGamma g γ) (hz : IsFirstOrderRedSolPrime f D g α γ c z)
    (hzγ : z γ = 0) :
    ∃ φ : ℝ → ℝ, IsWavefront f D g c φ ∧
      (∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) ∧
      (∃ ξ_γ : ℝ, φ ξ_γ = γ) ∧ (∀ ξ : ℝ, φ ξ = γ → HasDerivAt φ 0 ξ) := by
  have hα := hs.diffusivity.alpha_mem; have hγ := hs.reaction.gamma_mem
  have hD3 := hs.diffusivity.continuousOn.mono (Icc_subset_Icc_left hγ.1.le)
  have hD2 := hs.diffusivity.continuousOn.mono (Icc_subset_Icc hα.1.le hγ.2.le)
  have hD1 := hs.diffusivity.continuousOn.mono (Icc_subset_Icc_right hα.2.le)
  have hz3 := hz.1.mono (Icc_subset_Icc_left hγ.1.le)
  have hz2 := hz.1.mono (Icc_subset_Icc hα.1.le hγ.2.le)
  have hz1 := hz.1.mono (Icc_subset_Icc_right hα.2.le)
  have hz3_ne : ∀ t ∈ Ioo γ 1, z t ≠ 0 := fun _ h ↦ (hz.2.2.1 _ (Or.inr h)).ne'
  have hz2_ne : ∀ t ∈ Ioo α γ, z t ≠ 0 := fun _ h ↦ (hz.2.2.1 _ (Or.inl h)).ne'
  have hz1_ne : ∀ t ∈ Ioo 0 α, z t ≠ 0 := fun _ h ↦ (hz.2.1 _ h).ne
  have hneg3 : ∀ t ∈ Ioo γ 1, z t / D t < 0 := fun _ h ↦
    div_neg_of_pos_of_neg (hz.2.2.1 _ (Or.inr h)) (hs.diffusivity.neg_right ⟨hαγ.trans h.1, h.2⟩)
  have hneg2 : ∀ t ∈ Ioo α γ, z t / D t < 0 := fun _ h ↦
    div_neg_of_pos_of_neg (hz.2.2.1 _ (Or.inl h)) (hs.diffusivity.neg_right ⟨h.1, h.2.trans hγ.2⟩)
  have hneg1 : ∀ t ∈ Ioo 0 α, z t / D t < 0 :=
    fun _ h ↦ div_neg_of_neg_of_pos (hz.2.1 _ h) (hs.diffusivity.pos_left h)
  obtain ⟨hint_1L, hint_2R⟩ := intervalIntegrable_div_alpha_of_redSolPrime hs hαγ hz
  obtain ⟨hint_2L, hint_3R⟩ := intervalIntegrable_div_gamma_of_lt_gamma hs hαγ hsteep hz hzγ
  obtain ⟨r₃, _, hr₃⟩ := exists_real_of_branchRightBound_ne_top hγ.2
    (hD3.mono Ioo_subset_Icc_self) (hz3.mono Ioo_subset_Icc_self) hz3_ne hneg3
    ((branchRightBound_ne_top_iff hγ.2 (hD3.mono Ioo_subset_Icc_self)
      (hz3.mono Ioo_subset_Icc_self) hz3_ne hneg3).mpr hint_3R).1
  obtain ⟨l₂, _, hl₂⟩ := exists_real_of_branchLeftBound_ne_bot hαγ
    (hD2.mono Ioo_subset_Icc_self) (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2
    ((branchLeftBound_ne_bot_iff hαγ (hD2.mono Ioo_subset_Icc_self)
      (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2).mpr hint_2L).1
  obtain ⟨r₂, _, hr₂⟩ := exists_real_of_branchRightBound_ne_top hαγ
    (hD2.mono Ioo_subset_Icc_self) (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2
    ((branchRightBound_ne_top_iff hαγ (hD2.mono Ioo_subset_Icc_self)
      (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2).mpr hint_2R).1
  obtain ⟨l₁, _, hl₁⟩ := exists_real_of_branchLeftBound_ne_bot hα.1
    (hD1.mono Ioo_subset_Icc_self) (hz1.mono Ioo_subset_Icc_self) hz1_ne hneg1
    ((branchLeftBound_ne_bot_iff hα.1 (hD1.mono Ioo_subset_Icc_self)
      (hz1.mono Ioo_subset_Icc_self) hz1_ne hneg1).mpr (by simpa only [zero_add] using hint_1L)).1
  obtain ⟨htw3, hflux3, hd3_dom, hψ₃_0, hψ₃_cont, hψ₃_anti, hψ₃_bot⟩ :=
    branch_rightSide_piece hs hγ.1.le hγ.2 le_rfl
      (fun _ ht ↦ (hs.diffusivity.neg_right ⟨hαγ.trans ht.1, ht.2⟩).ne) hz3 hz3_ne hneg3
      (fun t ht ↦ hz.2.2.2.2.2.2 t
        ⟨⟨hγ.1.trans ht.1, ht.2⟩, by simp [(hαγ.trans ht.1).ne', ht.1.ne']⟩)
      hs.reaction.map_one hz.2.2.2.2.2.1 hr₃
  obtain ⟨hcls₂, hpts₂, hψ₂_cont, hψ₂_anti⟩ := branchProfile_isClassicalTWOn hs hα.1.le hαγ
    hγ.2.le (fun _ ht ↦ (hs.diffusivity.neg_right ⟨ht.1, ht.2.trans hγ.2⟩).ne)
    (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2 (fun t ht ↦ hz.2.2.2.2.2.2 t
      ⟨⟨hα.1.trans ht.1, ht.2.trans hγ.2⟩, by simp [ht.1.ne', ht.2.ne]⟩)
  obtain ⟨htw1, hflux1, _, hψ₁_W, hψ₁_cont, hψ₁_anti, hψ₁_top⟩ :=
    branch_leftSide_piece hs le_rfl hα.1 hα.2.le (fun _ ht ↦ (hs.diffusivity.pos_left ht).ne')
      hz1 hz1_ne hneg1 (fun t ht ↦ hz.2.2.2.2.2.2 t
        ⟨⟨ht.1, ht.2.trans hα.2⟩, by simp [ht.2.ne, (ht.2.trans hαγ).ne]⟩)
      hs.reaction.map_zero hz.2.2.2.1 hl₁
  let W : ℝ := r₂ - l₂
  have hW_pos : 0 < W := by
    have h1 := EReal.coe_lt_coe_iff.mp (hl₂ ▸ branchLeftBound_neg hαγ
      (hD2.mono Ioo_subset_Icc_self) (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2)
    have h2 := EReal.coe_lt_coe_iff.mp (hr₂ ▸ branchRightBound_pos hαγ
      (hD2.mono Ioo_subset_Icc_self) (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2)
    dsimp [W]; linarith
  have hψ₂_0 : branchProfile D z α γ l₂ = γ := branchProfile_eq_left_of_le
    (hD2.mono Ioo_subset_Icc_self) (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2 (hl₂ ▸ le_rfl)
  have hψ₂_W : branchProfile D z α γ (W + l₂) = α := by
    rw [show W + l₂ = r₂ by dsimp [W]; ring]
    exact branchProfile_eq_right_of_le hαγ (hD2.mono Ioo_subset_Icc_self)
      (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2 (hr₂ ▸ le_rfl)
  let φ₂₁ : ℝ → ℝ :=
    fun ξ ↦ if ξ ≤ W then branchProfile D z α γ (ξ + l₂) else branchProfile D z 0 α (ξ + (l₁ - W))
  let φ : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then branchProfile D z γ 1 (ξ + r₃) else φ₂₁ ξ
  have hφ_3 : ∀ {ξ}, ξ ≤ 0 → φ ξ = branchProfile D z γ 1 (ξ + r₃) :=
    fun h ↦ ite_eq_left_iff.mpr fun h1 ↦ absurd h h1
  have hφ_2 : ∀ {ξ}, 0 < ξ → ξ ≤ W → φ ξ = branchProfile D z α γ (ξ + l₂) := fun h1 h2 ↦ by
    dsimp [φ, φ₂₁]; split_ifs <;> first | rfl | linarith
  have hφ_1 : ∀ {ξ}, W < ξ → φ ξ = branchProfile D z 0 α (ξ + (l₁ - W)) := fun h ↦ by
    dsimp [φ, φ₂₁]; split_ifs <;> first | rfl | linarith [hW_pos]
  have hφ_0 : φ 0 = γ := by rw [hφ_3 le_rfl, zero_add, hψ₃_0]
  obtain ⟨h21_cont, h21_anti⟩ := continuous_antitone_if_le
    (fun ξ ↦ branchProfile D z α γ (ξ + l₂)) (fun ξ ↦ branchProfile D z 0 α (ξ + (l₁ - W))) W
    (hψ₂_cont.comp (continuous_id.add_const l₂))
    (hψ₁_cont.comp (continuous_id.add_const (l₁ - W)))
    (fun _ _ hxy ↦ hψ₂_anti (by linarith)) (fun _ _ hxy ↦ hψ₁_anti (by linarith))
    (by rw [hψ₂_W, show W + (l₁ - W) = l₁ by ring, hψ₁_W])
  obtain ⟨hφ_cont, hφ_anti⟩ := continuous_antitone_if_le
    (fun ξ ↦ branchProfile D z γ 1 (ξ + r₃)) φ₂₁ 0
    (hψ₃_cont.comp (continuous_id.add_const r₃)) h21_cont
    (fun _ _ hxy ↦ hψ₃_anti (by linarith)) h21_anti
    (by dsimp only [φ₂₁]; split_ifs with h
        · rw [zero_add, zero_add, hψ₂_0, hψ₃_0]
        · exact absurd hW_pos.le h)
  have hφ_mem : ∀ ξ, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ ↦ (le_or_gt ξ 0).elim
    (fun h0 ↦ let hm := branchProfile_mem_Icc (D := D) (z := z) hγ.2 (ξ + r₃)
      hφ_3 h0 ▸ ⟨hγ.1.le.trans hm.1, hm.2⟩)
    fun h0 ↦ (le_or_gt ξ W).elim
      (fun hW ↦ let hm := branchProfile_mem_Icc (D := D) (z := z) hαγ (ξ + l₂)
        hφ_2 h0 hW ▸ ⟨hα.1.le.trans hm.1, hm.2.trans hγ.2.le⟩)
      fun hW ↦ let hm := branchProfile_mem_Icc (D := D) (z := z) hα.1 (ξ + (l₁ - W))
        hφ_1 hW ▸ ⟨hm.1, hm.2.trans hα.2.le⟩
  let S : Finset ℝ := {0, W}
  have htw_off : IsTravelingWave f D g (univ \ (S : Set ℝ)) c φ := by
    rw [show univ \ (S : Set ℝ) = (Iio 0 ∪ Ioo 0 W) ∪ Ioi W by
      ext ξ; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, mem_univ,
        mem_insert_iff, mem_singleton_iff, not_or, true_and, mem_union, mem_Iio, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨h0, hW⟩ ↦ (lt_or_gt_of_ne h0).elim (fun h ↦ Or.inl (Or.inl h))
        fun h0' ↦ (lt_or_gt_of_ne hW).elim (fun hW' ↦ Or.inl (Or.inr ⟨h0', hW'⟩)) Or.inr,
        fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ ⟨h.ne, (h.trans hW_pos).ne⟩)
          fun ⟨h1, h2⟩ ↦ ⟨h1.ne', h2.ne⟩) fun h ↦ ⟨(hW_pos.trans h).ne', h.ne'⟩⟩]
    have h3' := htw3.translate_open r₃; have h2' := hcls₂.1.translate_open l₂
    have h1' := htw1.translate_open (l₁ - W)
    rw [show (fun ξ : ℝ ↦ ξ + r₃) ⁻¹' Iio r₃ = Iio 0 by ext; simp] at h3'
    rw [show (fun ξ : ℝ ↦ ξ + l₂) ⁻¹' branchDomain D z α γ = Ioo 0 W by
      ext ξ; simp only [mem_preimage, mem_branchDomain, hl₂, hr₂, EReal.coe_lt_coe_iff, mem_Ioo,
        W]; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩] at h2'
    rw [show (fun ξ : ℝ ↦ ξ + (l₁ - W)) ⁻¹' Ioi l₁ = Ioi W by
      ext ξ; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
      at h1'
    exact ((h3'.congr_on fun _ (hξ : _ < 0) ↦ (hφ_3 hξ.le).symm).disjoint_union
      hs.convection.continuousOn hs.reaction.continuousOn
      (h2'.congr_on fun _ (hξ : _ ∈ Ioo 0 W) ↦ (hφ_2 hξ.1 hξ.2.le).symm)
      (disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2.1)).disjoint_union
      hs.convection.continuousOn hs.reaction.continuousOn
      (h1'.congr_on fun _ (hξ : W < _) ↦ (hφ_1 hξ).symm)
      (disjoint_left.mpr fun _ h1 h2 ↦
        h1.elim (fun h ↦ hW_pos.not_gt (h2.trans h)) fun h ↦ h.2.not_gt h2)
  have hDγ_ne : D γ ≠ 0 := (hs.diffusivity.neg_right ⟨hαγ, hγ.2⟩).ne
  have hd_zero : HasDerivAt φ 0 0 := by
    have hd3 := (branchProfile_hasDerivAt_rightBound hγ.2 hD3 hDγ_ne hz3 hz3_ne hzγ hneg3 hr₃
      hd3_dom).comp_of_eq 0 ((hasDerivAt_id 0).add_const r₃) (zero_add r₃).symm
    have hd2 := (branchProfile_hasDerivAt_leftBound hαγ hD2 hDγ_ne hz2 hz2_ne hzγ hneg2 hl₂
      (fun t ht ↦ (hpts₂ t ht).2.1)).comp_of_eq 0 ((hasDerivAt_id 0).add_const l₂)
      (zero_add l₂).symm
    simp only [mul_one] at hd3 hd2
    have hL : HasDerivWithinAt φ 0 (Iic 0) 0 := hd3.hasDerivWithinAt.congr (fun _ ht ↦ hφ_3 ht)
      (by change φ 0 = branchProfile D z γ 1 (0 + r₃); rw [zero_add, hφ_0, hψ₃_0])
    have hR : HasDerivWithinAt φ 0 (Ici 0) 0 :=
      (hd2.hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhdsGE hW_pos) fun t ht ↦
          (eq_or_lt_of_le ht.1).elim (fun h ↦ by
            subst h; change φ 0 = branchProfile D z α γ (0 + l₂); rw [zero_add, hφ_0, hψ₂_0])
            fun hpos ↦ hφ_2 hpos ht.2)
        (by change φ 0 = branchProfile D z α γ (0 + l₂); rw [zero_add, hφ_0, hψ₂_0])
    simpa [Iic_union_Ici] using hL.union hR
  have hflux_neS : ∀ ξ, ξ ≠ 0 → ξ ≠ W → z (φ ξ) = D (φ ξ) * deriv φ ξ := fun ξ h0 hW ↦ by
    rcases lt_or_gt_of_ne h0 with hlt0 | hgt0
    · have hev : φ =ᶠ[𝓝 ξ] fun t ↦ branchProfile D z γ 1 (t + r₃) :=
        eventually_of_mem (Iio_mem_nhds hlt0) fun _ ht ↦ hφ_3 ht.le
      rw [hφ_3 hlt0.le, hev.deriv_eq, deriv_comp_add_const]; exact hflux3 (ξ + r₃) (by linarith)
    · rcases lt_or_gt_of_ne hW with hltW | hgtW
      · have hev : φ =ᶠ[𝓝 ξ] fun t ↦ branchProfile D z α γ (t + l₂) :=
          eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt0, hltW⟩) fun _ ht ↦ hφ_2 ht.1 ht.2.le
        have hdom : ξ + l₂ ∈ branchDomain D z α γ := by
          rw [mem_branchDomain, hl₂, hr₂, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
          exact ⟨by linarith, by dsimp [W] at hltW; linarith⟩
        rw [hφ_2 hgt0 hltW.le, hev.deriv_eq, deriv_comp_add_const]
        exact (hpts₂ (ξ + l₂) hdom).2.2.symm
      · have hev : φ =ᶠ[𝓝 ξ] fun t ↦ branchProfile D z 0 α (t + (l₁ - W)) :=
          eventually_of_mem (Ioi_mem_nhds hgtW) fun _ ht ↦ hφ_1 ht
        rw [hφ_1 hgtW, hev.deriv_eq, deriv_comp_add_const]
        exact hflux1 (ξ + (l₁ - W)) (by linarith)
  have h𝒱_ae : (fun ξ ↦ z (φ ξ)) =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ := by
    refine (ae_iff.mpr (by
        rw [show {ξ : ℝ | ¬ ξ ∉ (S : Set ℝ)} = (S : Set ℝ) by ext; simp]
        exact S.finite_toSet.measure_zero volume) :
      ∀ᵐ ξ ∂volume, ξ ∉ (S : Set ℝ)).mono fun ξ hξS ↦ ?_
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hξS
    exact hflux_neS ξ hξS.1 hξS.2
  have h_eq_gamma : ∀ ξ, φ ξ = γ → ξ = 0 := fun ξ hξ ↦ by
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · exfalso; rw [hφ_3 hlt.le] at hξ
      by_cases hdom : ξ + r₃ ∈ branchDomain D z γ 1
      · linarith [(branchProfile_mem_Ioo_and_time (hD3.mono Ioo_subset_Icc_self)
          (hz3.mono Ioo_subset_Icc_self) hz3_ne hneg3 hdom).1.1]
      · have hleL : ((ξ + r₃ : ℝ) : EReal) ≤ branchLeftBound D z γ 1 :=
          not_lt.mp fun h ↦ hdom ⟨h, hr₃ ▸ EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        linarith [hγ.2, branchProfile_eq_left_of_le (hD3.mono Ioo_subset_Icc_self)
          (hz3.mono Ioo_subset_Icc_self) hz3_ne hneg3 hleL]
    · rfl
    · exfalso; rcases le_or_gt ξ W with hleW | hgtW
      · rw [hφ_2 hgt hleW] at hξ
        rcases eq_or_lt_of_le hleW with rfl | hltW
        · linarith [hψ₂_W, hαγ]
        · have hdom : ξ + l₂ ∈ branchDomain D z α γ := by
            rw [mem_branchDomain, hl₂, hr₂, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
            exact ⟨by linarith, by dsimp [W] at hltW; linarith⟩
          linarith [(branchProfile_mem_Ioo_and_time (hD2.mono Ioo_subset_Icc_self)
            (hz2.mono Ioo_subset_Icc_self) hz2_ne hneg2 hdom).1.2]
      · rw [hφ_1 hgtW] at hξ
        linarith [(branchProfile_mem_Icc (D := D) (z := z) hα.1 (ξ + (l₁ - W))).2]
  exact ⟨φ, ⟨isGlobalTW_of_piecewise_classical hs.convection.continuousOn
    hs.diffusivity.continuousOn hs.reaction.continuousOn hφ_cont hφ_mem htw_off
    (hz.1.comp_continuous hφ_cont hφ_mem) h𝒱_ae, hφ_anti,
    (hψ₃_bot.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := r₃)))).congr'
      (eventually_lt_atBot (0 : ℝ) |>.mono fun _ hξ ↦ (hφ_3 hξ.le).symm),
    (hψ₁_top.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := l₁ - W)))).congr'
      (eventually_gt_atTop W |>.mono fun _ hξ ↦ (hφ_1 hξ).symm)⟩,
    fun ξ hDξ ↦ by
      by_cases h0 : ξ = 0
      · rw [h0, hφ_0, hd_zero.deriv, mul_zero, hzγ]
      · exact hflux_neS ξ h0 fun hW ↦ hDξ (by
          rw [hW, hφ_2 hW_pos le_rfl, hψ₂_W, hs.diffusivity.apply_alpha]),
    ⟨0, hφ_0⟩, fun ξ hξ ↦ (h_eq_gamma ξ hξ) ▸ hd_zero⟩

/-- **Sufficiency of the singular first-order reduction**: a wavefront with speed `c` exists
whenever `(3.6)` is solvable with `α ≠ γ`, or `(3.6)` is solvable with `α = γ` under reaction
steepness at `γ`, or `(3.7)` is solvable with `z γ = 0`, `α < γ`, and reaction steepness at
`γ`. -/
theorem prop_suff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ)
    (hcase : (∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z ∧
        (α ≠ γ ∨ (α = γ ∧ IsIntegrableSteepAtGamma g γ))) ∨
      (∃ z : ℝ → ℝ, IsFirstOrderRedSolPrime f D g α γ c z ∧
        z γ = 0 ∧ α < γ ∧ IsIntegrableSteepAtGamma g γ)) :
    ∃ φ : ℝ → ℝ, IsWavefront f D g c φ := by
  rcases hcase with ⟨z, hz, hne | ⟨hαγ, hsteep⟩⟩ | ⟨z, hz, hzγ, hαγ, hsteep⟩
  · exact let ⟨φ, hwf, _⟩ := wavefront_of_firstOrderRedSol_ne hs hne hz; ⟨φ, hwf⟩
  · exact let ⟨φ, hwf, _⟩ := wavefront_of_firstOrderRedSol_eq hs hαγ hsteep hz; ⟨φ, hwf⟩
  · exact let ⟨φ, hwf, _⟩ := wavefront_of_firstOrderRedSolPrime_zero hs hαγ hsteep hz hzγ
      ⟨φ, hwf⟩

end Sufficiency

/-! ### 2. Zero-Slope Predicate and Derivative Characterization at `γ` -/

section ZeroSlopeAtGamma

/-- A profile `φ : ℝ → ℝ` has **zero slope at level `γ`** if `deriv φ ξ_γ = 0` at every
crossing `ξ_γ` where `φ ξ_γ = γ`. -/
def IsZeroSlopeAtGamma (γ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ ξ_γ : ℝ, φ ξ_γ = γ → deriv φ ξ_γ = 0

theorem isZeroSlopeAtGamma_def (γ : ℝ) (φ : ℝ → ℝ) :
    IsZeroSlopeAtGamma γ φ = (∀ ξ_γ : ℝ, φ ξ_γ = γ → deriv φ ξ_γ = 0) := by rfl

@[simp, grind =]
theorem isZeroSlopeAtGamma_iff {γ : ℝ} {φ : ℝ → ℝ} :
    IsZeroSlopeAtGamma γ φ ↔ ∀ ξ_γ : ℝ, φ ξ_γ = γ → deriv φ ξ_γ = 0 := by rfl

theorem IsZeroSlopeAtGamma.deriv_eq_zero {γ : ℝ} {φ : ℝ → ℝ}
    (h : IsZeroSlopeAtGamma γ φ) {ξ_γ : ℝ} (hξ : φ ξ_γ = γ) : deriv φ ξ_γ = 0 := h ξ_γ hξ

/-- When `α < γ`, every wavefront realizing `z(φ) = D(φ) φ'` away from `D(φ) = 0` is
differentiable with derivative `z γ / D γ` at every crossing of level `γ`. -/
theorem wavefront_hasDerivAt_at_gamma_of_lt {f D g z : ℝ → ℝ} {α γ c ξ_γ : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) (hξ : φ ξ_γ = γ) :
    HasDerivAt φ (z γ / D γ) ξ_γ := by
  have hDγ_ne : D γ ≠ 0 := (hs.diffusivity.neg_right ⟨hαγ, hs.reaction.gamma_lt_one⟩).ne
  have hopen : IsOpen {ξ : ℝ | D (φ ξ) ≠ 0} := isOpen_ne_fun
    (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
    continuous_const
  have hDξ_ne : D (φ ξ_γ) ≠ 0 := hξ.symm ▸ hDγ_ne
  obtain ⟨hdiff, _⟩ := hasDerivAt_flux_of_isTravelingWave_ne_zero
    hs.convection.contDiffOn hs.diffusivity.contDiffOn hs.reaction.continuousOn
    (hwf.globalTW.mono hopen (subset_univ _)) (fun _ ht ↦ ht) hDξ_ne
  have hprod := hflux ξ_γ hDξ_ne; rw [hξ] at hprod
  exact (eq_div_of_mul_eq hDγ_ne (by linarith) : deriv φ ξ_γ = z γ / D γ) ▸ hdiff.hasDerivAt

/-- When `α < γ`, `z γ = 0` holds iff the wavefront `φ` has zero derivative at some `γ`-level
point. -/
theorem redSol_apply_gamma_eq_zero_iff_exists_deriv_eq_zero {f D g z : ℝ → ℝ} {α γ c : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    z γ = 0 ↔ ∃ ξ_γ : ℝ, φ ξ_γ = γ ∧ deriv φ ξ_γ = 0 := by
  have hDγ_ne : D γ ≠ 0 := (hs.diffusivity.neg_right ⟨hαγ, hs.reaction.gamma_lt_one⟩).ne
  refine ⟨fun hzγ ↦ ?_, fun ⟨ξ_γ, hξ_γ, hd0⟩ ↦ ?_⟩
  · obtain ⟨ξ_γ, hξ_γ⟩ := wavefront_exists_eq hwf hs.reaction.gamma_mem
    exact ⟨ξ_γ, hξ_γ, by rw [(wavefront_hasDerivAt_at_gamma_of_lt hs hαγ hwf hflux hξ_γ).deriv,
      hzγ, zero_div]⟩
  · have hprod := hflux ξ_γ (hξ_γ.symm ▸ hDγ_ne); rw [hξ_γ, hd0, mul_zero] at hprod; exact hprod

/-- When `α < γ`, `IsZeroSlopeAtGamma γ φ` holds iff `z γ = 0`. -/
theorem isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero {f D g z : ℝ → ℝ} {α γ c : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    IsZeroSlopeAtGamma γ φ ↔ z γ = 0 := by
  refine ⟨fun hzero ↦
      (redSol_apply_gamma_eq_zero_iff_exists_deriv_eq_zero hs hαγ hwf hflux).mpr ?_,
    fun hzγ ξ_γ hξ_γ ↦ ?_⟩
  · obtain ⟨ξ_γ, hξ_γ⟩ := wavefront_exists_eq hwf hs.reaction.gamma_mem
    exact ⟨ξ_γ, hξ_γ, hzero ξ_γ hξ_γ⟩
  · rw [(wavefront_hasDerivAt_at_gamma_of_lt hs hαγ hwf hflux hξ_γ).deriv, hzγ, zero_div]

/-- When `α < γ` and `0 < z γ`, the wavefront crosses `γ` at a unique point `ξ_γ`, where its
slope equals `z γ / D γ < 0`. -/
theorem existsUnique_eq_gamma_and_deriv_eq_div_neg_of_redSol_pos
    {f D g z : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) (hzγ : 0 < z γ) :
    (∃! ξ_γ : ℝ, φ ξ_γ = γ) ∧
      ∀ ξ_γ : ℝ, φ ξ_γ = γ → HasDerivAt φ (z γ / D γ) ξ_γ ∧ deriv φ ξ_γ < 0 := by
  have hDγ_neg : D γ < 0 := hs.diffusivity.neg_right ⟨hαγ, hs.reaction.gamma_lt_one⟩
  have hslope : ∀ ξ_γ : ℝ, φ ξ_γ = γ → HasDerivAt φ (z γ / D γ) ξ_γ ∧ deriv φ ξ_γ < 0 :=
    fun ξ_γ hξ_γ ↦ let hd := wavefront_hasDerivAt_at_gamma_of_lt hs hαγ hwf hflux hξ_γ
    ⟨hd, hd.deriv ▸ div_neg_of_pos_of_neg hzγ hDγ_neg⟩
  refine ⟨?_, hslope⟩
  obtain ⟨ξ₂, ξ₁, hξ₂₁, hlt₂, hIcc, hgt₁⟩ := wavefront_level_bounds_eq hwf hs.reaction.gamma_mem
  have heq : ξ₂ = ξ₁ := by
    by_contra hne; have hlt := lt_of_le_of_ne hξ₂₁ hne; let m := (ξ₂ + ξ₁) / 2
    have hev : φ =ᶠ[𝓝 m] fun _ ↦ γ := eventually_of_mem
      (isOpen_Ioo.mem_nhds (⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩ : m ∈ Ioo ξ₂ ξ₁))
      fun t ht ↦ hIcc t (Ioo_subset_Icc_self ht)
    exact (hslope m (hIcc m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩)).2.ne
      (by rw [hev.deriv_eq, deriv_const])
  subst heq; refine ⟨ξ₂, hIcc ξ₂ ⟨le_rfl, le_rfl⟩, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y ξ₂ with hlt | rfl | hgt
  · exact absurd hy (hlt₂ y hlt).ne'
  · rfl
  · exact absurd hy (hgt₁ y hgt).ne

end ZeroSlopeAtGamma

end Papers.arxiv_2107_10530

end

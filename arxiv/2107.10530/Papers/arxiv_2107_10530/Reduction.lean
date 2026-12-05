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

public import Papers.arxiv_2107_10530.Gluing

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Singular First-Order Reduction for Sign-Changing Bistable Wavefronts

This module formalizes the necessity direction of the singular first-order reduction of wavefront
profiles to problems `(3.6)` and `(3.7)` (Proposition 3.1) for Diego Berti, Andrea Corli, and Luisa
Malaguti, *Diffusion-convection reaction equations with sign-changing diffusivity and bistable
reaction term* (`arXiv:2107.10530v1`, Section 3). Together with the interior regularity and flux
continuity results in `Regularity` and the converse piecewise continuous-flux gluing and plateau
stretching results in `Gluing`, this module re-exports the complete regularity, gluing, and
reduction layer of the formalization.

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **Strict monotonicity away from `{0, 1, α, γ}` (`(3.8)`)**: `wavefront_strictAnti_off_zeros`.
* **Reduction to `(3.6)` when `α ≥ γ` (Proposition 3.1(i))**:
  `exists_firstOrderRedSol_of_wavefront_ge`.
* **Reduction to `(3.7)` and `(3.6)` when `α < γ` (Proposition 3.1(ii))**:
  `exists_firstOrderRedSolPrime_of_wavefront_lt`,
  `exists_firstOrderRedSol_of_wavefront_lt_of_sublinear`.
* **Unique crossing and negative slope at `γ`**:
  `existsUnique_eq_gamma_and_deriv_neg_of_wavefront`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 3 (``, ``, ``,
    ``): `wavefront_strictAnti_off_zeros`,
    `exists_firstOrderRedSol_of_wavefront_ge`, `exists_firstOrderRedSolPrime_of_wavefront_lt`,
    `exists_firstOrderRedSol_of_wavefront_lt_of_sublinear`,
    `existsUnique_eq_gamma_and_deriv_neg_of_wavefront`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Strict Monotonicity Away from `{0, 1, α, γ}` and Piecewise Inverse Branches -/

section BranchReduction

/-- **Strict negativity of `φ'` away from `{0, 1, α, γ}` (`(3.8)` in Proposition 3.1)**:
for any sign-changing bistable system and wavefront `φ`, at every `ξ ∈ ℝ` with
`φ ξ ∉ ({0, 1, α, γ} : Set ℝ)`, `φ` is differentiable at `ξ` and `deriv φ ξ < 0`. -/
theorem wavefront_strictAnti_off_zeros {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hwf : IsWavefront f D g c φ) {ξ : ℝ}
    (hξ : φ ξ ∉ ({0, 1, α, γ} : Set ℝ)) :
    HasDerivAt φ (deriv φ ξ) ξ ∧ deriv φ ξ < 0 := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hξ
  obtain ⟨h0, h1, hα, hγ⟩ := hξ
  have hmem := hwf.range_subset_Icc ξ
  have hIoo : φ ξ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0),
    lt_of_le_of_ne hmem.2 h1⟩
  have hD_ne_pt : D (φ ξ) ≠ 0 := by
    rcases lt_trichotomy (φ ξ) α with hlt | heq | hgt
    · exact (hs.diffusivity.pos_left ⟨hIoo.1, hlt⟩).ne'
    · exact absurd heq hα
    · exact (hs.diffusivity.neg_right ⟨hgt, hIoo.2⟩).ne
  have hg_ne_pt : g (φ ξ) ≠ 0 := fun hg0 ↦ by
    rcases (hs.reaction.eq_zero_iff hmem).mp hg0 with h | h | h
    · exact h0 h
    · exact hγ h
    · exact h1 h
  have hopen : IsOpen {t : ℝ | D (φ t) ≠ 0} :=
    isOpen_ne_fun (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
      continuous_const
  have htw_ne : IsTravelingWave f D g {t : ℝ | D (φ t) ≠ 0} c φ :=
    hwf.globalTW.mono hopen (subset_univ _)
  obtain ⟨hdiff, hflux_deriv⟩ := hasDerivAt_flux_of_isTravelingWave_ne_zero
    hs.convection.contDiffOn hs.diffusivity.contDiffOn hs.reaction.continuousOn htw_ne
    (fun _ ht ↦ ht) hD_ne_pt
  refine ⟨hdiff.hasDerivAt, ?_⟩
  have hle : deriv φ ξ ≤ 0 := hwf.antitone.deriv_nonpos
  refine lt_of_le_of_ne hle fun hderiv0 ↦ ?_
  -- If `deriv φ ξ = 0`, then `F(t) = D(φ t) * deriv φ t` vanishes at `ξ` and has nonzero
  -- derivative `-g(φ ξ)` at `ξ`, forcing `deriv φ > 0` on one side of `ξ`!
  let F : ℝ → ℝ := fun t ↦ D (φ t) * deriv φ t
  have hF0 : F ξ = 0 := by simp [F, hderiv0]
  have hF_deriv : HasDerivAt F (-g (φ ξ)) ξ := by
    refine hflux_deriv.congr_deriv ?_
    rw [hderiv0]; ring
  have hslope := hasDerivAt_iff_tendsto_slope.mp hF_deriv
  rcases lt_or_gt_of_ne hg_ne_pt with hg_neg | hg_pos
  · -- `-g(φ ξ) > 0`: for `t > ξ` close to `ξ`, `F t > 0`; if `D(φ ξ) > 0`, use `t > ξ`,
    -- if `D(φ ξ) < 0`, use `t < ξ` where `F t < 0`!
    have hpos_d : 0 < -g (φ ξ) := neg_pos.mpr hg_neg
    rcases lt_or_gt_of_ne hD_ne_pt with hD_neg | hD_pos
    · have : (𝓝[<] ξ).NeBot := nhdsLT_neBot ξ
      have hev1 : ∀ᶠ t in 𝓝[<] ξ, 0 < slope F ξ t :=
        (hslope.mono_left (nhdsWithin_mono ξ fun _ ht ↦ ne_of_lt ht)).eventually
          (lt_mem_nhds hpos_d)
      have hev2 : ∀ᶠ t in 𝓝[<] ξ, D (φ t) < 0 :=
        ((hs.diffusivity.continuousOn.comp_continuous hwf.continuous
          hwf.range_subset_Icc).continuousAt.eventually (gt_mem_nhds hD_neg)).filter_mono
          nhdsWithin_le_nhds
      have hev_all : ∀ᶠ t in 𝓝[<] ξ, (t < ξ ∧ 0 < slope F ξ t) ∧ D (φ t) < 0 :=
        ((eventually_mem_nhdsWithin.and hev1).and hev2)
      obtain ⟨t, ⟨ht_lt, ht_slope⟩, ht_D⟩ := hev_all.exists
      rw [slope_def_field, hF0, sub_zero] at ht_slope
      have hFt_neg : F t < 0 := by
        have hden : t - ξ < 0 := sub_neg.mpr ht_lt
        exact (div_pos_iff.mp ht_slope).resolve_left (fun h ↦ h.2.not_gt hden) |>.1
      have hφ'_pos : 0 < deriv φ t := pos_of_mul_neg_right hFt_neg ht_D.le
      exact absurd hwf.antitone.deriv_nonpos (not_le_of_gt hφ'_pos)
    · have : (𝓝[>] ξ).NeBot := nhdsGT_neBot ξ
      have hev1 : ∀ᶠ t in 𝓝[>] ξ, 0 < slope F ξ t :=
        (hslope.mono_left (nhdsWithin_mono ξ fun _ ht ↦ ne_of_gt ht)).eventually
          (lt_mem_nhds hpos_d)
      have hev2 : ∀ᶠ t in 𝓝[>] ξ, 0 < D (φ t) :=
        ((hs.diffusivity.continuousOn.comp_continuous hwf.continuous
          hwf.range_subset_Icc).continuousAt.eventually (lt_mem_nhds hD_pos)).filter_mono
          nhdsWithin_le_nhds
      have hev_all : ∀ᶠ t in 𝓝[>] ξ, (ξ < t ∧ 0 < slope F ξ t) ∧ 0 < D (φ t) :=
        ((eventually_mem_nhdsWithin.and hev1).and hev2)
      obtain ⟨t, ⟨ht_gt, ht_slope⟩, ht_D⟩ := hev_all.exists
      rw [slope_def_field, hF0, sub_zero] at ht_slope
      have hFt_pos : 0 < F t := by
        have hden : 0 < t - ξ := sub_pos.mpr ht_gt
        exact (div_pos_iff.mp ht_slope).resolve_right (fun h ↦ h.2.not_gt hden) |>.1
      have hφ'_pos : 0 < deriv φ t := pos_of_mul_pos_right hFt_pos ht_D.le
      exact absurd hwf.antitone.deriv_nonpos (not_le_of_gt hφ'_pos)
  · have hneg_d : -g (φ ξ) < 0 := neg_lt_zero.mpr hg_pos
    rcases lt_or_gt_of_ne hD_ne_pt with hD_neg | hD_pos
    · have : (𝓝[>] ξ).NeBot := nhdsGT_neBot ξ
      have hev1 : ∀ᶠ t in 𝓝[>] ξ, slope F ξ t < 0 :=
        (hslope.mono_left (nhdsWithin_mono ξ fun _ ht ↦ ne_of_gt ht)).eventually
          (gt_mem_nhds hneg_d)
      have hev2 : ∀ᶠ t in 𝓝[>] ξ, D (φ t) < 0 :=
        ((hs.diffusivity.continuousOn.comp_continuous hwf.continuous
          hwf.range_subset_Icc).continuousAt.eventually (gt_mem_nhds hD_neg)).filter_mono
          nhdsWithin_le_nhds
      have hev_all : ∀ᶠ t in 𝓝[>] ξ, (ξ < t ∧ slope F ξ t < 0) ∧ D (φ t) < 0 :=
        ((eventually_mem_nhdsWithin.and hev1).and hev2)
      obtain ⟨t, ⟨ht_gt, ht_slope⟩, ht_D⟩ := hev_all.exists
      rw [slope_def_field, hF0, sub_zero] at ht_slope
      have hFt_neg : F t < 0 := by
        have hden : 0 < t - ξ := sub_pos.mpr ht_gt
        exact (div_neg_iff.mp ht_slope).resolve_left (fun h ↦ h.2.not_gt hden) |>.1
      have hφ'_pos : 0 < deriv φ t := pos_of_mul_neg_right hFt_neg ht_D.le
      exact absurd hwf.antitone.deriv_nonpos (not_le_of_gt hφ'_pos)
    · have : (𝓝[<] ξ).NeBot := nhdsLT_neBot ξ
      have hev1 : ∀ᶠ t in 𝓝[<] ξ, slope F ξ t < 0 :=
        (hslope.mono_left (nhdsWithin_mono ξ fun _ ht ↦ ne_of_lt ht)).eventually
          (gt_mem_nhds hneg_d)
      have hev2 : ∀ᶠ t in 𝓝[<] ξ, 0 < D (φ t) :=
        ((hs.diffusivity.continuousOn.comp_continuous hwf.continuous
          hwf.range_subset_Icc).continuousAt.eventually (lt_mem_nhds hD_pos)).filter_mono
          nhdsWithin_le_nhds
      have hev_all : ∀ᶠ t in 𝓝[<] ξ, (t < ξ ∧ slope F ξ t < 0) ∧ 0 < D (φ t) :=
        ((eventually_mem_nhdsWithin.and hev1).and hev2)
      obtain ⟨t, ⟨ht_lt, ht_slope⟩, ht_D⟩ := hev_all.exists
      rw [slope_def_field, hF0, sub_zero] at ht_slope
      have hFt_pos : 0 < F t := by
        have hden : t - ξ < 0 := sub_neg.mpr ht_lt
        exact (div_neg_iff.mp ht_slope).resolve_right (fun h ↦ h.2.not_gt hden) |>.1
      have hφ'_pos : 0 < deriv φ t := pos_of_mul_pos_right hFt_pos ht_D.le
      exact absurd hwf.antitone.deriv_nonpos (not_le_of_gt hφ'_pos)

/-- Every value `u ∈ (0, 1)` is attained by a wavefront `φ` on a nonempty compact closed interval
`[a, b]`, with `u < φ ξ` for `ξ < a` and `φ ξ < u` for `ξ > b`. -/
private lemma wavefront_level_bounds {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsWavefront f D g c φ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, a ≤ b ∧
      (∀ ξ < a, u < φ ξ) ∧ (∀ ξ ∈ Icc a b, φ ξ = u) ∧ (∀ ξ > b, φ ξ < u) := by
  obtain ⟨ξL, hξL⟩ := (hwf.tendsto_atBot.eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨ξR, hξR⟩ := (hwf.tendsto_atTop.eventually (gt_mem_nhds hu.1)).exists
  have hLR : ξL < ξR := by
    by_contra hnot
    linarith [hwf.antitone (not_lt.mp hnot), hu.1, hu.2]
  obtain ⟨ξ₀, _, hφξ₀⟩ := intermediate_value_Icc' hLR.le hwf.continuous.continuousOn
    ⟨hξR.le, hξL.le⟩
  let S_le : Set ℝ := φ ⁻¹' Iic u
  let S_ge : Set ℝ := φ ⁻¹' Ici u
  have hSle_ne : S_le.Nonempty := ⟨ξ₀, hφξ₀.le⟩
  have hSge_ne : S_ge.Nonempty := ⟨ξ₀, hφξ₀.ge⟩
  have hSle_bdd : BddBelow S_le := ⟨ξL, fun ξ hξ ↦ by
    by_contra hlt; linarith [hwf.antitone (not_le.mp hlt).le, show φ ξ ≤ u from hξ]⟩
  have hSge_bdd : BddAbove S_ge := ⟨ξR, fun ξ hξ ↦ by
    by_contra hgt; linarith [hwf.antitone (not_le.mp hgt).le, show u ≤ φ ξ from hξ]⟩
  let a := sInf S_le
  let b := sSup S_ge
  have ha_mem : φ a ≤ u :=
    (isClosed_Iic.preimage hwf.continuous).csInf_mem hSle_ne hSle_bdd
  have hb_mem : u ≤ φ b :=
    (isClosed_Ici.preimage hwf.continuous).csSup_mem hSge_ne hSge_bdd
  have hab : a ≤ b := (csInf_le hSle_bdd hφξ₀.le).trans (le_csSup hSge_bdd hφξ₀.ge)
  have hlt_a : ∀ ξ < a, u < φ ξ := fun ξ hξ ↦
    not_le.mp fun hm ↦ not_le_of_gt hξ (csInf_le hSle_bdd hm)
  have hgt_b : ∀ ξ > b, φ ξ < u := fun ξ hξ ↦
    not_le.mp fun hm ↦ not_le_of_gt hξ (le_csSup hSge_bdd hm)
  have hφa : φ a = u := by
    have : (𝓝[<] a).NeBot := nhdsLT_neBot a
    exact le_antisymm ha_mem (ge_of_tendsto
      (hwf.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio a)))
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hlt_a t ht).le))
  have hφb : φ b = u := by
    have : (𝓝[>] b).NeBot := nhdsGT_neBot b
    exact le_antisymm (le_of_tendsto
      (hwf.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi b)))
      (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hgt_b t ht).le)) hb_mem
  refine ⟨a, b, hab, hlt_a, fun ξ hξ ↦ le_antisymm ?_ ?_, hgt_b⟩
  · exact hφa ▸ hwf.antitone hξ.1
  · exact hφb ▸ hwf.antitone hξ.2

/-- **Unified construction of the reduced flux profile `z : ℝ → ℝ` on `[0, 1]`**:
for any sign-changing bistable system and wavefront `φ` with continuous flux extension `𝒱`, the
function `z` defined by `z(u) = 𝒱(sInf (φ ⁻¹' Iic u))` on `(0, 1)` and `0` at `0, 1` satisfies
`z ∘ φ = 𝒱` everywhere on `ℝ`, is continuous on `[0, 1]`, has strict signs off `{0, 1, α, γ}`,
vanishes at `{0, α, 1}`, and satisfies both the singular first-order ODE and the inverse-profile
derivative formula `ζ'(u) = D(u) / z(u)` wherever `u ≠ α` and `u ≠ γ ∨ z u ≠ 0`. -/
private lemma exists_reduced_flux_profile_of_wavefront {f D g : ℝ → ℝ} {α γ c : ℝ}
    {φ 𝒱 : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ)
    (hwf : IsWavefront f D g c φ) (h𝒱_cont : Continuous 𝒱)
    (h𝒱_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ)
    (h𝒱_ne : EqOn 𝒱 (fun ξ ↦ D (φ ξ) * deriv φ ξ) {ξ : ℝ | D (φ ξ) ≠ 0}) :
    ∃ z ζ : ℝ → ℝ,
      ContinuousOn z (Icc 0 1) ∧
      (∀ ξ : ℝ, z (φ ξ) = 𝒱 ξ) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, φ (ζ u) = u ∧ z u = 𝒱 (ζ u)) ∧
      (∀ u ∈ Ioo (0 : ℝ) α, u ≠ γ → z u < 0) ∧
      (∀ u ∈ Ioo α 1, u ≠ γ → 0 < z u) ∧
      z 0 = 0 ∧ z α = 0 ∧ z 1 = 0 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ α → (u ≠ γ ∨ z u ≠ 0) →
        HasDerivAt z (derivWithin f (Icc 0 1) u - c - D u * g u / z u) u ∧
        HasDerivAt ζ (D u / z u) u := by
  have hlim0 := wavefront_flux_tendsto_zero hs hwf h𝒱_cont h𝒱_ae
  let ξ_left : ℝ → ℝ := fun u ↦ sInf (φ ⁻¹' Iic u)
  let z : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else if 1 ≤ u then 0 else 𝒱 (ξ_left u)
  have hz_zero : z 0 = 0 := by simp [z]
  have hz_one : z 1 = 0 := by simp [z]
  have hz_Ioo : ∀ u ∈ Ioo (0 : ℝ) 1, z u = 𝒱 (ξ_left u) := fun u hu ↦ by
    simp [z, not_le.mpr hu.1, not_le.mpr hu.2]
  have h𝒱_const_on_level : ∀ u ∈ Ioo (0 : ℝ) 1,
      φ (ξ_left u) = u ∧ ∀ ξ : ℝ, φ ξ = u → 𝒱 ξ = 𝒱 (ξ_left u) := by
    intro u hu
    obtain ⟨a, b, hab, hlt_a, hIcc, hgt_b⟩ := wavefront_level_bounds hwf hu
    have ha_eq : ξ_left u = a := by
      dsimp [ξ_left]
      refine le_antisymm (csInf_le ⟨a - 1, fun x hx ↦ ?_⟩ (hIcc a ⟨le_rfl, hab⟩).le)
        (le_csInf ⟨a, (hIcc a ⟨le_rfl, hab⟩).le⟩ fun x hx ↦ ?_)
      · by_contra hlt
        have hxa : x < a := by linarith
        linarith [hlt_a x hxa, show φ x ≤ u from hx]
      · by_contra hlt
        linarith [hlt_a x (not_le.mp hlt), show φ x ≤ u from hx]
    rw [ha_eq]
    refine ⟨hIcc a ⟨le_rfl, hab⟩, fun ξ hξ ↦ ?_⟩
    have hξ_mem : ξ ∈ Icc a b := ⟨by by_contra h; exact (hlt_a ξ (not_le.mp h)).ne' hξ,
      by by_contra h; exact (hgt_b ξ (not_le.mp h)).ne hξ⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [show ξ = a from le_antisymm hξ_mem.2 hξ_mem.1]
    · have hae_Ioo : 𝒱 =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_of_ae h𝒱_ae, self_mem_ae_restrict measurableSet_Ioo]
          with t ht ht_mem
        have hev : φ =ᶠ[𝓝 t] fun _ ↦ u :=
          eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs ↦ hIcc s (Ioo_subset_Icc_self hs)
        rw [ht, hev.deriv_eq, deriv_const, mul_zero]
      have h0_Ioo : EqOn 𝒱 (fun _ ↦ 0) (Ioo a b) :=
        Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo h𝒱_cont.continuousOn continuousOn_const
      have h0_Icc : EqOn 𝒱 (fun _ ↦ 0) (Icc a b) := by
        have hcl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hlt.ne]
        exact (EqOn.closure h0_Ioo h𝒱_cont continuous_const).mono hcl
      rw [h0_Icc hξ_mem, h0_Icc ⟨le_rfl, hab⟩]
  have hz_comp : ∀ ξ : ℝ, z (φ ξ) = 𝒱 ξ := by
    intro ξ
    have hmem := hwf.range_subset_Icc ξ
    rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · rw [← h0, hz_zero]
      rcases hlim0.2 with ⟨hpz, _⟩ | ⟨ξ₀, _, hge0, hlt0, _, h𝒱_ξ₀⟩
      · exfalso
        -- If `plateauZeroStart φ = ⊤`, then `0 < φ ξ` for all `ξ`!
        have hgt : (ξ : EReal) < plateauZeroStart φ := hpz ▸ EReal.coe_lt_top ξ
        rw [plateauZeroStart_def, lt_sSup_iff] at hgt
        obtain ⟨_, ⟨t, ht_pos, rfl⟩, hξt⟩ := hgt
        have ht_gt : ξ < t := EReal.coe_lt_coe_iff.mp hξt
        have hpos_t : 0 < φ t := ht_pos
        linarith [hwf.antitone ht_gt.le, h0]
      · have hξ_ge : ξ₀ ≤ ξ := by
          by_contra hlt; linarith [hlt0 ξ (not_le.mp hlt), h0]
        rcases eq_or_lt_of_le hξ_ge with rfl | hgt
        · exact h𝒱_ξ₀.symm
        · have hae_Ioi : 𝒱 =ᵐ[volume.restrict (Ioi ξ₀)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [ae_restrict_of_ae h𝒱_ae, self_mem_ae_restrict measurableSet_Ioi]
              with t ht ht_mem
            have hevt : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
              eventually_of_mem (Ioi_mem_nhds ht_mem) fun s hs ↦ hge0 s hs.le
            rw [ht, hevt.deriv_eq, deriv_const, mul_zero]
          exact (Measure.eqOn_open_of_ae_eq hae_Ioi isOpen_Ioi h𝒱_cont.continuousOn
            continuousOn_const hgt).symm
    · rcases eq_or_lt_of_le hmem.2 with h1 | hlt1
      · rw [h1, hz_one]
        rcases hlim0.1 with ⟨hpe, _⟩ | ⟨ξ₁, _, hle1, hgt1, _, h𝒱_ξ₁⟩
        · exfalso
          have hlt : plateauOneEnd φ < (ξ : EReal) := hpe ▸ EReal.bot_lt_coe ξ
          rw [plateauOneEnd_def, sInf_lt_iff] at hlt
          obtain ⟨_, ⟨t, ht_lt1, rfl⟩, htξ⟩ := hlt
          have hlt_t : φ t < 1 := ht_lt1
          linarith [hwf.antitone (EReal.coe_lt_coe_iff.mp htξ).le, h1]
        · have hξ_le : ξ ≤ ξ₁ := by
            by_contra hgt; linarith [hgt1 ξ (not_le.mp hgt), h1]
          rcases eq_or_lt_of_le hξ_le with rfl | hlt
          · exact h𝒱_ξ₁.symm
          · have hae_Iio : 𝒱 =ᵐ[volume.restrict (Iio ξ₁)] fun _ ↦ (0 : ℝ) := by
              filter_upwards [ae_restrict_of_ae h𝒱_ae, self_mem_ae_restrict measurableSet_Iio]
                with t ht ht_mem
              have hevt : φ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
                eventually_of_mem (Iio_mem_nhds ht_mem) fun s hs ↦ hle1 s hs.le
              rw [ht, hevt.deriv_eq, deriv_const, mul_zero]
            exact (Measure.eqOn_open_of_ae_eq hae_Iio isOpen_Iio h𝒱_cont.continuousOn
              continuousOn_const hlt).symm
      · rw [hz_Ioo (φ ξ) ⟨hpos, hlt1⟩, ((h𝒱_const_on_level (φ ξ) ⟨hpos, hlt1⟩).2 ξ rfl).symm]
  have hz_cont_Ioo : ContinuousOn z (Ioo 0 1) := by
    intro u hu
    let u₁ := u / 2
    let u₂ := (u + 1) / 2
    have hu₁_mem : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u₁]; linarith [hu.1],
      by dsimp [u₁]; linarith [hu.2]⟩
    have hu₂_mem : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [u₂]; linarith [hu.1],
      by dsimp [u₂]; linarith [hu.2]⟩
    let ξ₁ := ξ_left u₁
    let ξ₂ := ξ_left u₂
    have hφξ₁ : φ ξ₁ = u₁ := (h𝒱_const_on_level u₁ hu₁_mem).1
    have hφξ₂ : φ ξ₂ = u₂ := (h𝒱_const_on_level u₂ hu₂_mem).1
    have hξ₂_lt_ξ₁ : ξ₂ < ξ₁ := by
      by_contra hnot
      have hle := hwf.antitone (not_lt.mp hnot)
      dsimp [u₁, u₂] at hφξ₁ hφξ₂; linarith [hu.2]
    have hcont_sub : ContinuousOn z (Icc u₁ u₂) := by
      rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨φ '' (Icc ξ₂ ξ₁ ∩ 𝒱 ⁻¹' C),
        ((isCompact_Icc.inter_right (hC.preimage h𝒱_cont)).image hwf.continuous).isClosed, ?_⟩
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hvC, hv_Icc⟩
        have hv_mem : φ ξ₁ ≤ v ∧ v ≤ φ ξ₂ := ⟨hφξ₁.trans_le hv_Icc.1, hv_Icc.2.trans_eq hφξ₂.symm⟩
        obtain ⟨t, ht_Icc, hφt⟩ := intermediate_value_Icc' hξ₂_lt_ξ₁.le
          hwf.continuous.continuousOn hv_mem
        exact ⟨⟨t, ⟨ht_Icc, by rwa [← hz_comp t, hφt]⟩, hφt⟩, hv_Icc⟩
      · rintro ⟨⟨t, ⟨_, htC⟩, rfl⟩, hv_Icc⟩
        exact ⟨by rwa [hz_comp t], hv_Icc⟩
    have hmem_nhds : Icc u₁ u₂ ∈ 𝓝 u :=
      Icc_mem_nhds (by dsimp [u₁]; linarith [hu.1]) (by dsimp [u₂]; linarith [hu.2])
    exact (hcont_sub.continuousAt hmem_nhds).continuousWithinAt
  have hz_cont_zero : ContinuousWithinAt z (Icc 0 1) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases hlim0.2 with ⟨hpz, h𝒱_top⟩ | ⟨ξ₀, _, hge0, hlt0, _, h𝒱_ξ₀⟩
    · obtain ⟨R, hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h𝒱_top) ε hε)
      have hφR_pos : 0 < φ R := by
        have hgt : (R : EReal) < plateauZeroStart φ := hpz ▸ EReal.coe_lt_top R
        rw [plateauZeroStart_def, lt_sSup_iff] at hgt
        obtain ⟨_, ⟨t, ht_pos, rfl⟩, hRt⟩ := hgt
        exact lt_of_lt_of_le ht_pos (hwf.antitone (EReal.coe_lt_coe_iff.mp hRt).le)
      refine ⟨φ R, hφR_pos, fun v hv hv_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1] at hv_dist
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · simpa [hz_zero] using hε
      · have hv_lt1 : v < 1 := hv_dist.trans_le (hwf.range_subset_Icc R).2
        have hφ_ξv : φ (ξ_left v) = v := (h𝒱_const_on_level v ⟨hv_pos, hv_lt1⟩).1
        have hR_le : R ≤ ξ_left v := by
          by_contra hlt; linarith [hwf.antitone (not_le.mp hlt).le, hφ_ξv, hv_dist]
        rw [hz_Ioo v ⟨hv_pos, hv_lt1⟩, hz_zero]
        exact hR (ξ_left v) hR_le
    · obtain ⟨δ, hδ, h𝒱_ball⟩ := Metric.continuousAt_iff.mp h𝒱_cont.continuousAt ε hε
      have hφ_pos : 0 < φ (ξ₀ - δ / 2) := hlt0 (ξ₀ - δ / 2) (by linarith)
      refine ⟨φ (ξ₀ - δ / 2), hφ_pos, fun v hv hv_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1] at hv_dist
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · simpa [hz_zero] using hε
      · have hv_lt1 : v < 1 := hv_dist.trans_le (hwf.range_subset_Icc (ξ₀ - δ / 2)).2
        have hφ_ξv : φ (ξ_left v) = v := (h𝒱_const_on_level v ⟨hv_pos, hv_lt1⟩).1
        have h1 : ξ₀ - δ / 2 < ξ_left v := by
          by_contra hle; linarith [hwf.antitone (not_lt.mp hle), hφ_ξv, hv_dist]
        have h2 : ξ_left v < ξ₀ := by
          by_contra hge; linarith [hge0 (ξ_left v) (not_lt.mp hge), hφ_ξv, hv_pos]
        rw [hz_Ioo v ⟨hv_pos, hv_lt1⟩, hz_zero, ← h𝒱_ξ₀]
        exact h𝒱_ball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hz_cont_one : ContinuousWithinAt z (Icc 0 1) 1 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases hlim0.1 with ⟨hpe, h𝒱_bot⟩ | ⟨ξ₁, _, hle1, hgt1, _, h𝒱_ξ₁⟩
    · obtain ⟨R, hR⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp h𝒱_bot) ε hε)
      have hφR_lt1 : φ R < 1 := by
        have hlt : plateauOneEnd φ < (R : EReal) := hpe ▸ EReal.bot_lt_coe R
        rw [plateauOneEnd_def, sInf_lt_iff] at hlt
        obtain ⟨_, ⟨t, ht_lt1, rfl⟩, htR⟩ := hlt
        exact lt_of_le_of_lt (hwf.antitone (EReal.coe_lt_coe_iff.mp htR).le) ht_lt1
      refine ⟨1 - φ R, sub_pos.mpr hφR_lt1, fun v hv hv_dist ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.2)] at hv_dist
      rcases eq_or_lt_of_le hv.2 with rfl | hv_lt1
      · simpa [hz_one] using hε
      · have hv_pos : 0 < v := by linarith [(hwf.range_subset_Icc R).1, hv_dist]
        have hφ_ξv : φ (ξ_left v) = v := (h𝒱_const_on_level v ⟨hv_pos, hv_lt1⟩).1
        have hle_R : ξ_left v ≤ R := by
          by_contra hgt; linarith [hwf.antitone (not_le.mp hgt).le, hφ_ξv, hv_dist]
        rw [hz_Ioo v ⟨hv_pos, hv_lt1⟩, hz_one]
        exact hR (ξ_left v) hle_R
    · obtain ⟨δ, hδ, h𝒱_ball⟩ := Metric.continuousAt_iff.mp h𝒱_cont.continuousAt ε hε
      have hφ_lt1 : φ (ξ₁ + δ / 2) < 1 := hgt1 (ξ₁ + δ / 2) (by linarith)
      refine ⟨1 - φ (ξ₁ + δ / 2), sub_pos.mpr hφ_lt1, fun v hv hv_dist ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.2)] at hv_dist
      rcases eq_or_lt_of_le hv.2 with rfl | hv_lt1
      · simpa [hz_one] using hε
      · have hv_pos : 0 < v := by linarith [(hwf.range_subset_Icc (ξ₁ + δ / 2)).1, hv_dist]
        have hφ_ξv : φ (ξ_left v) = v := (h𝒱_const_on_level v ⟨hv_pos, hv_lt1⟩).1
        have h1 : ξ_left v < ξ₁ + δ / 2 := by
          by_contra hge; linarith [hwf.antitone (not_lt.mp hge), hφ_ξv, hv_dist]
        have h2 : ξ₁ < ξ_left v := by
          by_contra hle; linarith [hle1 (ξ_left v) (not_lt.mp hle), hφ_ξv, hv_lt1]
        rw [hz_Ioo v ⟨hv_pos, hv_lt1⟩, hz_one, ← h𝒱_ξ₁]
        exact h𝒱_ball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hz_cont : ContinuousOn z (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · exact hz_cont_zero
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt1
      · exact hz_cont_one
      · exact (hz_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hpos, hlt1⟩)).continuousWithinAt
  -- ODE and inverse derivative at every `u ∈ (0, 1) \ {α}` where `u ≠ γ ∨ z u ≠ 0`.
  have hopen_Dne : IsOpen {t : ℝ | D (φ t) ≠ 0} :=
    isOpen_ne_fun (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
      continuous_const
  have htw_Dne : IsTravelingWave f D g {t : ℝ | D (φ t) ≠ 0} c φ :=
    hwf.globalTW.mono hopen_Dne (subset_univ _)
  have hφ_c2_Dne := contDiffOn_two_of_isTravelingWave_ne_zero
    hs.convection.contDiffOn hs.diffusivity.contDiffOn hs.reaction.continuousOn htw_Dne
    fun _ ht ↦ ht
  have hz_ode_and_inv : ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ α → (u ≠ γ ∨ z u ≠ 0) →
      HasDerivAt z (derivWithin f (Icc 0 1) u - c - D u * g u / z u) u ∧
      HasDerivAt ξ_left (D u / z u) u := by
    intro u hu huα h_or
    let ξu := ξ_left u
    have hφξu : φ ξu = u := (h𝒱_const_on_level u hu).1
    have hDu_ne : D u ≠ 0 := by
      rcases lt_or_gt_of_ne huα with hlt | hgt
      · exact (hs.diffusivity.pos_left ⟨hu.1, hlt⟩).ne'
      · exact (hs.diffusivity.neg_right ⟨hgt, hu.2⟩).ne
    have hDξu_ne : D (φ ξu) ≠ 0 := hφξu.symm ▸ hDu_ne
    obtain ⟨hdiff_ξu, hflux_deriv⟩ := hasDerivAt_flux_of_isTravelingWave_ne_zero
      hs.convection.contDiffOn hs.diffusivity.contDiffOn hs.reaction.continuousOn htw_Dne
      (fun _ ht ↦ ht) hDξu_ne
    have hderiv_neg : deriv φ ξu < 0 := by
      rcases h_or with huγ | hzu_ne
      · refine (wavefront_strictAnti_off_zeros hs hwf ?_).2
        simp [hφξu, hu.1.ne', hu.2.ne, huα, huγ]
      · refine lt_of_le_of_ne hwf.antitone.deriv_nonpos fun hd0 ↦ hzu_ne ?_
        rw [← hφξu, hz_comp ξu, h𝒱_ne hDξu_ne]
        dsimp
        rw [hd0, mul_zero]
    have hzu_eq : z u = D u * deriv φ ξu := by
      rw [← hφξu, hz_comp ξu, h𝒱_ne hDξu_ne]
    have hzu_ne : z u ≠ 0 := by
      rw [hzu_eq]; exact mul_ne_zero hDu_ne hderiv_neg.ne
    have hstrict_φ : HasStrictDerivAt φ (deriv φ ξu) ξu :=
      (hφ_c2_Dne.contDiffAt (hopen_Dne.mem_nhds hDξu_ne)).hasStrictDerivAt_deriv (by norm_num)
    have hderiv_cont : ContinuousOn (deriv φ) {t : ℝ | D (φ t) ≠ 0} := by
      have h1 : ContDiffOn ℝ (0 + 1) φ {t : ℝ | D (φ t) ≠ 0} := hφ_c2_Dne.of_le (by norm_num)
      exact ((contDiffOn_succ_iff_deriv_of_isOpen hopen_Dne).mp h1).2.2.continuousOn
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hopen_Dne.eventually_mem hDξu_ne).and
        ((hderiv_cont.continuousAt (hopen_Dne.mem_nhds hDξu_ne)).eventually
          (gt_mem_nhds hderiv_neg)))
    have hstrictAnti_loc : StrictAntiOn φ (Ioo (ξu - δ) (ξu + δ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hwf.continuous.continuousOn ?_
      intro t ht
      rw [interior_Ioo] at ht
      exact (hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
    have hleft_inv : ∀ᶠ t in 𝓝 ξu, ξ_left (φ t) = t := by
      filter_upwards [isOpen_Ioo.mem_nhds (show ξu ∈ Ioo (ξu - δ) (ξu + δ) by
        exact ⟨by linarith, by linarith⟩)] with t ht
      dsimp [ξ_left]
      refine le_antisymm (csInf_le ⟨ξu - δ, fun s hs ↦ ?_⟩ le_rfl)
        (le_csInf ⟨t, le_rfl⟩ fun s hs ↦ ?_)
      · by_contra hlt
        have h1 : φ ((ξu - δ + t) / 2) ≤ φ s := hwf.antitone (by linarith [ht.1])
        have h2 : φ t < φ ((ξu - δ + t) / 2) :=
          hstrictAnti_loc ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht (by linarith [ht.1])
        linarith [show φ s ≤ φ t from hs]
      · by_contra hlt
        have hlt' : s < t := not_le.mp hlt
        rcases le_or_gt (ξu - δ) s with hs_ge | hs_lt
        · exact absurd (hstrictAnti_loc ⟨lt_of_le_of_ne hs_ge (by
              rintro rfl
              have h1 := hstrictAnti_loc ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht
                (by linarith [ht.1] : (ξu - δ + t) / 2 < t)
              have h2 := hwf.antitone (by linarith [ht.1] : ξu - δ ≤ (ξu - δ + t) / 2)
              linarith [show φ (ξu - δ) ≤ φ t from hs]), hlt'.trans ht.2⟩ ht hlt')
            (not_lt.mpr hs)
        · have h1 := hwf.antitone hs_lt.le
          have h2 := hwf.antitone (by linarith [ht.1] : ξu - δ ≤ (ξu - δ + t) / 2)
          have h3 := hstrictAnti_loc ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht
            (by linarith [ht.1] : (ξu - δ + t) / 2 < t)
          linarith [show φ s ≤ φ t from hs]
    have hinv_deriv : HasDerivAt ξ_left (D u / z u) u := by
      have hd := (hstrict_φ.to_local_left_inverse hderiv_neg.ne hleft_inv).hasDerivAt
      rw [hφξu] at hd
      refine hd.congr_deriv ?_
      rw [hzu_eq]; field_simp [hDu_ne, hderiv_neg.ne]
    have hz_deriv : HasDerivAt z (derivWithin f (Icc 0 1) u - c - D u * g u / z u) u := by
      have h𝒱_deriv : HasDerivAt 𝒱
          ((derivWithin f (Icc 0 1) (φ ξu) - c) * deriv φ ξu - g (φ ξu)) ξu :=
        hflux_deriv.congr_of_eventuallyEq
          (eventually_of_mem (hopen_Dne.mem_nhds hDξu_ne) fun t ht ↦ h𝒱_ne ht)
      have hcomp : HasDerivAt (fun v ↦ 𝒱 (ξ_left v))
          (((derivWithin f (Icc 0 1) (φ ξu) - c) * deriv φ ξu - g (φ ξu)) * (D u / z u)) u :=
        h𝒱_deriv.comp u hinv_deriv
      have hz_eq_loc : z =ᶠ[𝓝 u] fun v ↦ 𝒱 (ξ_left v) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦ hz_Ioo v hv
      refine (hcomp.congr_of_eventuallyEq hz_eq_loc).congr_deriv ?_
      rw [hφξu, hzu_eq]
      field_simp [hDu_ne, hderiv_neg.ne]
    exact ⟨hz_deriv, hinv_deriv⟩
  -- Signs on `(0, α) \ {γ}`, `(α, γ) ∪ (γ, 1)`, and `z α = 0`.
  have hz_neg_off_gamma : ∀ u ∈ Ioo (0 : ℝ) α, u ≠ γ → z u < 0 := by
    intro u hu huγ
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs.diffusivity.alpha_lt_one⟩
    have hφξu : φ (ξ_left u) = u := (h𝒱_const_on_level u hu_Ioo).1
    have hDu_pos : 0 < D (φ (ξ_left u)) := hφξu.symm ▸ hs.diffusivity.pos_left hu
    have hd_neg : deriv φ (ξ_left u) < 0 := by
      refine (wavefront_strictAnti_off_zeros hs hwf ?_).2
      simp [hφξu, hu.1.ne', hu_Ioo.2.ne, hu.2.ne, huγ]
    rw [← hφξu, hz_comp, h𝒱_ne hDu_pos.ne']
    exact mul_neg_of_pos_of_neg hDu_pos hd_neg
  have hz_pos_off_gamma : ∀ u ∈ Ioo α 1, u ≠ γ → 0 < z u := by
    intro u hu huγ
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.diffusivity.alpha_pos.trans hu.1, hu.2⟩
    have hφξu : φ (ξ_left u) = u := (h𝒱_const_on_level u hu_Ioo).1
    have hDu_neg : D (φ (ξ_left u)) < 0 := hφξu.symm ▸ hs.diffusivity.neg_right hu
    have hd_neg : deriv φ (ξ_left u) < 0 := by
      refine (wavefront_strictAnti_off_zeros hs hwf ?_).2
      simp [hφξu, hu_Ioo.1.ne', hu.2.ne, hu.1.ne', huγ]
    rw [← hφξu, hz_comp, h𝒱_ne hDu_neg.ne]
    exact mul_pos_of_neg_of_neg hDu_neg hd_neg
  have hz_alpha : z α = 0 := by
    have hα_cont : ContinuousAt z α :=
      hz_cont.continuousAt (Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one)
    have hle : z α ≤ 0 := by
      let r := if γ < α then γ else 0
      have hr_lt : r < α := by
        dsimp [r]; split_ifs with h <;> [exact h; exact hs.diffusivity.alpha_pos]
      have : (𝓝[Ioo r α] α).NeBot := right_nhdsWithin_Ioo_neBot hr_lt
      refine le_of_tendsto (hα_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo r α))) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := lt_of_le_of_lt (by
        dsimp [r]; split_ifs <;> [exact hs.reaction.gamma_pos.le; exact le_rfl]) hu.1
      have huγ : u ≠ γ := by
        dsimp [r] at hu; split_ifs at hu with h
        · exact hu.1.ne'
        · exact (hu.2.trans_le (not_lt.mp h)).ne
      exact (hz_neg_off_gamma u ⟨hu0, hu.2⟩ huγ).le
    have hge : 0 ≤ z α := by
      let r := if α < γ then γ else 1
      have hα_lt : α < r := by
        dsimp [r]; split_ifs with h <;> [exact h; exact hs.diffusivity.alpha_lt_one]
      have : (𝓝[Ioo α r] α).NeBot := left_nhdsWithin_Ioo_neBot hα_lt
      refine ge_of_tendsto (hα_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo α r))) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu1 : u < 1 := lt_of_lt_of_le hu.2 (by
        dsimp [r]; split_ifs <;> [exact hs.reaction.gamma_lt_one.le; exact le_rfl])
      have huγ : u ≠ γ := by
        dsimp [r] at hu; split_ifs at hu with h
        · exact hu.2.ne
        · exact ((not_lt.mp h).trans_lt hu.1).ne'
      exact (hz_pos_off_gamma u ⟨hu.1, hu1⟩ huγ).le
    exact le_antisymm hle hge
  exact ⟨z, ξ_left, hz_cont, hz_comp, fun u hu ↦ ⟨(h𝒱_const_on_level u hu).1, hz_Ioo u hu⟩,
    hz_neg_off_gamma, hz_pos_off_gamma, hz_zero, hz_alpha, hz_one, hz_ode_and_inv⟩

/-- **Necessity of the singular first-order problem `(3.6)` when `α ≥ γ` (Proposition 3.1(i))**:
if `α ≥ γ` and `(f, D, g)` admits a wavefront with speed `c`, then there exists a solution `z` of
`IsFirstOrderRedSol f D g α c z` satisfying `z(φ ξ) = 𝒱 ξ` for the continuous flux `𝒱`. -/
theorem exists_firstOrderRedSol_of_wavefront_ge {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ ≤ α) (hwf : IsWavefront f D g c φ) :
    ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z ∧
      ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ := by
  obtain ⟨𝒱, h𝒱_cont, h𝒱_ae, h𝒱_ne⟩ := wavefront_flux_continuousExtension hs hwf
  obtain ⟨z, ζ, hz_cont, hz_comp, hζ_mem, hz_neg_off, hz_pos_off, hz0, hzα, hz1, hz_ode⟩ :=
    exists_reduced_flux_profile_of_wavefront hs hwf h𝒱_cont h𝒱_ae h𝒱_ne
  rcases eq_or_lt_of_le hαγ with rfl | hγ_lt_α
  · -- Case `α = γ`: `(0, α) ∪ (α, 1)` contains `γ` nowhere!
    refine ⟨z, ⟨hz_cont, fun u hu ↦ hz_neg_off u hu hu.2.ne,
      fun u hu ↦ hz_pos_off u hu hu.1.ne', hz0, hzα, hz1, fun u ⟨hu, huα⟩ ↦ ?_⟩,
      fun ξ hξ ↦ (hz_comp ξ).trans (h𝒱_ne hξ)⟩
    exact (hz_ode u hu huα (Or.inl huα)).1
  · -- Case `α > γ`: prove `z γ < 0` via the `(777)–(793)` log-divergence contradiction!
    have hz_gamma_le : z γ ≤ 0 := by
      have hcont_γ := hz_cont.continuousAt
        (Icc_mem_nhds hs.reaction.gamma_pos hs.reaction.gamma_lt_one)
      have : (𝓝[Ioo 0 γ] γ).NeBot := right_nhdsWithin_Ioo_neBot hs.reaction.gamma_pos
      refine le_of_tendsto
        (hcont_γ.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 γ))) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hz_neg_off u ⟨hu.1, hu.2.trans hγ_lt_α⟩ hu.2.ne).le
    have hz_gamma_neg : z γ < 0 := by
      refine lt_of_le_of_ne hz_gamma_le fun hzγ0 ↦ ?_
      -- Obtain a linear bound `z u > Δ * (u - γ)` on `(0, γ)` (`Δ > 0`).
      have hh_cont : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
        hs.convection.continuousOn_derivWithin
      obtain ⟨Kh, hKh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
      let Δ : ℝ := max (Kh + |c| + 1) 1
      have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hh_sub_c_lt : ∀ σ ∈ Ioo (0 : ℝ) γ, derivWithin f (Icc 0 1) σ - c < Δ := by
        intro σ hσ
        have hσ_Icc : σ ∈ Icc (0 : ℝ) 1 :=
          ⟨hσ.1.le, (hσ.2.trans hs.reaction.gamma_lt_one).le⟩
        have h1 : derivWithin f (Icc 0 1) σ ≤ Kh := (le_abs_self _).trans (hKh σ hσ_Icc)
        have h2 : -c ≤ |c| := neg_le_abs c
        have h3 : Kh + |c| + 1 ≤ Δ := le_max_left _ _
        linarith
      -- On `[u, γ]` (`u ∈ (0, γ)`), `w(σ) := z(σ) - Δ * (σ - γ)` is continuous, vanishes at `γ`,
      -- and has derivative `z'(σ) - Δ < - D(σ) g(σ) / z(σ) < 0` on `(u, γ)`!
      -- Wait: on `(0, γ)`, `D > 0`, `g < 0`, `z < 0`, so `D * g / z > 0`, so `- D * g / z < 0`!
      -- Thus `z'(σ) = h(σ) - c - D(σ) g(σ) / z(σ) < Δ - 0 = Δ`, so `w'(σ) < 0` on `(0, γ)`!
      -- Since `w` is strictly decreasing on `[u, γ]` and `w(γ) = 0`, we get `w(u) > 0`, i.e.,
      -- `z(u) > Δ * (u - γ)` for ALL `u ∈ (0, γ)`!!
      -- ZERO interval integration needed for `(3.11)` — just `antitoneOn_of_deriv_nonpos`!!
      have hz_gt_lin : ∀ u ∈ Ioo (0 : ℝ) γ, Δ * (u - γ) < z u := by
        intro u hu
        let w : ℝ → ℝ := fun σ ↦ z σ - Δ * (σ - γ)
        have hw_cont : ContinuousOn w (Icc u γ) :=
          (hz_cont.mono (Icc_subset_Icc hu.1.le hs.reaction.gamma_lt_one.le)).sub
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        have hw_deriv : ∀ σ ∈ Ioo u γ,
            HasDerivAt w (derivWithin f (Icc 0 1) σ - c - D σ * g σ / z σ - Δ) σ := by
          intro σ hσ
          have hσ0γ : σ ∈ Ioo (0 : ℝ) γ := ⟨hu.1.trans hσ.1, hσ.2⟩
          have hd1 := (hz_ode σ ⟨hσ0γ.1, hσ0γ.2.trans hs.reaction.gamma_lt_one⟩
            (hσ0γ.2.trans hγ_lt_α).ne (Or.inl hσ0γ.2.ne)).1
          have hd2 : HasDerivAt (fun t ↦ Δ * (t - γ)) Δ σ := by
            simpa using ((hasDerivAt_id σ).sub_const γ).const_mul Δ
          exact hd1.sub hd2
        have hw_strict : StrictAntiOn w (Icc u γ) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc u γ) hw_cont fun σ hσ ↦ ?_
          rw [interior_Icc] at hσ
          rw [(hw_deriv σ hσ).deriv]
          have hσ0γ : σ ∈ Ioo (0 : ℝ) γ := ⟨hu.1.trans hσ.1, hσ.2⟩
          have hD_pos : 0 < D σ := hs.diffusivity.pos_left ⟨hσ0γ.1, hσ0γ.2.trans hγ_lt_α⟩
          have hg_neg : g σ < 0 := hs.reaction.neg_left hσ0γ
          have hz_neg : z σ < 0 := hz_neg_off σ ⟨hσ0γ.1, hσ0γ.2.trans hγ_lt_α⟩ hσ0γ.2.ne
          have hquot_pos : 0 < D σ * g σ / z σ :=
            div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hD_pos hg_neg) hz_neg
          linarith [hh_sub_c_lt σ hσ0γ]
        have hw_lt : w γ < w u := hw_strict ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
        dsimp [w] at hw_lt
        linarith [hzγ0]
      have hDγ_pos : 0 < D γ := hs.diffusivity.pos_left ⟨hs.reaction.gamma_pos, hγ_lt_α⟩
      let d₀ := D γ / 2
      have hd₀_pos : 0 < d₀ := half_pos hDγ_pos
      have hD_contAt : ContinuousAt D γ :=
        hs.diffusivity.continuousOn.continuousAt
          (Icc_mem_nhds hs.reaction.gamma_pos hs.reaction.gamma_lt_one)
      obtain ⟨η, hη, hD_ball⟩ := Metric.eventually_nhds_iff.mp
        (hD_contAt.eventually (lt_mem_nhds (half_lt_self hDγ_pos)))
      let u₀ := max (γ / 2) (γ - η / 2)
      have hu₀_mem : u₀ ∈ Ioo (0 : ℝ) γ := ⟨lt_of_lt_of_le (half_pos hs.reaction.gamma_pos)
        (le_max_left _ _), max_lt (half_lt_self hs.reaction.gamma_pos) (by linarith)⟩
      let L_fun : ℝ → ℝ := fun u ↦ ζ u - (d₀ / Δ) * Real.log (γ - u)
      have hL_deriv : ∀ u ∈ Ioo u₀ γ,
          HasDerivAt L_fun (D u / z u - (d₀ / Δ) * (-1 / (γ - u))) u := by
        intro u hu
        have hu01 : u ∈ Ioo (0 : ℝ) 1 :=
          ⟨hu₀_mem.1.trans hu.1, (hu.2.trans hs.reaction.gamma_lt_one)⟩
        have hdζ := (hz_ode u hu01 (hu.2.trans hγ_lt_α).ne (Or.inl hu.2.ne)).2
        have hsub_pos : 0 < γ - u := sub_pos.mpr hu.2
        have hdlog : HasDerivAt (fun t ↦ Real.log (γ - t)) (-1 / (γ - u)) u :=
          ((hasDerivAt_id u).const_sub γ).log hsub_pos.ne'
        exact hdζ.sub (hdlog.const_mul (d₀ / Δ))
      have hL_anti : AntitoneOn L_fun (Ico u₀ γ) := by
        have hL_diff : DifferentiableOn ℝ L_fun (Ico u₀ γ) := by
          intro u hu
          rcases eq_or_lt_of_le hu.1 with rfl | hgt
          · have hu01 : u₀ ∈ Ioo (0 : ℝ) 1 :=
              ⟨hu₀_mem.1, hu₀_mem.2.trans hs.reaction.gamma_lt_one⟩
            have hdζ := (hz_ode u₀ hu01 (hu₀_mem.2.trans hγ_lt_α).ne
              (Or.inl hu₀_mem.2.ne)).2
            have hdlog := (((hasDerivAt_id u₀).const_sub γ).log
              (sub_pos.mpr hu₀_mem.2).ne').const_mul (d₀ / Δ)
            exact (hdζ.sub hdlog).differentiableAt.differentiableWithinAt
          · exact (hL_deriv u ⟨hgt, hu.2⟩).differentiableAt.differentiableWithinAt
        refine antitoneOn_of_deriv_nonpos (convex_Ico u₀ γ) hL_diff.continuousOn
          (hL_diff.mono interior_subset) fun u hu ↦ ?_
        rw [interior_Ico] at hu
        rw [(hL_deriv u hu).deriv]
        have hu0γ : u ∈ Ioo (0 : ℝ) γ := ⟨hu₀_mem.1.trans hu.1, hu.2⟩
        have hDu_gt : d₀ < D u := by
          refine hD_ball ?_
          rw [Real.dist_eq, abs_lt]
          have : γ - η / 2 ≤ u₀ := le_max_right _ _
          exact ⟨by linarith [hu.1], by linarith [hu.2, hη]⟩
        have hzu_neg : z u < 0 := hz_neg_off u ⟨hu0γ.1, hu0γ.2.trans hγ_lt_α⟩ hu0γ.2.ne
        have hzu_gt : Δ * (u - γ) < z u := hz_gt_lin u hu0γ
        have hneg_zu_pos : 0 < -z u := neg_pos.mpr hzu_neg
        have hneg_zu_lt : -z u < Δ * (γ - u) := by linarith
        have hinv_lt : 1 / (Δ * (γ - u)) < 1 / (-z u) :=
          one_div_lt_one_div_of_lt hneg_zu_pos hneg_zu_lt
        have hmul1 : d₀ / (Δ * (γ - u)) < d₀ / (-z u) := by
          simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv_lt hd₀_pos
        have hmul2 : d₀ / (-z u) ≤ D u / (-z u) :=
          div_le_div_of_nonneg_right hDu_gt.le hneg_zu_pos.le
        have hrew1 : D u / (-z u) = -(D u / z u) := div_neg (D u)
        have hsub_ne : γ - u ≠ 0 := (sub_pos.mpr hu.2).ne'
        have hrew2 : (d₀ / Δ) * (-1 / (γ - u)) = -(d₀ / (Δ * (γ - u))) := by
          field_simp [hΔ_pos.ne', hsub_ne]
        linarith
      let K_target := Real.exp (((ζ α - L_fun u₀ - 1) * Δ) / d₀)
      let δ_u := min ((γ - u₀) / 2) (min (K_target / 2) (1 / 2))
      have hδ_pos : 0 < δ_u := lt_min (half_pos (sub_pos.mpr hu₀_mem.2))
        (lt_min (half_pos (Real.exp_pos _)) (by norm_num))
      let u_test := γ - δ_u
      have hut_mem : u_test ∈ Ico u₀ γ := by
        have h1 : δ_u ≤ (γ - u₀) / 2 := min_le_left _ _
        exact ⟨by dsimp [u_test]; linarith [hu₀_mem.2], by dsimp [u_test]; linarith⟩
      have hL_le : L_fun u_test ≤ L_fun u₀ :=
        hL_anti ⟨le_rfl, hu₀_mem.2⟩ hut_mem hut_mem.1
      have hlog_lt : Real.log (γ - u_test) < ((ζ α - L_fun u₀ - 1) * Δ) / d₀ := by
        have hsub : γ - u_test = δ_u := by dsimp [u_test]; ring
        rw [hsub]
        have hltK : δ_u < K_target :=
          lt_of_le_of_lt (min_le_right _ _)
            (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (Real.exp_pos _)))
        have := Real.log_lt_log hδ_pos hltK
        rwa [Real.log_exp] at this
      have hmul_lt : (d₀ / Δ) * Real.log (γ - u_test) < ζ α - L_fun u₀ - 1 := by
        have hpos_ratio : 0 < d₀ / Δ := div_pos hd₀_pos hΔ_pos
        calc (d₀ / Δ) * Real.log (γ - u_test)
            < (d₀ / Δ) * (((ζ α - L_fun u₀ - 1) * Δ) / d₀) :=
              mul_lt_mul_of_pos_left hlog_lt hpos_ratio
          _ = ζ α - L_fun u₀ - 1 := by field_simp [hd₀_pos.ne', hΔ_pos.ne']
      have hζ_lt : ζ u_test < ζ α := by
        dsimp [L_fun] at hL_le
        linarith
      have hut_01 : u_test ∈ Ioo (0 : ℝ) 1 :=
        ⟨hu₀_mem.1.trans_le hut_mem.1, hut_mem.2.trans hs.reaction.gamma_lt_one⟩
      have hφ_ut : φ (ζ u_test) = u_test := (hζ_mem u_test hut_01).1
      have hφ_α : φ (ζ α) = α := (hζ_mem α hs.diffusivity.alpha_mem).1
      have hle_φ : φ (ζ α) ≤ φ (ζ u_test) := hwf.antitone hζ_lt.le
      linarith [hut_mem.2, hγ_lt_α]
    refine ⟨z, ⟨hz_cont, fun u hu ↦ ?_, fun u hu ↦ hz_pos_off u hu (hγ_lt_α.trans hu.1).ne',
      hz0, hzα, hz1, fun u ⟨hu, huα⟩ ↦ ?_⟩, fun ξ hξ ↦ (hz_comp ξ).trans (h𝒱_ne hξ)⟩
    · rcases eq_or_ne u γ with h_eq | hne
      · exact h_eq ▸ hz_gamma_neg
      · exact hz_neg_off u hu hne
    · rcases eq_or_ne u γ with h_eq | hne
      · subst h_eq
        exact (hz_ode u hs.reaction.gamma_mem hγ_lt_α.ne (Or.inr hz_gamma_neg.ne)).1
      · exact (hz_ode u hu huα (Or.inl hne)).1

/-- **Necessity of the weakened singular first-order problem `(3.7)` when `α < γ`
(Proposition 3.1(ii), first part)**: if `α < γ` and `(f, D, g)` admits a wavefront with speed `c`,
then there exists a solution `z` of `IsFirstOrderRedSolPrime f D g α γ c z` satisfying
`z(φ ξ) = D(φ ξ) * deriv φ ξ` wherever `D(φ ξ) ≠ 0`, and if `z γ ≠ 0` then `z` satisfies
`IsFirstOrderRedSol f D g α c z`. -/
theorem exists_firstOrderRedSolPrime_of_wavefront_lt {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hwf : IsWavefront f D g c φ) :
    ∃ z : ℝ → ℝ, IsFirstOrderRedSolPrime f D g α γ c z ∧
      (∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) ∧
      (z γ ≠ 0 → 0 < z γ ∧ IsFirstOrderRedSol f D g α c z) := by
  obtain ⟨𝒱, h𝒱_cont, h𝒱_ae, h𝒱_ne⟩ := wavefront_flux_continuousExtension hs hwf
  obtain ⟨z, _, hz_cont, hz_comp, _, hz_neg_off, hz_pos_off, hz0, hzα, hz1, hz_ode⟩ :=
    exists_reduced_flux_profile_of_wavefront hs hwf h𝒱_cont h𝒱_ae h𝒱_ne
  have hzγ_nonneg : 0 ≤ z γ := by
    have hcont_γ := hz_cont.continuousAt
      (Icc_mem_nhds hs.reaction.gamma_pos hs.reaction.gamma_lt_one)
    have : (𝓝[Ioo α γ] γ).NeBot := right_nhdsWithin_Ioo_neBot hαγ
    refine ge_of_tendsto
      (hcont_γ.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo α γ))) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hz_pos_off u ⟨hu.1, hu.2.trans hs.reaction.gamma_lt_one⟩ hu.2.ne).le
  refine ⟨z, ⟨hz_cont, fun u hu ↦ hz_neg_off u hu (hu.2.trans hαγ).ne, ?_, hz0, hzα, hz1, ?_⟩,
    fun ξ hξ ↦ (hz_comp ξ).trans (h𝒱_ne hξ), fun hzγ_ne ↦ ?_⟩
  · rintro u (hu | hu)
    · exact hz_pos_off u ⟨hu.1, hu.2.trans hs.reaction.gamma_lt_one⟩ hu.2.ne
    · exact hz_pos_off u ⟨hαγ.trans hu.1, hu.2⟩ hu.1.ne'
  · intro u ⟨hu, hu_not⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hu_not
    exact (hz_ode u hu hu_not.1 (Or.inl hu_not.2)).1
  · have hzγ_pos : 0 < z γ := lt_of_le_of_ne hzγ_nonneg (Ne.symm hzγ_ne)
    refine ⟨hzγ_pos, hz_cont, fun u hu ↦ hz_neg_off u hu (hu.2.trans hαγ).ne,
      fun u hu ↦ ?_, hz0, hzα, hz1, fun u ⟨hu, huα⟩ ↦ ?_⟩
    · rcases eq_or_ne u γ with h_eq | hne
      · exact h_eq ▸ hzγ_pos
      · exact hz_pos_off u hu hne
    · rcases eq_or_ne u γ with h_eq | hne
      · subst h_eq
        exact (hz_ode u hs.reaction.gamma_mem hαγ.ne' (Or.inr hzγ_ne)).1
      · exact (hz_ode u hu huα (Or.inl hne)).1

/-- One-sided linear differential inequality contradiction: if `v` is differentiable on `[ξ₁, ξ₁+r]`
with `r > 0`, `v ξ₁ = 0`, `v (ξ₁ + r) > 0`, and `deriv v ξ ≤ M * v ξ` on `[ξ₁, ξ₁ + r]`, `False`. -/
private lemma false_of_gronwall_right {v : ℝ → ℝ} {ξ₁ r M : ℝ} (hr : 0 < r) (hv0 : v ξ₁ = 0)
    (hvr : 0 < v (ξ₁ + r)) (hdiff : ∀ ξ ∈ Icc ξ₁ (ξ₁ + r), DifferentiableAt ℝ v ξ)
    (hle : ∀ ξ ∈ Icc ξ₁ (ξ₁ + r), deriv v ξ ≤ M * v ξ) : False := by
  let E : ℝ → ℝ := fun ξ ↦ Real.exp (-M * ξ) * v ξ
  have hE : ∀ ξ ∈ Icc ξ₁ (ξ₁ + r),
      HasDerivAt E (Real.exp (-M * ξ) * (deriv v ξ - M * v ξ)) ξ := fun ξ hξ ↦ by
    have hd1 : HasDerivAt (fun s ↦ Real.exp (-M * s)) (Real.exp (-M * ξ) * (-M)) ξ := by
      simpa [mul_comm] using (((hasDerivAt_id ξ).const_mul (-M)).congr_deriv
        (by ring : -M * 1 = -M)).exp
    exact (hd1.mul (hdiff ξ hξ).hasDerivAt).congr_deriv (by ring)
  have hanti : AntitoneOn E (Icc ξ₁ (ξ₁ + r)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun ξ hξ ↦ (hE ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ ↦ (hE ξ (interior_subset hξ)).differentiableAt.differentiableWithinAt)
      fun ξ hξ ↦ by
        rw [interior_Icc] at hξ; rw [(hE ξ (Ioo_subset_Icc_self hξ)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hle ξ (Ioo_subset_Icc_self hξ)))
  have h1 : E (ξ₁ + r) ≤ E ξ₁ := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have h2 : E ξ₁ = 0 := by simp [E, hv0]
  have h3 : 0 < E (ξ₁ + r) := mul_pos (Real.exp_pos _) hvr
  linarith

/-- **Exclusion of plateaus at `γ` and solvability of `(3.6)` when `α < γ` under sublinearity
`(2.1)`**: if `α < γ`, `IsSublinearAtGamma g γ`, and `(f, D, g)` admits a wavefront with speed
`c`, then the reduced flux `z` satisfies `0 < z γ` and solves `IsFirstOrderRedSol f D g α c z`. -/
theorem exists_firstOrderRedSol_of_wavefront_lt_of_sublinear {f D g : ℝ → ℝ} {α γ c : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsub : IsSublinearAtGamma g γ) (hwf : IsWavefront f D g c φ) :
    ∃ z : ℝ → ℝ, 0 < z γ ∧ IsFirstOrderRedSol f D g α c z ∧
      ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ := by
  obtain ⟨z, _, hz_flux, hz_upgrade⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hwf
  have hzγ_ne : z γ ≠ 0 := by
    intro hzγ0
    obtain ⟨ξ₂, ξ₁, hξ₂₁, hlt_ξ₂, hIcc_γ, hgt_ξ₁⟩ :=
      wavefront_level_bounds hwf hs.reaction.gamma_mem
    have hDγ_neg : D γ < 0 := hs.diffusivity.neg_right ⟨hαγ, hs.reaction.gamma_lt_one⟩
    let d₀ := -D γ / 2
    have hd₀_pos : 0 < d₀ := half_pos (neg_pos.mpr hDγ_neg)
    have hDφ_cont : Continuous (fun ξ ↦ D (φ ξ)) :=
      hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc
    have hopen_D : IsOpen {ξ : ℝ | D (φ ξ) < -d₀} := isOpen_lt hDφ_cont continuous_const
    have hopen_Dne : IsOpen {ξ : ℝ | D (φ ξ) ≠ 0} := isOpen_ne_fun hDφ_cont continuous_const
    have htw_Dne : IsTravelingWave f D g {ξ : ℝ | D (φ ξ) ≠ 0} c φ :=
      hwf.globalTW.mono hopen_Dne (subset_univ _)
    have hξ₂_D : D (φ ξ₂) < -d₀ := by rw [hIcc_γ ξ₂ ⟨le_rfl, hξ₂₁⟩]; dsimp [d₀]; linarith
    have hξ₁_D : D (φ ξ₁) < -d₀ := by rw [hIcc_γ ξ₁ ⟨hξ₂₁, le_rfl⟩]; dsimp [d₀]; linarith
    have hflux_comb_deriv : ∀ ξ, D (φ ξ) ≠ 0 → DifferentiableAt ℝ φ ξ ∧
        HasDerivAt (fun s ↦ D (φ s) * deriv φ s - f (φ s) + c * φ s) (-g (φ ξ)) ξ := by
      intro ξ hξ
      obtain ⟨hdiff, hd_flux⟩ := hasDerivAt_flux_of_isTravelingWave_ne_zero
        hs.convection.contDiffOn hs.diffusivity.contDiffOn hs.reaction.continuousOn htw_Dne
        (fun _ ht ↦ ht) hξ
      have hf_chain : HasDerivAt (fun s ↦ f (φ s))
          (derivWithin f (Icc 0 1) (φ ξ) * deriv φ ξ) ξ := by
        have h1 := hasDerivAt_unitIntervalC1Ext hs.convection.contDiffOn (φ ξ)
        rw [show (projIcc (0 : ℝ) 1 zero_le_one (φ ξ) : ℝ) = φ ξ from
          congrArg Subtype.val (projIcc_of_mem zero_le_one (hwf.range_subset_Icc ξ))] at h1
        exact (h1.comp ξ hdiff.hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦
            (unitIntervalC1Ext_of_mem_Icc f (hwf.range_subset_Icc t)).symm)
      exact ⟨hdiff, ((hd_flux.sub hf_chain).add (hdiff.hasDerivAt.const_mul c)).congr_deriv
        (by ring)⟩
    obtain ⟨Kh, hKh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      hs.convection.continuousOn_derivWithin
    let Kf : ℝ := max Kh 0 + |c|
    have hfc_lip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        |(f u - c * u) - (f v - c * v)| ≤ Kf * |u - v| := by
      intro u hu v hv
      have hd_sub : ∀ x, HasDerivAt (fun t ↦ unitIntervalC1Ext f t - c * t)
          (derivWithin f (Icc 0 1) (projIcc 0 1 zero_le_one x) - c) x := fun x ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
        exact (hasDerivAt_unitIntervalC1Ext hs.convection.contDiffOn x).sub h2
      have hd_bound : ∀ x, ‖deriv (fun t ↦ unitIntervalC1Ext f t - c * t) x‖ ≤ Kf := fun x ↦ by
        rw [(hd_sub x).deriv, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add
          ((hKh _ (projIcc 0 1 zero_le_one x).2).trans (le_max_left Kh 0)) le_rfl)
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (f := fun t ↦ unitIntervalC1Ext f t - c * t) (fun x _ ↦ (hd_sub x).differentiableAt)
        (fun x _ ↦ hd_bound x) convex_univ (mem_univ v) (mem_univ u)
      simpa [Real.norm_eq_abs, unitIntervalC1Ext_of_mem_Icc f hu,
        unitIntervalC1Ext_of_mem_Icc f hv] using hmv
    have hgφ_cont : Continuous (fun s ↦ -g (φ s)) :=
      (hs.reaction.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc).neg
    obtain ⟨L, hL_pos, δg, hδg_pos, hsub_left | hsub_right⟩ := hsub
    · obtain ⟨η, hη_pos, hball1⟩ := Metric.eventually_nhds_iff.mp
        (show {ξ : ℝ | D (φ ξ) < -d₀ ∧ γ - δg < φ ξ} ∈ 𝓝 ξ₁ from
          Filter.inter_mem (hopen_D.mem_nhds hξ₁_D)
            (hwf.continuous.continuousAt.eventually
              (lt_mem_nhds (by rw [hIcc_γ ξ₁ ⟨hξ₂₁, le_rfl⟩]; linarith))))
      let r := η / 2
      have hr_pos : 0 < r := half_pos hη_pos
      have hgood : ∀ ξ ∈ Icc ξ₁ (ξ₁ + r), D (φ ξ) < -d₀ ∧ γ - δg < φ ξ := fun ξ hξ ↦
        hball1 (by
          rw [Real.dist_eq, abs_lt]; dsimp [r] at hξ
          exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
      have hflux_ξ₁ : D (φ ξ₁) * deriv φ ξ₁ = 0 := by
        rw [← hz_flux ξ₁ (hξ₁_D.trans (by linarith)).ne, hIcc_γ ξ₁ ⟨hξ₂₁, le_rfl⟩, hzγ0]
      refine false_of_gronwall_right (v := fun ξ ↦ γ - φ ξ) hr_pos
        (sub_eq_zero.mpr (hIcc_γ ξ₁ ⟨hξ₂₁, le_rfl⟩).symm)
        (sub_pos.mpr (hgt_ξ₁ (ξ₁ + r) (by linarith)))
        (fun ξ hξ ↦ ((hflux_comb_deriv ξ
          (((hgood ξ hξ).1.trans (neg_lt_zero.mpr hd₀_pos)).ne)).1.const_sub γ))
        (M := (Kf + L * r) / d₀) fun ξ hξ ↦ ?_
      have hd_v : deriv (fun t ↦ γ - φ t) ξ = -deriv φ ξ := by
        have hd1 : HasDerivAt (fun t ↦ γ - φ t) (0 - deriv φ ξ) ξ :=
          (hasDerivAt_const ξ γ).sub ((hflux_comb_deriv ξ
            (((hgood ξ hξ).1.trans (neg_lt_zero.mpr hd₀_pos)).ne)).1.hasDerivAt)
        rw [hd1.deriv, zero_sub]
      rw [hd_v]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ D (φ s) * deriv φ s - f (φ s) + c * φ s)
        (fun s hs ↦ (hflux_comb_deriv s (by
          rw [uIcc_of_le hξ.1] at hs
          exact ((hgood s ⟨hs.1, hs.2.trans hξ.2⟩).1.trans (by linarith)).ne)).2)
        (hgφ_cont.intervalIntegrable ξ₁ ξ)
      rw [hflux_ξ₁, hIcc_γ ξ₁ ⟨hξ₂₁, le_rfl⟩, zero_sub] at hftc
      have hφξ_le_γ : φ ξ ≤ γ := hIcc_γ ξ₁ ⟨hξ₂₁, le_rfl⟩ ▸ hwf.antitone hξ.1
      have hlip_ξ : |(f (φ ξ) - c * φ ξ) - (f γ - c * γ)| ≤ Kf * (γ - φ ξ) := by
        have := hfc_lip (φ ξ) (hwf.range_subset_Icc ξ) γ (Ioo_subset_Icc_self hs.reaction.gamma_mem)
        rwa [abs_sub_comm (φ ξ) γ, abs_of_nonneg (sub_nonneg.mpr hφξ_le_γ)] at this
      have hint_le : |∫ s in ξ₁..ξ, -g (φ s)| ≤ L * r * (γ - φ ξ) := by
        rw [intervalIntegral.integral_of_le hξ.1, ← Real.norm_eq_abs]
        calc ‖∫ s in Ioc ξ₁ ξ, -g (φ s)‖
            ≤ ∫ s in Ioc ξ₁ ξ, ‖-g (φ s)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioc ξ₁ ξ, L * (γ - φ ξ) := setIntegral_mono_on
              hgφ_cont.norm.integrableOn_Ioc (integrableOn_const (by simp)) measurableSet_Ioc
              fun s hs ↦ by
                rw [Real.norm_eq_abs, abs_neg]
                have hφs_le : φ s ≤ γ := hIcc_γ ξ₁ ⟨hξ₂₁, le_rfl⟩ ▸ hwf.antitone hs.1.le
                have h1 := hsub_left (φ s) ⟨(hgood s ⟨hs.1.le, hs.2.trans hξ.2⟩).2, hφs_le⟩
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hφs_le)] at h1
                exact h1.trans
                  (mul_le_mul_of_nonneg_left (sub_le_sub_left (hwf.antitone hs.2) γ) hL_pos.le)
          _ = (ξ - ξ₁) * (L * (γ - φ ξ)) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hξ.1, smul_eq_mul]
          _ ≤ L * r * (γ - φ ξ) := by
              calc (ξ - ξ₁) * (L * (γ - φ ξ)) ≤ r * (L * (γ - φ ξ)) :=
                    mul_le_mul_of_nonneg_right (by linarith [hξ.2])
                      (mul_nonneg hL_pos.le (sub_nonneg.mpr hφξ_le_γ))
                _ = L * r * (γ - φ ξ) := by ring
      have hflux_le : |D (φ ξ) * deriv φ ξ| ≤ (Kf + L * r) * (γ - φ ξ) := by
        rw [show D (φ ξ) * deriv φ ξ =
          ((f (φ ξ) - c * φ ξ) - (f γ - c * γ)) + ∫ s in ξ₁..ξ, -g (φ s) by linarith]
        exact (abs_add_le _ _).trans (by linarith)
      have hd_nonpos := hwf.antitone.deriv_nonpos (x := ξ)
      have hprod_ge : d₀ * (-deriv φ ξ) ≤ |D (φ ξ) * deriv φ ξ| := by
        rw [abs_mul, abs_of_neg ((hgood ξ hξ).1.trans (neg_lt_zero.mpr hd₀_pos)),
          abs_of_nonpos hd_nonpos]
        exact mul_le_mul_of_nonneg_right (by linarith [(hgood ξ hξ).1]) (neg_nonneg.mpr hd_nonpos)
      rw [div_mul_eq_mul_div, le_div_iff₀ hd₀_pos]; linarith
    · obtain ⟨η, hη_pos, hball2⟩ := Metric.eventually_nhds_iff.mp
        (show {ξ : ℝ | D (φ ξ) < -d₀ ∧ φ ξ < γ + δg} ∈ 𝓝 ξ₂ from
          Filter.inter_mem (hopen_D.mem_nhds hξ₂_D)
            (hwf.continuous.continuousAt.eventually
              (gt_mem_nhds (by rw [hIcc_γ ξ₂ ⟨le_rfl, hξ₂₁⟩]; linarith))))
      let r := η / 2
      have hr_pos : 0 < r := half_pos hη_pos
      have hgood : ∀ ξ ∈ Icc (ξ₂ - r) ξ₂, D (φ ξ) < -d₀ ∧ φ ξ < γ + δg := fun ξ hξ ↦
        hball2 (by
          rw [Real.dist_eq, abs_lt]; dsimp [r] at hξ
          exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
      have hflux_ξ₂ : D (φ ξ₂) * deriv φ ξ₂ = 0 := by
        rw [← hz_flux ξ₂ (hξ₂_D.trans (by linarith)).ne, hIcc_γ ξ₂ ⟨le_rfl, hξ₂₁⟩, hzγ0]
      -- Apply `false_of_gronwall_right` to `v(t) := φ (-t) - γ` on `[-ξ₂, -ξ₂ + r]`!
      refine false_of_gronwall_right (v := fun t ↦ φ (-t) - γ) (ξ₁ := -ξ₂) hr_pos
        (by simp [hIcc_γ ξ₂ ⟨le_rfl, hξ₂₁⟩])
        (sub_pos.mpr (hlt_ξ₂ (-(-ξ₂ + r)) (by linarith)))
        (fun t ht ↦ by
          have hmt : -t ∈ Icc (ξ₂ - r) ξ₂ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          exact ((hflux_comb_deriv (-t)
            (((hgood (-t) hmt).1.trans (neg_lt_zero.mpr hd₀_pos)).ne)).1.comp t
            differentiableAt_id.neg).sub_const γ)
        (M := (Kf + L * r) / d₀) fun t ht ↦ ?_
      let ξ := -t
      have hξ : ξ ∈ Icc (ξ₂ - r) ξ₂ :=
        ⟨by dsimp [ξ]; linarith [ht.2], by dsimp [ξ]; linarith [ht.1]⟩
      have hd_v : deriv (fun s ↦ φ (-s) - γ) t = -deriv φ ξ := by
        have hneg_t : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
        have hd1 : HasDerivAt (fun s ↦ φ (-s) - γ) (deriv φ ξ * (-1)) t :=
          (((hflux_comb_deriv ξ
            (((hgood ξ hξ).1.trans (neg_lt_zero.mpr hd₀_pos)).ne)).1.hasDerivAt).comp t
            hneg_t).sub_const γ
        rw [hd1.deriv]; ring
      rw [hd_v]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ D (φ s) * deriv φ s - f (φ s) + c * φ s)
        (fun s hs ↦ (hflux_comb_deriv s (by
          rw [uIcc_of_le hξ.2] at hs
          exact ((hgood s ⟨hξ.1.trans hs.1, hs.2⟩).1.trans (by linarith)).ne)).2)
        (hgφ_cont.intervalIntegrable ξ ξ₂)
      rw [hflux_ξ₂, hIcc_γ ξ₂ ⟨le_rfl, hξ₂₁⟩, zero_sub] at hftc
      have hγ_le_φξ : γ ≤ φ ξ := hIcc_γ ξ₂ ⟨le_rfl, hξ₂₁⟩ ▸ hwf.antitone hξ.2
      have hlip_ξ : |(f (φ ξ) - c * φ ξ) - (f γ - c * γ)| ≤ Kf * (φ ξ - γ) := by
        have := hfc_lip (φ ξ) (hwf.range_subset_Icc ξ) γ (Ioo_subset_Icc_self hs.reaction.gamma_mem)
        rwa [abs_of_nonneg (sub_nonneg.mpr hγ_le_φξ)] at this
      have hint_le : |∫ s in ξ..ξ₂, -g (φ s)| ≤ L * r * (φ ξ - γ) := by
        rw [intervalIntegral.integral_of_le hξ.2, ← Real.norm_eq_abs]
        calc ‖∫ s in Ioc ξ ξ₂, -g (φ s)‖
            ≤ ∫ s in Ioc ξ ξ₂, ‖-g (φ s)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioc ξ ξ₂, L * (φ ξ - γ) := setIntegral_mono_on
              hgφ_cont.norm.integrableOn_Ioc (integrableOn_const (by simp)) measurableSet_Ioc
              fun s hs ↦ by
                rw [Real.norm_eq_abs, abs_neg]
                have hγ_le : γ ≤ φ s := hIcc_γ ξ₂ ⟨le_rfl, hξ₂₁⟩ ▸ hwf.antitone hs.2
                have h1 := hsub_right (φ s) ⟨hγ_le, (hgood s ⟨hξ.1.trans hs.1.le, hs.2⟩).2⟩
                rw [abs_of_nonneg (sub_nonneg.mpr hγ_le)] at h1
                exact h1.trans
                  (mul_le_mul_of_nonneg_left (sub_le_sub_right (hwf.antitone hs.1.le) γ) hL_pos.le)
          _ = (ξ₂ - ξ) * (L * (φ ξ - γ)) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hξ.2, smul_eq_mul]
          _ ≤ L * r * (φ ξ - γ) := by
              calc (ξ₂ - ξ) * (L * (φ ξ - γ)) ≤ r * (L * (φ ξ - γ)) :=
                    mul_le_mul_of_nonneg_right (by linarith [hξ.1])
                      (mul_nonneg hL_pos.le (sub_nonneg.mpr hγ_le_φξ))
                _ = L * r * (φ ξ - γ) := by ring
      have hflux_le : |D (φ ξ) * deriv φ ξ| ≤ (Kf + L * r) * (φ ξ - γ) := by
        rw [show D (φ ξ) * deriv φ ξ =
          ((f (φ ξ) - c * φ ξ) - (f γ - c * γ)) - ∫ s in ξ..ξ₂, -g (φ s) by linarith]
        exact (abs_sub _ _).trans (by linarith)
      have hd_nonpos := hwf.antitone.deriv_nonpos (x := ξ)
      have hprod_ge : d₀ * (-deriv φ ξ) ≤ |D (φ ξ) * deriv φ ξ| := by
        rw [abs_mul, abs_of_neg ((hgood ξ hξ).1.trans (neg_lt_zero.mpr hd₀_pos)),
          abs_of_nonpos hd_nonpos]
        exact mul_le_mul_of_nonneg_right (by linarith [(hgood ξ hξ).1]) (neg_nonneg.mpr hd_nonpos)
      change -deriv φ ξ ≤ (Kf + L * r) / d₀ * (φ ξ - γ)
      rw [div_mul_eq_mul_div, le_div_iff₀ hd₀_pos]; linarith
  obtain ⟨hzγ_pos, hz_sol⟩ := hz_upgrade hzγ_ne
  exact ⟨z, hzγ_pos, hz_sol, hz_flux⟩

/-- **Unique crossing and negative slope at `γ` (Proposition 3.1, final part)**:
when either `γ < α` or (`α < γ` and `IsSublinearAtGamma g γ`), any wavefront `φ` crosses `γ` at a
unique `ξ_γ ∈ ℝ`, is differentiable at `ξ_γ`, and satisfies `deriv φ ξ_γ < 0`. -/
theorem existsUnique_eq_gamma_and_deriv_neg_of_wavefront {f D g : ℝ → ℝ} {α γ c : ℝ}
    {φ : ℝ → ℝ} (hs : IsSignChangingBistableSystem f D g α γ)
    (hcase : γ < α ∨ (α < γ ∧ IsSublinearAtGamma g γ))
    (hwf : IsWavefront f D g c φ) :
    (∃! ξ_γ : ℝ, φ ξ_γ = γ) ∧
      ∀ ξ_γ : ℝ, φ ξ_γ = γ → HasDerivAt φ (deriv φ ξ_γ) ξ_γ ∧ deriv φ ξ_γ < 0 := by
  have hDγ_ne : D γ ≠ 0 := by
    rcases hcase with hlt | ⟨hgt, _⟩
    · exact (hs.diffusivity.pos_left ⟨hs.reaction.gamma_pos, hlt⟩).ne'
    · exact (hs.diffusivity.neg_right ⟨hgt, hs.reaction.gamma_lt_one⟩).ne
  -- Obtain `z` solving `(3.6)` with `z(φ ξ) = D(φ ξ) * deriv φ ξ` wherever `D(φ ξ) ≠ 0`.
  have hz_exists : ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z ∧
      ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ := by
    rcases hcase with hlt | ⟨hgt, hsub⟩
    · exact exists_firstOrderRedSol_of_wavefront_ge hs hlt.le hwf
    · obtain ⟨z, _, hz, hflux⟩ :=
        exists_firstOrderRedSol_of_wavefront_lt_of_sublinear hs hgt hsub hwf
      exact ⟨z, hz, hflux⟩
  obtain ⟨z, hz, hflux⟩ := hz_exists
  have hopen_Dne : IsOpen {ξ : ℝ | D (φ ξ) ≠ 0} :=
    isOpen_ne_fun (hs.diffusivity.continuousOn.comp_continuous hwf.continuous hwf.range_subset_Icc)
      continuous_const
  have htw_Dne : IsTravelingWave f D g {ξ : ℝ | D (φ ξ) ≠ 0} c φ :=
    hwf.globalTW.mono hopen_Dne (subset_univ _)
  have hslope_γ : ∀ ξ_γ : ℝ, φ ξ_γ = γ → HasDerivAt φ (deriv φ ξ_γ) ξ_γ ∧ deriv φ ξ_γ < 0 := by
    intro ξ_γ hξ_γ
    have hDξ_ne : D (φ ξ_γ) ≠ 0 := hξ_γ.symm ▸ hDγ_ne
    obtain ⟨hdiff, _⟩ := hasDerivAt_flux_of_isTravelingWave_ne_zero
      hs.convection.contDiffOn hs.diffusivity.contDiffOn hs.reaction.continuousOn htw_Dne
      (fun _ ht ↦ ht) hDξ_ne
    have hprod := hflux ξ_γ hDξ_ne
    rw [hξ_γ] at hprod
    refine ⟨hdiff.hasDerivAt, ?_⟩
    rcases hcase with hlt | ⟨hgt, _⟩
    · have hz_neg : z γ < 0 := hz.2.1 γ ⟨hs.reaction.gamma_pos, hlt⟩
      have hD_pos : 0 < D γ := hs.diffusivity.pos_left ⟨hs.reaction.gamma_pos, hlt⟩
      exact neg_of_mul_neg_right (hprod ▸ hz_neg) hD_pos.le
    · have hz_pos : 0 < z γ := hz.2.2.1 γ ⟨hgt, hs.reaction.gamma_lt_one⟩
      have hD_neg : D γ < 0 := hs.diffusivity.neg_right ⟨hgt, hs.reaction.gamma_lt_one⟩
      exact neg_of_mul_pos_right (hprod ▸ hz_pos) hD_neg.le
  refine ⟨?_, hslope_γ⟩
  obtain ⟨ξ₂, ξ₁, hξ₂₁, hlt_ξ₂, hIcc_γ, hgt_ξ₁⟩ :=
    wavefront_level_bounds hwf hs.reaction.gamma_mem
  have heq : ξ₂ = ξ₁ := by
    by_contra hne
    have hlt : ξ₂ < ξ₁ := lt_of_le_of_ne hξ₂₁ hne
    let m := (ξ₂ + ξ₁) / 2
    have hm : m ∈ Ioo ξ₂ ξ₁ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hev : φ =ᶠ[𝓝 m] fun _ ↦ γ :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun t ht ↦ hIcc_γ t (Ioo_subset_Icc_self ht)
    have hd0 : deriv φ m = 0 := by rw [hev.deriv_eq, deriv_const]
    exact (hslope_γ m (hIcc_γ m (Ioo_subset_Icc_self hm))).2.ne hd0
  subst heq
  refine ⟨ξ₂, hIcc_γ ξ₂ ⟨le_rfl, le_rfl⟩, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y ξ₂ with hlt | rfl | hgt
  · exact absurd hy (hlt_ξ₂ y hlt).ne'
  · rfl
  · exact absurd hy (hgt_ξ₁ y hgt).ne

end BranchReduction

end Papers.arxiv_2107_10530

end

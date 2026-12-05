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

public import Papers.arxiv_2107_10530.Reduction
public import PaperLib.Analysis.ODE.SingularFirstOrder.Threshold

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Profile Construction and Endpoint Integrability Barriers

This module constructs the separable inverse branch profile `branchProfile` for the ODE
`φ' = z(φ) / D(φ)` and proves the endpoint integrability criteria for `D / z` near `α` and `γ`
from Sections 3 and 5 of Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection
reaction equations with sign-changing diffusivity and bistable reaction term*
(`arXiv:2107.10530v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **Separable inverse time-map & branch properties**: `branchTimeMap`, `branchLeftBound`,
  `branchRightBound`, `branchDomain`, `branchProfile`, `isOpen_branchDomain`, `branchLeftBound_neg`,
  `branchRightBound_pos`, `branchLeftBound_ne_bot_iff`, `branchRightBound_ne_top_iff`,
  `branchProfile_mem_Ioo_and_time`, `branchProfile_branchTimeMap`, `branchProfile_mem_Icc`,
  `branchProfile_eq_left_of_le`, `branchProfile_eq_right_of_le`, `branchProfile_continuous`,
  `branchProfile_antitone`, `branchProfile_strictAntiOn`, `branchProfile_isClassicalTWOn`,
  `branchProfile_tendsto_atBot`, `branchProfile_tendsto_atTop`, `branchProfile_unique_shift`.
* **Endpoint integrability via ODE barriers**: `intervalIntegrable_div_alpha_of_redSolPrime`,
  `intervalIntegrable_div_alpha_of_ne_gamma`, `intervalIntegrable_div_alpha_of_eq_gamma`,
  `intervalIntegrable_div_gamma_of_lt_gamma`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 3 (`(3.9)`–`(3.11)`) & Section 5 (``, ``,
    ``, ``–``): inverse time-map branches
    and endpoint integrability barriers at `α` and `γ`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Separable Inverse Time-Map Construction and Branch Uniqueness -/

section InverseBranch

/-- Inverse time map `τ(ρ) = ∫ t in ((a + b) / 2)..ρ, D t / z t` on `(a, b)`. -/
def branchTimeMap (D z : ℝ → ℝ) (a b ρ : ℝ) : ℝ :=
  ∫ t in ((a + b) / 2)..ρ, D t / z t

theorem branchTimeMap_def (D z : ℝ → ℝ) (a b : ℝ) :
    branchTimeMap D z a b = fun ρ ↦ ∫ t in ((a + b) / 2)..ρ, D t / z t := rfl

@[simp, grind =]
theorem branchTimeMap_apply (D z : ℝ → ℝ) (a b ρ : ℝ) :
    branchTimeMap D z a b ρ = ∫ t in ((a + b) / 2)..ρ, D t / z t := rfl

/-- Left `EReal` endpoint `τ(b⁻)` of the spatial domain of `branchProfile D z a b`. -/
def branchLeftBound (D z : ℝ → ℝ) (a b : ℝ) : EReal :=
  sInf (Real.toEReal '' (branchTimeMap D z a b '' Ioo a b))

theorem branchLeftBound_def (D z : ℝ → ℝ) (a b : ℝ) :
    branchLeftBound D z a b =
      sInf (Real.toEReal '' (branchTimeMap D z a b '' Ioo a b)) := rfl

/-- Right `EReal` endpoint `τ(a⁺)` of the spatial domain of `branchProfile D z a b`. -/
def branchRightBound (D z : ℝ → ℝ) (a b : ℝ) : EReal :=
  sSup (Real.toEReal '' (branchTimeMap D z a b '' Ioo a b))

theorem branchRightBound_def (D z : ℝ → ℝ) (a b : ℝ) :
    branchRightBound D z a b =
      sSup (Real.toEReal '' (branchTimeMap D z a b '' Ioo a b)) := rfl

/-- Spatial open interval `(τ_left, τ_right) ⊆ ℝ` onto which `branchTimeMap D z a b` maps
`(a, b)`. -/
def branchDomain (D z : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {ξ : ℝ | branchLeftBound D z a b < (ξ : EReal) ∧ (ξ : EReal) < branchRightBound D z a b}

theorem branchDomain_def (D z : ℝ → ℝ) (a b : ℝ) :
    branchDomain D z a b =
      {ξ : ℝ | branchLeftBound D z a b < (ξ : EReal) ∧
        (ξ : EReal) < branchRightBound D z a b} := rfl

@[simp, grind =]
theorem mem_branchDomain {D z : ℝ → ℝ} {a b ξ : ℝ} :
    ξ ∈ branchDomain D z a b ↔
      branchLeftBound D z a b < (ξ : EReal) ∧ (ξ : EReal) < branchRightBound D z a b :=
  Iff.rfl

/-- Inverse branch profile `φ : ℝ → ℝ` obtained by inverting `branchTimeMap D z a b` on
`branchDomain D z a b`, clamped to `b` on the left and `a` on the right. -/
def branchProfile (D z : ℝ → ℝ) (a b ξ : ℝ) : ℝ :=
  @ite ℝ (ξ ∈ branchTimeMap D z a b '' Ioo a b) (Classical.propDecidable _)
    (Function.invFunOn (branchTimeMap D z a b) (Ioo a b) ξ)
    (@ite ℝ ((ξ : EReal) ≤ branchLeftBound D z a b) (Classical.propDecidable _) b a)

theorem branchProfile_def (D z : ℝ → ℝ) (a b : ℝ) :
    branchProfile D z a b = fun ξ ↦
      @ite ℝ (ξ ∈ branchTimeMap D z a b '' Ioo a b) (Classical.propDecidable _)
        (Function.invFunOn (branchTimeMap D z a b) (Ioo a b) ξ)
        (@ite ℝ ((ξ : EReal) ≤ branchLeftBound D z a b) (Classical.propDecidable _) b a) := rfl

@[simp, grind =]
theorem branchProfile_apply (D z : ℝ → ℝ) (a b ξ : ℝ) :
    branchProfile D z a b ξ =
      @ite ℝ (ξ ∈ branchTimeMap D z a b '' Ioo a b) (Classical.propDecidable _)
        (Function.invFunOn (branchTimeMap D z a b) (Ioo a b) ξ)
        (@ite ℝ ((ξ : EReal) ≤ branchLeftBound D z a b) (Classical.propDecidable _) b a) := rfl

private lemma branchTimeMap_hasDerivAt {D z : ℝ → ℝ} {a b ρ : ℝ}
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hρ : ρ ∈ Ioo a b) :
    HasDerivAt (branchTimeMap D z a b) (D ρ / z ρ) ρ := by
  have hcont : ContinuousOn (fun t ↦ D t / z t) (Ioo a b) := hD_cont.div hz_cont hz_ne
  have hsub : uIcc ((a + b) / 2) ρ ⊆ Ioo a b := fun _ hx ↦
    ⟨lt_of_lt_of_le (lt_min (by linarith [hρ.1, hρ.2]) hρ.1) hx.1,
      lt_of_le_of_lt hx.2 (max_lt (by linarith [hρ.1, hρ.2]) hρ.2)⟩
  simpa only [branchTimeMap_def] using intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono hsub).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont ρ hρ)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hρ))

private lemma branchTimeMap_strictAntiOn {D z : ℝ → ℝ} {a b : ℝ}
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    StrictAntiOn (branchTimeMap D z a b) (Ioo a b) :=
  strictAntiOn_of_deriv_neg (convex_Ioo a b) (fun ρ hρ ↦
    (branchTimeMap_hasDerivAt hD_cont hz_cont hz_ne hρ).continuousAt.continuousWithinAt)
    fun ρ hρ ↦ by
      rw [interior_Ioo] at hρ; rw [(branchTimeMap_hasDerivAt hD_cont hz_cont hz_ne hρ).deriv]
      simpa using inv_lt_zero.mpr (hneg ρ hρ)

private lemma branchTimeMap_image_eq_domain {D z : ℝ → ℝ} {a b : ℝ}
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    branchTimeMap D z a b '' Ioo a b = branchDomain D z a b := by
  have hanti := branchTimeMap_strictAntiOn hD_cont hz_cont hz_ne hneg
  have hcont : ContinuousOn (branchTimeMap D z a b) (Ioo a b) := fun ρ hρ ↦
    (branchTimeMap_hasDerivAt hD_cont hz_cont hz_ne hρ).continuousAt.continuousWithinAt
  ext ξ; simp only [mem_branchDomain, branchLeftBound_def, branchRightBound_def]; constructor
  · rintro ⟨ρ, hρ, rfl⟩
    let r₁ : ℝ := (a + ρ) / 2; let r₂ : ℝ := (ρ + b) / 2
    have hr₁ : r₁ ∈ Ioo a b :=
      ⟨by dsimp [r₁]; linarith [hρ.1], by dsimp [r₁]; linarith [hρ.1, hρ.2]⟩
    have hr₂ : r₂ ∈ Ioo a b :=
      ⟨by dsimp [r₂]; linarith [hρ.1, hρ.2], by dsimp [r₂]; linarith [hρ.2]⟩
    exact ⟨lt_of_le_of_lt (sInf_le ⟨_, ⟨r₂, hr₂, rfl⟩, rfl⟩)
        (EReal.coe_lt_coe_iff.mpr (hanti hρ hr₂ (by dsimp [r₂]; linarith [hρ.2]))),
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr
        (hanti hr₁ hρ (by dsimp [r₁]; linarith [hρ.1]))) (le_sSup ⟨_, ⟨r₁, hr₁, rfl⟩, rfl⟩)⟩
  · rintro ⟨hL, hR⟩
    rw [sInf_lt_iff] at hL; rw [lt_sSup_iff] at hR
    obtain ⟨_, ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩, hx₂_lt⟩ := hL
    obtain ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩, hx₁_gt⟩ := hR
    have hx_le : x₁ ≤ x₂ := by
      by_contra hlt; linarith [hanti hx₂ hx₁ (not_le.mp hlt),
        EReal.coe_lt_coe_iff.mp hx₂_lt, EReal.coe_lt_coe_iff.mp hx₁_gt]
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc' hx_le
      (hcont.mono (Icc_subset_Ioo hx₁.1 hx₂.2))
      ⟨(EReal.coe_lt_coe_iff.mp hx₂_lt).le, (EReal.coe_lt_coe_iff.mp hx₁_gt).le⟩
    exact ⟨ρ, Icc_subset_Ioo hx₁.1 hx₂.2 hρ_mem, hρ_eq⟩

/-- `branchDomain D z a b` is an open subset of `ℝ`. -/
theorem isOpen_branchDomain (D z : ℝ → ℝ) (a b : ℝ) : IsOpen (branchDomain D z a b) := by
  rw [branchDomain_def]
  have h1 : IsOpen {ξ : ℝ | branchLeftBound D z a b < (ξ : EReal)} := by
    cases branchLeftBound D z a b with
    | bot => simp [EReal.bot_lt_coe] | top => simp [not_top_lt]
    | coe r => simp only [EReal.coe_lt_coe_iff]; exact isOpen_Ioi
  have h2 : IsOpen {ξ : ℝ | (ξ : EReal) < branchRightBound D z a b} := by
    cases branchRightBound D z a b with
    | bot => simp [not_lt_bot] | top => simp [EReal.coe_lt_top]
    | coe r => simp only [EReal.coe_lt_coe_iff]; exact isOpen_Iio
  exact h1.inter h2

/-- The left `EReal` endpoint `branchLeftBound D z a b` is strictly negative. -/
theorem branchLeftBound_neg {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    branchLeftBound D z a b < 0 := by
  have hρ₂ : ((a + b) / 2 + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hlt : branchTimeMap D z a b (((a + b) / 2 + b) / 2) < 0 := by
    rw [← show branchTimeMap D z a b ((a + b) / 2) = 0 by simp]
    exact branchTimeMap_strictAntiOn hD_cont hz_cont hz_ne hneg
      ⟨by linarith, by linarith⟩ hρ₂ (by linarith)
  exact lt_of_le_of_lt (sInf_le ⟨_, ⟨_, hρ₂, rfl⟩, rfl⟩) (EReal.coe_lt_coe_iff.mpr hlt)

/-- The right `EReal` endpoint `branchRightBound D z a b` is strictly positive. -/
theorem branchRightBound_pos {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    0 < branchRightBound D z a b := by
  have hρ₁ : (a + (a + b) / 2) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hlt : 0 < branchTimeMap D z a b ((a + (a + b) / 2) / 2) := by
    rw [← show branchTimeMap D z a b ((a + b) / 2) = 0 by simp]
    exact branchTimeMap_strictAntiOn hD_cont hz_cont hz_ne hneg
      hρ₁ ⟨by linarith, by linarith⟩ (by linarith)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (le_sSup ⟨_, ⟨_, hρ₁, rfl⟩, rfl⟩)

/-- Left endpoint `τ(b⁻)` of `branchDomain D z a b` is finite iff `D / z` is interval
integrable on `((a + b) / 2)..b`, in which case it equals `∫ s in ((a + b) / 2)..b, D s / z s`. -/
theorem branchLeftBound_ne_bot_iff {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    (branchLeftBound D z a b ≠ ⊥ ∧
      branchLeftBound D z a b = ((∫ s in ((a + b) / 2)..b, D s / z s : ℝ) : EReal)) ↔
      IntervalIntegrable (fun s ↦ D s / z s) volume ((a + b) / 2) b := by
  let m := (a + b) / 2; have hm_lt : m < b := by dsimp [m]; linarith
  have ha_lt_m : a < m := by dsimp [m]; linarith
  have hanti := branchTimeMap_strictAntiOn hD_cont hz_cont hz_ne hneg
  have hcont_div : ContinuousOn (fun s ↦ D s / z s) (Ioo a b) := hD_cont.div hz_cont hz_ne
  constructor
  · rintro ⟨hne_bot, _⟩
    lift branchLeftBound D z a b to ℝ using
      ⟨((branchLeftBound_neg hab hD_cont hz_cont hz_ne hneg).trans (EReal.coe_lt_top 0)).ne,
       hne_bot⟩ with r hr
    let bSeq : ℕ → ℝ := fun n ↦ b - (b - m) / ((n : ℝ) + 2)
    have hbSeq_mem : ∀ n : ℕ, bSeq n ∈ Ioo m b := fun n ↦ by
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by dsimp [bSeq]; linarith [div_lt_self (sub_pos.mpr hm_lt) h2],
        by dsimp [bSeq]; linarith [div_pos (sub_pos.mpr hm_lt) (zero_lt_one.trans h2)]⟩
    have hbSeq_tend : Tendsto bSeq atTop (𝓝 b) := by
      simpa [bSeq] using (tendsto_const_nhds (x := b)).sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hint_on : ∀ n : ℕ, IntegrableOn (fun s ↦ D s / z s) (Ioc m (bSeq n)) volume := fun n ↦ by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (hbSeq_mem n).1.le]
      exact (hcont_div.mono (uIcc_of_le (hbSeq_mem n).1.le ▸
        Icc_subset_Ioo ha_lt_m (hbSeq_mem n).2)).intervalIntegrable
    have hbound : ∀ᶠ n in atTop, ∫ s in Ioc m (bSeq n), ‖D s / z s‖ ≤ -r :=
      Eventually.of_forall fun n ↦ by
        have hle_coe : (r : EReal) ≤ (branchTimeMap D z a b (bSeq n) : EReal) := by
          rw [hr]; exact sInf_le ⟨_, ⟨bSeq n, ⟨ha_lt_m.trans (hbSeq_mem n).1,
            (hbSeq_mem n).2⟩, rfl⟩, rfl⟩
        norm_cast at hle_coe
        have hneg_eq : ∫ s in Ioc m (bSeq n), ‖D s / z s‖ = -branchTimeMap D z a b (bSeq n) := by
          rw [branchTimeMap_apply, intervalIntegral.integral_of_le (hbSeq_mem n).1.le,
            ← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_neg : D s / z s < 0 := by
            simpa using inv_lt_zero.mpr (hneg s ⟨ha_lt_m.trans hs.1,
              hs.2.trans_lt (hbSeq_mem n).2⟩)
          rw [Real.norm_eq_abs, abs_of_neg hs_neg]
        linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm_lt.le]
    exact integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hint_on hbSeq_tend hbound
  · intro hint
    have hprim_cont : ContinuousOn (branchTimeMap D z a b) (Icc m b) := by
      change ContinuousOn (fun ρ ↦ ∫ t in m..ρ, D t / z t) (Icc m b); rw [← uIcc_of_le hm_lt.le]
      exact intervalIntegral.continuousOn_primitive_interval' hint
        (left_mem_uIcc (a := m) (b := b))
    have hlim_m : Tendsto (branchTimeMap D z a b) (𝓝[Ioo m b] b)
        (𝓝 (∫ s in m..b, D s / z s)) :=
      (hprim_cont b (right_mem_Icc.mpr hm_lt.le)).tendsto.mono_left
        (nhdsWithin_mono b Ioo_subset_Icc_self)
    have heq : branchLeftBound D z a b = ((∫ s in m..b, D s / z s : ℝ) : EReal) := by
      rw [branchLeftBound_def]
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) (le_sInf ?_)
      · induction y with
        | bot => exact absurd hy not_lt_bot | top => exact le_top
        | coe r =>
          norm_cast at hy; have : (𝓝[Ioo m b] b).NeBot := right_nhdsWithin_Ioo_neBot hm_lt
          obtain ⟨s, hs_lt, hs_oo⟩ :=
            ((hlim_m.eventually (gt_mem_nhds hy)).and self_mem_nhdsWithin).exists
          exact le_trans (sInf_le ⟨_, ⟨s, ⟨ha_lt_m.trans hs_oo.1, hs_oo.2⟩, rfl⟩, rfl⟩)
            (EReal.coe_le_coe_iff.mpr hs_lt.le)
      · rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
        norm_cast; have : (𝓝[Ioo m b] b).NeBot := right_nhdsWithin_Ioo_neBot hm_lt
        refine le_of_tendsto hlim_m ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds hρ.2)] with s hs hρs
        exact (hanti hρ ⟨ha_lt_m.trans hs.1, hs.2⟩ hρs).le
    exact ⟨by rw [heq]; exact EReal.coe_ne_bot _, heq⟩

/-- Right endpoint `τ(a⁺)` of `branchDomain D z a b` is finite iff `D / z` is interval
integrable on `a..((a + b) / 2)`, in which case it equals `∫ s in ((a + b) / 2)..a, D s / z s`. -/
theorem branchRightBound_ne_top_iff {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    (branchRightBound D z a b ≠ ⊤ ∧
      branchRightBound D z a b = ((∫ s in ((a + b) / 2)..a, D s / z s : ℝ) : EReal)) ↔
      IntervalIntegrable (fun s ↦ D s / z s) volume a ((a + b) / 2) := by
  let D' : ℝ → ℝ := fun t ↦ D (a + b - t); let z' : ℝ → ℝ := fun t ↦ z (a + b - t)
  have hmaps : MapsTo (fun t : ℝ ↦ a + b - t) (Ioo a b) (Ioo a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have htime : ∀ ρ, branchTimeMap D' z' a b ρ = -branchTimeMap D z a b (a + b - ρ) := fun ρ ↦ by
    rw [branchTimeMap_apply, branchTimeMap_apply,
      intervalIntegral.integral_comp_sub_left (fun s ↦ D s / z s) (a + b),
      show a + b - (a + b) / 2 = (a + b) / 2 by ring, intervalIntegral.integral_symm]
  have hbound_eq : branchLeftBound D' z' a b = -branchRightBound D z a b := by
    rw [branchLeftBound_def, branchRightBound_def]
    refine le_antisymm (EReal.le_neg.mp (sSup_le ?_)) (le_sInf ?_)
    · rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩; rw [EReal.le_neg]
      simpa only [htime, sub_sub_cancel, EReal.coe_neg] using
        (sInf_le ⟨_, ⟨a + b - ρ, hmaps hρ, rfl⟩, rfl⟩ :
          sInf (Real.toEReal '' (branchTimeMap D' z' a b '' Ioo a b)) ≤ _)
    · rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩; rw [EReal.neg_le]
      simpa only [htime, EReal.coe_neg, neg_neg] using
        (le_sSup ⟨_, ⟨a + b - ρ, hmaps hρ, rfl⟩, rfl⟩ :
          _ ≤ sSup (Real.toEReal '' (branchTimeMap D z a b '' Ioo a b)))
  have hint_eq : ∫ s in ((a + b) / 2)..b, D' s / z' s =
      -(∫ s in ((a + b) / 2)..a, D s / z s) := by
    dsimp only [D', z']
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ D s / z s) (a + b),
      show a + b - b = a by ring, show a + b - (a + b) / 2 = (a + b) / 2 by ring,
      intervalIntegral.integral_symm]
  have hiff := branchLeftBound_ne_bot_iff (D := D') (z := z') hab
    (hD_cont.comp (continuousOn_const.sub continuousOn_id) hmaps)
    (hz_cont.comp (continuousOn_const.sub continuousOn_id) hmaps)
    (fun t ht ↦ hz_ne _ (hmaps ht)) (fun t ht ↦ hneg _ (hmaps ht))
  rw [hbound_eq, hint_eq, EReal.coe_neg, ne_eq, EReal.neg_eq_bot_iff, neg_inj] at hiff
  have hint_iff : IntervalIntegrable (fun s ↦ D' s / z' s) volume ((a + b) / 2) b ↔
      IntervalIntegrable (fun s ↦ D s / z s) volume a ((a + b) / 2) := by
    have h1 := IntervalIntegrable.comp_sub_left_iff (f := fun s ↦ D s / z s)
      (a := (a + b) / 2) (b := a) (a + b)
    rw [show a + b - (a + b) / 2 = (a + b) / 2 by ring, show a + b - a = b by ring] at h1
    exact h1.trans ⟨IntervalIntegrable.symm, IntervalIntegrable.symm⟩
  exact hiff.trans hint_iff

/-- Inside `branchDomain D z a b`, `branchProfile D z a b ξ ∈ (a, b)` inverts
`branchTimeMap D z a b`. -/
theorem branchProfile_mem_Ioo_and_time {D z : ℝ → ℝ} {a b ξ : ℝ}
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hξ : ξ ∈ branchDomain D z a b) :
    branchProfile D z a b ξ ∈ Ioo a b ∧ branchTimeMap D z a b (branchProfile D z a b ξ) = ξ := by
  classical
  have hξ_img : ξ ∈ branchTimeMap D z a b '' Ioo a b :=
    (branchTimeMap_image_eq_domain hD_cont hz_cont hz_ne hneg) ▸ hξ
  rw [branchProfile_apply, ite_eq_left_iff.mpr fun h ↦ absurd hξ_img h]
  exact ⟨Function.invFunOn_mem hξ_img, Function.invFunOn_eq hξ_img⟩

/-- Right inverse identity `branchProfile D z a b (branchTimeMap D z a b ρ) = ρ` on `(a, b)`. -/
theorem branchProfile_branchTimeMap {D z : ℝ → ℝ} {a b ρ : ℝ}
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hρ : ρ ∈ Ioo a b) :
    branchProfile D z a b (branchTimeMap D z a b ρ) = ρ := by
  classical
  have himg : branchTimeMap D z a b ρ ∈ branchTimeMap D z a b '' Ioo a b := ⟨ρ, hρ, rfl⟩
  rw [branchProfile_apply, ite_eq_left_iff.mpr fun h ↦ absurd himg h]
  exact (branchTimeMap_strictAntiOn hD_cont hz_cont hz_ne hneg).injOn
    (Function.invFunOn_mem himg) hρ (Function.invFunOn_eq himg)

/-- `branchProfile D z a b` takes values in `[a, b]` on all of `ℝ`. -/
theorem branchProfile_mem_Icc {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (ξ : ℝ) :
    branchProfile D z a b ξ ∈ Icc a b := by
  classical
  rw [branchProfile_apply]
  split_ifs with h1 _
  exacts [Ioo_subset_Icc_self (Function.invFunOn_mem h1), right_mem_Icc.mpr hab.le,
    left_mem_Icc.mpr hab.le]

/-- Clamping on the left: `branchProfile D z a b ξ = b` for `(ξ : EReal) ≤ branchLeftBound`. -/
theorem branchProfile_eq_left_of_le {D z : ℝ → ℝ} {a b ξ : ℝ}
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hξ : (ξ : EReal) ≤ branchLeftBound D z a b) : branchProfile D z a b ξ = b := by
  have hnot : ξ ∉ branchTimeMap D z a b '' Ioo a b :=
    (branchTimeMap_image_eq_domain hD_cont hz_cont hz_ne hneg) ▸ fun h ↦ h.1.not_ge hξ
  classical
  rw [branchProfile_apply]; split_ifs; rfl

/-- Clamping on the right: `branchProfile D z a b ξ = a` for `branchRightBound ≤ (ξ : EReal)`. -/
theorem branchProfile_eq_right_of_le {D z : ℝ → ℝ} {a b ξ : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hξ : branchRightBound D z a b ≤ (ξ : EReal)) : branchProfile D z a b ξ = a := by
  have hnot : ξ ∉ branchTimeMap D z a b '' Ioo a b :=
    (branchTimeMap_image_eq_domain hD_cont hz_cont hz_ne hneg) ▸ fun h ↦ h.2.not_ge hξ
  have hnotL : ¬ (ξ : EReal) ≤ branchLeftBound D z a b := not_le.mpr
    (((branchLeftBound_neg hab hD_cont hz_cont hz_ne hneg).trans
      (branchRightBound_pos hab hD_cont hz_cont hz_ne hneg)).trans_le hξ)
  classical
  rw [branchProfile_apply]; split_ifs; rfl

/-- `branchProfile D z a b` is monotone non-increasing (`Antitone`) on `ℝ`. -/
theorem branchProfile_antitone {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    Antitone (branchProfile D z a b) := by
  have hanti := branchTimeMap_strictAntiOn hD_cont hz_cont hz_ne hneg
  have hrange := branchProfile_mem_Icc (D := D) (z := z) hab
  intro x y hxy; by_cases hx : x ∈ branchDomain D z a b
  · by_cases hy : y ∈ branchDomain D z a b
    · obtain ⟨hx_mem, hx_eq⟩ := branchProfile_mem_Ioo_and_time hD_cont hz_cont hz_ne hneg hx
      obtain ⟨hy_mem, hy_eq⟩ := branchProfile_mem_Ioo_and_time hD_cont hz_cont hz_ne hneg hy
      by_contra hlt; have hlt' := not_le.mp hlt
      linarith [hanti hx_mem hy_mem hlt', hx_eq, hy_eq, hxy]
    · rw [branchProfile_eq_right_of_le hab hD_cont hz_cont hz_ne hneg
        (not_lt.mp fun hlt ↦ hy ⟨hx.1.trans_le (EReal.coe_le_coe hxy), hlt⟩)]
      exact (hrange x).1
  · by_cases hxL : (x : EReal) ≤ branchLeftBound D z a b
    · rw [branchProfile_eq_left_of_le hD_cont hz_cont hz_ne hneg hxL]; exact (hrange y).2
    · have hxR : branchRightBound D z a b ≤ (x : EReal) :=
        not_lt.mp fun hlt ↦ hx ⟨not_le.mp hxL, hlt⟩
      rw [branchProfile_eq_right_of_le hab hD_cont hz_cont hz_ne hneg hxR,
        branchProfile_eq_right_of_le hab hD_cont hz_cont hz_ne hneg
          (hxR.trans (EReal.coe_le_coe hxy))]

/-- `branchProfile D z a b` is strictly decreasing on `branchDomain D z a b`. -/
theorem branchProfile_strictAntiOn {D z : ℝ → ℝ} {a b : ℝ}
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    StrictAntiOn (branchProfile D z a b) (branchDomain D z a b) := fun x hx y hy hxy ↦ by
  obtain ⟨hx_mem, hx_eq⟩ := branchProfile_mem_Ioo_and_time hD_cont hz_cont hz_ne hneg hx
  obtain ⟨hy_mem, hy_eq⟩ := branchProfile_mem_Ioo_and_time hD_cont hz_cont hz_ne hneg hy
  have hanti := branchTimeMap_strictAntiOn hD_cont hz_cont hz_ne hneg
  rcases lt_trichotomy (branchProfile D z a b y) (branchProfile D z a b x) with hlt | heq | hgt
  · exact hlt
  · exfalso; rw [← heq, hy_eq] at hx_eq; linarith [hx_eq, hxy]
  · exfalso; linarith [hanti hx_mem hy_mem hgt, hx_eq, hy_eq, hxy]

/-- `branchProfile D z a b` is continuous on `ℝ`. -/
theorem branchProfile_continuous {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    Continuous (branchProfile D z a b) := by
  have hanti := branchProfile_antitone hab hD_cont hz_cont hz_ne hneg
  have hrange := branchProfile_mem_Icc (D := D) (z := z) hab
  rw [continuous_iff_continuousAt]; intro ξ; rw [Metric.continuousAt_iff]; intro ε hε
  have hleft : ∃ u < ξ, branchProfile D z a b u ≤ branchProfile D z a b ξ + ε / 2 := by
    rcases eq_or_lt_of_le (hrange ξ).2 with heq | hlt
    · exact ⟨ξ - 1, by linarith, (hrange _).2.trans (by linarith)⟩
    · let y := min ((branchProfile D z a b ξ + b) / 2) (branchProfile D z a b ξ + ε / 2)
      have hy : y ∈ Ioo a b := ⟨(hrange ξ).1.trans_lt (lt_min (by linarith) (by linarith)),
        (min_le_left _ _).trans_lt (by linarith)⟩
      have hlt_y : branchProfile D z a b ξ < y := lt_min (by linarith) (by linarith)
      refine ⟨branchTimeMap D z a b y, ?_,
        (branchProfile_branchTimeMap hD_cont hz_cont hz_ne hneg hy).symm ▸ min_le_right _ _⟩
      by_contra hle; have := hanti (not_lt.mp hle)
      rw [branchProfile_branchTimeMap hD_cont hz_cont hz_ne hneg hy] at this; linarith
  have hright : ∃ v > ξ, branchProfile D z a b ξ - ε / 2 ≤ branchProfile D z a b v := by
    rcases eq_or_lt_of_le (hrange ξ).1 with heq | hlt
    · exact ⟨ξ + 1, by linarith,
        (by linarith : branchProfile D z a b ξ - ε / 2 ≤ a).trans (hrange _).1⟩
    · let y := max ((a + branchProfile D z a b ξ) / 2) (branchProfile D z a b ξ - ε / 2)
      have hy : y ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        (max_lt (by linarith) (by linarith)).trans_le (hrange ξ).2⟩
      have hy_lt : y < branchProfile D z a b ξ := max_lt (by linarith) (by linarith)
      refine ⟨branchTimeMap D z a b y, ?_,
        (branchProfile_branchTimeMap hD_cont hz_cont hz_ne hneg hy).symm ▸ le_max_right _ _⟩
      by_contra hle; have := hanti (not_lt.mp hle)
      rw [branchProfile_branchTimeMap hD_cont hz_cont hz_ne hneg hy] at this; linarith
  obtain ⟨u, hu_lt, _⟩ := hleft; obtain ⟨v, hv_lt, _⟩ := hright
  refine ⟨min (ξ - u) (v - ξ), lt_min (sub_pos.mpr hu_lt) (sub_pos.mpr hv_lt), fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at ht ⊢
  have h1 := hanti (show u ≤ t by linarith [min_le_left (ξ - u) (v - ξ), ht.1])
  have h2 := hanti (show t ≤ v by linarith [min_le_right (ξ - u) (v - ξ), ht.2])
  exact ⟨by linarith, by linarith⟩

private lemma branchProfile_hasDerivAt {D z : ℝ → ℝ} {a b ξ : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hξ : ξ ∈ branchDomain D z a b) :
    HasDerivAt (branchProfile D z a b)
      (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ := by
  have hcont := (branchProfile_continuous hab hD_cont hz_cont hz_ne hneg).continuousAt (x := ξ)
  obtain ⟨hmem, _⟩ := branchProfile_mem_Ioo_and_time hD_cont hz_cont hz_ne hneg hξ
  have hD_ne : D (branchProfile D z a b ξ) ≠ 0 := fun h0 ↦ by
    have := hneg _ hmem; rw [h0, div_zero] at this; exact lt_irrefl 0 this
  have hev : ∀ᶠ y in 𝓝 ξ, branchTimeMap D z a b (branchProfile D z a b y) = y :=
    eventually_of_mem ((isOpen_branchDomain D z a b).mem_nhds hξ) fun y hy ↦
      (branchProfile_mem_Ioo_and_time hD_cont hz_cont hz_ne hneg hy).2
  have hd := (branchTimeMap_hasDerivAt hD_cont hz_cont hz_ne hmem).of_local_left_inverse
    hcont (div_ne_zero hD_ne (hz_ne _ hmem)) hev
  rwa [inv_div] at hd

private lemma isTravelingWave_of_hasDerivAt_flux {f D g : ℝ → ℝ} {J : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hf : IsConvectionFlux f) (hD_cont : ContinuousOn D (Icc 0 1))
    (hg_cont : ContinuousOn g (Icc 0 1)) (hJ : IsOpen J)
    (hφ_mem : ∀ ξ ∈ J, φ ξ ∈ Ioo (0 : ℝ) 1) (hφ_diff : ∀ ξ ∈ J, DifferentiableAt ℝ φ ξ)
    (hflux_cont : ContinuousOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) J)
    (hflux_deriv : ∀ ξ ∈ J, HasDerivAt (fun s ↦ D (φ s) * deriv φ s)
      ((derivWithin f (Icc 0 1) (φ ξ) - c) * deriv φ ξ - g (φ ξ)) ξ) :
    IsTravelingWave f D g J c φ := by
  have hφ_cont : ContinuousOn φ J := fun ξ hξ ↦ (hφ_diff ξ hξ).continuousAt.continuousWithinAt
  have hφ_Icc : ∀ ξ ∈ J, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦ Ioo_subset_Icc_self (hφ_mem ξ hξ)
  refine ⟨hJ, hφ_cont, hφ_Icc,
    (ae_restrict_iff' hJ.measurableSet).mpr (Eventually.of_forall hφ_diff),
    hflux_cont.locallyIntegrableOn hJ.measurableSet, ?_, ?_⟩
  · intro a' _ b' _ hab' hsub
    have hA_cont : ContinuousOn (diffusivityPrimitive D) (Icc 0 1) :=
      fun ρ hρ ↦ (diffusivityPrimitive_hasDerivWithinAt hD_cont hρ).continuousWithinAt
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab'
      (hA_cont.comp (hφ_cont.mono hsub) fun ξ hξ ↦ hφ_Icc ξ (hsub hξ))
      (fun ξ hξ ↦ (diffusivityPrimitive_hasDerivAt hD_cont
        (hφ_mem ξ (hsub (Ioo_subset_Icc_self hξ)))).comp ξ
          (hφ_diff ξ (hsub (Ioo_subset_Icc_self hξ))).hasDerivAt)
      ((hflux_cont.mono (uIcc_of_le hab' ▸ hsub)).intervalIntegrable)).symm
  · intro ψ hψ hcs hsupp; classical
    let H : ℝ → ℝ := fun ξ ↦ D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ
    have hH_cont : ContinuousOn H J :=
      (hflux_cont.sub (hf.continuousOn.comp hφ_cont hφ_Icc)).add (continuousOn_const.mul hφ_cont)
    have hH_deriv : ∀ ξ ∈ J, HasDerivAt H (-g (φ ξ)) ξ := fun ξ hξ ↦
      (((hflux_deriv ξ hξ).sub ((hf.hasDerivAt (hφ_mem ξ hξ)).comp ξ
        (hφ_diff ξ hξ).hasDerivAt)).add
        ((hφ_diff ξ hξ).hasDerivAt.const_mul c)).congr_deriv (by ring)
    let K : ℝ → ℝ := fun ξ ↦ if ξ ∈ J then H ξ * ψ ξ else 0
    let K' : ℝ → ℝ := fun ξ ↦ if ξ ∈ J then H ξ * deriv ψ ξ - g (φ ξ) * ψ ξ else 0
    have hK_deriv : ∀ ξ : ℝ, HasDerivAt K (K' ξ) ξ := fun ξ ↦ by
      by_cases hξ : ξ ∈ J
      · refine (((hH_deriv ξ hξ).mul (hψ.contDiffAt.differentiableAt
          (by simp)).hasDerivAt).congr_of_eventuallyEq
          (eventually_of_mem (hJ.mem_nhds hξ) fun t ht ↦ by simp [K, ht])).congr_deriv ?_
        simp only [K', hξ, ↓reduceIte]; ring
      · have hev : K =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ hξ (hsupp h))
            fun t ht ↦ by dsimp [K]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport ht]
        exact ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv
          (by simp [K', hξ])
    have hK'_cont : Continuous K' := continuous_iff_continuousAt.mpr fun ξ ↦ by
      by_cases hξ : ξ ∈ J
      · exact (((hH_cont.mul (hψ.continuous_deriv (by simp)).continuousOn).sub
          ((hg_cont.comp hφ_cont hφ_Icc).mul hψ.continuous.continuousOn)).continuousAt
          (hJ.mem_nhds hξ)).congr (eventually_of_mem (hJ.mem_nhds hξ) fun t ht ↦ by simp [K', ht])
      · have hev : K' =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ hξ (hsupp h))
            fun t ht ↦ by
              have h0 := image_eq_zero_of_notMem_tsupport ht
              have hd0 := image_eq_zero_of_notMem_tsupport fun h ↦ ht (tsupport_deriv_subset h)
              dsimp [K']; split_ifs <;> simp [h0, hd0]
        exact continuousAt_const.congr hev.symm
    obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball 0; let M := max R 1
    have hsubM : tsupport ψ ⊆ Ioo (-M) M := fun x hx ↦ by
      have hx' : |x| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hR hx
      exact ⟨by dsimp [M]; linarith [(abs_lt.mp hx').1, le_max_left R 1],
        by dsimp [M]; linarith [(abs_lt.mp hx').2, le_max_left R 1]⟩
    have hK_zero : ∀ x, x ∉ Ioo (-M) M → K x = 0 ∧ K' x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport ψ := fun h ↦ hx (hsubM h)
      have h0 := image_eq_zero_of_notMem_tsupport hnot
      have hd0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_deriv_subset h)
      exact ⟨by dsimp [K]; split_ifs <;> simp [h0], by dsimp [K']; split_ifs <;> simp [h0, hd0]⟩
    have hint_K : ∫ ξ, K' ξ = 0 := by
      rw [show ∫ ξ, K' ξ = ∫ ξ in (-M)..M, K' ξ by
          rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith [le_max_right R 1]),
            ← setIntegral_eq_integral_of_forall_compl_eq_zero]
          exact fun x hx ↦ (hK_zero x fun hm ↦ hx (mem_Ioc.mpr ⟨hm.1, hm.2.le⟩)).2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hK_deriv x)
          (hK'_cont.intervalIntegrable (-M) M),
        (hK_zero M fun h ↦ h.2.ne rfl).1, (hK_zero (-M) fun h ↦ h.1.ne rfl).1, sub_self]
    rw [← hint_K]; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ J
    · simp only [K', hξ, ↓reduceIte, H]
    · have hnot : ξ ∉ tsupport ψ := fun h ↦ hξ (hsupp h)
      simp [K', hξ, image_eq_zero_of_notMem_tsupport hnot,
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_deriv_subset h)]

/-- On `branchDomain D z a b`, `branchProfile D z a b` is a classical traveling-wave solution
satisfying `D(φ ξ) * deriv φ ξ = z(φ ξ)` and `φ ξ ∈ (a, b)`. -/
theorem branchProfile_isClassicalTWOn {f D g : ℝ → ℝ} {α γ a b c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hD_ne : ∀ t ∈ Ioo a b, D t ≠ 0) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0)
    (hz_ode : ∀ t ∈ Ioo a b, HasDerivAt z (derivWithin f (Icc 0 1) t - c - D t * g t / z t) t) :
    IsClassicalTWOn f D g (branchDomain D z a b) c (branchProfile D z a b) ∧
      (∀ ξ ∈ branchDomain D z a b, branchProfile D z a b ξ ∈ Ioo a b ∧
        HasDerivAt (branchProfile D z a b)
          (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ ∧
        D (branchProfile D z a b ξ) * deriv (branchProfile D z a b) ξ =
          z (branchProfile D z a b ξ)) ∧
      Continuous (branchProfile D z a b) ∧ Antitone (branchProfile D z a b) := by
  have hD_cont : ContinuousOn D (Ioo a b) :=
    hs.diffusivity.continuousOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hb1))
  have hφ_cont := branchProfile_continuous hab hD_cont hz_cont hz_ne hneg
  have hφ_anti := branchProfile_antitone hab hD_cont hz_cont hz_ne hneg
  have hopen := isOpen_branchDomain D z a b
  have hmem : ∀ ξ ∈ branchDomain D z a b, branchProfile D z a b ξ ∈ Ioo a b := fun ξ hξ ↦
    (branchProfile_mem_Ioo_and_time hD_cont hz_cont hz_ne hneg hξ).1
  have hderiv : ∀ ξ ∈ branchDomain D z a b, HasDerivAt (branchProfile D z a b)
      (z (branchProfile D z a b ξ) / D (branchProfile D z a b ξ)) ξ :=
    fun ξ hξ ↦ branchProfile_hasDerivAt hab hD_cont hz_cont hz_ne hneg hξ
  have hflux_eq : ∀ ξ ∈ branchDomain D z a b,
      D (branchProfile D z a b ξ) * deriv (branchProfile D z a b) ξ =
        z (branchProfile D z a b ξ) := fun ξ hξ ↦ by
    rw [(hderiv ξ hξ).deriv]; exact mul_div_cancel₀ _ (hD_ne _ (hmem ξ hξ))
  have hflux_cont : ContinuousOn (fun ξ ↦ D (branchProfile D z a b ξ) *
      deriv (branchProfile D z a b) ξ) (branchDomain D z a b) :=
    (hz_cont.comp hφ_cont.continuousOn hmem).congr fun ξ hξ ↦ hflux_eq ξ hξ
  have hflux_deriv : ∀ ξ ∈ branchDomain D z a b,
      HasDerivAt (fun s ↦ D (branchProfile D z a b s) * deriv (branchProfile D z a b) s)
        ((derivWithin f (Icc 0 1) (branchProfile D z a b ξ) - c) *
          deriv (branchProfile D z a b) ξ - g (branchProfile D z a b ξ)) ξ := fun ξ hξ ↦ by
    have hcomp := (hz_ode _ (hmem ξ hξ)).comp ξ (hderiv ξ hξ)
    have hev : (fun s ↦ D (branchProfile D z a b s) * deriv (branchProfile D z a b) s) =ᶠ[𝓝 ξ]
        fun s ↦ z (branchProfile D z a b s) :=
      eventually_of_mem (hopen.mem_nhds hξ) fun s hs ↦ hflux_eq s hs
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    have hD0 := hD_ne _ (hmem ξ hξ); have hz0 := hz_ne _ (hmem ξ hξ)
    rw [(hderiv ξ hξ).deriv]; field_simp
  have htw := isTravelingWave_of_hasDerivAt_flux hs.convection hs.diffusivity.continuousOn
    hs.reaction.continuousOn hopen
    (fun ξ hξ ↦ ⟨ha0.trans_lt (hmem ξ hξ).1, (hmem ξ hξ).2.trans_le hb1⟩)
    (fun ξ hξ ↦ (hderiv ξ hξ).differentiableAt) hflux_cont hflux_deriv
  refine ⟨isClassicalTWOn_of_isTravelingWave_ne_zero hs.convection.contDiffOn
      hs.diffusivity.contDiffOn hs.reaction.continuousOn htw fun ξ hξ ↦ hD_ne _ (hmem ξ hξ),
    fun ξ hξ ↦ ⟨hmem ξ hξ, hderiv ξ hξ, hflux_eq ξ hξ⟩, hφ_cont, hφ_anti⟩

/-- Asymptotic limit `branchProfile D z a b ξ → b` as `ξ → -∞`. -/
theorem branchProfile_tendsto_atBot {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    Tendsto (branchProfile D z a b) atBot (𝓝 b) := by
  have hanti := branchProfile_antitone hab hD_cont hz_cont hz_ne hneg
  rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atBot]
  let ρ := max ((a + b) / 2) (b - ε / 2)
  have hρ_mem : ρ ∈ Ioo a b :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
  refine ⟨branchTimeMap D z a b ρ, fun ξ hξ ↦ ?_⟩
  have hge : b - ε / 2 ≤ branchProfile D z a b ξ :=
    (le_max_right _ _).trans ((branchProfile_branchTimeMap hD_cont hz_cont hz_ne hneg hρ_mem) ▸
      hanti hξ)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (branchProfile_mem_Icc hab ξ).2), neg_sub]
  linarith

/-- Asymptotic limit `branchProfile D z a b ξ → a` as `ξ → +∞`. -/
theorem branchProfile_tendsto_atTop {D z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD_cont : ContinuousOn D (Ioo a b)) (hz_cont : ContinuousOn z (Ioo a b))
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) :
    Tendsto (branchProfile D z a b) atTop (𝓝 a) := by
  have hanti := branchProfile_antitone hab hD_cont hz_cont hz_ne hneg
  rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atTop]
  let ρ := min ((a + b) / 2) (a + ε / 2)
  have hρ_mem : ρ ∈ Ioo a b :=
    ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
  refine ⟨branchTimeMap D z a b ρ, fun ξ hξ ↦ ?_⟩
  have hle : branchProfile D z a b ξ ≤ a + ε / 2 :=
    ((branchProfile_branchTimeMap hD_cont hz_cont hz_ne hneg hρ_mem) ▸ hanti hξ).trans
      (min_le_right _ _)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (branchProfile_mem_Icc hab ξ).1)]; linarith

/-- **Branch uniqueness up to space shift**: any differentiable profile `ψ` mapping a nonempty
convex open set `J` into `(a, b)` and solving `D(ψ ξ) * deriv ψ ξ = z(ψ ξ)` on `J` coincides
with a shift of `branchProfile D z a b` on `J`. -/
theorem branchProfile_unique_shift {D z ψ : ℝ → ℝ} {a b : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hJ_ne : J.Nonempty)
    (hD_cont : ContinuousOn D (Ioo a b)) (hD_ne : ∀ t ∈ Ioo a b, D t ≠ 0)
    (hz_cont : ContinuousOn z (Ioo a b)) (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0)
    (hneg : ∀ t ∈ Ioo a b, z t / D t < 0) (hψ_maps : MapsTo ψ J (Ioo a b))
    (hψ_ode : ∀ ξ ∈ J, DifferentiableAt ℝ ψ ξ ∧ D (ψ ξ) * deriv ψ ξ = z (ψ ξ)) :
    ∃ τ : ℝ, ∀ ξ ∈ J,
      ξ + τ ∈ branchDomain D z a b ∧ ψ ξ = branchProfile D z a b (ξ + τ) := by
  let F : ℝ → ℝ := fun ξ ↦ branchTimeMap D z a b (ψ ξ) - ξ
  have hF_deriv : ∀ ξ ∈ J, HasDerivAt F 0 ξ := fun ξ hξ ↦ by
    obtain ⟨hdiff, hode⟩ := hψ_ode ξ hξ
    have hd_comp := (branchTimeMap_hasDerivAt hD_cont hz_cont hz_ne (hψ_maps hξ)).comp ξ
      hdiff.hasDerivAt
    refine (hd_comp.sub (hasDerivAt_id ξ)).congr_deriv ?_
    have hD_pt := hD_ne _ (hψ_maps hξ); have hz_pt := hz_ne _ (hψ_maps hξ)
    have hderiv_eq : deriv ψ ξ = z (ψ ξ) / D (ψ ξ) := by rw [eq_div_iff hD_pt, mul_comm, hode]
    rw [hderiv_eq]; field_simp; exact sub_self 1
  have hF_mono : MonotoneOn F J := monotoneOn_of_deriv_nonneg hJ_conv
    (fun ξ hξ ↦ (hF_deriv ξ hξ).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ (hF_deriv ξ (interior_subset hξ)).differentiableAt.differentiableWithinAt)
    fun ξ hξ ↦ by rw [hJ_open.interior_eq] at hξ; rw [(hF_deriv ξ hξ).deriv]
  have hF_anti : AntitoneOn F J := antitoneOn_of_deriv_nonpos hJ_conv
    (fun ξ hξ ↦ (hF_deriv ξ hξ).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ (hF_deriv ξ (interior_subset hξ)).differentiableAt.differentiableWithinAt)
    fun ξ hξ ↦ by rw [hJ_open.interior_eq] at hξ; rw [(hF_deriv ξ hξ).deriv]
  obtain ⟨ξ₀, hξ₀⟩ := hJ_ne; refine ⟨F ξ₀, fun ξ hξ ↦ ?_⟩
  have hF_eq : F ξ = F ξ₀ := by
    rcases le_total ξ₀ ξ with hle | hle
    · exact le_antisymm (hF_anti hξ₀ hξ hle) (hF_mono hξ₀ hξ hle)
    · exact le_antisymm (hF_mono hξ hξ₀ hle) (hF_anti hξ hξ₀ hle)
  have hτ_eq : branchTimeMap D z a b (ψ ξ) = ξ + F ξ₀ := by dsimp [F] at hF_eq ⊢; linarith
  refine ⟨(branchTimeMap_image_eq_domain hD_cont hz_cont hz_ne hneg) ▸ ⟨ψ ξ, hψ_maps hξ, hτ_eq⟩,
    (branchProfile_branchTimeMap hD_cont hz_cont hz_ne hneg (hψ_maps hξ)).symm.trans ?_⟩
  rw [hτ_eq]

end InverseBranch

/-! ### 2. Endpoint Integrability via Elementary ODE Barriers -/

section EndpointIntegrability

private lemma exists_lipschitz_of_contDiffOn {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc 0 1)) :
    ∃ M ≥ (1 : ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |F u - F v| ≤ M * |u - v|) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (deriv F u) u ∧ |deriv F u| ≤ M := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  let M : ℝ := max K 1
  refine ⟨M, le_max_right K 1, fun u hu v hv ↦ ?_, fun u hu ↦ ?_⟩
  · have hd := fun x ↦ hasDerivAt_unitIntervalC1Ext hF x
    have hbd : ∀ x, ‖deriv (unitIntervalC1Ext F) x‖ ≤ M := fun x ↦ by
      rw [(hd x).deriv, Real.norm_eq_abs]
      exact (by simpa [Real.norm_eq_abs] using hK _ (projIcc 0 1 zero_le_one x).2 :
        |derivWithin F (Icc 0 1) (projIcc 0 1 zero_le_one x)| ≤ K).trans (le_max_left K 1)
    simpa [Real.norm_eq_abs, unitIntervalC1Ext_of_mem_Icc F hu,
      unitIntervalC1Ext_of_mem_Icc F hv] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ (hd x).differentiableAt) (fun x _ ↦ hbd x) convex_univ (mem_univ v) (mem_univ u)
  · have hda : HasDerivAt F (derivWithin F (Icc 0 1) u) u :=
      ((hF.differentiableOn one_ne_zero u (Ioo_subset_Icc_self hu)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)
    refine ⟨hda.deriv ▸ hda, ?_⟩; rw [hda.deriv]
    exact (by simpa [Real.norm_eq_abs] using hK u (Ioo_subset_Icc_self hu) :
      |derivWithin F (Icc 0 1) u| ≤ K).trans (le_max_left K 1)

private lemma intervalIntegrable_of_continuousOn_Ico_le_rpow_right {f : ℝ → ℝ}
    {a t₁ b C r : ℝ} (hat₁ : a ≤ t₁) (ht₁b : t₁ < b) (hr : -1 < r)
    (hcont : ContinuousOn f (Ico a b)) (hle : ∀ t ∈ Ioo t₁ b, |f t| ≤ C * (b - t) ^ r) :
    IntervalIntegrable f volume a b := by
  have h1 : IntervalIntegrable f volume a t₁ :=
    (hcont.mono (uIcc_of_le hat₁ ▸ Icc_subset_Ico_right ht₁b)).intervalIntegrable
  have hrpow : IntervalIntegrable (fun t : ℝ ↦ C * (b - t) ^ r) volume t₁ b := by
    simpa only [sub_zero, sub_sub_cancel] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := b - t₁) (b := 0) hr).comp_sub_left
        b).const_mul C
  have hIoo_ae : volume.restrict (uIoc t₁ b) = volume.restrict (Ioo t₁ b) :=
    uIoc_of_le ht₁b.le ▸ Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  exact h1.trans (hrpow.mono_fun'
    (by rw [hIoo_ae]; exact (hcont.mono ((Ioo_subset_Ioo_left hat₁).trans
      Ioo_subset_Ico_self)).aestronglyMeasurable measurableSet_Ioo)
    (by rw [hIoo_ae]; filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
        simpa only [Real.norm_eq_abs] using hle t ht))

private lemma intervalIntegrable_one_sub_iff {F : ℝ → ℝ} {a b : ℝ} :
    IntervalIntegrable (fun θ ↦ F (1 - θ)) volume (1 - b) (1 - a) ↔
      IntervalIntegrable F volume a b :=
  (IntervalIntegrable.comp_sub_left_iff (f := F) (a := b) (b := a) 1).trans
    ⟨IntervalIntegrable.symm, IntervalIntegrable.symm⟩

private lemma negSol_le_barrier_right_of_deriv_lt {y y' z z' : ℝ → ℝ} {σ₁ σ₂ K : ℝ}
    (hσ : σ₁ < σ₂) (hK : 0 ≤ K) (hy_cont : ContinuousOn y (Icc σ₁ σ₂))
    (hy_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt y (y' φ) φ ∧ -K ≤ y' φ)
    (hz_cont : ContinuousOn z (Icc σ₁ σ₂)) (hz_neg : ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0)
    (hz_right : z σ₂ = 0)
    (hz_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt z (z' φ) φ ∧ (y φ < z φ → z' φ < -(K + 1))) :
    ∃ t₁ ∈ Ioo σ₁ σ₂, ∀ φ ∈ Ioo t₁ σ₂, z φ ≤ y φ := by
  have hex : ∃ t₁ ∈ Ioo σ₁ σ₂, z t₁ ≤ y t₁ := by
    by_contra hnot; push Not at hnot
    let m := (σ₁ + σ₂) / 2
    have hm : m ∈ Ioo σ₁ σ₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hanti : StrictAntiOn z (Icc m σ₂) := strictAntiOn_of_deriv_neg (convex_Icc m σ₂)
      (hz_cont.mono (Icc_subset_Icc_left hm.1.le)) fun φ hφ ↦ by
        rw [interior_Icc] at hφ; have hφ_oo : φ ∈ Ioo σ₁ σ₂ := ⟨hm.1.trans hφ.1, hφ.2⟩
        rw [(hz_deriv φ hφ_oo).1.deriv]; linarith [(hz_deriv φ hφ_oo).2 (hnot φ hφ_oo)]
    linarith [hanti ⟨le_rfl, hm.2.le⟩ ⟨hm.2.le, le_rfl⟩ hm.2, hz_right, hz_neg m hm]
  obtain ⟨t₁, ht₁, hzt₁⟩ := hex; refine ⟨t₁, ht₁, fun s hs ↦ ?_⟩; by_contra hnot
  let S : Set ℝ := Icc t₁ s ∩ (fun u ↦ z u - y u) ⁻¹' Iic 0
  have hS_closed : IsClosed S := ((hz_cont.sub hy_cont).mono
    (Icc_subset_Icc ht₁.1.le hs.2.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let u₀ := sSup S
  have hu₀_mem : u₀ ∈ S := hS_closed.csSup_mem
    ⟨t₁, left_mem_Icc.mpr hs.1.le, sub_nonpos.mpr hzt₁⟩ ⟨s, fun _ hu ↦ hu.1.2⟩
  have hu₀_lt_s : u₀ < s := lt_of_le_of_ne hu₀_mem.1.2 fun heq ↦ by
    have : z s - y s ≤ 0 := heq ▸ hu₀_mem.2; linarith [not_le.mp hnot]
  have hdiff_anti : StrictAntiOn (fun u ↦ z u - y u) (Icc u₀ s) :=
    strictAntiOn_of_deriv_neg (convex_Icc u₀ s)
      ((hz_cont.sub hy_cont).mono (Icc_subset_Icc (ht₁.1.le.trans hu₀_mem.1.1) hs.2.le))
      fun u hu ↦ by
        rw [interior_Icc] at hu
        have hu_oo : u ∈ Ioo σ₁ σ₂ := ⟨ht₁.1.trans (hu₀_mem.1.1.trans_lt hu.1), hu.2.trans hs.2⟩
        have hyu_lt : y u < z u := not_le.mp fun hle ↦ hu.1.not_ge
          (le_csSup ⟨s, fun _ hw ↦ hw.1.2⟩
            ⟨⟨hu₀_mem.1.1.trans hu.1.le, hu.2.le⟩, sub_nonpos.mpr hle⟩)
        change deriv (z - y) u < 0; rw [((hz_deriv u hu_oo).1.sub (hy_deriv u hu_oo).1).deriv]
        linarith [(hz_deriv u hu_oo).2 hyu_lt, (hy_deriv u hu_oo).2]
  have hlt := hdiff_anti ⟨le_rfl, hu₀_lt_s.le⟩ ⟨hu₀_lt_s.le, le_rfl⟩ hu₀_lt_s
  have : z u₀ - y u₀ ≤ 0 := hu₀_mem.2; linarith [not_le.mp hnot]

private lemma intervalIntegrable_div_right_of_rpow {d r h z : ℝ → ℝ}
    {σ₁ σ₂ c M H r₀ τ : ℝ} (hσ : σ₁ < σ₂) (hσ_le : σ₂ - σ₁ ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hr₀ : 0 < r₀) (hτ : τ ∈ Ico (0 : ℝ) 1)
    (hd_cont : ContinuousOn d (Icc σ₁ σ₂)) (hd_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < d φ)
    (hd_right : d σ₂ = 0) (hd_lip : ∀ φ ∈ Ioo σ₁ σ₂, d φ ≤ M * (σ₂ - φ))
    (hd_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt d (deriv d φ) φ ∧ |deriv d φ| ≤ M)
    (hh_bound : ∀ φ ∈ Ioo σ₁ σ₂, |h φ| ≤ H)
    (hz_cont : ContinuousOn z (Icc σ₁ σ₂)) (hz_left : z σ₁ < 0)
    (hz_neg : ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0) (hz_right : z σ₂ = 0)
    (hz_ode : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt z (h φ - c - d φ * r φ / z φ) φ)
    (hr_sign : (∀ φ ∈ Ioo σ₁ σ₂, r₀ * (σ₂ - φ) ^ τ ≤ r φ) ∨
      (∀ φ ∈ Ioo σ₁ σ₂, r φ ≤ -r₀ * (σ₂ - φ) ^ τ)) :
    IntervalIntegrable (fun s ↦ d s / z s) volume σ₁ σ₂ := by
  let k : ℝ := min (1 / 2 : ℝ) (r₀ / (H + |c| + 2 * M + 1))
  have hk_pos : 0 < k := lt_min (by norm_num) (div_pos hr₀ (by positivity))
  have hk_le_one : k ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hr₀_div_k : H + |c| + 2 * M + 1 ≤ r₀ / k := (le_div_iff₀ hk_pos).mpr <| by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < H + |c| + 2 * M + 1 by positivity)).mp (min_le_right _ _)
  let y : ℝ → ℝ := fun φ ↦ -k * d φ * (σ₂ - φ) ^ τ
  let y' : ℝ → ℝ := fun φ ↦
    -k * deriv d φ * (σ₂ - φ) ^ τ + (-k * d φ) * (τ * (σ₂ - φ) ^ (τ - 1) * (-1))
  have hy_cont : ContinuousOn y (Icc σ₁ σ₂) := (continuousOn_const.mul hd_cont).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hτ.1)
  have hy_neg : ∀ φ ∈ Ioo σ₁ σ₂, y φ < 0 := fun φ hφ ↦ mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk_pos) (hd_pos φ hφ))
    (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) τ)
  have hy_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt y (y' φ) φ ∧ |y' φ| ≤ 2 * M := fun φ hφ ↦ by
    have hsub_pos : 0 < σ₂ - φ := sub_pos.mpr hφ.2
    have hrp_pos : 0 < (σ₂ - φ) ^ τ := Real.rpow_pos_of_pos hsub_pos τ
    have hrp_le_one : (σ₂ - φ) ^ τ ≤ 1 :=
      Real.rpow_le_one hsub_pos.le (by linarith [hφ.1, hσ_le]) hτ.1
    have hdp : HasDerivAt (fun t : ℝ ↦ (σ₂ - t) ^ τ) (τ * (σ₂ - φ) ^ (τ - 1) * (-1)) φ :=
      (((hasDerivAt_id' φ).const_sub σ₂).rpow_const
        (p := τ) (Or.inl hsub_pos.ne')).congr_deriv (by ring)
    have ht1 : |-k * deriv d φ * (σ₂ - φ) ^ τ| ≤ M := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hk_pos, abs_of_pos hrp_pos]
      exact (mul_le_mul ((mul_le_mul hk_le_one (hd_deriv φ hφ).2 (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M)) hrp_le_one hrp_pos.le hM).trans_eq (mul_one M)
    have ht2 : |(-k * d φ) * (τ * (σ₂ - φ) ^ (τ - 1) * (-1))| ≤ M := by
      have hpow : (σ₂ - φ) * (σ₂ - φ) ^ (τ - 1) = (σ₂ - φ) ^ τ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (σ₂ - φ)]
        rw [← Real.rpow_add hsub_pos]; ring_nf
      have h1 : d φ * (σ₂ - φ) ^ (τ - 1) ≤ M := by
        calc d φ * (σ₂ - φ) ^ (τ - 1) ≤ M * (σ₂ - φ) * (σ₂ - φ) ^ (τ - 1) :=
              mul_le_mul_of_nonneg_right (hd_lip φ hφ) (Real.rpow_nonneg hsub_pos.le _)
          _ = M * ((σ₂ - φ) * (σ₂ - φ) ^ (τ - 1)) := by ring
          _ ≤ M * 1 := by rw [hpow]; exact mul_le_mul_of_nonneg_left hrp_le_one hM
          _ = M := mul_one M
      rw [show (-k * d φ) * (τ * (σ₂ - φ) ^ (τ - 1) * (-1)) =
          k * τ * (d φ * (σ₂ - φ) ^ (τ - 1)) by ring, abs_of_nonneg (mul_nonneg
          (mul_nonneg hk_pos.le hτ.1) (mul_nonneg (hd_pos φ hφ).le
            (Real.rpow_nonneg hsub_pos.le _)))]
      exact (mul_le_mul ((mul_le_mul hk_le_one hτ.2.le hτ.1 zero_le_one).trans_eq (one_mul 1)) h1
        (mul_nonneg (hd_pos φ hφ).le (Real.rpow_nonneg hsub_pos.le _)) zero_le_one).trans_eq
        (one_mul M)
    exact ⟨((hd_deriv φ hφ).1.const_mul (-k)).mul hdp, (abs_add_le _ _).trans (by linarith)⟩
  have hdiv_cont : ContinuousOn (fun s ↦ d s / z s) (Ico σ₁ σ₂) :=
    (hd_cont.mono Ico_subset_Icc_self).div (hz_cont.mono Ico_subset_Icc_self) fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt; exacts [hz_left.ne, (hz_neg s ⟨hlt, hs.2⟩).ne]
  have hex_t₁ : ∃ t₁ ∈ Ico σ₁ σ₂, ∀ φ ∈ Ioo t₁ σ₂, z φ ≤ y φ := by
    rcases hr_sign with hr_pos | hr_neg
    · have hz_sol : ODE.IsSingularFirstOrderNegSol (fun φ ↦ d φ * r φ) h σ₁ σ₂ c z :=
        ⟨hσ, hz_cont, hz_neg, hz_ode⟩
      have hle_y := hz_sol.ge_on_Icc_of_barrier_right hy_cont hy_neg (fun φ hφ ↦ (hy_deriv φ hφ).1)
        (fun φ hφ ↦ mul_nonneg (hd_pos φ hφ).le
          ((mul_pos hr₀ (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) τ)).le.trans (hr_pos φ hφ)))
        (fun φ hφ ↦ by
          have hrp_pos : 0 < (σ₂ - φ) ^ τ := Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) τ
          have hrew : -(d φ * r φ / y φ) = r φ / (k * (σ₂ - φ) ^ τ) := by
            dsimp [y]; field_simp [(hd_pos φ hφ).ne', hk_pos.ne', hrp_pos.ne']
          have hdiv_ge : r₀ / k ≤ r φ / (k * (σ₂ - φ) ^ τ) := by
            rw [le_div_iff₀ (mul_pos hk_pos hrp_pos)]
            calc r₀ / k * (k * (σ₂ - φ) ^ τ) = r₀ * (σ₂ - φ) ^ τ := by field_simp [hk_pos.ne']
              _ ≤ r φ := hr_pos φ hφ
          have hsub : h φ - c - d φ * r φ / y φ = h φ - c + -(d φ * r φ / y φ) := by ring
          have h1 := (abs_le.mp (hy_deriv φ hφ).2).2
          have h2 := (abs_le.mp (hh_bound φ hφ)).1; have hc := le_abs_self c
          rw [hsub, hrew]; linarith)
        (by simp [hz_right, y, hd_right])
      exact ⟨σ₁, left_mem_Ico.mpr hσ, fun φ hφ ↦ hle_y φ (Ioo_subset_Icc_self hφ)⟩
    · obtain ⟨t₁, ht₁, hle⟩ := negSol_le_barrier_right_of_deriv_lt hσ (by positivity) hy_cont
        (fun φ hφ ↦ ⟨(hy_deriv φ hφ).1, (abs_le.mp (hy_deriv φ hφ).2).1⟩)
        hz_cont hz_neg hz_right fun φ hφ ↦ ⟨hz_ode φ hφ, fun hyz ↦ by
          have hrp_pos : 0 < (σ₂ - φ) ^ τ := Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) τ
          have hq_pos : 0 < d φ * (-r φ) :=
            mul_pos (hd_pos φ hφ) (by linarith [hr_neg φ hφ, mul_pos hr₀ hrp_pos])
          have hdiv_lt : d φ * (-r φ) / (-y φ) < d φ * (-r φ) / (-z φ) :=
            div_lt_div_of_pos_left hq_pos (neg_pos.mpr (hz_neg φ hφ)) (by linarith)
          have hdiv_ge : r₀ / k ≤ d φ * (-r φ) / (-y φ) := by
            have heq : d φ * (-r φ) / (-y φ) = (-r φ) / (k * (σ₂ - φ) ^ τ) := by
              dsimp [y]; field_simp [(hd_pos φ hφ).ne', hk_pos.ne', hrp_pos.ne']
            rw [heq, le_div_iff₀ (mul_pos hk_pos hrp_pos)]
            calc r₀ / k * (k * (σ₂ - φ) ^ τ) = r₀ * (σ₂ - φ) ^ τ := by field_simp [hk_pos.ne']
              _ ≤ -r φ := by linarith [hr_neg φ hφ]
          have hrew : h φ - c - d φ * r φ / z φ = h φ - c - d φ * (-r φ) / (-z φ) := by
            field_simp [(hz_neg φ hφ).ne]
          have hB := (abs_le.mp (hh_bound φ hφ)).2; have hc := neg_le_abs c
          rw [hrew]; linarith⟩
      exact ⟨t₁, Ioo_subset_Ico_self ht₁, hle⟩
  obtain ⟨t₁, ht₁, hle_y⟩ := hex_t₁
  refine intervalIntegrable_of_continuousOn_Ico_le_rpow_right ht₁.1 ht₁.2
    (r := -τ) (C := 1 / k) (by linarith [hτ.2]) hdiv_cont fun t ht ↦ ?_
  have ht_oo : t ∈ Ioo σ₁ σ₂ := ⟨ht₁.1.trans_lt ht.1, ht.2⟩
  have hdt : 0 < d t := hd_pos t ht_oo; have hsub_pos : 0 < σ₂ - t := sub_pos.mpr ht.2
  have hrp_pos : 0 < (σ₂ - t) ^ τ := Real.rpow_pos_of_pos hsub_pos τ
  have hle_neg : k * d t * (σ₂ - t) ^ τ ≤ -z t := by
    have := hle_y t ht; dsimp [y] at this; linarith
  rw [abs_div, abs_of_pos hdt, abs_of_neg (hz_neg t ht_oo), Real.rpow_neg hsub_pos.le]
  calc d t / -z t ≤ d t / (k * d t * (σ₂ - t) ^ τ) :=
        div_le_div_of_nonneg_left hdt.le (by positivity) hle_neg
    _ = 1 / k * ((σ₂ - t) ^ τ)⁻¹ := by field_simp [hdt.ne', hk_pos.ne', hrp_pos.ne']

private lemma intervalIntegrable_div_alpha_aux {f D g z : ℝ → ℝ} {α γ c σ₁L σ₂R r₀ τ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hτ : τ ∈ Ico (0 : ℝ) 1) (hr₀ : 0 < r₀)
    (hσ₁L : σ₁L ∈ Ioo (0 : ℝ) α) (hσ₂R : σ₂R ∈ Ioo α 1)
    (hz_cont : ContinuousOn z (Icc 0 1)) (hzα : z α = 0)
    (hz_negL : ∀ φ ∈ Ioo σ₁L α, z φ < 0) (hz_posR : ∀ φ ∈ Ioo α σ₂R, 0 < z φ)
    (hz_sigL : z σ₁L < 0) (hz_sigR : 0 < z σ₂R)
    (hz_odeL : ∀ φ ∈ Ioo σ₁L α, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ)
    (hz_odeR : ∀ φ ∈ Ioo α σ₂R, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ)
    (hrL : (∀ φ ∈ Ioo σ₁L α, r₀ * (α - φ) ^ τ ≤ g φ) ∨
      (∀ φ ∈ Ioo σ₁L α, g φ ≤ -r₀ * (α - φ) ^ τ))
    (hrR : (∀ φ ∈ Ioo α σ₂R, r₀ * (φ - α) ^ τ ≤ g φ) ∨
      (∀ φ ∈ Ioo α σ₂R, g φ ≤ -r₀ * (φ - α) ^ τ)) :
    IntervalIntegrable (fun s ↦ D s / z s) volume σ₁L α ∧
      IntervalIntegrable (fun s ↦ D s / z s) volume α σ₂R := by
  have hα := hs.diffusivity.alpha_mem
  obtain ⟨M_D, hM_D_ge, hD_lip, hD_deriv⟩ :=
    exists_lipschitz_of_contDiffOn hs.diffusivity.contDiffOn
  have hM_D : 0 ≤ M_D := by linarith
  obtain ⟨H_f, hH_f⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hs.convection.continuousOn_derivWithin
  have hH_bd : ∀ φ ∈ Ioo (0 : ℝ) 1, |derivWithin f (Icc 0 1) φ| ≤ max H_f 0 := fun φ hφ ↦
    (by simpa [Real.norm_eq_abs] using hH_f φ (Ioo_subset_Icc_self hφ) :
      |derivWithin f (Icc 0 1) φ| ≤ H_f).trans (le_max_left _ _)
  constructor
  · have hsub_01 : Icc σ₁L α ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hσ₁L.1.le hα.2.le
    have hsub_oo : Ioo σ₁L α ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hσ₁L.1.le hα.2.le
    exact intervalIntegrable_div_right_of_rpow hσ₁L.2 (by linarith [hσ₁L.1, hα.2])
      hM_D (le_max_right H_f 0) hr₀ hτ (hs.diffusivity.continuousOn.mono hsub_01)
      (fun φ hφ ↦ hs.diffusivity.pos_left ⟨hσ₁L.1.trans hφ.1, hφ.2⟩) hs.diffusivity.apply_alpha
      (fun φ hφ ↦ by
        have h1 := hD_lip φ (hsub_01 (Ioo_subset_Icc_self hφ)) α (Ioo_subset_Icc_self hα)
        rwa [hs.diffusivity.apply_alpha, sub_zero,
          abs_of_pos (hs.diffusivity.pos_left ⟨hσ₁L.1.trans hφ.1, hφ.2⟩),
          abs_of_neg (sub_neg.mpr hφ.2), neg_sub] at h1)
      (fun φ hφ ↦ hD_deriv φ (hsub_oo hφ)) (fun φ hφ ↦ hH_bd φ (hsub_oo hφ))
      (hz_cont.mono hsub_01) hz_sigL hz_negL hzα hz_odeL hrL
  · let θ₁ := 1 - σ₂R; let αR := 1 - α
    have hmaps_cc : MapsTo (fun θ : ℝ ↦ 1 - θ) (Icc θ₁ αR) (Icc 0 1) := fun _ hθ ↦
      ⟨by dsimp [αR] at hθ; linarith [hθ.2, hα.1], by dsimp [θ₁] at hθ; linarith [hθ.1, hσ₂R.2]⟩
    have hmaps_oo : MapsTo (fun θ : ℝ ↦ 1 - θ) (Ioo θ₁ αR) (Ioo α σ₂R) := fun _ hθ ↦
      ⟨by dsimp [αR] at hθ; linarith [hθ.2], by dsimp [θ₁] at hθ; linarith [hθ.1]⟩
    have hint_refl : IntervalIntegrable (fun s ↦ (-D (1 - s)) / (-z (1 - s))) volume θ₁ αR :=
      intervalIntegrable_div_right_of_rpow (d := fun θ ↦ -D (1 - θ)) (r := fun θ ↦ g (1 - θ))
        (h := fun θ ↦ derivWithin f (Icc 0 1) (1 - θ)) (z := fun θ ↦ -z (1 - θ))
        (sub_lt_sub_left hσ₂R.1 1) (by dsimp [θ₁, αR]; linarith [hσ₂R.2, hα.1]) hM_D
        (le_max_right H_f 0) hr₀ hτ
        (hs.diffusivity.continuousOn.comp (continuousOn_const.sub continuousOn_id) hmaps_cc).neg
        (fun θ hθ ↦ neg_pos.mpr
          (hs.diffusivity.neg_right ⟨(hmaps_oo hθ).1, (hmaps_oo hθ).2.trans hσ₂R.2⟩))
        (by simp [αR, hs.diffusivity.apply_alpha])
        (fun θ hθ ↦ by
          have h1θ := hmaps_oo hθ
          have h1 := hD_lip (1 - θ) (hmaps_cc (Ioo_subset_Icc_self hθ)) α (Ioo_subset_Icc_self hα)
          rw [hs.diffusivity.apply_alpha, sub_zero,
            abs_of_neg (hs.diffusivity.neg_right ⟨h1θ.1, h1θ.2.trans hσ₂R.2⟩),
            abs_of_pos (sub_pos.mpr h1θ.1)] at h1
          simpa [αR, show αR - θ = 1 - θ - α by dsimp [αR]; ring] using h1)
        (fun θ hθ ↦ by
          have h1θ := hmaps_oo hθ
          obtain ⟨hd1, hbd1⟩ := hD_deriv (1 - θ) ⟨hα.1.trans h1θ.1, h1θ.2.trans hσ₂R.2⟩
          have hdc : HasDerivAt (fun t ↦ -D (1 - t)) (deriv D (1 - θ)) θ :=
            ((hd1.comp θ ((hasDerivAt_id' θ).const_sub 1)).neg).congr_deriv (by ring)
          exact ⟨hdc.deriv ▸ hdc, by rw [hdc.deriv]; exact hbd1⟩)
        (fun θ hθ ↦ hH_bd (1 - θ) ⟨hα.1.trans (hmaps_oo hθ).1, (hmaps_oo hθ).2.trans hσ₂R.2⟩)
        (hz_cont.comp (continuousOn_const.sub continuousOn_id) hmaps_cc).neg
        (by simp [θ₁, neg_lt_zero.mpr hz_sigR])
        (fun θ hθ ↦ neg_lt_zero.mpr (hz_posR (1 - θ) (hmaps_oo hθ))) (by simp [αR, hzα])
        (fun θ hθ ↦ by
          have h1θ := hmaps_oo hθ; have hne' : z (1 - θ) ≠ 0 := (hz_posR (1 - θ) h1θ).ne'
          exact (((hz_odeR (1 - θ) h1θ).comp θ ((hasDerivAt_id' θ).const_sub 1)).neg).congr_deriv
            (by field_simp [hne']))
        (by
          have hrew : ∀ θ, αR - θ = 1 - θ - α := fun θ ↦ by dsimp [αR]; ring
          rcases hrR with h1 | h1
          · exact Or.inl fun θ hθ ↦ by simpa only [hrew θ] using h1 (1 - θ) (hmaps_oo hθ)
          · exact Or.inr fun θ hθ ↦ by simpa only [hrew θ] using h1 (1 - θ) (hmaps_oo hθ))
    rw [show (fun s ↦ (-D (1 - s)) / (-z (1 - s))) = fun s ↦ D (1 - s) / z (1 - s) from
      funext fun s ↦ neg_div_neg_eq _ _] at hint_refl
    exact (intervalIntegrable_one_sub_iff (F := fun s ↦ D s / z s)).mp hint_refl

private lemma exists_g_bound_on_Icc {g : ℝ → ℝ} {γ a b : ℝ} (hg : IsBistableReaction g γ)
    (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo 0 γ ∨ Icc a b ⊆ Ioo γ 1) :
    ∃ r > 0, (∀ φ ∈ Ioo a b, r ≤ g φ) ∨ (∀ φ ∈ Ioo a b, g φ ≤ -r) := by
  rcases hsub with hL | hR
  · have hcc : Icc a b ⊆ Icc 0 1 :=
      hL.trans ((Ioo_subset_Ioo_right hg.gamma_lt_one.le).trans Ioo_subset_Icc_self)
    obtain ⟨t, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
      (hg.continuousOn.mono hcc)
    exact ⟨-g t, neg_pos.mpr (hg.neg_left (hL ht_mem)),
      Or.inr fun φ hφ ↦ by rw [neg_neg]; exact ht_max (Ioo_subset_Icc_self hφ)⟩
  · have hcc : Icc a b ⊆ Icc 0 1 :=
      hR.trans ((Ioo_subset_Ioo_left hg.gamma_pos.le).trans Ioo_subset_Icc_self)
    obtain ⟨t, ht_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
      (hg.continuousOn.mono hcc)
    exact ⟨g t, hg.pos_right (hR ht_mem), Or.inl fun φ hφ ↦ ht_min (Ioo_subset_Icc_self hφ)⟩

private lemma intervalIntegrable_div_alpha_of_prime {f D g z : ℝ → ℝ} {α γ c mR : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hne : α ≠ γ)
    (hmR_gt : α < mR) (hmR_lt : mR < 1) (hmR_lt_γ : α < γ → mR < γ)
    (hz_cont : ContinuousOn z (Icc 0 1)) (hz_neg : ∀ φ ∈ Ioo 0 α, z φ < 0)
    (hz_pos : ∀ φ ∈ Ioo α 1, φ ≠ γ → 0 < z φ) (hzα : z α = 0)
    (hz_ode : ∀ φ ∈ Ioo (0 : ℝ) 1 \ {α, γ},
      HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ) :
    IntervalIntegrable (fun s ↦ D s / z s) volume (α / 2) α ∧
      IntervalIntegrable (fun s ↦ D s / z s) volume α mR := by
  have hα := hs.diffusivity.alpha_mem
  let σ₁ : ℝ := if γ < α then max (α / 2) ((γ + α) / 2) else α / 2
  have hσ₁_mem : σ₁ ∈ Ioo (0 : ℝ) α := by
    dsimp [σ₁]; split_ifs
    · exact ⟨lt_of_lt_of_le (half_pos hα.1) (le_max_left _ _),
        max_lt (half_lt_self hα.1) (by linarith)⟩
    · exact ⟨half_pos hα.1, half_lt_self hα.1⟩
  have hσ₁_ge : α / 2 ≤ σ₁ := by dsimp [σ₁]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have hsubL : Icc σ₁ α ⊆ Ioo 0 γ ∨ Icc σ₁ α ⊆ Ioo γ 1 := by
    rcases lt_or_gt_of_ne hne.symm with hγα | hαγ
    · have hγ_lt : γ < σ₁ := by
        dsimp [σ₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hγα h]
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact Or.inr fun φ hφ ↦ ⟨hγ_lt.trans_le hφ.1, hφ.2.trans_lt hα.2⟩
    · exact Or.inl fun φ hφ ↦ ⟨hσ₁_mem.1.trans_le hφ.1, hφ.2.trans_lt hαγ⟩
  have hsubR : Icc α mR ⊆ Ioo 0 γ ∨ Icc α mR ⊆ Ioo γ 1 := by
    rcases lt_or_gt_of_ne hne with hαγ | hγα
    · exact Or.inl fun φ hφ ↦ ⟨hα.1.trans_le hφ.1, hφ.2.trans_lt (hmR_lt_γ hαγ)⟩
    · exact Or.inr fun φ hφ ↦ ⟨hγα.trans_le hφ.1, hφ.2.trans_lt hmR_lt⟩
  obtain ⟨r₁, hr₁, hrL'⟩ := exists_g_bound_on_Icc hs.reaction hσ₁_mem.2.le hsubL
  obtain ⟨r₂, hr₂, hrR'⟩ := exists_g_bound_on_Icc hs.reaction hmR_gt.le hsubR
  let r₀ := min r₁ r₂
  have hγ_ne_L : ∀ φ ∈ Ioo σ₁ α, φ ≠ γ := fun φ hφ _ ↦ by
    rcases hsubL with h | h <;> linarith [(h (Ioo_subset_Icc_self hφ)).1,
      (h (Ioo_subset_Icc_self hφ)).2]
  have hγ_ne_R : ∀ φ ∈ Ioo α mR, φ ≠ γ := fun φ hφ _ ↦ by
    rcases hsubR with h | h <;> linarith [(h (Ioo_subset_Icc_self hφ)).1,
      (h (Ioo_subset_Icc_self hφ)).2]
  obtain ⟨hIntL, hIntR⟩ :=
    intervalIntegrable_div_alpha_aux hs ⟨le_rfl, zero_lt_one⟩ (lt_min hr₁ hr₂)
      hσ₁_mem ⟨hmR_gt, hmR_lt⟩ hz_cont hzα
      (fun φ hφ ↦ hz_neg φ ⟨hσ₁_mem.1.trans hφ.1, hφ.2⟩)
      (fun φ hφ ↦ hz_pos φ ⟨hφ.1, hφ.2.trans hmR_lt⟩ (hγ_ne_R φ hφ)) (hz_neg σ₁ hσ₁_mem)
      (hz_pos mR ⟨hmR_gt, hmR_lt⟩ fun h ↦ by
        rcases lt_or_gt_of_ne hne with hαγ | hγα <;> [linarith [hmR_lt_γ hαγ]; linarith])
      (fun φ hφ ↦ hz_ode φ ⟨⟨hσ₁_mem.1.trans hφ.1, hφ.2.trans hα.2⟩, by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨hφ.2.ne, hγ_ne_L φ hφ⟩⟩)
      (fun φ hφ ↦ hz_ode φ ⟨⟨hα.1.trans hφ.1, hφ.2.trans hmR_lt⟩, by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨hφ.1.ne', hγ_ne_R φ hφ⟩⟩)
      (hrL'.imp (fun h φ hφ ↦ by
          rw [Real.rpow_zero, mul_one]; exact (min_le_left _ _).trans (h φ hφ))
        (fun h φ hφ ↦ by rw [Real.rpow_zero, mul_one]; linarith [min_le_left r₁ r₂, h φ hφ]))
      (hrR'.imp (fun h φ hφ ↦ by
          rw [Real.rpow_zero, mul_one]; exact (min_le_right _ _).trans (h φ hφ))
        (fun h φ hφ ↦ by rw [Real.rpow_zero, mul_one]; linarith [min_le_right r₁ r₂, h φ hφ]))
  have hhead : ContinuousOn (fun s ↦ D s / z s) (Icc (α / 2) σ₁) :=
    (hs.diffusivity.continuousOn.mono (Icc_subset_Icc (half_pos hα.1).le
      (hσ₁_mem.2.le.trans hα.2.le))).div
      (hz_cont.mono (Icc_subset_Icc (half_pos hα.1).le (hσ₁_mem.2.le.trans hα.2.le)))
      fun s hs_mem ↦ (hz_neg s ⟨(half_pos hα.1).trans_le hs_mem.1,
        hs_mem.2.trans_lt hσ₁_mem.2⟩).ne
  exact ⟨(hhead.intervalIntegrable_of_Icc hσ₁_ge).trans hIntL, hIntR⟩

/-- **Endpoint integrability near `α` for `(3.7)` when `α < γ`**: `D / z` is interval integrable
up to `α` from `(0, α)` and `(α, γ)`. -/
theorem intervalIntegrable_div_alpha_of_redSolPrime {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hz : IsFirstOrderRedSolPrime f D g α γ c z) :
    IntervalIntegrable (fun s ↦ D s / z s) volume (α / 2) α ∧
      IntervalIntegrable (fun s ↦ D s / z s) volume α ((α + γ) / 2) :=
  intervalIntegrable_div_alpha_of_prime hs hαγ.ne (by linarith)
    (by linarith [hs.reaction.gamma_lt_one]) (fun _ ↦ by linarith) hz.1 hz.2.1
    (fun _ hφ hne ↦ hz.2.2.1 _ ((lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hφ.1, h⟩) fun h ↦ ⟨h, hφ.2⟩))
    hz.2.2.2.2.1 hz.2.2.2.2.2.2

/-- **Endpoint integrability near `α` when `α ≠ γ`**: `D / z` is interval integrable up to `α`
from both `(0, α)` and `(α, 1)`. -/
theorem intervalIntegrable_div_alpha_of_ne_gamma {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hne : α ≠ γ)
    (hz : IsFirstOrderRedSol f D g α c z) :
    IntervalIntegrable (fun s ↦ D s / z s) volume (α / 2) α ∧
      IntervalIntegrable (fun s ↦ D s / z s) volume α ((α + 1) / 2) := by
  have hα := hs.diffusivity.alpha_mem
  let mR : ℝ := if α < γ then (α + γ) / 2 else (α + 1) / 2
  have hmR_gt : α < mR := by dsimp [mR]; split_ifs <;> linarith [hα.2]
  have hmR_lt : mR < 1 := by dsimp [mR]; split_ifs <;> linarith [hα.2, hs.reaction.gamma_lt_one]
  obtain ⟨hL, hR⟩ := intervalIntegrable_div_alpha_of_prime hs hne hmR_gt hmR_lt
    (fun hαγ ↦ by dsimp [mR]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hαγ h]; linarith)
    hz.1 hz.2.1 (fun φ hφ _ ↦ hz.2.2.1 φ hφ) hz.2.2.2.2.1
    fun φ hφ ↦ hz.2.2.2.2.2.2 φ ⟨hφ.1, fun h ↦ hφ.2 (Or.inl h)⟩
  refine ⟨hL, ?_⟩
  by_cases hαγ : α < γ
  · have hmR_eq : mR = (α + γ) / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hαγ h
    have hmR_le : mR ≤ (α + 1) / 2 := by rw [hmR_eq]; linarith [hs.reaction.gamma_lt_one]
    have hcont : ContinuousOn (fun s ↦ D s / z s) (Icc mR ((α + 1) / 2)) :=
      (hs.diffusivity.continuousOn.mono
        (Icc_subset_Icc (hα.1.le.trans hmR_gt.le) (by linarith [hα.2]))).div
        (hz.1.mono (Icc_subset_Icc (hα.1.le.trans hmR_gt.le) (by linarith [hα.2])))
        fun s hs_mem ↦ (hz.2.2.1 s ⟨hmR_gt.trans_le hs_mem.1,
          hs_mem.2.trans_lt (by linarith [hα.2])⟩).ne'
    exact hR.trans (hcont.intervalIntegrable_of_Icc hmR_le)
  · simpa only [mR, ite_eq_right_iff.mpr fun h ↦ absurd h hαγ] using hR

/-- **Endpoint integrability near `α = γ` under steepness `(2.2)`**: `D / z` is interval
integrable up to `α` from both `(0, α)` and `(α, 1)`. -/
theorem intervalIntegrable_div_alpha_of_eq_gamma {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ)
    (hsteep : IsIntegrableSteepAtGamma g γ) (hz : IsFirstOrderRedSol f D g α c z) :
    IntervalIntegrable (fun s ↦ D s / z s) volume (α / 2) α ∧
      IntervalIntegrable (fun s ↦ D s / z s) volume α ((α + 1) / 2) := by
  have hα := hs.diffusivity.alpha_mem
  obtain ⟨L, hL_pos, τ, hτ, δ, hδ_pos, hg_steep⟩ := hsteep
  let σ₁ : ℝ := max (α / 2) (α - min δ 1 / 2)
  let σ₂ : ℝ := min ((α + 1) / 2) (α + min δ 1 / 2)
  have hσ₁_mem : σ₁ ∈ Ioo (0 : ℝ) α := ⟨(half_pos hα.1).trans_le (le_max_left _ _),
    max_lt (half_lt_self hα.1) (by linarith [lt_min hδ_pos zero_lt_one])⟩
  have hσ₂_mem : σ₂ ∈ Ioo α 1 := ⟨lt_min (by linarith [hα.2])
    (by linarith [lt_min hδ_pos zero_lt_one]), (min_le_left _ _).trans_lt (by linarith [hα.2])⟩
  obtain ⟨hIntL, hIntR⟩ := intervalIntegrable_div_alpha_aux hs ⟨hτ.1.le, hτ.2⟩ hL_pos hσ₁_mem
    hσ₂_mem hz.1 hz.2.2.2.2.1 (fun φ hφ ↦ hz.2.1 φ ⟨hσ₁_mem.1.trans hφ.1, hφ.2⟩)
    (fun φ hφ ↦ hz.2.2.1 φ ⟨hφ.1, hφ.2.trans hσ₂_mem.2⟩) (hz.2.1 σ₁ hσ₁_mem) (hz.2.2.1 σ₂ hσ₂_mem)
    (fun φ hφ ↦ hz.2.2.2.2.2.2 φ ⟨⟨hσ₁_mem.1.trans hφ.1, hφ.2.trans hα.2⟩, hφ.2.ne⟩)
    (fun φ hφ ↦ hz.2.2.2.2.2.2 φ ⟨⟨hα.1.trans hφ.1, hφ.2.trans hσ₂_mem.2⟩, hφ.1.ne'⟩)
    (Or.inr fun φ hφ ↦ by
      have h1 : α - σ₁ < δ := by
        have := le_max_right (α / 2) (α - min δ 1 / 2)
        linarith [lt_min hδ_pos zero_lt_one, min_le_left δ 1]
      have hst := hg_steep φ ⟨by linarith [hαγ, hφ.1, h1], by linarith [hαγ, hφ.2, hδ_pos]⟩
      rw [abs_of_neg (sub_neg.mpr (by linarith [hφ.2, hαγ] : φ < γ)),
        abs_of_neg (hs.reaction.neg_left ⟨hσ₁_mem.1.trans hφ.1, by linarith [hφ.2, hαγ]⟩),
        neg_sub, ← hαγ] at hst
      linarith)
    (Or.inl fun φ hφ ↦ by
      have h1 : σ₂ - α < δ := by
        have := min_le_right ((α + 1) / 2) (α + min δ 1 / 2)
        linarith [lt_min hδ_pos zero_lt_one, min_le_left δ 1]
      have hst := hg_steep φ ⟨by linarith [hαγ, hφ.1, hδ_pos], by linarith [hαγ, hφ.2, h1]⟩
      rw [abs_of_pos (by linarith [hφ.1, hαγ] : 0 < φ - γ), abs_of_pos (hs.reaction.pos_right
        ⟨by linarith [hφ.1, hαγ], hφ.2.trans hσ₂_mem.2⟩), ← hαγ] at hst
      exact hst)
  have hhead : ContinuousOn (fun s ↦ D s / z s) (Icc (α / 2) σ₁) :=
    (hs.diffusivity.continuousOn.mono (Icc_subset_Icc (half_pos hα.1).le
      (hσ₁_mem.2.le.trans hα.2.le))).div
      (hz.1.mono (Icc_subset_Icc (half_pos hα.1).le (hσ₁_mem.2.le.trans hα.2.le)))
      fun s hs_mem ↦ (hz.2.1 s ⟨(half_pos hα.1).trans_le hs_mem.1,
        hs_mem.2.trans_lt hσ₁_mem.2⟩).ne
  have htail : ContinuousOn (fun s ↦ D s / z s) (Icc σ₂ ((α + 1) / 2)) :=
    (hs.diffusivity.continuousOn.mono
      (Icc_subset_Icc (hα.1.le.trans hσ₂_mem.1.le) (by linarith [hα.2]))).div
      (hz.1.mono (Icc_subset_Icc (hα.1.le.trans hσ₂_mem.1.le) (by linarith [hα.2])))
      fun s hs_mem ↦ (hz.2.2.1 s ⟨hσ₂_mem.1.trans_le hs_mem.1,
        hs_mem.2.trans_lt (by linarith [hα.2])⟩).ne'
  exact ⟨(hhead.intervalIntegrable_of_Icc (le_max_left _ _)).trans hIntL,
    hIntR.trans (htail.intervalIntegrable_of_Icc (min_le_left _ _))⟩

private lemma intervalIntegrable_div_of_negSol_rpow {d q h w : ℝ → ℝ}
    {m σ₁ σ₂ c M H Q₀ τ : ℝ} (hm_le : m ≤ σ₁) (hσ : σ₁ < σ₂) (hσ_le : σ₂ - σ₁ ≤ 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hQ₀ : 0 < Q₀) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hd_cont : ContinuousOn d (Ico m σ₂)) (hd_bd : ∀ φ ∈ Ioo σ₁ σ₂, |d φ| ≤ M)
    (hh_bd : ∀ φ ∈ Ioo σ₁ σ₂, |h φ| ≤ H) (hq_steep : ∀ φ ∈ Ioo σ₁ σ₂, Q₀ * (σ₂ - φ) ^ τ ≤ q φ)
    (hw_cont : ContinuousOn w (Ico m σ₂)) (hw_neg : ∀ φ ∈ Ico m σ₂, w φ < 0)
    (hw : ODE.IsSingularFirstOrderNegSol q h σ₁ σ₂ c w) (hw_right : w σ₂ = 0) :
    IntervalIntegrable (fun s ↦ d s / w s) volume m σ₂ := by
  let p : ℝ := (τ + 1) / 2
  have hp_pos : 0 < p := by dsimp [p]; linarith [hτ.1]
  have hp_lt : p < 1 := by dsimp [p]; linarith [hτ.2]
  let k : ℝ := min (1 : ℝ) (Q₀ / (H + |c| + 2))
  have hk_pos : 0 < k := lt_min zero_lt_one (div_pos hQ₀ (by positivity))
  have hk_le_one : k ≤ 1 := min_le_left _ _
  have hQ_div_k : H + |c| + 2 ≤ Q₀ / k := (le_div_iff₀ hk_pos).mpr <| by
    rw [mul_comm]; exact (le_div_iff₀ (show 0 < H + |c| + 2 by positivity)).mp (min_le_right _ _)
  let y : ℝ → ℝ := fun φ ↦ -k * (σ₂ - φ) ^ p; let y' : ℝ → ℝ := fun φ ↦ k * p * (σ₂ - φ) ^ (p - 1)
  have hy_cont : ContinuousOn y (Icc σ₁ σ₂) := continuousOn_const.mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hy_neg : ∀ φ ∈ Ioo σ₁ σ₂, y φ < 0 := fun φ hφ ↦
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk_pos) (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) p)
  have hy_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt y (y' φ) φ := fun φ hφ ↦
    ((((hasDerivAt_id' φ).const_sub σ₂).rpow_const (p := p)
      (Or.inl (sub_pos.mpr hφ.2).ne')).const_mul (-k)).congr_deriv (by dsimp only [y']; ring)
  have hle_y := hw.ge_on_Icc_of_barrier_right hy_cont hy_neg hy_deriv
    (fun φ hφ ↦ (mul_pos hQ₀ (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) τ)).le.trans (hq_steep φ hφ))
    (fun φ hφ ↦ by
      have hsub_pos : 0 < σ₂ - φ := sub_pos.mpr hφ.2
      have hrpow_p_pos : 0 < (σ₂ - φ) ^ p := Real.rpow_pos_of_pos hsub_pos p
      have hpow_ge_one : 1 ≤ (σ₂ - φ) ^ (p - 1) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hsub_pos
          (show σ₂ - φ ≤ 1 by linarith [hφ.1, hσ_le]) (show p - 1 ≤ 0 by linarith [hp_lt])
      have hpow_div : (σ₂ - φ) ^ τ / (σ₂ - φ) ^ p = (σ₂ - φ) ^ (p - 1) := by
        rw [← Real.rpow_sub hsub_pos, show τ - p = p - 1 by dsimp [p]; ring]
      have hq_ge : (Q₀ / k) * (σ₂ - φ) ^ (p - 1) ≤ -(q φ / y φ) := by
        have hrew_div : -(q φ / y φ) = q φ / (k * (σ₂ - φ) ^ p) := by
          dsimp [y]; field_simp [hk_pos.ne', hrpow_p_pos.ne']
        rw [hrew_div, ← hpow_div]
        calc (Q₀ / k) * ((σ₂ - φ) ^ τ / (σ₂ - φ) ^ p) =
              (Q₀ * (σ₂ - φ) ^ τ) / (k * (σ₂ - φ) ^ p) := by ring
          _ ≤ q φ / (k * (σ₂ - φ) ^ p) :=
              div_le_div_of_nonneg_right (hq_steep φ hφ) (mul_pos hk_pos hrpow_p_pos).le
      have hHc_mul : H + |c| ≤ (H + |c|) * (σ₂ - φ) ^ (p - 1) :=
        le_mul_of_one_le_right (by positivity) hpow_ge_one
      have hk_mul : k * p ≤ Q₀ / k - (H + |c|) := by
        have := (mul_le_mul hk_le_one hp_lt.le hp_pos.le zero_le_one).trans_eq (one_mul 1); linarith
      have hcomp_mul : k * p * (σ₂ - φ) ^ (p - 1) ≤
          (Q₀ / k) * (σ₂ - φ) ^ (p - 1) - (H + |c|) * (σ₂ - φ) ^ (p - 1) := by
        rw [← sub_mul]; exact mul_le_mul_of_nonneg_right hk_mul (Real.rpow_nonneg hsub_pos.le _)
      have hsub_eq : h φ - c - q φ / y φ = h φ - c + -(q φ / y φ) := by ring
      have h1 := (abs_le.mp (hh_bd φ hφ)).1; have h2 := le_abs_self c
      dsimp only [y']; rw [hsub_eq]; linarith)
    (by simp [hw_right, y, Real.zero_rpow hp_pos.ne'])
  refine intervalIntegrable_of_continuousOn_Ico_le_rpow_right hm_le hσ (r := -p) (C := M / k)
    (by linarith [hp_lt]) (hd_cont.div hw_cont fun φ hφ ↦ (hw_neg φ hφ).ne) fun φ hφ ↦ ?_
  have hsub_pos : 0 < σ₂ - φ := sub_pos.mpr hφ.2
  have hle_neg : k * (σ₂ - φ) ^ p ≤ -w φ := by
    have := hle_y φ (Ioo_subset_Icc_self hφ); dsimp [y] at this; linarith
  rw [abs_div, abs_of_neg (hw.neg_on_Ioo hφ), Real.rpow_neg hsub_pos.le]
  calc |d φ| / -w φ ≤ M / (k * (σ₂ - φ) ^ p) := div_le_div₀ hM (hd_bd φ hφ)
        (mul_pos hk_pos (Real.rpow_pos_of_pos hsub_pos p)) hle_neg
    _ = M / k * ((σ₂ - φ) ^ p)⁻¹ := by ring

/-- **Endpoint integrability near `γ` when `α < γ`, `z γ = 0`, and `(2.2)` holds**: `D / z` is
interval integrable up to `γ` from both `(α, γ)` and `(γ, 1)`. -/
theorem intervalIntegrable_div_gamma_of_lt_gamma {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hsteep : IsIntegrableSteepAtGamma g γ) (hz : IsFirstOrderRedSolPrime f D g α γ c z)
    (hzγ : z γ = 0) :
    IntervalIntegrable (fun s ↦ D s / z s) volume ((α + γ) / 2) γ ∧
      IntervalIntegrable (fun s ↦ D s / z s) volume γ ((γ + 1) / 2) := by
  have hα := hs.diffusivity.alpha_mem; have hγ := hs.reaction.gamma_mem
  obtain ⟨L, hL_pos, τ, hτ, δ, hδ_pos, hg_steep⟩ := hsteep
  obtain ⟨H_f, hH_f⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hs.convection.continuousOn_derivWithin
  let H : ℝ := max H_f 0
  have hH_bd : ∀ φ ∈ Ioo (0 : ℝ) 1, |derivWithin f (Icc 0 1) φ| ≤ H := fun φ hφ ↦
    (by simpa [Real.norm_eq_abs] using hH_f φ (Ioo_subset_Icc_self hφ) :
      |derivWithin f (Icc 0 1) φ| ≤ H_f).trans (le_max_left _ _)
  obtain ⟨K_D, hK_D⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.diffusivity.continuousOn
  have hK_D_nn : 0 ≤ max K_D 0 := le_max_right _ _
  have hD_bd : ∀ φ ∈ Icc (0 : ℝ) 1, |D φ| ≤ max K_D 0 := fun φ hφ ↦
    (by simpa [Real.norm_eq_abs] using hK_D φ hφ : |D φ| ≤ K_D).trans (le_max_left _ _)
  constructor
  · let m := (α + γ) / 2; let σ₁ := max m (γ - min δ 1 / 2)
    have hσ₁_ge : m ≤ σ₁ := le_max_left _ _
    have hσ₁_lt : σ₁ < γ :=
      max_lt (by dsimp [m]; linarith) (by linarith [lt_min hδ_pos zero_lt_one])
    have hσ₁_gt_α : α < σ₁ := lt_of_lt_of_le (by dsimp [m]; linarith) hσ₁_ge
    obtain ⟨tD, htD_mem, htD_max⟩ := isCompact_Icc.exists_isMaxOn ⟨σ₁, left_mem_Icc.mpr hσ₁_lt.le⟩
      (hs.diffusivity.continuousOn.mono (Icc_subset_Icc (hα.1.le.trans hσ₁_gt_α.le) hγ.2.le))
    let d₀ : ℝ := -D tD
    have hd₀_pos : 0 < d₀ := neg_pos.mpr
      (hs.diffusivity.neg_right ⟨hσ₁_gt_α.trans_le htD_mem.1, htD_mem.2.trans_lt hγ.2⟩)
    let w : ℝ → ℝ := fun φ ↦ -z φ
    have hw_neg : ∀ φ ∈ Ico m γ, w φ < 0 := fun φ hφ ↦
      neg_lt_zero.mpr (hz.2.2.1 φ (Or.inl ⟨by dsimp [m] at hφ; linarith [hφ.1], hφ.2⟩))
    have hw_ode : ∀ φ ∈ Ioo σ₁ γ,
        HasDerivAt w (-derivWithin f (Icc 0 1) φ - (-c) - D φ * g φ / w φ) φ := fun φ hφ ↦ by
      have h1 : φ ∈ Ioo (0 : ℝ) 1 \ {α, γ} :=
        ⟨⟨hα.1.trans (hσ₁_gt_α.trans hφ.1), hφ.2.trans hγ.2⟩,
         by simp only [mem_insert_iff, mem_singleton_iff, not_or]
            exact ⟨(hσ₁_gt_α.trans hφ.1).ne', hφ.2.ne⟩⟩
      have hne : z φ ≠ 0 := neg_ne_zero.mp (hw_neg φ ⟨hσ₁_ge.trans hφ.1.le, hφ.2⟩).ne
      exact ((hz.2.2.2.2.2.2 φ h1).neg).congr_deriv (by dsimp only [w]; field_simp [hne]; ring)
    have hint_w : IntervalIntegrable (fun s ↦ D s / w s) volume m γ :=
      intervalIntegrable_div_of_negSol_rpow hσ₁_ge hσ₁_lt
        (by have := le_max_right m (γ - min δ 1 / 2); linarith [min_le_right δ 1])
        hK_D_nn (le_max_right H_f 0) (mul_pos hd₀_pos hL_pos) hτ
        (hs.diffusivity.continuousOn.mono (Ico_subset_Icc_self.trans
          (Icc_subset_Icc (by dsimp [m]; linarith [hα.1]) hγ.2.le)))
        (fun φ hφ ↦ hD_bd φ ⟨hα.1.le.trans (hσ₁_gt_α.le.trans hφ.1.le), hφ.2.le.trans hγ.2.le⟩)
        (fun φ hφ ↦ by
          rw [abs_neg]; exact hH_bd φ ⟨hα.1.trans (hσ₁_gt_α.trans hφ.1), hφ.2.trans hγ.2⟩)
        (fun φ hφ ↦ by
          have hmax : D φ ≤ D tD := htD_max (Ioo_subset_Icc_self hφ)
          have hD_le : d₀ ≤ -D φ := by dsimp [d₀]; linarith
          have h1 : γ - σ₁ < δ := by
            have := le_max_right m (γ - min δ 1 / 2)
            linarith [lt_min hδ_pos zero_lt_one, min_le_left δ 1]
          have hst := hg_steep φ ⟨by linarith [hφ.1], by linarith [hφ.2, hδ_pos]⟩
          rw [abs_of_neg (sub_neg.mpr hφ.2), abs_of_neg (hs.reaction.neg_left
            ⟨hα.1.trans (hσ₁_gt_α.trans hφ.1), hφ.2⟩), neg_sub] at hst
          have hsub_pos : 0 < γ - φ := sub_pos.mpr hφ.2
          calc d₀ * L * (γ - φ) ^ τ = d₀ * (L * (γ - φ) ^ τ) := by ring
            _ ≤ (-D φ) * (-g φ) :=
              mul_le_mul hD_le hst (mul_nonneg hL_pos.le (Real.rpow_nonneg hsub_pos.le τ))
                (hd₀_pos.le.trans hD_le)
            _ = D φ * g φ := by ring)
        (hz.1.mono (Ico_subset_Icc_self.trans
          (Icc_subset_Icc (by dsimp [m]; linarith [hα.1]) hγ.2.le))).neg
        hw_neg ⟨hσ₁_lt, (hz.1.mono (Icc_subset_Icc (hα.1.le.trans hσ₁_gt_α.le) hγ.2.le)).neg,
          fun φ hφ ↦ hw_neg φ ⟨hσ₁_ge.trans hφ.1.le, hφ.2⟩, hw_ode⟩ (by simp [w, hzγ])
    have heq : (fun s ↦ D s / z s) = fun s ↦ -(D s / w s) :=
      funext fun s ↦ by dsimp [w]; rw [div_neg, neg_neg]
    rw [heq]; exact hint_w.neg
  · let θm : ℝ := (1 - γ) / 2; let θ₀ : ℝ := max θm (1 - γ - min δ 1 / 2)
    have hθ₀_ge : θm ≤ θ₀ := le_max_left _ _
    have hθ₀_lt : θ₀ < 1 - γ :=
      max_lt (half_lt_self (sub_pos.mpr hγ.2)) (by linarith [lt_min hδ_pos zero_lt_one])
    have hmaps : MapsTo (fun θ : ℝ ↦ 1 - θ) (Icc θ₀ (1 - γ)) (Icc 0 1) := fun _ hθ ↦
      ⟨by linarith [hθ.2, hγ.1], by dsimp [θm] at hθ₀_ge; linarith [hθ₀_ge.trans hθ.1, hγ.2]⟩
    have hmaps_m : MapsTo (fun θ : ℝ ↦ 1 - θ) (Ico θm (1 - γ)) (Icc 0 1) := fun _ hθ ↦
      ⟨by linarith [hθ.2, hγ.1], by dsimp [θm] at hθ; linarith [hθ.1, hγ.2]⟩
    obtain ⟨tD, htD_mem, htD_max⟩ := isCompact_Icc.exists_isMaxOn ⟨θ₀, left_mem_Icc.mpr hθ₀_lt.le⟩
      (hs.diffusivity.continuousOn.comp (continuousOn_const.sub continuousOn_id) hmaps)
    let d₀ : ℝ := -D (1 - tD)
    have hd₀_pos : 0 < d₀ := neg_pos.mpr (hs.diffusivity.neg_right ⟨hαγ.trans_le
      (by linarith [htD_mem.2]), by dsimp [θm] at hθ₀_ge; linarith [hθ₀_ge, htD_mem.1, hγ.2]⟩)
    let w : ℝ → ℝ := fun θ ↦ -z (1 - θ)
    have hw_neg : ∀ θ ∈ Ico θm (1 - γ), w θ < 0 := fun θ hθ ↦ neg_lt_zero.mpr (hz.2.2.1 (1 - θ)
      (Or.inr ⟨by linarith [hθ.2], by dsimp [θm] at hθ; linarith [hθ.1, hγ.2]⟩))
    have hw_ode : ∀ θ ∈ Ioo θ₀ (1 - γ), HasDerivAt w
        (derivWithin f (Icc 0 1) (1 - θ) - c - (-D (1 - θ)) * g (1 - θ) / w θ) θ := fun θ hθ ↦ by
      have h1θ : 1 - θ ∈ Ioo (0 : ℝ) 1 \ {α, γ} :=
        ⟨⟨by linarith [hθ.2, hγ.1], by dsimp [θm] at hθ₀_ge; linarith [hθ₀_ge.trans_lt hθ.1, hγ.2]⟩,
         by simp only [mem_insert_iff, mem_singleton_iff, not_or]
            exact ⟨by linarith [hθ.2, hαγ], by linarith [hθ.2]⟩⟩
      have hne : z (1 - θ) ≠ 0 := neg_ne_zero.mp (hw_neg θ ⟨hθ₀_ge.trans hθ.1.le, hθ.2⟩).ne
      exact (((hz.2.2.2.2.2.2 (1 - θ) h1θ).comp θ
        ((hasDerivAt_id' θ).const_sub 1)).neg).congr_deriv (by dsimp only [w]; field_simp [hne])
    have hθ₀_sub_lt : (1 - γ) - θ₀ < min δ 1 := by
      have := le_max_right θm (1 - γ - min δ 1 / 2); linarith [lt_min hδ_pos zero_lt_one]
    have hint_w : IntervalIntegrable (fun θ ↦ D (1 - θ) / w θ) volume θm (1 - γ) :=
      intervalIntegrable_div_of_negSol_rpow (d := fun θ ↦ D (1 - θ))
        (q := fun θ ↦ (-D (1 - θ)) * g (1 - θ)) (h := fun θ ↦ derivWithin f (Icc 0 1) (1 - θ))
        (w := w) hθ₀_ge hθ₀_lt (by linarith [hθ₀_sub_lt, min_le_right δ 1])
        hK_D_nn (le_max_right H_f 0) (mul_pos hd₀_pos hL_pos) hτ
        (hs.diffusivity.continuousOn.comp (continuousOn_const.sub continuousOn_id) hmaps_m)
        (fun θ hθ ↦ hD_bd (1 - θ) (hmaps (Ioo_subset_Icc_self hθ)))
        (fun θ hθ ↦ hH_bd (1 - θ) ⟨by linarith [hθ.2, hγ.1],
          by dsimp [θm] at hθ₀_ge; linarith [hθ₀_ge.trans_lt hθ.1, hγ.2]⟩)
        (fun θ hθ ↦ by
          have hmax : D (1 - θ) ≤ D (1 - tD) := htD_max (Ioo_subset_Icc_self hθ)
          have hD_le : d₀ ≤ -D (1 - θ) := by dsimp [d₀]; linarith
          have h1 : 1 - γ - θ < δ := by linarith [hθ.1, hθ₀_sub_lt, min_le_left δ 1]
          have hst := hg_steep (1 - θ) ⟨by linarith [hθ.2, hδ_pos], by linarith⟩
          rw [abs_of_pos (by linarith [hθ.2] : 0 < 1 - θ - γ), abs_of_pos (hs.reaction.pos_right
            ⟨by linarith [hθ.2],
             by dsimp [θm] at hθ₀_ge; linarith [hθ₀_ge.trans_lt hθ.1, hγ.2]⟩),
            show 1 - θ - γ = 1 - γ - θ by ring] at hst
          have hsub_pos : 0 < 1 - γ - θ := by linarith [hθ.2]
          calc d₀ * L * (1 - γ - θ) ^ τ = d₀ * (L * (1 - γ - θ) ^ τ) := by ring
            _ ≤ (-D (1 - θ)) * g (1 - θ) :=
              mul_le_mul hD_le hst (mul_nonneg hL_pos.le (Real.rpow_nonneg hsub_pos.le τ))
                (hd₀_pos.le.trans hD_le))
        (hz.1.comp (continuousOn_const.sub continuousOn_id) hmaps_m).neg hw_neg
        ⟨hθ₀_lt, (hz.1.comp (continuousOn_const.sub continuousOn_id) hmaps).neg,
          fun θ hθ ↦ hw_neg θ ⟨hθ₀_ge.trans hθ.1.le, hθ.2⟩, hw_ode⟩ (by simp [w, hzγ])
    have heq_neg : (fun θ ↦ D (1 - θ) / z (1 - θ)) = fun θ ↦ -(D (1 - θ) / w θ) :=
      funext fun θ ↦ by dsimp [w]; rw [div_neg, neg_neg]
    rw [← intervalIntegrable_one_sub_iff, show (1 : ℝ) - (γ + 1) / 2 = θm by dsimp [θm]; ring,
      heq_neg]
    exact hint_w.neg

end EndpointIntegrability

end Papers.arxiv_2107_10530

end

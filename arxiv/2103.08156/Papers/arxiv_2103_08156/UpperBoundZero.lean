/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, Katsuaki Morisawa,
   Hiroyuki Takamura, "The lifespan of classical solutions of semilinear wave equations with
   spatial weights and compactly supported data in one space dimension", arXiv:2103.08156,
   https://arxiv.org/abs/2103.08156, DOI: https://doi.org/10.1016/j.jde.2021.10.062. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08156.Defs
public import Papers.arxiv_2103_08156.WeightedScales

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2103_08156.NullLowerBounds

/-!
# Upper Bounds on the Lifespan for Zero Total Initial Velocity

This module proves finite-time blow-up (upper bounds on the maximal classical existence time `T`)
for the 1D semilinear wave Cauchy problem
`(∂_t² - ∂_x²) u(t, x) = |u(t, x)| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)` on `[0, T) × ℝ` with
compactly supported initial data `(ε * f, ε * g)` where `p > 1`, `a ∈ ℝ`, `f ≥ 0` is continuous and
not identically zero with `tsupport f ⊆ [-R, R]` (`R ≥ 1`), and `g ≡ 0`.

## Main declarations

* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_zero_pos`:
  Case `a > 0`, nonexistence of a classical `C²` solution when `C * ε ^ (-p * (p - 1)) ≤ T`.
* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_zero_zero`:
  Case `a = 0`, nonexistence of a classical `C²` solution when
  `Real.invMulLogPow p (C * ε ^ (-p * (p - 1))) ≤ T`.
* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_zero_neg`:
  Case `a < 0`, nonexistence of a classical `C²` solution when
  `C * ε ^ (-p * (p - 1) / (1 - p * a)) ≤ T` (covering all `a < 0`, including `a < -1`).
* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_zero`:
  Unified finite-time blow-up theorem for all `a : ℝ` above `lifespanZeroBound p a C ε`.

## Source correspondence

* `main.tex`:
  - Section 2 (``, ``, ``)
    and Section 4.2 (``, ``, ``,
    ``, ``, ``, ``,
    ``, ``, ``, ``,
    ``, ``):
    `not_exists_classicalSol_upperBound_zero_pos`,
    `not_exists_classicalSol_upperBound_zero_zero`,
    `not_exists_classicalSol_upperBound_zero_neg`,
    `not_exists_classicalSol_upperBound_zero`.

## Formalization Notes

* In `main.tex` Section 4.2 Case 3 (line 1870), the display
  inequality prints `t₀^{1-a}` where the preceding estimate yields `t₀^{1-pa}`; the theorem
  statement (``, line 359) and our formalization use `1 - p * a`.
* In Section 4.2 Case 2 (line 1777), `\log(2 + t₀)` is missing the exponent `^p` that appears in
  the next display (line 1781).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open Function Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Section 1: Spatial reflection, boundary vanishing, and strip base estimate -/

private lemma eq_zero_of_tsupport_subset {f : ℝ → ℝ} {R y : ℝ}
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hy : R < |y|) : f y = 0 := by
  by_contra hne
  have hmem : y ∈ Icc (-R) R := hf_supp (subset_tsupport f hne)
  rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hmem.1, hmem.2]

private lemma apply_boundary_eq_zero {f : ℝ → ℝ} {R : ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Icc (-R) R) : f R = 0 ∧ f (-R) = 0 := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hfn_pos : (f ∘ fun n : ℕ ↦ R + ((n : ℝ) + 1)⁻¹) = fun _ ↦ 0 := funext fun n ↦
    eq_zero_of_tsupport_subset hf_supp
      (lt_of_lt_of_le (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]) (le_abs_self _))
  have hfn_neg : (f ∘ fun n : ℕ ↦ -R - ((n : ℝ) + 1)⁻¹) = fun _ ↦ 0 := funext fun n ↦
    eq_zero_of_tsupport_subset hf_supp
      (lt_of_lt_of_le (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]) (neg_le_abs _))
  exact ⟨tendsto_nhds_unique (hfn_pos ▸ hf_cont.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add hinv)) tendsto_const_nhds,
    tendsto_nhds_unique (hfn_neg ▸ hf_cont.continuousAt.tendsto.comp
      (by simpa [sub_eq_add_neg] using tendsto_const_nhds.add hinv.neg)) tendsto_const_nhds⟩

private lemma integral_neg_rpow_pos {p R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) {x₀ : ℝ}
    (hx₀_gt : -R < x₀) (hx₀_le : x₀ ≤ 0) (hfx₀ : 0 < f x₀) :
    0 < ∫ β in (0 : ℝ)..R, f (-β) ^ p := by
  have hg_cont : Continuous (fun β : ℝ ↦ f (-β) ^ p) :=
    (Real.continuous_rpow_const (zero_lt_one.trans hp).le).comp (hf_cont.comp continuous_neg)
  refine intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn
    (fun β _ ↦ Real.rpow_nonneg (hf_nonneg (-β)) p) ⟨-x₀, ⟨by linarith, by linarith⟩, ?_⟩
  simpa using Real.rpow_pos_of_pos hfx₀ p

private lemma tsupport_neg_subset {f : ℝ → ℝ} {R : ℝ} (hf_supp : tsupport f ⊆ Icc (-R) R) :
    tsupport (fun x ↦ f (-x)) ⊆ Icc (-R) R := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  have hmem : -x ∈ Icc (-R) R := hf_supp (subset_tsupport f hx)
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

private lemma wlog_refl_integral_pos {p a R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_ne : ∃ x : ℝ, f x ≠ 0) (hg_zero : ∀ x : ℝ, g x = 0)
    (L : ℝ → ℝ → ℝ)
    (hmain : ∀ {f' g' : ℝ → ℝ}, Continuous f' → tsupport f' ⊆ Icc (-R) R →
      (∀ x : ℝ, 0 ≤ f' x) → (∀ x : ℝ, g' x = 0) →
      0 < (∫ β in (0 : ℝ)..R, f' (-β) ^ p) →
      ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T, L C ε ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f' g' T u) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T, L C ε ≤ T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  obtain ⟨x, hfx⟩ := hf_ne
  have hfx_pos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) hfx.symm
  have hx_Icc : x ∈ Icc (-R) R := hf_supp (subset_tsupport f hfx)
  obtain ⟨hfR, hfnegR⟩ := apply_boundary_eq_zero hf_cont hf_supp
  have hx_gt : -R < x := lt_of_le_of_ne hx_Icc.1
    fun h ↦ by rw [← h, hfnegR] at hfx_pos; exact hfx_pos.false
  have hx_lt : x < R := lt_of_le_of_ne hx_Icc.2
    fun h ↦ by rw [h, hfR] at hfx_pos; exact hfx_pos.false
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hmain hf_cont hf_supp hf_nonneg hg_zero
      (integral_neg_rpow_pos hp hR hf_cont hf_nonneg hx_gt hx0 hfx_pos)
  · let fR : ℝ → ℝ := fun y ↦ f (-y)
    have hfR_cont : Continuous fR := hf_cont.comp continuous_neg
    have hfR_nn : ∀ y : ℝ, 0 ≤ fR y := fun y ↦ hf_nonneg (-y)
    obtain ⟨ε₄, hε₄, C, hC, hcontra⟩ := hmain hfR_cont (tsupport_neg_subset hf_supp) hfR_nn
      (fun y ↦ hg_zero (-y)) (integral_neg_rpow_pos (x₀ := -x) hp hR hfR_cont hfR_nn
        (by linarith) (by linarith) (by dsimp [fR]; rw [neg_neg]; exact hfx_pos))
    exact ⟨ε₄, hε₄, C, hC, fun ε hε hε_le T hT ⟨u, hu⟩ ↦
      hcontra ε hε hε_le T hT ⟨fun t y ↦ u t (-y), hu.neg_space⟩⟩

private lemma dAlembert_ge_half_sub {f g : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hg_zero : ∀ x : ℝ, g x = 0) (s y : ℝ) :
    (2 : ℝ)⁻¹ * f (y - s) ≤ TauCeti.PDE.dAlembert f g s y := by
  rw [TauCeti.PDE.dAlembert_def, smul_eq_mul, smul_eq_mul,
    show (∫ z in (y - s)..(y + s), g z) = 0 by simp [hg_zero], mul_zero, add_zero]
  linarith [hf_nonneg (y + s)]

private lemma continuousOn_inv_one_add_half_rpow (a β c d : ℝ) (hβc : β ≤ c) :
    ContinuousOn (fun α : ℝ ↦ ((1 + (α - β) / 2) ^ (1 + a))⁻¹) (Icc c d) := by
  have hb : ContinuousOn (fun α : ℝ ↦ 1 + (α - β) / 2) (Icc c d) :=
    (continuous_const.add ((continuous_id.sub continuous_const).div_const 2)).continuousOn
  exact ContinuousOn.inv₀
    (hb.rpow_const fun α hα ↦ Or.inl (by linarith [hα.1, hβc] : 0 < 1 + (α - β) / 2).ne')
    fun α hα ↦ (Real.rpow_pos_of_pos (by linarith [hα.1, hβc] : 0 < 1 + (α - β) / 2) _).ne'

private lemma classicalSol_ge_null_zero_g {p a ε R T : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_zero : ∀ x : ℝ, g x = 0)
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) :
    nullLowerConst a * (∫ β in (0 : ℝ)..R, ∫ α in β..(t + x),
        |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) +
      nullLowerConst a * (∫ β in R..(t - x), ∫ α in β..(t + x),
        |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) ≤ u t x := by
  have hg_supp : tsupport g ⊆ Icc (-R) R := by rw [funext hg_zero]; simp
  have hstrip := classicalSol_ge_nullIntegral_add_initialStrip hR hf_cont hf_supp hg_supp hu htx
  rwa [show (∫ y : ℝ, g y) = 0 by simp [hg_zero], mul_zero, zero_add] at hstrip

private lemma classicalSol_ge_base_of_lower {p a ε R T L : ℝ} (hp : 1 < p)
    (hε : 0 < ε) (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hg_zero : ∀ x : ℝ, g x = 0) {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T)
    (hL : ∀ β ∈ Icc 0 R, L ≤ ∫ α in β..(t + x), ((1 + (α - β) / 2) ^ (1 + a))⁻¹) :
    nullLowerConst a * (2⁻¹ : ℝ) ^ p * ε ^ p * (∫ β in (0 : ℝ)..R, f (-β) ^ p) * L ≤
      u t x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have hstrip := classicalSol_ge_null_zero_g hR hf_cont hf_supp hg_zero hu htx
  have hinner_lb : ∀ β ∈ Icc 0 R, (2⁻¹ : ℝ) ^ p * ε ^ p * L * f (-β) ^ p ≤
      ∫ α in β..(t + x), |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
    intro β hβ
    have hβ_tx : β ≤ t + x := by linarith [hβ.2, htx'.2.1, htx'.2.2]
    have hmul_le : (2⁻¹ : ℝ) ^ p * ε ^ p * L * f (-β) ^ p ≤
        (2⁻¹ : ℝ) ^ p * ε ^ p * f (-β) ^ p *
          ∫ α in β..(t + x), ((1 + (α - β) / 2) ^ (1 + a))⁻¹ := by
      rw [show (2⁻¹ : ℝ) ^ p * ε ^ p * L * f (-β) ^ p =
        ((2⁻¹ : ℝ) ^ p * ε ^ p * f (-β) ^ p) * L by ring]
      exact mul_le_mul_of_nonneg_left (hL β hβ)
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hε p).le)
          (Real.rpow_nonneg (hf_nonneg (-β)) p))
    refine hmul_le.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hβ_tx
      (((continuousOn_inv_one_add_half_rpow a β β (t + x) le_rfl).intervalIntegrable_of_Icc
        hβ_tx).const_mul _)
      (hu.intervalIntegrable_nullIntegrand_inner htx ⟨hβ.1, hβ.2.trans htx'.2.2.le⟩
        ⟨le_rfl, hβ_tx⟩ ⟨hβ_tx, le_rfl⟩) fun α hα ↦ ?_
    have hda := dAlembert_ge_half_sub hf_nonneg hg_zero ((α + β) / 2) ((α - β) / 2)
    rw [show (α - β) / 2 - (α + β) / 2 = -β by ring] at hda
    have husy : ε * ((2 : ℝ)⁻¹ * f (-β)) ≤ u ((α + β) / 2) ((α - β) / 2) :=
      (mul_le_mul_of_nonneg_left hda hε.le).trans (classicalSol_ge_smul_dAlembert hu
        ⟨by linarith [hβ.1, hα.1], by linarith [hβ.2, hα.2, htx'.1.2, htx'.2.2]⟩ ((α - β) / 2))
    have hpow_le : (2⁻¹ : ℝ) ^ p * ε ^ p * f (-β) ^ p ≤ |u ((α + β) / 2) ((α - β) / 2)| ^ p := by
      have hr := Real.rpow_le_rpow
        (mul_nonneg hε.le (mul_nonneg (by positivity) (hf_nonneg (-β))))
        (husy.trans (le_abs_self _)) hp0.le
      rw [Real.mul_rpow hε.le (mul_nonneg (by positivity) (hf_nonneg (-β))),
        Real.mul_rpow (by positivity) (hf_nonneg (-β))] at hr
      linarith
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hpow_le
      (Real.rpow_pos_of_pos (by linarith [hα.1] : 0 < 1 + (α - β) / 2) _).le
  have hc_strip : Continuous (fun β : ℝ ↦ (2⁻¹ : ℝ) ^ p * ε ^ p * L * f (-β) ^ p) :=
    continuous_const.mul ((Real.continuous_rpow_const hp0.le).comp (hf_cont.comp continuous_neg))
  have houter := intervalIntegral.integral_mono_on (by linarith) (hc_strip.intervalIntegrable 0 R)
    (hu.intervalIntegrable_nullIntegrand_outer htx ⟨le_rfl, by linarith [htx'.2.2]⟩
      ⟨by linarith, htx'.2.2.le⟩) hinner_lb
  rw [intervalIntegral.integral_const_mul] at houter
  have hrem_nn : 0 ≤ ∫ β in R..(t - x), ∫ α in β..(t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) :=
    intervalIntegral.integral_nonneg htx'.2.2.le fun β hβ ↦
      intervalIntegral.integral_nonneg (by linarith [hβ.2, htx'.2.1]) fun α hα ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_pos_of_pos (by linarith [hα.1] : 0 < 1 + (α - β) / 2) _).le
  have hcalc : nullLowerConst a * ((2⁻¹ : ℝ) ^ p * ε ^ p * L * ∫ β in (0 : ℝ)..R, f (-β) ^ p) =
      nullLowerConst a * (2⁻¹ : ℝ) ^ p * ε ^ p * (∫ β in (0 : ℝ)..R, f (-β) ^ p) * L := by
    ring
  nlinarith [mul_le_mul_of_nonneg_left houter (nullLowerConst_pos a).le, (nullLowerConst_pos a).le]

/-! ### Section 2: Characteristic integration and recurrence helpers -/

private lemma integral_sub_rpow_eq {r : ℝ} (hr : 0 ≤ r) (c d : ℝ) :
    ∫ β in c..d, (β - c) ^ r = (d - c) ^ (r + 1) / (r + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ r) c, sub_self,
    _root_.integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : r + 1 ≠ 0),
    sub_zero]

private lemma integral_sub_half_rpow_eq {r : ℝ} (hr : 0 ≤ r) (β γ : ℝ) :
    ∫ α in β..γ, ((α - β) / 2) ^ r = (2 / (r + 1)) * ((γ - β) / 2) ^ (r + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun z : ℝ ↦ (z / 2) ^ r) β, sub_self]
  have h2 := intervalIntegral.inv_mul_integral_comp_div (a := (0 : ℝ)) (b := γ - β)
    (f := fun u : ℝ ↦ u ^ r) (2 : ℝ)
  rw [zero_div, _root_.integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero] at h2
  rw [show ∫ z in (0 : ℝ)..(γ - β), (z / 2) ^ r =
    2 * ((2⁻¹ : ℝ) * ∫ z in (0 : ℝ)..(γ - β), (z / 2) ^ r) by ring, h2]
  ring

private lemma integral_log_rpow_div_eq {r β γ : ℝ} (hr : 0 ≤ r) (hβγ : β ≤ γ) :
    ∫ α in β..γ, (Real.log (1 + (α - β) / 2)) ^ r / (1 + (α - β) / 2) =
      (2 / (r + 1)) * (Real.log (1 + (γ - β) / 2)) ^ (r + 1) := by
  let G : ℝ → ℝ := fun α ↦ (2 / (r + 1)) * (Real.log (1 + (α - β) / 2)) ^ (r + 1)
  have hb : ContinuousOn (fun α : ℝ ↦ 1 + (α - β) / 2) (Icc β γ) :=
    (continuous_const.add ((continuous_id.sub continuous_const).div_const 2)).continuousOn
  have hlog_on : ContinuousOn (fun α : ℝ ↦ Real.log (1 + (α - β) / 2)) (Icc β γ) :=
    Real.continuousOn_log.comp hb fun α hα ↦ (by linarith [hα.1] : 0 < 1 + (α - β) / 2).ne'
  have hG_deriv : ∀ α ∈ Ioo β γ,
      HasDerivAt G ((Real.log (1 + (α - β) / 2)) ^ r / (1 + (α - β) / 2)) α := fun α hα ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 + (z - β) / 2) (1 / 2) α := by
      simpa using (((hasDerivAt_id α).sub_const β).div_const 2).const_add 1
    have hlog_d : HasDerivAt (fun z : ℝ ↦ Real.log (1 + (z - β) / 2))
        ((1 / 2) / (1 + (α - β) / 2)) α :=
      (hlin.log (by linarith [hα.1] : 1 + (α - β) / 2 ≠ 0)).congr_deriv (by ring)
    have hrpow : HasDerivAt (fun z : ℝ ↦ (Real.log (1 + (z - β) / 2)) ^ (r + 1))
        ((1 / 2) / (1 + (α - β) / 2) * (r + 1) * (Real.log (1 + (α - β) / 2)) ^ r) α := by
      simpa [add_sub_cancel_right] using
        (hlog_d.rpow_const (p := r + 1) (Or.inl (Real.log_pos (by linarith [hα.1])).ne'))
    refine (hrpow.const_mul (2 / (r + 1))).congr_deriv ?_
    field_simp [(by linarith : r + 1 ≠ 0)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hβγ
    (continuousOn_const.mul ((Real.continuous_rpow_const
      (by linarith : 0 ≤ r + 1)).comp_continuousOn hlog_on))
    hG_deriv
    ((((Real.continuous_rpow_const hr).comp_continuousOn hlog_on).div hb
      fun α hα ↦ (by linarith [hα.1] : 0 < 1 + (α - β) / 2).ne').intervalIntegrable_of_Icc hβγ)]
  simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]

private lemma mem_upperInteriorDomain_null {R T t x β α : ℝ} (hR : 0 ≤ R)
    (htx : (t, x) ∈ upperInteriorDomain R T) (hβ : β ∈ Ioo R (t - x))
    (hα : α ∈ Ioo β (t + x)) :
    ((α + β) / 2, (α - β) / 2) ∈ upperInteriorDomain R T := by
  have htx' := mem_upperInteriorDomain_iff.mp htx
  refine mem_upperInteriorDomain_iff.mpr ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;>
    linarith [hR, hβ.1, hβ.2, hα.1, hα.2, htx'.1.2]

private lemma mem_boundedInteriorDomain_null {R T t x β α : ℝ} (hR : 0 ≤ R)
    (htx : (t, x) ∈ boundedInteriorDomain R T) (hβ : β ∈ Ioo R (t - x))
    (hα : α ∈ Ioo β (β + 2 * x)) :
    ((α + β) / 2, (α - β) / 2) ∈ boundedInteriorDomain R T := by
  have htx' := mem_boundedInteriorDomain_iff.mp htx
  refine mem_boundedInteriorDomain_iff.mpr
    ⟨mem_upperInteriorDomain_null hR htx'.1 hβ ⟨hα.1, by linarith [hα.2, hβ.2]⟩, ?_⟩
  dsimp only; linarith [hα.2, htx'.2]

private lemma classicalSol_ge_outer_of_inner {p a ε R T : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_zero : ∀ x : ℝ, g x = 0) {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) {a_e K : ℝ} (ha_e : 0 ≤ a_e)
    (hinner : ∀ β ∈ Ioo R (t - x),
      K * (β - R) ^ (p * a_e) ≤
        ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) :
    nullLowerConst a * (K * ((t - x - R) ^ (p * a_e + 1) / (p * a_e + 1))) ≤ u t x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have hstrip := classicalSol_ge_null_zero_g hR hf_cont hf_supp hg_zero hu htx
  have h0R_nn : 0 ≤ ∫ β in (0 : ℝ)..R, ∫ α in β..(t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) :=
    intervalIntegral.integral_nonneg (by linarith) fun β hβ ↦
      intervalIntegral.integral_nonneg (by linarith [hβ.2, htx'.2.1, htx'.2.2]) fun α hα ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_pos_of_pos (by linarith [hα.1] : 0 < 1 + (α - β) / 2) _).le
  have hpa : 0 ≤ p * a_e := mul_nonneg hp0.le ha_e
  have hR_le : R ≤ t - x := htx'.2.2.le
  have hc : Continuous (fun β : ℝ ↦ K * (β - R) ^ (p * a_e)) :=
    continuous_const.mul
      ((Real.continuous_rpow_const hpa).comp (continuous_id.sub continuous_const))
  have houter := intervalIntegral.integral_mono_on_of_le_Ioo hR_le (hc.intervalIntegrable R (t - x))
    (hu.intervalIntegrable_nullIntegrand_outer htx ⟨by linarith, hR_le⟩ ⟨by linarith, le_rfl⟩)
    hinner
  rw [intervalIntegral.integral_const_mul, integral_sub_rpow_eq hpa R (t - x)] at houter
  have hca_pos : 0 < nullLowerConst a := nullLowerConst_pos a
  linarith [mul_le_mul_of_nonneg_left houter hca_pos.le, mul_nonneg hca_pos.le h0R_nn]

private lemma pow_lower_of_le {p m A B uval a_e b_e : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hA : 0 < A) (hB : 0 < B) (hle : m * A ^ a_e * B ^ b_e ≤ uval) :
    m ^ p * A ^ (p * a_e) * B ^ (p * b_e) ≤ |uval| ^ p := by
  have hr := Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg hm (Real.rpow_pos_of_pos hA _).le) (Real.rpow_pos_of_pos hB _).le)
    (hle.trans (le_abs_self _)) hp
  rwa [Real.mul_rpow (mul_nonneg hm (Real.rpow_pos_of_pos hA _).le) (Real.rpow_pos_of_pos hB _).le,
    Real.mul_rpow hm (Real.rpow_pos_of_pos hA _).le, ← Real.rpow_mul hA.le,
    ← Real.rpow_mul hB.le, mul_comm a_e p, mul_comm b_e p] at hr

private lemma le_mul_rpow_neg_of_le {L K μ ε : ℝ} (hL : 0 < L) (hK : 0 < K) (hμ : 0 < μ)
    (hε : 0 < ε) (hε_le : ε ≤ (K / L) ^ (1 / μ)) : L ≤ K * ε ^ (-μ) := by
  have hpow : ε ^ μ ≤ K / L := by
    refine (Real.rpow_le_rpow hε.le hε_le hμ.le).trans_eq ?_
    rw [← Real.rpow_mul (div_pos hK hL).le, one_div_mul_cancel hμ.ne', Real.rpow_one]
  rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε μ)]
  calc L * ε ^ μ ≤ L * (K / L) := mul_le_mul_of_nonneg_left hpow hL.le
    _ = K := mul_div_cancel₀ K hL.ne'

private lemma rpow_scale_window {C_crit R μ ε T : ℝ} (hC : 0 < C_crit) (hR : 0 < R)
    (hμ : 0 < μ) (hε : 0 < ε) (hε_le : ε ≤ ((3 / 2 * C_crit) / (4 * R)) ^ (1 / μ))
    (hT : (2 * C_crit) * ε ^ (-μ) ≤ T) :
    4 * R ≤ (3 / 2) * C_crit * ε ^ (-μ) ∧ (3 / 2) * C_crit * ε ^ (-μ) < T ∧
      C_crit * ε ^ (-μ) < (3 / 2) * C_crit * ε ^ (-μ) := by
  have h1 : 4 * R ≤ (3 / 2) * C_crit * ε ^ (-μ) := by
    simpa [mul_assoc] using le_mul_rpow_neg_of_le (by positivity)
      (by positivity : 0 < (3 / 2 : ℝ) * C_crit) hμ hε hε_le
  have h2 : (3 / 2) * C_crit * ε ^ (-μ) < T :=
    (mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hε (-μ))).trans_le hT
  have h3 : C_crit * ε ^ (-μ) < (3 / 2) * C_crit * ε ^ (-μ) := by
    nlinarith [mul_pos hC (Real.rpow_pos_of_pos hε (-μ))]
  exact ⟨h1, h2, h3⟩

private lemma hlarge_of_ab_lower {p C₁ C_f ε A B D : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁)
    (hC_f : 0 < C_f) (hε : 0 < ε)
    (hD_lt :
      Real.exp (2 * (p + (1 / 2 : ℝ) * (p - 1)) / (p - 1) * Real.log p) /
          ((p - 1) ^ 2 * C₁ * C_f ^ (p - 1)) * ε ^ (-p * (p - 1)) < D)
    (hDAB : D ≤ A * B ^ p) :
    Real.exp (2 * (p + (1 / 2 : ℝ) * (p - 1)) / (p - 1) * Real.log p) <
      ((p - 1) ^ 2 * C₁) * (C_f * ε ^ p) ^ (p - 1) * A * B ^ (1 + (1 : ℝ) * (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let E_p : ℝ := Real.exp (2 * (p + (1 / 2 : ℝ) * (p - 1)) / (p - 1) * Real.log p)
  let K : ℝ := (p - 1) ^ 2 * C₁ * C_f ^ (p - 1)
  have hK : 0 < K := mul_pos (mul_pos (sq_pos_of_pos hp1) hC₁) (Real.rpow_pos_of_pos hC_f _)
  have heps_pos : 0 < ε ^ (p * (p - 1)) := Real.rpow_pos_of_pos hε _
  have heps_inv : ε ^ (-p * (p - 1)) * ε ^ (p * (p - 1)) = 1 := by
    rw [← Real.rpow_add hε, show -p * (p - 1) + p * (p - 1) = 0 by ring, Real.rpow_zero]
  have hE_eq : E_p = (E_p / K * ε ^ (-p * (p - 1))) * (K * ε ^ (p * (p - 1))) := by
    calc E_p = (E_p / K) * K * (ε ^ (-p * (p - 1)) * ε ^ (p * (p - 1))) := by
          rw [div_mul_cancel₀ _ hK.ne', heps_inv, mul_one]
      _ = (E_p / K * ε ^ (-p * (p - 1))) * (K * ε ^ (p * (p - 1))) := by ring
  refine (hE_eq ▸ mul_lt_mul_of_pos_right hD_lt (mul_pos hK heps_pos)).trans_le
    ((mul_le_mul_of_nonneg_right hDAB (mul_pos hK heps_pos).le).trans_eq ?_)
  have hpow_eps : (C_f * ε ^ p) ^ (p - 1) = C_f ^ (p - 1) * ε ^ (p * (p - 1)) := by
    rw [Real.mul_rpow hC_f.le (Real.rpow_pos_of_pos hε p).le, ← Real.rpow_mul hε.le]
  rw [hpow_eps, show (1 : ℝ) + (1 : ℝ) * (p - 1) = p by ring]; dsimp [K]; ring

/-! ### Section 3: Case 1 (`a > 0`) -/

private lemma base_pos_of_integral_pos {p a R ε T : ℝ} (hp : 1 < p) (ha : 0 < a) (hR : 1 ≤ R)
    (hε : 0 < ε) {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hg_zero : ∀ x : ℝ, g x = 0) {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) :
    ∀ q ∈ boundedInteriorDomain R T,
      ((nullLowerConst a * (2⁻¹ : ℝ) ^ p * (2 / (1 + R) ^ (1 + a)) *
          ∫ β in (0 : ℝ)..R, f (-β) ^ p) * ε ^ p) *
        (q.1 - q.2 - R) ^ (0 : ℝ) * q.2 ^ (1 : ℝ) ≤ u q.1 q.2 := by
  rintro ⟨t, x⟩ htx
  have htx_b := mem_boundedInteriorDomain_iff.mp htx
  have htx_u := mem_upperInteriorDomain_iff.mp htx_b.1
  have hL : ∀ β ∈ Icc 0 R,
      2 * x / (1 + R) ^ (1 + a) ≤ ∫ α in β..(t + x), ((1 + (α - β) / 2) ^ (1 + a))⁻¹ := by
    intro β hβ
    have hβ2x : β + 2 * x ≤ t + x := by linarith [htx_u.2.2, hβ.2]
    have hc_den1 := continuousOn_inv_one_add_half_rpow a β β (β + 2 * x) le_rfl
    have hmono_val := intervalIntegral.integral_mono_on (μ := volume) (by linarith [htx_u.2.1])
      intervalIntegrable_const (hc_den1.intervalIntegrable_of_Icc (by linarith [htx_u.2.1]))
      fun α hα ↦ inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hα.1] : 0 < 1 + (α - β) / 2) _)
        (Real.rpow_le_rpow (by linarith [hα.1] : 0 ≤ 1 + (α - β) / 2)
          (by linarith [hα.2, htx_b.2] : 1 + (α - β) / 2 ≤ 1 + R) (by linarith))
    rw [show ∫ α in β..(β + 2 * x), ((1 + R) ^ (1 + a))⁻¹ = 2 * x / (1 + R) ^ (1 + a) by
      simp [div_eq_mul_inv, mul_comm]] at hmono_val
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc_den1.intervalIntegrable_of_Icc (by linarith [htx_u.2.1]))
      ((continuousOn_inv_one_add_half_rpow a β (β + 2 * x) (t + x)
        (by linarith [htx_u.2.1])).intervalIntegrable_of_Icc hβ2x)
    have hrem_nn : 0 ≤ ∫ α in (β + 2 * x)..(t + x), ((1 + (α - β) / 2) ^ (1 + a))⁻¹ :=
      intervalIntegral.integral_nonneg hβ2x fun α hα ↦ inv_nonneg.mpr
        (Real.rpow_pos_of_pos (by linarith [hα.1, htx_u.2.1] : 0 < 1 + (α - β) / 2) _).le
    linarith
  refine (classicalSol_ge_base_of_lower hp hε hR hf_cont hf_supp hf_nonneg hg_zero
    hu htx_b.1 hL).trans_eq' ?_
  rw [Real.rpow_zero, Real.rpow_one]; ring

private lemma step_pos_of_bound {p a R ε T : ℝ} (hp : 1 < p) (ha : 0 < a) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_zero : ∀ x : ℝ, g x = 0) {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {a_e b_e m : ℝ} (ha_e : 0 ≤ a_e)
    (hb_e : 0 ≤ b_e) (hm : 0 < m)
    (hP : ∀ q ∈ boundedInteriorDomain R T, m * (q.1 - q.2 - R) ^ a_e * q.2 ^ b_e ≤ u q.1 q.2) :
    ∀ q ∈ boundedInteriorDomain R T,
      ((2 * nullLowerConst a / (1 + R) ^ (1 + a)) * m ^ p / ((p * a_e + 1) * (p * b_e + 1))) *
        (q.1 - q.2 - R) ^ (p * a_e + 1) * q.2 ^ (p * b_e + 1) ≤ u q.1 q.2 := by
  rintro ⟨t, x⟩ htx
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htx_b := mem_boundedInteriorDomain_iff.mp htx
  have htx_u := mem_upperInteriorDomain_iff.mp htx_b.1
  have hpb : 0 ≤ p * b_e := mul_nonneg hp0.le hb_e
  have h1R_ne : (1 + R) ^ (1 + a) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hinner : ∀ β ∈ Ioo R (t - x),
      ((1 + R) ^ (1 + a))⁻¹ * (2 * m ^ p / (p * b_e + 1)) * x ^ (p * b_e + 1) *
          (β - R) ^ (p * a_e) ≤
        ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
    intro β hβ
    have hβ_sub : β ∈ Icc 0 (t - x) := ⟨by linarith [hβ.1], hβ.2.le⟩
    have hβ2x : β + 2 * x ≤ t + x := by linarith [hβ.2]
    have hc_lhs : Continuous (fun α : ℝ ↦
        (m ^ p * (β - R) ^ (p * a_e) / (1 + R) ^ (1 + a)) * ((α - β) / 2) ^ (p * b_e)) :=
      continuous_const.mul ((Real.continuous_rpow_const hpb).comp
        ((continuous_id.sub continuous_const).div_const 2))
    have hmono_inner := intervalIntegral.integral_mono_on_of_le_Ioo
      (by linarith [htx_u.2.1] : β ≤ β + 2 * x) (hc_lhs.intervalIntegrable β (β + 2 * x))
      (hu.intervalIntegrable_nullIntegrand_inner htx_b.1 hβ_sub
        ⟨le_rfl, by linarith [htx_u.2.1]⟩ ⟨by linarith [htx_u.2.1], hβ2x⟩) fun α hα ↦ ?_
    · rw [intervalIntegral.integral_const_mul,
        integral_sub_half_rpow_eq hpb β (β + 2 * x),
        show (β + 2 * x - β) / 2 = x by ring] at hmono_inner
      rw [show ((1 + R) ^ (1 + a))⁻¹ * (2 * m ^ p / (p * b_e + 1)) * x ^ (p * b_e + 1) *
            (β - R) ^ (p * a_e) =
          (m ^ p * (β - R) ^ (p * a_e) / (1 + R) ^ (1 + a)) *
            ((2 / (p * b_e + 1)) * x ^ (p * b_e + 1)) by ring]
      exact hmono_inner.trans
        (hu.nullIntegral_inner_mono_right htx_b.1 hβ_sub ⟨by linarith [htx_u.2.1], hβ2x⟩)
    · have hPq := hP _ (mem_boundedInteriorDomain_null (by linarith) htx hβ hα)
      rw [show ((α + β) / 2) - ((α - β) / 2) - R = β - R by ring] at hPq
      have hpow := pow_lower_of_le hp0.le hm.le (by linarith [hβ.1]) (by linarith [hα.1]) hPq
      rw [show (m ^ p * (β - R) ^ (p * a_e) / (1 + R) ^ (1 + a)) * ((α - β) / 2) ^ (p * b_e) =
          (m ^ p * (β - R) ^ (p * a_e) * ((α - β) / 2) ^ (p * b_e)) / (1 + R) ^ (1 + a) by ring]
      exact div_le_div₀ (Real.rpow_nonneg (abs_nonneg _) p) hpow
        (Real.rpow_pos_of_pos (by linarith [hα.1]) _)
        (Real.rpow_le_rpow (by linarith [hα.1]) (by linarith [hα.2, htx_b.2]) (by linarith))
  refine (classicalSol_ge_outer_of_inner hp hR hf_cont hf_supp hg_zero hu htx_b.1 ha_e
    hinner).trans_eq' ?_
  field_simp [h1R_ne, (by linarith [mul_nonneg hp0.le ha_e] : p * a_e + 1 ≠ 0),
    (by linarith : p * b_e + 1 ≠ 0)]

private lemma upperBound_zero_pos_of_integral_pos {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 < a)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hg_zero : ∀ x : ℝ, g x = 0) (hI_pos : 0 < ∫ β in (0 : ℝ)..R, f (-β) ^ p) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T, C * ε ^ (-p * (p - 1)) ≤ T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hca_pos : 0 < nullLowerConst a := nullLowerConst_pos a
  have h1R_pos : 0 < (1 + R) ^ (1 + a) := Real.rpow_pos_of_pos (by linarith) _
  let C₁ : ℝ := 2 * nullLowerConst a / (1 + R) ^ (1 + a)
  have hC₁ : 0 < C₁ := div_pos (mul_pos zero_lt_two hca_pos) h1R_pos
  let C_f : ℝ := nullLowerConst a * (2⁻¹ : ℝ) ^ p * (2 / (1 + R) ^ (1 + a)) *
    ∫ β in (0 : ℝ)..R, f (-β) ^ p
  have hC_f : 0 < C_f := by positivity
  let E_p : ℝ := Real.exp (2 * (p + (1 / 2 : ℝ) * (p - 1)) / (p - 1) * Real.log p)
  let K₁ : ℝ := (p - 1) ^ 2 * C₁ * C_f ^ (p - 1)
  have hK₁ : 0 < K₁ := mul_pos (mul_pos (sq_pos_of_pos hp1) hC₁) (Real.rpow_pos_of_pos hC_f _)
  let C_crit : ℝ := 2 * E_p / (K₁ * R ^ p)
  have hC_crit : 0 < C_crit := div_pos (mul_pos zero_lt_two (Real.exp_pos _))
    (mul_pos hK₁ (Real.rpow_pos_of_pos (by linarith) _))
  let μ : ℝ := p * (p - 1)
  let ε₄ : ℝ := ((3 / 2 * C_crit) / (4 * R)) ^ (1 / μ)
  refine ⟨ε₄, Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _, 2 * C_crit,
    mul_pos zero_lt_two hC_crit, fun ε hε hε_le T hT ⟨u, hu⟩ ↦ ?_⟩
  let t₀ : ℝ := (3 / 2) * C_crit * ε ^ (-μ)
  have hT' : (2 * C_crit) * ε ^ (-μ) ≤ T := by
    dsimp [μ]; rwa [show -(p * (p - 1)) = -p * (p - 1) by ring]
  obtain ⟨ht₀_4R, ht₀_lt_T, ht_strict⟩ :=
    rpow_scale_window (μ := μ) hC_crit (by linarith : 0 < R) (mul_pos hp0 hp1) hε hε_le hT'
  change 4 * R ≤ t₀ at ht₀_4R
  change t₀ < T at ht₀_lt_T
  have htx₀ : (t₀, R) ∈ boundedInteriorDomain R T := mem_boundedInteriorDomain_iff.mpr
    ⟨mem_upperInteriorDomain_iff.mpr ⟨⟨by linarith, ht₀_lt_T⟩, by linarith, by linarith⟩, le_rfl⟩
  have hB_pos : 0 < R := by linarith
  have hD_lt : E_p / K₁ * ε ^ (-p * (p - 1)) < (t₀ / 2) * R ^ p := by
    calc E_p / K₁ * ε ^ (-p * (p - 1))
        = (C_crit * ε ^ (-μ)) * (2⁻¹ * R ^ p) := by
          dsimp [C_crit, μ]; rw [neg_mul]
          field_simp [hK₁.ne', (Real.rpow_pos_of_pos hB_pos p).ne']
      _ < ((3 / 2) * C_crit * ε ^ (-μ)) * (2⁻¹ * R ^ p) :=
          mul_lt_mul_of_pos_right ht_strict
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hB_pos p))
      _ = (t₀ / 2) * R ^ p := by dsimp [t₀]; ring
  exact Real.false_of_superlinear_geomAffineSeq_bound
    (P := fun a_e b_e m ↦ ∀ q ∈ boundedInteriorDomain R T,
      m * (q.1 - q.2 - R) ^ a_e * q.2 ^ b_e ≤ u q.1 q.2)
    (u := u t₀ R) hp (Or.inr rfl) hC₁ (mul_pos hC_f (Real.rpow_pos_of_pos hε p))
    (by linarith : 0 < t₀ - R - R) hB_pos
    (base_pos_of_integral_pos hp ha hR hε hf_cont hf_supp hf_nonneg hg_zero hu)
    (fun _ _ _ ha_e hb_e hm hP ↦
      step_pos_of_bound hp ha hR hf_cont hf_supp hg_zero hu ha_e hb_e hm hP)
    (fun _ _ _ h ↦ h (t₀, R) htx₀)
    (hlarge_of_ab_lower hp hC₁ hC_f hε hD_lt
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hB_pos p).le))

/-- Finite-time blow-up for zero total initial velocity in the super-critical spatial decay
regime `0 < a`: there exist `ε₄ > 0` and `C > 0` such that no classical `C²` solution exists on
`[0, T) × ℝ` whenever `0 < ε ≤ ε₄` and `C * ε ^ (-p * (p - 1)) ≤ T`. -/
theorem not_exists_classicalSol_upperBound_zero_pos {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 < a)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_ne : ∃ x : ℝ, f x ≠ 0) (hg_zero : ∀ x : ℝ, g x = 0) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T,
      C * ε ^ (-p * (p - 1)) ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u :=
  wlog_refl_integral_pos hp hR hf_cont hf_supp hf_nonneg hf_ne hg_zero
    (fun C ε ↦ C * ε ^ (-p * (p - 1))) (upperBound_zero_pos_of_integral_pos hp ha hR)

/-! ### Section 4: Case 2 (`a = 0`) -/

private lemma base_zero_of_integral_pos {p R ε T : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hε : 0 < ε)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hg_zero : ∀ x : ℝ, g x = 0) {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p 0 ε f g T u) :
    ∀ q ∈ upperInteriorDomain R T,
      ((nullLowerConst 0 * (2⁻¹ : ℝ) ^ p * 2 * ∫ β in (0 : ℝ)..R, f (-β) ^ p) * ε ^ p) *
        (q.1 - q.2 - R) ^ (0 : ℝ) * (Real.log (1 + q.2)) ^ (1 : ℝ) ≤ u q.1 q.2 := by
  rintro ⟨t, x⟩ htx
  have htx_u := mem_upperInteriorDomain_iff.mp htx
  have hL : ∀ β ∈ Icc 0 R,
      2 * Real.log (1 + x) ≤ ∫ α in β..(t + x), ((1 + (α - β) / 2) ^ (1 + (0 : ℝ)))⁻¹ := by
    intro β hβ
    have hβ_tx : β ≤ t + x := by linarith [hβ.2, htx_u.2.1, htx_u.2.2]
    rw [show (∫ α in β..(t + x), ((1 + (α - β) / 2) ^ (1 + (0 : ℝ)))⁻¹) =
        ∫ α in β..(t + x), (Real.log (1 + (α - β) / 2)) ^ (0 : ℝ) / (1 + (α - β) / 2) from
      intervalIntegral.integral_congr fun α _ ↦ by
        rw [add_zero, Real.rpow_one, Real.rpow_zero, one_div],
      integral_log_rpow_div_eq le_rfl hβ_tx, zero_add, div_one, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [htx_u.2.1]) (by linarith [hβ.2, htx_u.2.2])) zero_le_two
  refine (classicalSol_ge_base_of_lower hp hε hR hf_cont hf_supp hf_nonneg hg_zero
    hu htx hL).trans_eq' ?_
  rw [Real.rpow_zero, Real.rpow_one]; ring

private lemma step_zero_of_bound {p R ε T : ℝ} (hp : 1 < p) (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_zero : ∀ x : ℝ, g x = 0)
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p 0 ε f g T u) {a_e b_e m : ℝ}
    (ha_e : 0 ≤ a_e) (hb_e : 0 ≤ b_e) (hm : 0 < m)
    (hP : ∀ q ∈ upperInteriorDomain R T,
      m * (q.1 - q.2 - R) ^ a_e * (Real.log (1 + q.2)) ^ b_e ≤ u q.1 q.2) :
    ∀ q ∈ upperInteriorDomain R T,
      ((2 * nullLowerConst 0) * m ^ p / ((p * a_e + 1) * (p * b_e + 1))) *
        (q.1 - q.2 - R) ^ (p * a_e + 1) * (Real.log (1 + q.2)) ^ (p * b_e + 1) ≤ u q.1 q.2 := by
  rintro ⟨t, x⟩ htx
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htx_u := mem_upperInteriorDomain_iff.mp htx
  have hpb : 0 ≤ p * b_e := mul_nonneg hp0.le hb_e
  have hinner : ∀ β ∈ Ioo R (t - x),
      (2 * m ^ p / (p * b_e + 1)) * (Real.log (1 + x)) ^ (p * b_e + 1) * (β - R) ^ (p * a_e) ≤
        ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + (0 : ℝ)) := by
    intro β hβ
    have hβ_tx : β ≤ t + x := by linarith [hβ.2, htx_u.2.1]
    have hc_base : ContinuousOn (fun α : ℝ ↦ 1 + (α - β) / 2) (Icc β (t + x)) :=
      (continuous_const.add ((continuous_id.sub continuous_const).div_const 2)).continuousOn
    have hc_log : ContinuousOn (fun α : ℝ ↦ Real.log (1 + (α - β) / 2)) (Icc β (t + x)) :=
      Real.continuousOn_log.comp hc_base fun α hα ↦ (by linarith [hα.1] : 0 < 1 + (α - β) / 2).ne'
    have hc_lhs : ContinuousOn
        (fun α : ℝ ↦ m ^ p * (β - R) ^ (p * a_e) *
          ((Real.log (1 + (α - β) / 2)) ^ (p * b_e) / (1 + (α - β) / 2))) (Icc β (t + x)) :=
      continuousOn_const.mul (((Real.continuous_rpow_const hpb).comp_continuousOn hc_log).div
        hc_base fun α hα ↦ (by linarith [hα.1] : 0 < 1 + (α - β) / 2).ne')
    have hmono_inner := intervalIntegral.integral_mono_on_of_le_Ioo hβ_tx
      (hc_lhs.intervalIntegrable_of_Icc hβ_tx)
      (hu.intervalIntegrable_nullIntegrand_inner htx ⟨by linarith [hβ.1], hβ.2.le⟩
        ⟨le_rfl, hβ_tx⟩ ⟨hβ_tx, le_rfl⟩) fun α hα ↦ ?_
    · rw [intervalIntegral.integral_const_mul, integral_log_rpow_div_eq hpb hβ_tx] at hmono_inner
      have hrpow_le : (Real.log (1 + x)) ^ (p * b_e + 1) ≤
          (Real.log (1 + (t + x - β) / 2)) ^ (p * b_e + 1) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith [htx_u.2.1]))
          (Real.log_le_log (by linarith [htx_u.2.1]) (by linarith [hβ.2])) (by linarith)
      rw [show (2 * m ^ p / (p * b_e + 1)) * (Real.log (1 + x)) ^ (p * b_e + 1) *
            (β - R) ^ (p * a_e) =
          (m ^ p * (β - R) ^ (p * a_e) * (2 / (p * b_e + 1))) *
            (Real.log (1 + x)) ^ (p * b_e + 1) by ring]
      exact (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (mul_nonneg
        (Real.rpow_pos_of_pos hm p).le (Real.rpow_pos_of_pos (by linarith [hβ.1]) _).le)
        (by positivity))).trans (by rw [mul_assoc]; exact hmono_inner)
    · have hPq := hP _ (mem_upperInteriorDomain_null (by linarith) htx hβ hα)
      rw [show ((α + β) / 2) - ((α - β) / 2) - R = β - R by ring] at hPq
      have hpow := pow_lower_of_le hp0.le hm.le (by linarith [hβ.1])
        (Real.log_pos (by linarith [hα.1])) hPq
      rw [add_zero, Real.rpow_one,
        show m ^ p * (β - R) ^ (p * a_e) *
            ((Real.log (1 + (α - β) / 2)) ^ (p * b_e) / (1 + (α - β) / 2)) =
          (m ^ p * (β - R) ^ (p * a_e) * (Real.log (1 + (α - β) / 2)) ^ (p * b_e)) /
            (1 + (α - β) / 2) by ring]
      exact div_le_div_of_nonneg_right hpow (by linarith [hα.1])
  refine (classicalSol_ge_outer_of_inner hp hR hf_cont hf_supp hg_zero hu htx ha_e
    hinner).trans_eq' ?_
  field_simp [(by linarith [mul_nonneg hp0.le ha_e] : p * a_e + 1 ≠ 0),
    (by linarith : p * b_e + 1 ≠ 0)]

private lemma upperBound_zero_zero_of_integral_pos {p : ℝ} (hp : 1 < p) {R : ℝ} (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hg_zero : ∀ x : ℝ, g x = 0)
    (hI_pos : 0 < ∫ β in (0 : ℝ)..R, f (-β) ^ p) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T,
      Real.invMulLogPow p (C * ε ^ (-p * (p - 1))) ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p 0 ε f g T u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hca_pos : 0 < nullLowerConst 0 := nullLowerConst_pos 0
  let C₁ : ℝ := 2 * nullLowerConst 0
  have hC₁ : 0 < C₁ := mul_pos zero_lt_two hca_pos
  let C_f' : ℝ := nullLowerConst 0 * (2⁻¹ : ℝ) ^ p * 2 * ∫ β in (0 : ℝ)..R, f (-β) ^ p
  have hC_f' : 0 < C_f' := by positivity
  let E_p : ℝ := Real.exp (2 * (p + (1 / 2 : ℝ) * (p - 1)) / (p - 1) * Real.log p)
  let K₂ : ℝ := (p - 1) ^ 2 * C₁ * C_f' ^ (p - 1)
  have hK₂ : 0 < K₂ := mul_pos (mul_pos (sq_pos_of_pos hp1) hC₁) (Real.rpow_pos_of_pos hC_f' _)
  let C_crit : ℝ := 4 * 2 ^ p * E_p / K₂
  have hC_crit : 0 < C_crit :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos p)) (Real.exp_pos _)) hK₂
  have h4R_pos : 0 < Real.mulLogPow p (4 * R) := Real.mulLogPow_pos (by linarith)
  let ε₄ : ℝ := ((3 / 2 * C_crit) / Real.mulLogPow p (4 * R)) ^ (1 / (p * (p - 1)))
  refine ⟨ε₄, Real.rpow_pos_of_pos (div_pos (by positivity) h4R_pos) _, 2 * C_crit,
    mul_pos zero_lt_two hC_crit, fun ε hε hε_le T hT ⟨u, hu⟩ ↦ ?_⟩
  let t₀ : ℝ := Real.invMulLogPow p ((3 / 2) * C_crit * ε ^ (-p * (p - 1)))
  have ht₀_4R : 4 * R ≤ t₀ := by
    refine (Real.le_invMulLogPow_iff hp0.le (by linarith) (by positivity)).mpr ?_
    have h := le_mul_rpow_neg_of_le h4R_pos (by positivity : 0 < (3 / 2 : ℝ) * C_crit)
      (mul_pos hp0 hp1) hε hε_le
    simpa [mul_assoc, neg_mul] using h
  have ht₀_lt_T : t₀ < T :=
    (Real.strictMonoOn_invMulLogPow hp0.le (mem_Ici.mpr (by positivity))
      (mem_Ici.mpr (by positivity)) (mul_lt_mul_of_pos_right
        (by linarith : (3 / 2 : ℝ) * C_crit < 2 * C_crit) (Real.rpow_pos_of_pos hε _))).trans_le hT
  let x₀ : ℝ := t₀ / 2
  have htx₀ : (t₀, x₀) ∈ upperInteriorDomain R T := mem_upperInteriorDomain_iff.mpr
    ⟨⟨by linarith, ht₀_lt_T⟩, by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hD_lt : E_p / K₂ * ε ^ (-p * (p - 1)) < Real.mulLogPow p t₀ / (4 * 2 ^ p) := by
    have hm_eq := Real.mulLogPow_invMulLogPow hp0.le
      (by positivity : 0 ≤ (3 / 2) * C_crit * ε ^ (-p * (p - 1)))
    have h4p : 0 < (4 : ℝ) * 2 ^ p := mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos p)
    calc E_p / K₂ * ε ^ (-p * (p - 1))
        = (C_crit * ε ^ (-p * (p - 1))) / (4 * 2 ^ p) := by
          dsimp [C_crit]; field_simp [hK₂.ne', (Real.rpow_pos_of_pos two_pos p).ne']
      _ < ((3 / 2) * C_crit * ε ^ (-p * (p - 1))) / (4 * 2 ^ p) :=
          div_lt_div_of_pos_right
            (by nlinarith [mul_pos hC_crit (Real.rpow_pos_of_pos hε (-p * (p - 1)))]) h4p
      _ = Real.mulLogPow p t₀ / (4 * 2 ^ p) := by dsimp [t₀]; rw [hm_eq]
  have hDAB : Real.mulLogPow p t₀ / (4 * 2 ^ p) ≤ (t₀ - x₀ - R) * (Real.log (1 + x₀)) ^ p := by
    have hlog_le : Real.log (2 + t₀) / 2 ≤ Real.log (1 + x₀) := by
      have h1 := Real.log_le_log (by linarith : 0 < 2 + t₀)
        (by dsimp [x₀]; nlinarith [ht₀_4R, hR] : 2 + t₀ ≤ (1 + x₀) ^ 2)
      rw [Real.log_pow, Nat.cast_two] at h1; linarith
    have hlog_pow : (Real.log (2 + t₀)) ^ p / 2 ^ p ≤ (Real.log (1 + x₀)) ^ p := by
      have hdiv := Real.rpow_le_rpow (div_nonneg (Real.log_nonneg (by linarith)) zero_le_two)
        hlog_le hp0.le
      rwa [Real.div_rpow (Real.log_nonneg (by linarith)) zero_le_two] at hdiv
    refine (mul_le_mul (by dsimp [x₀]; linarith : t₀ / 4 ≤ t₀ - x₀ - R) hlog_pow
      (div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) p)
        (Real.rpow_pos_of_pos two_pos p).le) (by dsimp [x₀]; linarith)).trans_eq' ?_
    rw [Real.mulLogPow_def]; ring
  exact Real.false_of_superlinear_geomAffineSeq_bound
    (P := fun a_e b_e m ↦ ∀ q ∈ upperInteriorDomain R T,
      m * (q.1 - q.2 - R) ^ a_e * (Real.log (1 + q.2)) ^ b_e ≤ u q.1 q.2)
    (u := u t₀ x₀) hp (Or.inr rfl) hC₁ (mul_pos hC_f' (Real.rpow_pos_of_pos hε p))
    (by dsimp [x₀]; linarith : 0 < t₀ - x₀ - R) (Real.log_pos (by dsimp [x₀]; linarith))
    (base_zero_of_integral_pos hp hR hε hf_cont hf_supp hf_nonneg hg_zero hu)
    (fun _ _ _ ha_e hb_e hm hP ↦
      step_zero_of_bound hp hR hf_cont hf_supp hg_zero hu ha_e hb_e hm hP)
    (fun _ _ _ h ↦ h (t₀, x₀) htx₀) (hlarge_of_ab_lower hp hC₁ hC_f' hε hD_lt hDAB)

/-- Finite-time blow-up for zero total initial velocity in the critical spatial decay regime
`a = 0`: there exist `ε₄ > 0` and `C > 0` such that no classical `C²` solution exists on
`[0, T) × ℝ` whenever `0 < ε ≤ ε₄` and `Real.invMulLogPow p (C * ε ^ (-p * (p - 1))) ≤ T`. -/
theorem not_exists_classicalSol_upperBound_zero_zero {p : ℝ} (hp : 1 < p) {R : ℝ} (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_ne : ∃ x : ℝ, f x ≠ 0) (hg_zero : ∀ x : ℝ, g x = 0) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T,
      Real.invMulLogPow p (C * ε ^ (-p * (p - 1))) ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p 0 ε f g T u :=
  wlog_refl_integral_pos hp hR hf_cont hf_supp hf_nonneg hf_ne hg_zero
    (fun C ε ↦ Real.invMulLogPow p (C * ε ^ (-p * (p - 1))))
    (upperBound_zero_zero_of_integral_pos hp hR)

/-! ### Section 5: Case 3 (`a < 0`, covering all negative `a` including `a < -1`) -/

private lemma rpow_neg_one_add_ge_sub_rpow_div {a z M : ℝ} (ha : a < 0) (hz : 0 ≤ z)
    (hM : 1 + z ≤ M) : z ^ (-a) / M ≤ ((1 + z) ^ (1 + a))⁻¹ := by
  have h1z : 0 < 1 + z := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le h1z hM
  have h1 : z ^ (-a) ≤ (1 + z) ^ (-a) := Real.rpow_le_rpow hz (by linarith) (by linarith)
  have h2 : (1 + z) ^ (-a) * M⁻¹ ≤ (1 + z) ^ (-a) * (1 + z)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ h1z hM) (Real.rpow_pos_of_pos h1z _).le
  have h3 : (1 + z) ^ (-a) * (1 + z)⁻¹ = ((1 + z) ^ (1 + a))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1z, ← Real.rpow_neg h1z.le]; congr 1; ring
  calc z ^ (-a) / M = z ^ (-a) * M⁻¹ := div_eq_mul_inv _ _
    _ ≤ (1 + z) ^ (-a) * M⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hM_pos).le
    _ ≤ (1 + z) ^ (-a) * (1 + z)⁻¹ := h2
    _ = ((1 + z) ^ (1 + a))⁻¹ := h3

private lemma base_neg_of_integral_pos {p a R ε T : ℝ} (hp : 1 < p) (ha : a < 0) (hR : 1 ≤ R)
    (hε : 0 < ε) {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hg_zero : ∀ x : ℝ, g x = 0) {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) :
    ∀ q ∈ upperInteriorDomain R T,
      ((nullLowerConst a * (2⁻¹ : ℝ) ^ p * (2 / (1 - a)) * ∫ β in (0 : ℝ)..R, f (-β) ^ p) *
          ε ^ p) *
        (q.1 - q.2 - R) ^ (0 : ℝ) * (q.2 ^ (1 - a) / (1 + q.1 + q.2)) ^ (1 : ℝ) ≤ u q.1 q.2 := by
  rintro ⟨t, x⟩ htx
  have htx_u := mem_upperInteriorDomain_iff.mp htx
  have hL : ∀ β ∈ Icc 0 R,
      (2 / (1 - a)) * (x ^ (1 - a) / (1 + t + x)) ≤
        ∫ α in β..(t + x), ((1 + (α - β) / 2) ^ (1 + a))⁻¹ := by
    intro β hβ
    have hβ_tx : β ≤ t + x := by linarith [hβ.2, htx_u.2.1, htx_u.2.2]
    have hc_lhs : Continuous (fun α : ℝ ↦ ((α - β) / 2) ^ (-a) / (1 + t + x)) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ -a)).comp
        ((continuous_id.sub continuous_const).div_const 2)).div_const _
    have hmono_inner := intervalIntegral.integral_mono_on (μ := volume) hβ_tx
      (hc_lhs.intervalIntegrable β (t + x))
      ((continuousOn_inv_one_add_half_rpow a β β (t + x) le_rfl).intervalIntegrable_of_Icc hβ_tx)
      fun α hα ↦ rpow_neg_one_add_ge_sub_rpow_div (M := 1 + t + x) ha (by linarith [hα.1])
        (by linarith [hβ.1, hα.1, hα.2, htx_u.1.1, htx_u.2.1])
    rw [intervalIntegral.integral_div,
      integral_sub_half_rpow_eq (by linarith : 0 ≤ -a) β (t + x)] at hmono_inner
    have hx_le : x ^ (1 - a) ≤ ((t + x - β) / 2) ^ (-a + 1) := by
      rw [show -a + 1 = 1 - a by ring]
      exact Real.rpow_le_rpow htx_u.2.1.le (by linarith [hβ.2, htx_u.2.2]) (by linarith)
    calc (2 / (1 - a)) * (x ^ (1 - a) / (1 + t + x))
        = ((2 / (-a + 1)) * x ^ (1 - a)) / (1 + t + x) := by
          rw [show -a + 1 = 1 - a by ring]; ring
      _ ≤ ((2 / (-a + 1)) * ((t + x - β) / 2) ^ (-a + 1)) / (1 + t + x) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx_le (div_nonneg zero_le_two (by linarith)))
            (by linarith [htx_u.1.1, htx_u.2.1])
      _ ≤ _ := hmono_inner
  refine (classicalSol_ge_base_of_lower hp hε hR hf_cont hf_supp hf_nonneg hg_zero
    hu htx hL).trans_eq' ?_
  rw [Real.rpow_zero, Real.rpow_one]; ring

private lemma step_neg_of_bound {p a R ε T : ℝ} (hp : 1 < p) (ha : a < 0) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_zero : ∀ x : ℝ, g x = 0) {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {a_e b_e m : ℝ} (ha_e : 0 ≤ a_e)
    (hb_e : 0 ≤ b_e) (hm : 0 < m)
    (hP : ∀ q ∈ upperInteriorDomain R T,
      m * (q.1 - q.2 - R) ^ a_e * (q.2 ^ (1 - a) / (1 + q.1 + q.2)) ^ b_e ≤ u q.1 q.2) :
    ∀ q ∈ upperInteriorDomain R T,
      ((2 * nullLowerConst a / (1 - a)) * m ^ p / ((p * a_e + 1) * (p * b_e + 1))) *
        (q.1 - q.2 - R) ^ (p * a_e + 1) * (q.2 ^ (1 - a) / (1 + q.1 + q.2)) ^ (p * b_e + 1) ≤
        u q.1 q.2 := by
  rintro ⟨t, x⟩ htx
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1a : 0 < 1 - a := by linarith
  have htx_u := mem_upperInteriorDomain_iff.mp htx
  have hpb : 0 ≤ p * b_e := mul_nonneg hp0.le hb_e
  have hpb1 : p * b_e + 1 ≠ 0 := by linarith
  have hexp_nn : 0 ≤ (1 - a) * (p * b_e) - a := by linarith [mul_nonneg h1a.le hpb]
  have hinner : ∀ β ∈ Ioo R (t - x),
      (1 - a)⁻¹ * (2 * m ^ p / (p * b_e + 1)) *
          (x ^ (1 - a) / (1 + t + x)) ^ (p * b_e + 1) * (β - R) ^ (p * a_e) ≤
        ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
    intro β hβ
    have hβ_tx : β ≤ t + x := by linarith [hβ.2, htx_u.2.1]
    have hc_lhs : Continuous (fun α : ℝ ↦
        (m ^ p * (β - R) ^ (p * a_e) / (1 + t + x) ^ (p * b_e + 1)) *
          ((α - β) / 2) ^ ((1 - a) * (p * b_e) - a)) :=
      continuous_const.mul ((Real.continuous_rpow_const hexp_nn).comp
        ((continuous_id.sub continuous_const).div_const 2))
    have hmono_inner := intervalIntegral.integral_mono_on_of_le_Ioo hβ_tx
      (hc_lhs.intervalIntegrable β (t + x))
      (hu.intervalIntegrable_nullIntegrand_inner htx ⟨by linarith [hβ.1], hβ.2.le⟩
        ⟨le_rfl, hβ_tx⟩ ⟨hβ_tx, le_rfl⟩) fun α hα ↦ ?_
    · rw [intervalIntegral.integral_const_mul, integral_sub_half_rpow_eq hexp_nn β (t + x),
        show ((1 - a) * (p * b_e) - a) + 1 = (1 - a) * (p * b_e + 1) by ring] at hmono_inner
      have hx_le : (x ^ (1 - a)) ^ (p * b_e + 1) ≤
          ((t + x - β) / 2) ^ ((1 - a) * (p * b_e + 1)) := by
        rw [← Real.rpow_mul htx_u.2.1.le]
        exact Real.rpow_le_rpow htx_u.2.1.le (by linarith [hβ.2]) (mul_nonneg h1a.le (by linarith))
      have h1tx_pos : 0 < 1 + t + x := by linarith [htx_u.1.1, htx_u.2.1]
      rw [show (1 - a)⁻¹ * (2 * m ^ p / (p * b_e + 1)) *
            (x ^ (1 - a) / (1 + t + x)) ^ (p * b_e + 1) * (β - R) ^ (p * a_e) =
          (m ^ p * (β - R) ^ (p * a_e) / (1 + t + x) ^ (p * b_e + 1)) *
            (2 / ((1 - a) * (p * b_e + 1))) * (x ^ (1 - a)) ^ (p * b_e + 1) by
        rw [Real.div_rpow (Real.rpow_pos_of_pos htx_u.2.1 _).le h1tx_pos.le]
        field_simp [h1a.ne', hpb1]]
      exact (mul_le_mul_of_nonneg_left hx_le (mul_nonneg (div_nonneg
        (mul_nonneg (Real.rpow_pos_of_pos hm p).le (Real.rpow_pos_of_pos (by linarith [hβ.1]) _).le)
        (Real.rpow_pos_of_pos h1tx_pos _).le) (by positivity))).trans
        (by rw [mul_assoc]; exact hmono_inner)
    · have hPq := hP _ (mem_upperInteriorDomain_null (by linarith) htx hβ hα)
      rw [show ((α + β) / 2) - ((α - β) / 2) - R = β - R by ring,
        show 1 + ((α + β) / 2) + ((α - β) / 2) = 1 + α by ring] at hPq
      have hz_pos : 0 < (α - β) / 2 := by linarith [hα.1]
      have h1a_pos : 0 < 1 + α := by linarith [hα.1, hβ.1]
      have h1tx_pos : 0 < 1 + t + x := by linarith [htx_u.1.1, htx_u.2.1]
      have hpow := pow_lower_of_le hp0.le hm.le (by linarith [hβ.1])
        (div_pos (Real.rpow_pos_of_pos hz_pos _) h1a_pos) hPq
      rw [Real.div_rpow (Real.rpow_pos_of_pos hz_pos _).le h1a_pos.le,
        ← Real.rpow_mul hz_pos.le] at hpow
      have hrew : (m ^ p * (β - R) ^ (p * a_e) / (1 + t + x) ^ (p * b_e + 1)) *
            ((α - β) / 2) ^ ((1 - a) * (p * b_e) - a) =
          (m ^ p * (β - R) ^ (p * a_e) *
            (((α - β) / 2) ^ ((1 - a) * (p * b_e)) / (1 + t + x) ^ (p * b_e))) *
            (((α - β) / 2) ^ (-a) / (1 + t + x)) := by
        rw [show ((α - β) / 2) ^ ((1 - a) * (p * b_e) - a) =
              ((α - β) / 2) ^ ((1 - a) * (p * b_e)) * ((α - β) / 2) ^ (-a) by
            rw [← Real.rpow_add hz_pos, sub_eq_add_neg]; congr 1,
          show (1 + t + x) ^ (p * b_e + 1) = (1 + t + x) ^ (p * b_e) * (1 + t + x) by
            rw [Real.rpow_add h1tx_pos, Real.rpow_one]]
        field_simp [h1tx_pos.ne', (Real.rpow_pos_of_pos h1tx_pos (p * b_e)).ne']
      calc _ = _ := hrew
        _ ≤ (m ^ p * (β - R) ^ (p * a_e) *
              (((α - β) / 2) ^ ((1 - a) * (p * b_e)) / (1 + α) ^ (p * b_e))) *
              ((1 + (α - β) / 2) ^ (1 + a))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
              (Real.rpow_pos_of_pos hz_pos _).le (Real.rpow_pos_of_pos h1a_pos _)
              (Real.rpow_le_rpow h1a_pos.le (by linarith [hα.2, htx_u.2.1]) hpb))
              (mul_nonneg (Real.rpow_pos_of_pos hm p).le
                (Real.rpow_pos_of_pos (by linarith [hβ.1]) _).le))
            (rpow_neg_one_add_ge_sub_rpow_div (M := 1 + t + x) ha hz_pos.le
              (by linarith [hα.1, hα.2, hβ.1, htx_u.1.1, htx_u.2.1]))
            (div_nonneg (Real.rpow_pos_of_pos hz_pos _).le h1tx_pos.le)
            (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hm p).le
              (Real.rpow_pos_of_pos (by linarith [hβ.1]) _).le)
              (div_nonneg (Real.rpow_pos_of_pos hz_pos _).le (Real.rpow_pos_of_pos h1a_pos _).le))
        _ ≤ |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right hpow (Real.rpow_pos_of_pos (by linarith [hα.1]) _).le
  refine (classicalSol_ge_outer_of_inner hp hR hf_cont hf_supp hg_zero hu htx ha_e
    hinner).trans_eq' ?_
  field_simp [h1a.ne', (by linarith [mul_nonneg hp0.le ha_e] : p * a_e + 1 ≠ 0), hpb1]

private lemma upperBound_zero_neg_of_integral_pos {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : a < 0)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hg_zero : ∀ x : ℝ, g x = 0) (hI_pos : 0 < ∫ β in (0 : ℝ)..R, f (-β) ^ p) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T,
      C * ε ^ (-p * (p - 1) / (1 - p * a)) ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1a : 0 < 1 - a := by linarith
  have h1pa : 0 < 1 - p * a := by nlinarith
  have hca_pos : 0 < nullLowerConst a := nullLowerConst_pos a
  let C₁ : ℝ := 2 * nullLowerConst a / (1 - a)
  have hC₁ : 0 < C₁ := div_pos (mul_pos zero_lt_two hca_pos) h1a
  let C_f'' : ℝ := nullLowerConst a * (2⁻¹ : ℝ) ^ p * (2 / (1 - a)) *
    ∫ β in (0 : ℝ)..R, f (-β) ^ p
  have hC_f'' : 0 < C_f'' := by positivity
  let E_p : ℝ := Real.exp (2 * (p + (1 / 2 : ℝ) * (p - 1)) / (p - 1) * Real.log p)
  let K₃ : ℝ := (p - 1) ^ 2 * C₁ * C_f'' ^ (p - 1)
  have hK₃ : 0 < K₃ := mul_pos (mul_pos (sq_pos_of_pos hp1) hC₁) (Real.rpow_pos_of_pos hC_f'' _)
  let A_pow : ℝ := 4 * (2 : ℝ) ^ (p * (2 - a)) * E_p / K₃
  have hA_pow : 0 < A_pow := div_pos (mul_pos (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos two_pos _)) (Real.exp_pos _)) hK₃
  let C_crit : ℝ := A_pow ^ (1 / (1 - p * a))
  have hC_crit : 0 < C_crit := Real.rpow_pos_of_pos hA_pow _
  let μ : ℝ := p * (p - 1) / (1 - p * a)
  let ε₄ : ℝ := ((3 / 2 * C_crit) / (4 * R)) ^ (1 / μ)
  refine ⟨ε₄, Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _, 2 * C_crit,
    mul_pos zero_lt_two hC_crit, fun ε hε hε_le T hT ⟨u, hu⟩ ↦ ?_⟩
  let t₀ : ℝ := (3 / 2) * C_crit * ε ^ (-μ)
  have hT' : (2 * C_crit) * ε ^ (-μ) ≤ T := by
    dsimp [μ]; rwa [show -(p * (p - 1) / (1 - p * a)) = -p * (p - 1) / (1 - p * a) by ring]
  obtain ⟨ht₀_4R, ht₀_lt_T, ht_strict⟩ :=
    rpow_scale_window (μ := μ) hC_crit (by linarith : 0 < R) (div_pos (mul_pos hp0 hp1) h1pa)
      hε hε_le hT'
  change 4 * R ≤ t₀ at ht₀_4R
  change t₀ < T at ht₀_lt_T
  let x₀ : ℝ := t₀ / 2
  have htx₀ : (t₀, x₀) ∈ upperInteriorDomain R T := mem_upperInteriorDomain_iff.mpr
    ⟨⟨by linarith, ht₀_lt_T⟩, by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have ht₀_pos : 0 < t₀ := by linarith
  have hD_lt :
      E_p / K₃ * ε ^ (-p * (p - 1)) < t₀ ^ (1 - p * a) / (4 * (2 : ℝ) ^ (p * (2 - a))) := by
    have hr := Real.rpow_lt_rpow (mul_pos hC_crit (Real.rpow_pos_of_pos hε (-μ))).le
      ht_strict h1pa
    have hexp1 : (C_crit * ε ^ (-μ)) ^ (1 - p * a) = A_pow * ε ^ (-p * (p - 1)) := by
      rw [Real.mul_rpow hC_crit.le (Real.rpow_pos_of_pos hε _).le,
        ← Real.rpow_mul hA_pow.le, one_div_mul_cancel h1pa.ne', Real.rpow_one,
        ← Real.rpow_mul hε.le]
      congr 2; dsimp [μ]; field_simp [h1pa.ne']
    calc E_p / K₃ * ε ^ (-p * (p - 1))
        = (A_pow * ε ^ (-p * (p - 1))) / (4 * (2 : ℝ) ^ (p * (2 - a))) := by
          dsimp [A_pow]; field_simp [hK₃.ne', (Real.rpow_pos_of_pos two_pos (p * (2 - a))).ne']
      _ < t₀ ^ (1 - p * a) / (4 * (2 : ℝ) ^ (p * (2 - a))) := div_lt_div_of_pos_right
          (hexp1 ▸ hr) (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _))
  have hDAB : t₀ ^ (1 - p * a) / (4 * (2 : ℝ) ^ (p * (2 - a))) ≤
      (t₀ - x₀ - R) * (x₀ ^ (1 - a) / (1 + t₀ + x₀)) ^ p := by
    have hB_lb : t₀ ^ (-a) / (2 : ℝ) ^ (2 - a) ≤ x₀ ^ (1 - a) / (1 + t₀ + x₀) := by
      have hdiv_ge : t₀ ^ (1 - a) / ((2 : ℝ) ^ (1 - a) * (2 * t₀)) ≤
          x₀ ^ (1 - a) / (1 + t₀ + x₀) := by
        rw [show x₀ ^ (1 - a) = t₀ ^ (1 - a) / 2 ^ (1 - a) from
          Real.div_rpow ht₀_pos.le zero_le_two (1 - a), div_div]
        exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos ht₀_pos _).le
          (mul_pos (Real.rpow_pos_of_pos two_pos _) (by positivity))
          (mul_le_mul_of_nonneg_left (by dsimp [x₀]; linarith) (Real.rpow_pos_of_pos two_pos _).le)
      refine hdiv_ge.trans_eq' ?_
      rw [show t₀ ^ (1 - a) = t₀ * t₀ ^ (-a) by
          nth_rw 1 [show 1 - a = 1 + (-a) by ring, Real.rpow_add ht₀_pos, Real.rpow_one],
        show (2 : ℝ) ^ (2 - a) = 2 ^ (1 - a) * 2 by
          nth_rw 1 [show 2 - a = (1 - a) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]]
      field_simp [ht₀_pos.ne', (Real.rpow_pos_of_pos two_pos (1 - a)).ne']
    refine (mul_le_mul (by dsimp [x₀]; linarith : t₀ / 4 ≤ t₀ - x₀ - R)
      (Real.rpow_le_rpow (div_nonneg (Real.rpow_pos_of_pos ht₀_pos _).le
        (Real.rpow_pos_of_pos two_pos _).le) hB_lb hp0.le)
      (Real.rpow_nonneg (div_nonneg (Real.rpow_pos_of_pos ht₀_pos _).le
        (Real.rpow_pos_of_pos two_pos _).le) p) (by dsimp [x₀]; linarith)).trans_eq' ?_
    rw [Real.div_rpow (Real.rpow_pos_of_pos ht₀_pos _).le (Real.rpow_pos_of_pos two_pos _).le,
      ← Real.rpow_mul ht₀_pos.le, ← Real.rpow_mul zero_le_two,
      show (t₀ / 4) * (t₀ ^ (-a * p) / (2 : ℝ) ^ ((2 - a) * p)) =
        (t₀ * t₀ ^ (-a * p)) / (4 * (2 : ℝ) ^ (p * (2 - a))) by rw [mul_comm p (2 - a)]; ring]
    congr 1; nth_rw 1 [show 1 - p * a = 1 + (-a * p) by ring, Real.rpow_add ht₀_pos, Real.rpow_one]
  exact Real.false_of_superlinear_geomAffineSeq_bound
    (P := fun a_e b_e m ↦ ∀ q ∈ upperInteriorDomain R T,
      m * (q.1 - q.2 - R) ^ a_e * (q.2 ^ (1 - a) / (1 + q.1 + q.2)) ^ b_e ≤ u q.1 q.2)
    (u := u t₀ x₀) hp (Or.inr rfl) hC₁ (mul_pos hC_f'' (Real.rpow_pos_of_pos hε p))
    (by dsimp [x₀]; linarith : 0 < t₀ - x₀ - R)
    (div_pos (Real.rpow_pos_of_pos (by dsimp [x₀]; linarith) _) (by dsimp [x₀]; linarith))
    (base_neg_of_integral_pos hp ha hR hε hf_cont hf_supp hf_nonneg hg_zero hu)
    (fun _ _ _ ha_e hb_e hm hP ↦
      step_neg_of_bound hp ha hR hf_cont hf_supp hg_zero hu ha_e hb_e hm hP)
    (fun _ _ _ h ↦ h (t₀, x₀) htx₀) (hlarge_of_ab_lower hp hC₁ hC_f'' hε hD_lt hDAB)

/-- Finite-time blow-up for zero total initial velocity in the sub-critical spatial decay
regime `a < 0` (covering all `a < 0`, including `a < -1`): there exist `ε₄ > 0` and `C > 0` such
that no classical `C²` solution exists on `[0, T) × ℝ` whenever `0 < ε ≤ ε₄` and
`C * ε ^ (-p * (p - 1) / (1 - p * a)) ≤ T`. -/
theorem not_exists_classicalSol_upperBound_zero_neg {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : a < 0)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_ne : ∃ x : ℝ, f x ≠ 0) (hg_zero : ∀ x : ℝ, g x = 0) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T,
      C * ε ^ (-p * (p - 1) / (1 - p * a)) ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u :=
  wlog_refl_integral_pos hp hR hf_cont hf_supp hf_nonneg hf_ne hg_zero
    (fun C ε ↦ C * ε ^ (-p * (p - 1) / (1 - p * a)))
    (upperBound_zero_neg_of_integral_pos hp ha hR)

/-! ### Section 6: Unified finite-time blow-up theorem for zero total initial velocity -/

/-- **Finite-time blow-up for zero total initial velocity**: for `1 < p`, `a : ℝ`, `1 ≤ R`,
continuous nonnegative `f` not identically zero with `tsupport f ⊆ [-R, R]`, and `g ≡ 0`, there
exist `ε₄ > 0` and `C > 0` such that no classical `C²` solution of the weighted 1D semilinear wave
Cauchy problem with data `(ε * f, ε * g)` exists on `[0, T) × ℝ` whenever `0 < ε ≤ ε₄` and
`lifespanZeroBound p a C ε ≤ T`. -/
theorem not_exists_classicalSol_upperBound_zero {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ}
    (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_ne : ∃ x : ℝ, f x ≠ 0) (hg_zero : ∀ x : ℝ, g x = 0) :
    ∃ ε₄ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₄ → ∀ T,
      lifespanZeroBound p a C ε ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp_rw [lifespanZeroBound_of_lt ha]
    exact not_exists_classicalSol_upperBound_zero_neg hp ha hR hf_cont hf_supp hf_nonneg hf_ne
      hg_zero
  · simp_rw [lifespanZeroBound_of_zero rfl]
    exact not_exists_classicalSol_upperBound_zero_zero hp hR hf_cont hf_supp hf_nonneg hf_ne
      hg_zero
  · simp_rw [lifespanZeroBound_of_gt ha]
    exact not_exists_classicalSol_upperBound_zero_pos hp ha hR hf_cont hf_supp hf_nonneg hf_ne
      hg_zero

end Papers.arxiv_2103_08156

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.AuxFunctions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Truncated Log Barrier Function from Table 1

This module formalizes the truncated log barrier function `truncLogBarrier` (`0 < κ`, covering
`0 < κ ≤ 1`) from Section 3.1 and Table 1 of Liu, Liu, Zeng, Zhang, and Zhang
(`arXiv:2110.04974v1`), with matched `C^2` parameters `β₁ = -3/2 - log κ`, `β₂ = 0`,
`β₃ = κ^2/2`, `β₄ = 2κ`:

1. **Definition & branch characterization**: `truncLogBarrier`, `truncLogBarrier_of_nonneg`,
   `truncLogBarrier_of_lt`, `truncLogBarrier_of_le_of_neg`.
2. **First-derivative formula & `C^2` regularity**: `truncLogDeriv1`,
   `hasDerivAt_truncLogBarrier_toReal`, and `contDiffOn_truncLogBarrier_toReal` on `(-∞, 0)`.
3. **Standard barrier property**: `isStdBarrier_truncLogBarrier` for every `κ > 0`.

## Main declarations

- `Papers.arxiv_2110_04974.truncLogBarrier`,
  `Papers.arxiv_2110_04974.truncLogDeriv1`,
  `Papers.arxiv_2110_04974.hasDerivAt_truncLogBarrier_toReal`,
  `Papers.arxiv_2110_04974.contDiffOn_truncLogBarrier_toReal`,
  `Papers.arxiv_2110_04974.isStdBarrier_truncLogBarrier`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 3.1, Table 1: `truncLogBarrier` through
  `isStdBarrier_truncLogBarrier`.

## Formalization Notes

None in this section.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2110_04974

private lemma tendsto_coe_ereal_atTop_of_tendsto' {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) : Tendsto (fun x ↦ (f x : EReal)) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro M
  filter_upwards [hf.eventually (eventually_gt_atTop M)] with x hx
  exact EReal.coe_lt_coe_iff.2 hx

private lemma tendsto_neg_nhdsLT_zero' : Tendsto (fun ω : ℝ ↦ -ω) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hlim : Tendsto (fun ω : ℝ ↦ -ω) (𝓝 0) (𝓝 (-0 : ℝ)) := continuous_neg.continuousAt
    rw [neg_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ω hω
    exact neg_pos.2 hω

section TruncatedLogBarrier

/-- Truncated log barrier function `truncLogBarrier κ ω σ` (`0 < κ`, e.g. `0 < κ ≤ 1`) from
Table 1, with matched `C^2` parameters `β₁ = -3/2 - log κ`, `β₂ = 0`, `β₃ = κ^2/2`, `β₄ = 2κ`.
-/
def truncLogBarrier (κ ω σ : ℝ) : EReal := by
  classical
  exact if 0 ≤ ω then
    ⊤
  else if ω < -κ then
    ((-σ * (κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω) : ℝ) : EReal)
  else
    ((-σ * (Real.log (-ω) - 3 / 2 - Real.log κ) : ℝ) : EReal)

/-- Definitional unfolding of `truncLogBarrier`. -/
theorem truncLogBarrier_def (κ ω σ : ℝ) :
    truncLogBarrier κ ω σ = by
      classical
      exact if 0 ≤ ω then
        ⊤
      else if ω < -κ then
        ((-σ * (κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω) : ℝ) : EReal)
      else
        ((-σ * (Real.log (-ω) - 3 / 2 - Real.log κ) : ℝ) : EReal) := rfl

@[simp, grind =]
theorem truncLogBarrier_of_nonneg (κ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (σ : ℝ) :
    truncLogBarrier κ ω σ = ⊤ := by
  classical rw [truncLogBarrier_def, ite_eq_left hω]

@[simp, grind =]
theorem truncLogBarrier_of_lt {κ : ℝ} (hκ : 0 ≤ κ) {ω : ℝ} (hω : ω < -κ) (σ : ℝ) :
    truncLogBarrier κ ω σ = ((-σ * (κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω) : ℝ) : EReal) := by
  classical
  have hneg : ¬ (0 ≤ ω) := not_le.2 (by linarith)
  rw [truncLogBarrier_def, ite_eq_right hneg, ite_eq_left hω]

@[simp, grind =]
theorem truncLogBarrier_of_le_of_neg {κ ω : ℝ} (hκ : -κ ≤ ω) (hω : ω < 0) (σ : ℝ) :
    truncLogBarrier κ ω σ = ((-σ * (Real.log (-ω) - 3 / 2 - Real.log κ) : ℝ) : EReal) := by
  classical
  rw [truncLogBarrier_def, ite_eq_right (not_le.2 hω), ite_eq_right (not_lt.2 hκ)]

private lemma truncLogBarrier_branch_eq_at_seam {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) :
    -σ * (κ ^ 2 / (2 * (-κ) ^ 2) + 2 * κ / (-κ)) =
      -σ * (Real.log (-(-κ)) - 3 / 2 - Real.log κ) := by
  have hne : κ ≠ 0 := hκ.ne'
  rw [neg_neg]
  field_simp
  ring

private lemma hasDerivAt_truncLog_left {κ : ℝ} (σ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -σ * (κ ^ 2 / (2 * t ^ 2) + 2 * κ / t))
      (σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2)) ω := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (κ ^ 2 / 2) * (t ^ 2)⁻¹)
      ((κ ^ 2 / 2) * (-(2 * ω ^ 1) / (ω ^ 2) ^ 2)) ω :=
    ((hasDerivAt_pow 2 ω).inv (pow_ne_zero 2 hω)).const_mul (κ ^ 2 / 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 * κ) * t⁻¹) ((2 * κ) * (-(ω ^ 2)⁻¹)) ω :=
    (hasDerivAt_inv hω).const_mul (2 * κ)
  have heq : (fun t : ℝ ↦ -σ * (κ ^ 2 / (2 * t ^ 2) + 2 * κ / t)) =
      fun t : ℝ ↦ (-σ) * ((κ ^ 2 / 2) * (t ^ 2)⁻¹ + (2 * κ) * t⁻¹) := by
    ext t
    ring
  rw [heq]
  convert (h1.add h2).const_mul (-σ) using 1
  field_simp
  ring

private lemma hasDerivAt_truncLog_right (κ σ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -σ * (Real.log (-t) - 3 / 2 - Real.log κ)) (-σ / ω) ω := by
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) ω := (hasDerivAt_id ω).neg
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (-t)) ((-ω)⁻¹ * (-1)) ω :=
    (Real.hasDerivAt_log (neg_ne_zero.2 hω)).comp ω hneg
  have hsub : HasDerivAt (fun t : ℝ ↦ Real.log (-t) - 3 / 2 - Real.log κ) ((-ω)⁻¹ * (-1)) ω :=
    (hlog.sub_const _).sub_const _
  convert hsub.const_mul (-σ) using 1
  field_simp

/-- First-derivative formula for `truncLogBarrier κ · σ` on `(-∞, 0)`. -/
def truncLogDeriv1 (κ σ ω : ℝ) : ℝ :=
  if ω < -κ then σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2) else -σ / ω

/-- Definitional unfolding of `truncLogDeriv1`. -/
theorem truncLogDeriv1_def (κ σ ω : ℝ) :
    truncLogDeriv1 κ σ ω =
      if ω < -κ then σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2) else -σ / ω := rfl

@[simp, grind =]
theorem truncLogDeriv1_of_lt {κ ω : ℝ} (hω : ω < -κ) (σ : ℝ) :
    truncLogDeriv1 κ σ ω = σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2) := by
  rw [truncLogDeriv1_def, ite_eq_left hω]

@[simp, grind =]
theorem truncLogDeriv1_of_le {κ ω : ℝ} (hω : -κ ≤ ω) (σ : ℝ) :
    truncLogDeriv1 κ σ ω = -σ / ω := by
  rw [truncLogDeriv1_def, ite_eq_right (not_lt.2 hω)]

private def truncLogDeriv2 (κ σ ω : ℝ) : ℝ :=
  if ω < -κ then σ * (-3 * κ ^ 2 / ω ^ 4 - 4 * κ / ω ^ 3) else σ / ω ^ 2

private lemma truncLogDeriv2_def (κ σ ω : ℝ) :
    truncLogDeriv2 κ σ ω =
      if ω < -κ then σ * (-3 * κ ^ 2 / ω ^ 4 - 4 * κ / ω ^ 3) else σ / ω ^ 2 := rfl

private lemma continuous_truncLogDeriv2 {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) :
    ContinuousOn (truncLogDeriv2 κ σ) (Set.Iio 0) := by
  intro ω₀ hω₀
  have hω₀_ne : ω₀ ≠ 0 := ne_of_lt hω₀
  have hleft_cont : ContinuousAt (fun ω : ℝ ↦ σ * (-3 * κ ^ 2 / ω ^ 4 - 4 * κ / ω ^ 3)) ω₀ := by
    fun_prop (disch := simp [hω₀_ne])
  have hright_cont : ContinuousAt (fun ω : ℝ ↦ σ / ω ^ 2) ω₀ := by
    fun_prop (disch := simp [hω₀_ne])
  rcases lt_trichotomy ω₀ (-κ) with hlt | heq | hgt
  · have hev : truncLogDeriv2 κ σ =ᶠ[𝓝 ω₀]
        fun ω : ℝ ↦ σ * (-3 * κ ^ 2 / ω ^ 4 - 4 * κ / ω ^ 3) := by
      filter_upwards [Iio_mem_nhds hlt] with ω hω
      rw [truncLogDeriv2_def, ite_eq_left (mem_Iio.1 hω)]
    exact (hleft_cont.congr_of_eventuallyEq hev).continuousWithinAt
  · subst heq
    have hseam : σ * (-3 * κ ^ 2 / (-κ) ^ 4 - 4 * κ / (-κ) ^ 3) = σ / (-κ) ^ 2 := by
      have hne : κ ≠ 0 := hκ.ne'
      field_simp
      ring
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hleft_cont ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hright_cont ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ω _ hdist ↦ ?_⟩
    rw [truncLogDeriv2_def κ σ (-κ), ite_eq_right (lt_irrefl (-κ))]
    by_cases hlt : ω < -κ
    · rw [truncLogDeriv2_def, ite_eq_left hlt, ← hseam]
      exact h1 (lt_of_lt_of_le hdist (min_le_left _ _))
    · rw [truncLogDeriv2_def, ite_eq_right hlt]
      exact h2 (lt_of_lt_of_le hdist (min_le_right _ _))
  · have hev : truncLogDeriv2 κ σ =ᶠ[𝓝 ω₀] fun ω : ℝ ↦ σ / ω ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with ω hω
      rw [truncLogDeriv2_def, ite_eq_right (not_lt.2 hω.le)]
    exact (hright_cont.congr_of_eventuallyEq hev).continuousWithinAt

private lemma hasDerivAt_truncLogDeriv1 {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) {ω₀ : ℝ} (hω₀ : ω₀ < 0) :
    HasDerivAt (truncLogDeriv1 κ σ) (truncLogDeriv2 κ σ ω₀) ω₀ := by
  have hω₀_ne : ω₀ ≠ 0 := ne_of_lt hω₀
  have hd_left : HasDerivAt (fun ω : ℝ ↦ σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2))
      (σ * (-3 * κ ^ 2 / ω₀ ^ 4 - 4 * κ / ω₀ ^ 3)) ω₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ κ ^ 2 * (t ^ 3)⁻¹)
        (κ ^ 2 * (-(3 * ω₀ ^ 2) / (ω₀ ^ 3) ^ 2)) ω₀ :=
      ((hasDerivAt_pow 3 ω₀).inv (pow_ne_zero 3 hω₀_ne)).const_mul (κ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * κ * (t ^ 2)⁻¹)
        (2 * κ * (-(2 * ω₀ ^ 1) / (ω₀ ^ 2) ^ 2)) ω₀ :=
      ((hasDerivAt_pow 2 ω₀).inv (pow_ne_zero 2 hω₀_ne)).const_mul (2 * κ)
    have heq : (fun ω : ℝ ↦ σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2)) =
        fun ω : ℝ ↦ σ * (κ ^ 2 * (ω ^ 3)⁻¹ + 2 * κ * (ω ^ 2)⁻¹) := by
      ext ω
      ring
    rw [heq]
    convert (h1.add h2).const_mul σ using 1
    field_simp
    ring
  have hd_right : HasDerivAt (fun ω : ℝ ↦ -σ / ω) (σ / ω₀ ^ 2) ω₀ := by
    have heq : (fun ω : ℝ ↦ -σ / ω) = fun ω : ℝ ↦ (-σ) * ω⁻¹ := by
      ext ω
      ring
    rw [heq]
    convert (hasDerivAt_inv hω₀_ne).const_mul (-σ) using 1
    field_simp
  rcases lt_trichotomy ω₀ (-κ) with hlt | heq | hgt
  · have hev : truncLogDeriv1 κ σ =ᶠ[𝓝 ω₀]
        fun ω : ℝ ↦ σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with ω hω
      rw [truncLogDeriv1_of_lt hω]
    rw [truncLogDeriv2_def, ite_eq_left hlt]
    exact hd_left.congr_of_eventuallyEq hev
  · subst heq
    have hne : κ ≠ 0 := hκ.ne'
    have hseam1 : σ * (κ ^ 2 / (-κ) ^ 3 + 2 * κ / (-κ) ^ 2) = -σ / (-κ) := by
      field_simp
      ring
    have hseam2 : σ * (-3 * κ ^ 2 / (-κ) ^ 4 - 4 * κ / (-κ) ^ 3) = σ / (-κ) ^ 2 := by
      field_simp
      ring
    rw [truncLogDeriv2_def, ite_eq_right (lt_irrefl (-κ)), hasDerivAt_iff_tendsto_slope_zero]
    have hl : Tendsto
        (fun t : ℝ ↦ t⁻¹ • (truncLogDeriv1 κ σ (-κ + t) - truncLogDeriv1 κ σ (-κ)))
        (𝓝[<] 0) (𝓝 (σ / (-κ) ^ 2)) := by
      have hev :
          (fun t : ℝ ↦ t⁻¹ • (truncLogDeriv1 κ σ (-κ + t) - truncLogDeriv1 κ σ (-κ))) =ᶠ[𝓝[<] 0]
            fun t : ℝ ↦ t⁻¹ • (σ * (κ ^ 2 / (-κ + t) ^ 3 + 2 * κ / (-κ + t) ^ 2) -
              σ * (κ ^ 2 / (-κ) ^ 3 + 2 * κ / (-κ) ^ 2)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hlt : -κ + t < -κ := add_lt_of_neg_right (-κ) ht
        rw [truncLogDeriv1_of_lt hlt, truncLogDeriv1_of_le le_rfl, hseam1]
      rw [tendsto_congr' hev, ← hseam2]
      exact (hasDerivAt_iff_tendsto_slope_zero.1 hd_left).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)
    have hr : Tendsto
        (fun t : ℝ ↦ t⁻¹ • (truncLogDeriv1 κ σ (-κ + t) - truncLogDeriv1 κ σ (-κ)))
        (𝓝[>] 0) (𝓝 (σ / (-κ) ^ 2)) := by
      have hev :
          (fun t : ℝ ↦ t⁻¹ • (truncLogDeriv1 κ σ (-κ + t) - truncLogDeriv1 κ σ (-κ))) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ t⁻¹ • (-σ / (-κ + t) - -σ / (-κ)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hge : -κ ≤ -κ + t := le_add_of_nonneg_right ht.le
        rw [truncLogDeriv1_of_le hge, truncLogDeriv1_of_le le_rfl]
      rw [tendsto_congr' hev]
      exact (hasDerivAt_iff_tendsto_slope_zero.1 hd_right).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)
    have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = {0}ᶜ := Set.Iio_union_Ioi
    rw [← hunion, nhdsWithin_union]
    exact hl.sup hr
  · have hev : truncLogDeriv1 κ σ =ᶠ[𝓝 ω₀] fun ω : ℝ ↦ -σ / ω := by
      filter_upwards [Ioi_mem_nhds hgt] with ω hω
      rw [truncLogDeriv1_of_le hω.le]
    rw [truncLogDeriv2_def, ite_eq_right (not_lt.2 hgt.le)]
    exact hd_right.congr_of_eventuallyEq hev

/-- First derivative of the real-valued truncated log barrier function on `(-∞, 0)`. -/
theorem hasDerivAt_truncLogBarrier_toReal {κ : ℝ} (hκ : 0 < κ) (σ : ℝ)
    {ω₀ : ℝ} (hω₀ : ω₀ < 0) :
    HasDerivAt (fun ω : ℝ ↦ (truncLogBarrier κ ω σ).toReal) (truncLogDeriv1 κ σ ω₀) ω₀ := by
  have hω₀_ne : ω₀ ≠ 0 := ne_of_lt hω₀
  rcases lt_trichotomy ω₀ (-κ) with hlt | heq | hgt
  · have hev : (fun ω : ℝ ↦ (truncLogBarrier κ ω σ).toReal) =ᶠ[𝓝 ω₀]
        fun ω : ℝ ↦ -σ * (κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω) := by
      filter_upwards [Iio_mem_nhds hlt] with ω hω
      simp only [truncLogBarrier_of_lt hκ.le hω σ, EReal.toReal_coe]
    rw [truncLogDeriv1_of_lt hlt]
    exact (hasDerivAt_truncLog_left σ hω₀_ne).congr_of_eventuallyEq hev
  · subst heq
    have hseam := truncLogBarrier_branch_eq_at_seam hκ σ
    rw [truncLogDeriv1_of_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hl : Tendsto (fun t : ℝ ↦ t⁻¹ • ((truncLogBarrier κ (-κ + t) σ).toReal -
        (truncLogBarrier κ (-κ) σ).toReal)) (𝓝[<] 0) (𝓝 (-σ / (-κ))) := by
      have hev : (fun t : ℝ ↦ t⁻¹ • ((truncLogBarrier κ (-κ + t) σ).toReal -
            (truncLogBarrier κ (-κ) σ).toReal)) =ᶠ[𝓝[<] 0]
          fun t : ℝ ↦ t⁻¹ • (-σ * (κ ^ 2 / (2 * (-κ + t) ^ 2) + 2 * κ / (-κ + t)) -
            -σ * (κ ^ 2 / (2 * (-κ) ^ 2) + 2 * κ / (-κ))) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hlt : -κ + t < -κ := add_lt_of_neg_right (-κ) ht
        simp only [truncLogBarrier_of_lt hκ.le hlt σ,
          truncLogBarrier_of_le_of_neg le_rfl (neg_lt_zero.2 hκ) σ, EReal.toReal_coe, hseam]
      have hseam1 : -σ / (-κ) = σ * (κ ^ 2 / (-κ) ^ 3 + 2 * κ / (-κ) ^ 2) := by
        have hne : κ ≠ 0 := hκ.ne'
        field_simp
        ring
      rw [tendsto_congr' hev, hseam1]
      exact (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_truncLog_left σ hω₀_ne)).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)
    have hr : Tendsto (fun t : ℝ ↦ t⁻¹ • ((truncLogBarrier κ (-κ + t) σ).toReal -
        (truncLogBarrier κ (-κ) σ).toReal)) (𝓝[>] 0) (𝓝 (-σ / (-κ))) := by
      have hev : (fun t : ℝ ↦ t⁻¹ • ((truncLogBarrier κ (-κ + t) σ).toReal -
            (truncLogBarrier κ (-κ) σ).toReal)) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ t⁻¹ • (-σ * (Real.log (-(-κ + t)) - 3 / 2 - Real.log κ) -
            -σ * (Real.log (-(-κ)) - 3 / 2 - Real.log κ)) := by
        filter_upwards [Ioo_mem_nhdsGT hκ] with t ht
        have hge : -κ ≤ -κ + t := le_add_of_nonneg_right ht.1.le
        have hlt0 : -κ + t < 0 := by linarith [ht.2]
        simp only [truncLogBarrier_of_le_of_neg hge hlt0 σ,
          truncLogBarrier_of_le_of_neg le_rfl (neg_lt_zero.2 hκ) σ, EReal.toReal_coe]
      rw [tendsto_congr' hev]
      exact (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_truncLog_right κ σ hω₀_ne)).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)
    have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = {0}ᶜ := Set.Iio_union_Ioi
    rw [← hunion, nhdsWithin_union]
    exact hl.sup hr
  · have hev : (fun ω : ℝ ↦ (truncLogBarrier κ ω σ).toReal) =ᶠ[𝓝 ω₀]
        fun ω : ℝ ↦ -σ * (Real.log (-ω) - 3 / 2 - Real.log κ) := by
      filter_upwards [Ioo_mem_nhds hgt hω₀] with ω hω
      simp only [truncLogBarrier_of_le_of_neg hω.1.le hω.2 σ, EReal.toReal_coe]
    rw [truncLogDeriv1_of_le hgt.le]
    exact (hasDerivAt_truncLog_right κ σ hω₀_ne).congr_of_eventuallyEq hev

private lemma contDiffOn_smulRight_of_contDiffOn {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Set.Iio 0)) :
    ContDiffOn ℝ n (fun ω : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g ω)) (Set.Iio 0) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp_contDiffOn hg

private lemma fderiv_eq_smulRight_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hf : ∀ ω ∈ Set.Iio (0 : ℝ), HasDerivAt f (f' ω) ω) :
    Set.EqOn (fderiv ℝ f) (fun ω ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (f' ω)) (Set.Iio 0) := by
  intro ω hω
  rw [(hf ω hω).hasFDerivAt.fderiv]
  ext
  simp [mul_comm]

/-- On `(-∞, 0)`, the real-valued truncated log barrier function is `C^2` smooth. -/
theorem contDiffOn_truncLogBarrier_toReal {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) :
    ContDiffOn ℝ 2 (fun ω : ℝ ↦ (truncLogBarrier κ ω σ).toReal) (Set.Iio 0) := by
  have hc2 : ContDiffOn ℝ 0 (truncLogDeriv2 κ σ) (Set.Iio 0) :=
    contDiffOn_zero.2 (continuous_truncLogDeriv2 hκ σ)
  have hc1 : ContDiffOn ℝ 1 (truncLogDeriv1 κ σ) (Set.Iio 0) := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Iio]
    refine ⟨fun ω hω ↦ (hasDerivAt_truncLogDeriv1 hκ σ hω).differentiableAt.differentiableWithinAt,
      fun h ↦ False.elim (by simp at h), ?_⟩
    exact (contDiffOn_smulRight_of_contDiffOn hc2).congr
      (fderiv_eq_smulRight_of_hasDerivAt fun t ht ↦ hasDerivAt_truncLogDeriv1 hκ σ ht)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Iio]
  refine ⟨fun ω hω ↦
      (hasDerivAt_truncLogBarrier_toReal hκ σ hω).differentiableAt.differentiableWithinAt,
    fun h ↦ False.elim (by simp at h), ?_⟩
  exact (contDiffOn_smulRight_of_contDiffOn hc1).congr
    (fderiv_eq_smulRight_of_hasDerivAt fun t ht ↦ hasDerivAt_truncLogBarrier_toReal hκ σ ht)

/-- The truncated log barrier function (`κ > 0`) from Table 1 is a standard barrier function. -/
theorem isStdBarrier_truncLogBarrier {κ : ℝ} (hκ0 : 0 < κ) :
    IsStdBarrier (truncLogBarrier κ) := by
  intro σ hσ
  have hfin : ∀ ω < 0, truncLogBarrier κ ω σ ≠ ⊤ ∧ truncLogBarrier κ ω σ ≠ ⊥ := by
    intro ω hω
    by_cases hlt : ω < -κ
    · rw [truncLogBarrier_of_lt hκ0.le hlt σ]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · rw [truncLogBarrier_of_le_of_neg (not_lt.1 hlt) hω σ]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hderiv_pos : ∀ ω ∈ Set.Iio (0 : ℝ), 0 < truncLogDeriv1 κ σ ω := by
    intro ω hω
    change ω < 0 at hω
    by_cases hlt : ω < -κ
    · rw [truncLogDeriv1_of_lt hlt]
      have hω3 : ω ^ 3 < 0 := Odd.pow_neg (by decide) hω
      have hnum : κ ^ 2 + 2 * κ * ω < 0 := by nlinarith
      have heq : σ * (κ ^ 2 / ω ^ 3 + 2 * κ / ω ^ 2) = σ * (κ ^ 2 + 2 * κ * ω) / ω ^ 3 := by
        have hne : ω ≠ 0 := hω.ne
        field_simp
      rw [heq]
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hσ hnum) hω3
    · rw [truncLogDeriv1_of_le (not_lt.1 hlt)]
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hσ) hω
  have hstrictMono : StrictMonoOn (fun ω : ℝ ↦ (truncLogBarrier κ ω σ).toReal) (Set.Iio 0) :=
    strictMonoOn_of_deriv_pos (convex_Iio (0 : ℝ))
      (contDiffOn_truncLogBarrier_toReal hκ0 σ).continuousOn
      fun ω hω ↦ by
        have hω' : ω ∈ Set.Iio (0 : ℝ) := interior_subset hω
        have hd : deriv (fun t : ℝ ↦ (truncLogBarrier κ t σ).toReal) ω = truncLogDeriv1 κ σ ω :=
          (hasDerivAt_truncLogBarrier_toReal hκ0 σ hω').deriv
        rw [hd]
        exact hderiv_pos ω hω'
  have hmono : Monotone (fun ω : ℝ ↦ truncLogBarrier κ ω σ) := by
    intro a b hab
    dsimp only
    by_cases ha : a < 0 <;> by_cases hb : b < 0
    · rw [← EReal.coe_toReal (hfin a ha).1 (hfin a ha).2,
        ← EReal.coe_toReal (hfin b hb).1 (hfin b hb).2, EReal.coe_le_coe_iff]
      exact hstrictMono.monotoneOn ha hb hab
    · rw [truncLogBarrier_of_nonneg κ (not_lt.1 hb) σ]
      exact le_top
    · exact False.elim (ha (lt_of_le_of_lt hab hb))
    · rw [truncLogBarrier_of_nonneg κ (not_lt.1 ha) σ,
        truncLogBarrier_of_nonneg κ (not_lt.1 hb) σ]
  have hnonneg : ∀ ω < 0, 0 ≤ truncLogBarrier κ ω σ := by
    intro ω hω
    rw [← EReal.coe_toReal (hfin ω hω).1 (hfin ω hω).2, EReal.coe_nonneg]
    by_cases hlt : ω < -κ
    · simp only [truncLogBarrier_of_lt hκ0.le hlt σ, EReal.toReal_coe]
      have hneg_ω : 0 < -ω := neg_pos.2 hω
      have hk_le : κ ≤ -ω := by linarith
      have heq : -σ * (κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω) =
          σ * (κ / (-ω)) * (2 - κ / (2 * (-ω))) := by
        have hne : ω ≠ 0 := hω.ne
        field_simp
        ring
      rw [heq]
      have hdiv1 : κ / (-ω) ≤ 1 := (div_le_one hneg_ω).2 hk_le
      have hdiv2 : κ / (2 * (-ω)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hfac : 0 ≤ 2 - κ / (2 * (-ω)) := by linarith
      have hdiv_nn : 0 ≤ κ / (-ω) := by positivity
      exact mul_nonneg (mul_nonneg hσ.le hdiv_nn) hfac
    · simp only [truncLogBarrier_of_le_of_neg (not_lt.1 hlt) hω σ, EReal.toReal_coe]
      have hle : -ω ≤ κ := by linarith [not_lt.1 hlt]
      have hlog : Real.log (-ω) ≤ Real.log κ := Real.log_le_log (neg_pos.2 hω) hle
      nlinarith
  have hlim_sigma : ∀ ω < 0, Tendsto (fun s : ℝ ↦ truncLogBarrier κ ω s) (𝓝[>] 0) (𝓝 0) := by
    intro ω hω
    by_cases hlt : ω < -κ
    · have heq : (fun s : ℝ ↦ truncLogBarrier κ ω s) =
          fun s : ℝ ↦ (((-(κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω)) * s : ℝ) : EReal) := by
        ext s
        rw [truncLogBarrier_of_lt hκ0.le hlt s, EReal.coe_eq_coe_iff]
        ring
      rw [heq]
      have hlim : Tendsto (fun s : ℝ ↦ (-(κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω)) * s)
          (𝓝[>] 0) (𝓝 ((-(κ ^ 2 / (2 * ω ^ 2) + 2 * κ / ω)) * 0)) :=
        (continuous_const.mul continuous_id).continuousWithinAt
      rw [mul_zero] at hlim
      exact (continuous_coe_real_ereal.tendsto 0).comp hlim
    · have heq : (fun s : ℝ ↦ truncLogBarrier κ ω s) =
          fun s : ℝ ↦ (((-(Real.log (-ω) - 3 / 2 - Real.log κ)) * s : ℝ) : EReal) := by
        ext s
        rw [truncLogBarrier_of_le_of_neg (not_lt.1 hlt) hω s, EReal.coe_eq_coe_iff]
        ring
      rw [heq]
      have hlim : Tendsto (fun s : ℝ ↦ (-(Real.log (-ω) - 3 / 2 - Real.log κ)) * s)
          (𝓝[>] 0) (𝓝 ((-(Real.log (-ω) - 3 / 2 - Real.log κ)) * 0)) :=
        (continuous_const.mul continuous_id).continuousWithinAt
      rw [mul_zero] at hlim
      exact (continuous_coe_real_ereal.tendsto 0).comp hlim
  have hlim_zero : Tendsto (fun ω : ℝ ↦ truncLogBarrier κ ω σ) (𝓝[<] 0) (𝓝 ⊤) := by
    have hev : (fun ω : ℝ ↦ truncLogBarrier κ ω σ) =ᶠ[𝓝[<] 0]
        fun ω : ℝ ↦ ((σ * (-Real.log (-ω) + (3 / 2 + Real.log κ)) : ℝ) : EReal) := by
      have hmem : Set.Ico (-κ) 0 ∈ 𝓝[<] 0 := Ico_mem_nhdsLT (neg_lt_zero.2 hκ0)
      filter_upwards [hmem] with ω hω
      rw [truncLogBarrier_of_le_of_neg hω.1 hω.2 σ, EReal.coe_eq_coe_iff]
      ring
    rw [tendsto_congr' hev]
    have hlog_neg : Tendsto (fun ω : ℝ ↦ -Real.log (-ω)) (𝓝[<] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_neg_nhdsLT_zero')
    have hadd : Tendsto (fun ω : ℝ ↦ -Real.log (-ω) + (3 / 2 + Real.log κ)) (𝓝[<] 0) atTop :=
      tendsto_atTop_add_const_right (𝓝[<] 0) (3 / 2 + Real.log κ) hlog_neg
    exact tendsto_coe_ereal_atTop_of_tendsto' (hadd.const_mul_atTop hσ)
  exact ⟨hfin, (contDiffOn_truncLogBarrier_toReal hκ0 σ).of_le (by norm_num),
    fun ω hω ↦ truncLogBarrier_of_nonneg κ hω σ, hmono, hnonneg, hlim_sigma, hlim_zero⟩

end TruncatedLogBarrier

end Papers.arxiv_2110_04974

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Auxiliary Trigonometric and Step-Integral Lemmas for Brandwein-Strawderman

This module provides the one-dimensional Poisson, integration-by-parts, dominated-convergence, and
trigonometric step-integral monotonicity lemmas used in the proof of Lemma A.5
(``) in `Papers.arxiv-2102.13083.BrandweinStrawderman`.

## Main declarations

- `Papers.arxiv_2102_13083.monotoneOn_J_step_of_lt_one`: monotonicity of the truncated
  trigonometric
  step integral for `α ∈ (0, 1)`.
- `Papers.arxiv_2102_13083.monotoneOn_J_step_one`: limiting monotonicity at `α = 1`.
- `Papers.arxiv_2102_13083.bsDenom_s_pos`: positivity and linear lower bound for
  `1 + r ^ 2 + 2 * r * α * s` on `s ∈ (-1, 1)`.
- `Papers.arxiv_2102_13083.integrableOn_sqrt_one_sub_sq_div_bsDenom`: integrability of the
  Beta-weighted
  Brandwein-Strawderman kernel on `(-1, 1)`.
- `Papers.arxiv_2102_13083.integral_J_step_cos_subst`: cosine substitution converting the `(-1,
  1)`
  indicator integral into the `0..arccos` trigonometric integral.

## Source correspondence

- Auxiliary analytical steps supporting `` in
  `manuscrit.tex`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### 1. Calculus, Poisson Integral, and Monotonicity Helpers -/

section Helpers

/-- A function continuous on `Ioi 0` whose derivative is nonnegative away from a finite set
`S` is monotone on `Ioi 0`. -/
private lemma monotoneOn_Ioi_of_continuousOn_of_hasDerivAt_nonneg_diff_finset
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0)) (S : Finset ℝ)
    (hf_deriv : ∀ r ∈ Ioi (0 : ℝ), r ∉ S → ∃ f', HasDerivAt f f' r ∧ 0 ≤ f') :
    MonotoneOn f (Ioi 0) := by
  have hIcc : ∀ n (a b : ℝ), 0 < a → a < b → (S.filter (· ∈ Ioo a b)).card ≤ n → f a ≤ f b := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hcard
      have hemp : S.filter (· ∈ Ioo a b) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
      have hm : MonotoneOn f (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hf_cont.mono hsub) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hxS : x ∉ S := fun hxS ↦ by
            have : x ∈ S.filter (· ∈ Ioo a b) := Finset.mem_filter.mpr ⟨hxS, hx⟩
            rw [hemp] at this
            simp at this
          obtain ⟨f', hf', _⟩ := hf_deriv x (lt_trans ha hx.1) hxS
          exact hf'.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxS : x ∉ S := fun hxS ↦ by
            have : x ∈ S.filter (· ∈ Ioo a b) := Finset.mem_filter.mpr ⟨hxS, hx⟩
            rw [hemp] at this
            simp at this
          obtain ⟨f', hf', hf'0⟩ := hf_deriv x (lt_trans ha hx.1) hxS
          rwa [hf'.deriv]
      exact hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    | succ n ih =>
      intro a b ha hab hcard
      by_cases hemp : (S.filter (· ∈ Ioo a b)).Nonempty
      · let m := (S.filter (· ∈ Ioo a b)).min' hemp
        have hm_mem : m ∈ S.filter (· ∈ Ioo a b) := Finset.min'_mem _ hemp
        have hm_Ioo : m ∈ Ioo a b := (Finset.mem_filter.mp hm_mem).2
        have hleft_empty : S.filter (· ∈ Ioo a m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hx_ab : x ∈ S.filter (· ∈ Ioo a b) :=
            Finset.mem_filter.mpr ⟨hx'.1, hx'.2.1, lt_trans hx'.2.2 hm_Ioo.2⟩
          exact not_lt_of_ge (Finset.min'_le _ x hx_ab) hx'.2.2
        have hcard_left : (S.filter (· ∈ Ioo a m)).card ≤ 0 := by
          rw [hleft_empty, Finset.card_empty]
        have hfam : f a ≤ f m := ih a m ha hm_Ioo.1 (le_trans hcard_left (Nat.zero_le n))
        have hss : S.filter (· ∈ Ioo m b) ⊂ S.filter (· ∈ Ioo a b) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨m, hm_mem, ?_⟩
            simp [Finset.mem_filter, mem_Ioo]
          · intro x hx
            have hx' := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hx'.1, lt_trans hm_Ioo.1 hx'.2.1, hx'.2.2⟩
        have hcard_right : (S.filter (· ∈ Ioo m b)).card ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hss) hcard)
        have hfmb : f m ≤ f b := ih m b (lt_trans ha hm_Ioo.1) hm_Ioo.2 hcard_right
        exact le_trans hfam hfmb
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hcard0 : (S.filter (· ∈ Ioo a b)).card = 0 := by
          rw [hemp, Finset.card_empty]
        exact ih a b ha hab (by omega)
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact hIcc (S.filter (· ∈ Ioo a b)).card a b ha hlt le_rfl

/-- Poisson-type trigonometric integral: for `0 ≤ B < A`,
`∫ φ in 0..π, (A + B * cos φ)⁻¹ = π / √(A ^ 2 - B ^ 2)`. -/
private lemma integral_inv_add_mul_cos {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    ∫ φ in (0 : ℝ)..π, (A + B * cos φ)⁻¹ = π / √(A ^ 2 - B ^ 2) := by
  have hA : 0 < A := lt_of_le_of_lt hB hBA
  have hAB_pos : 0 < A + B := by linarith
  have hAmB_pos : 0 < A - B := sub_pos.mpr hBA
  have hdisc_pos : 0 < A ^ 2 - B ^ 2 := by nlinarith
  let c : ℝ := √(A ^ 2 - B ^ 2)
  have hc_pos : 0 < c := sqrt_pos.mpr hdisc_pos
  let k : ℝ := √((A - B) / (A + B))
  have hk_pos : 0 < k := sqrt_pos.mpr (div_pos hAmB_pos hAB_pos)
  let F : ℝ → ℝ := fun φ ↦ (2 / c) * arctan (k * tan (φ / 2))
  have hderiv : ∀ φ ∈ Ioo (0 : ℝ) π, HasDerivAt F ((A + B * cos φ)⁻¹) φ := by
    intro φ hφ
    have hhalf : φ / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2]⟩
    have hcos_pos : 0 < cos (φ / 2) := cos_pos_of_mem_Ioo hhalf
    have htan : HasDerivAt (fun x ↦ k * tan (x / 2))
        (k * (1 / cos (φ / 2) ^ 2 * (1 / 2))) φ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) φ := by
        simpa using (hasDerivAt_id φ).div_const 2
      exact ((hasDerivAt_tan hcos_pos.ne').comp φ h1).const_mul k
    have harctan : HasDerivAt (fun x ↦ (2 / c) * arctan (k * tan (x / 2)))
        ((2 / c) * ((1 + (k * tan (φ / 2)) ^ 2)⁻¹ * (k * (1 / cos (φ / 2) ^ 2 * (1 / 2))))) φ :=
      ((hasDerivAt_arctan' (k * tan (φ / 2))).comp φ htan).const_mul (2 / c)
    refine harctan.congr_deriv ?_
    have hk_sq : k ^ 2 = (A - B) / (A + B) := sq_sqrt (div_pos hAmB_pos hAB_pos).le
    have hkc : k / c = (A + B)⁻¹ := by
      have hc2 : c = √(A - B) * √(A + B) := by
        dsimp [c]
        rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, sqrt_mul hAmB_pos.le]
      have hk2 : k = √(A - B) / √(A + B) := sqrt_div hAmB_pos.le (A + B)
      rw [hk2, hc2]
      have hs1 : √(A - B) ≠ 0 := (sqrt_pos.mpr hAmB_pos).ne'
      have hs2 : √(A + B) ≠ 0 := (sqrt_pos.mpr hAB_pos).ne'
      field_simp
      rw [sq_sqrt hAB_pos.le]
    have htrig : (A + B) * (cos (φ / 2) ^ 2 + k ^ 2 * sin (φ / 2) ^ 2) = A + B * cos φ := by
      have hcos_double : cos φ = cos (φ / 2) ^ 2 - sin (φ / 2) ^ 2 := by
        calc
          cos φ = cos (2 * (φ / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero]
          _ = cos (φ / 2) ^ 2 - sin (φ / 2) ^ 2 := cos_two_mul' (φ / 2)
      have hpyth : cos (φ / 2) ^ 2 + sin (φ / 2) ^ 2 = 1 := cos_sq_add_sin_sq (φ / 2)
      rw [hk_sq]
      field_simp [hAB_pos.ne']
      rw [hcos_double]
      linear_combination A * hpyth
    have htan_def : tan (φ / 2) = sin (φ / 2) / cos (φ / 2) := tan_eq_sin_div_cos (φ / 2)
    have hsum_pos : 0 < cos (φ / 2) ^ 2 + k ^ 2 * sin (φ / 2) ^ 2 := by positivity
    rw [htan_def]
    calc
      (2 / c) * ((1 + (k * (sin (φ / 2) / cos (φ / 2))) ^ 2)⁻¹ *
          (k * (1 / cos (φ / 2) ^ 2 * (1 / 2))))
          = (k / c) / (cos (φ / 2) ^ 2 + k ^ 2 * sin (φ / 2) ^ 2) := by
        field_simp [hc_pos.ne', hcos_pos.ne', hsum_pos.ne']
      _ = ((A + B) * (cos (φ / 2) ^ 2 + k ^ 2 * sin (φ / 2) ^ 2))⁻¹ := by
        rw [hkc]
        field_simp [hAB_pos.ne', hsum_pos.ne']
      _ = (A + B * cos φ)⁻¹ := by rw [htrig]
  have hint : IntervalIntegrable (fun φ ↦ (A + B * cos φ)⁻¹) volume 0 π := by
    refine ContinuousOn.intervalIntegrable_of_Icc pi_pos.le ?_
    refine ContinuousOn.inv₀
      (continuousOn_const.add (continuousOn_const.mul continuous_cos.continuousOn)) ?_
    intro φ _
    have hcos_ge : -1 ≤ cos φ := neg_one_le_cos φ
    nlinarith
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt F 0 := by
      have htan0 : ContinuousAt (fun x : ℝ ↦ tan (x / 2)) 0 :=
        (hasDerivAt_tan (by simp)).continuousAt.comp (continuousAt_id.div_const 2)
      exact (continuous_arctan.continuousAt.comp
        (continuousAt_const.mul htan0)).const_mul (2 / c)
    have hF0 : F 0 = 0 := by simp [F]
    simpa [hF0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpi : Tendsto F (𝓝[<] π) (𝓝 (π / c)) := by
    have hhalf_tend : Tendsto (fun φ : ℝ ↦ φ / 2) (𝓝[<] π) (𝓝[<] (π / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuousAt_id.div_const 2).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with φ hφ
      exact div_lt_div_of_pos_right hφ two_pos
    have htan_top : Tendsto (fun φ : ℝ ↦ k * tan (φ / 2)) (𝓝[<] π) atTop :=
      (tendsto_tan_pi_div_two.comp hhalf_tend).const_mul_atTop hk_pos
    have harc_top : Tendsto (fun φ : ℝ ↦ arctan (k * tan (φ / 2))) (𝓝[<] π) (𝓝 (π / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan_top
    have hmul := harc_top.const_mul (2 / c)
    have hval : (2 / c) * (π / 2) = π / c := by field_simp [hc_pos.ne']
    simpa [F, hval] using hmul
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto pi_pos hderiv hint h0 hpi, sub_zero]

/-- Strict positivity of the Brandwein-Strawderman denominator `1 + r ^ 2 + 2 * r * α * cos φ`
for `α ∈ (0, 1)` and `r > 0`. -/
private lemma bsDenom_pos {α r : ℝ} (hα : α ∈ Ioo 0 1) (hr : 0 < r) (φ : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * α * cos φ := by
  have h1 : (1 - α) * (1 + r ^ 2) + α * (1 - r) ^ 2 + 2 * r * α * (1 + cos φ) =
      1 + r ^ 2 + 2 * r * α * cos φ := by ring
  have h2 : 0 < (1 - α) * (1 + r ^ 2) := mul_pos (sub_pos.mpr hα.2) (by positivity)
  have hα0 : 0 < α := hα.1
  have h3 : 0 ≤ α * (1 - r) ^ 2 := mul_nonneg hα0.le (sq_nonneg _)
  have h4 : 0 ≤ 2 * r * α * (1 + cos φ) :=
    mul_nonneg (by positivity) (by linarith [neg_one_le_cos φ])
  linarith

/-- Lower bound `1 - α ≤ 1 + r ^ 2 + 2 * r * α * cos φ` for `α ∈ (0, 1)` and `r > 0`. -/
private lemma one_sub_le_bsDenom {α r : ℝ} (hα : α ∈ Ioo 0 1) (hr : 0 < r) (φ : ℝ) :
    1 - α ≤ 1 + r ^ 2 + 2 * r * α * cos φ := by
  have hα0 : 0 < α := hα.1
  have h1 : (1 - α) + (1 - α) * r ^ 2 + α * (1 - r) ^ 2 + 2 * r * α * (1 + cos φ) =
      1 + r ^ 2 + 2 * r * α * cos φ := by ring
  have h2 : 0 ≤ (1 - α) * r ^ 2 := mul_nonneg (sub_pos.mpr hα.2).le (sq_nonneg _)
  have h3 : 0 ≤ α * (1 - r) ^ 2 := mul_nonneg hα0.le (sq_nonneg _)
  have h4 : 0 ≤ 2 * r * α * (1 + cos φ) :=
    mul_nonneg (by positivity) (by linarith [neg_one_le_cos φ])
  linarith

/-- Positivity of the full-period Brandwein-Strawderman auxiliary integral `H(α, r, π)`. -/
private lemma integral_H_nonneg_pi {α r : ℝ} (hα : α ∈ Ioo 0 1) (hr : 0 < r) :
    0 ≤ ∫ φ in (0 : ℝ)..π,
      r * (1 + (r / α) * cos φ) / (1 + r ^ 2 + 2 * r * α * cos φ) := by
  have hD_pos := bsDenom_pos hα hr
  have hid : ∀ φ : ℝ,
      r * (1 + (r / α) * cos φ) / (1 + r ^ 2 + 2 * r * α * cos φ) =
        (r / (2 * α ^ 2)) *
          (1 - (1 + r ^ 2 - 2 * α ^ 2) * (1 + r ^ 2 + 2 * r * α * cos φ)⁻¹) := by
    intro φ
    have hnum : r * (1 + r / α * cos φ) =
        (r / (2 * α ^ 2)) * ((1 + r ^ 2 + 2 * r * α * cos φ) - (1 + r ^ 2 - 2 * α ^ 2)) := by
      field_simp [hα.1.ne']
      ring
    rw [hnum, mul_div_assoc, sub_div, div_self (hD_pos φ).ne']
    rw [div_eq_mul_inv (1 + r ^ 2 - 2 * α ^ 2)]
  simp_rw [hid]
  have hint_inv : IntervalIntegrable (fun φ ↦ (1 + r ^ 2 + 2 * r * α * cos φ)⁻¹) volume 0 π := by
    refine ContinuousOn.intervalIntegrable_of_Icc pi_pos.le ?_
    refine ContinuousOn.inv₀
      (continuousOn_const.add (continuousOn_const.mul continuous_cos.continuousOn)) ?_
    intro φ _
    exact (hD_pos φ).ne'
  have hBA : 2 * r * α < 1 + r ^ 2 := by
    have h0 : 0 < (1 - α) * (1 + r ^ 2) + α * (1 - r) ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hα.2) (by positivity))
        (mul_nonneg hα.1.le (sq_nonneg _))
    linarith
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hint_inv.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_const_mul,
    integral_inv_add_mul_cos (mul_nonneg (mul_nonneg zero_le_two hr.le) hα.1.le) hBA]
  refine mul_nonneg (div_nonneg hr.le (by positivity)) ?_
  have hα0 : 0 < α := hα.1
  have hdisc : 0 < (1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2 := by
    have hfac : (1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2 =
        (1 + r ^ 2 - 2 * r * α) * (1 + r ^ 2 + 2 * r * α) := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hBA) (by positivity)
  have hsqrt_pos : 0 < √((1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2) := sqrt_pos.mpr hdisc
  have hle : 1 + r ^ 2 - 2 * α ^ 2 ≤ √((1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    have hdiff : (1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2 - (1 + r ^ 2 - 2 * α ^ 2) ^ 2 =
        4 * α ^ 2 * (1 - α ^ 2) := by ring
    have h1a : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    have hpos_diff : 0 ≤ 4 * α ^ 2 * (1 - α ^ 2) := mul_nonneg (by positivity) h1a
    linarith
  have hdiv_le : (1 + r ^ 2 - 2 * α ^ 2) / √((1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2) ≤ 1 :=
    (div_le_one hsqrt_pos).mpr hle
  have hrew : π - (1 + r ^ 2 - 2 * α ^ 2) * (π / √((1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2)) =
      π * (1 - (1 + r ^ 2 - 2 * α ^ 2) / √((1 + r ^ 2) ^ 2 - (2 * r * α) ^ 2)) := by ring
  rw [hrew]
  exact mul_nonneg pi_pos.le (sub_nonneg.mpr hdiv_le)

/-- Positivity of the truncated Brandwein-Strawderman auxiliary integral `H(α, r, φ₀)` for all
`φ₀ ∈ [0, π]`. -/
private lemma integral_H_nonneg {α r φ₀ : ℝ} (hα : α ∈ Ioo 0 1) (hr : 0 < r)
    (hφ₀ : φ₀ ∈ Icc 0 π) :
    0 ≤ ∫ φ in (0 : ℝ)..φ₀,
      r * (1 + (r / α) * cos φ) / (1 + r ^ 2 + 2 * r * α * cos φ) := by
  let h : ℝ → ℝ := fun φ ↦ r * (1 + (r / α) * cos φ) / (1 + r ^ 2 + 2 * r * α * cos φ)
  have hD_pos := bsDenom_pos hα hr
  have hh_cont : Continuous h := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun φ ↦ (hD_pos φ).ne'
  by_cases hsign : 0 ≤ 1 + (r / α) * cos φ₀
  · refine intervalIntegral.integral_nonneg hφ₀.1 fun φ hφ ↦ ?_
    have hcos : cos φ₀ ≤ cos φ :=
      antitoneOn_cos ⟨hφ.1, hφ.2.trans hφ₀.2⟩ hφ₀ hφ.2
    have hnum : 0 ≤ 1 + (r / α) * cos φ := by nlinarith [div_pos hr hα.1]
    exact div_nonneg (mul_nonneg hr.le hnum) (hD_pos φ).le
  · push Not at hsign
    have htail_neg : 0 ≤ ∫ φ in φ₀..π, (-h φ) := by
      refine intervalIntegral.integral_nonneg hφ₀.2 fun φ hφ ↦ ?_
      have hcos : cos φ ≤ cos φ₀ :=
        antitoneOn_cos hφ₀ ⟨hφ₀.1.trans hφ.1, hφ.2⟩ hφ.1
      have hnum : 1 + (r / α) * cos φ ≤ 0 := by nlinarith [div_pos hr hα.1]
      exact neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le hnum)
          (hD_pos φ).le)
    rw [intervalIntegral.integral_neg] at htail_neg
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) 0 φ₀)
      (hh_cont.intervalIntegrable (μ := volume) φ₀ π)
    have hpi := integral_H_nonneg_pi hα hr
    change 0 ≤ ∫ φ in (0 : ℝ)..π, h φ at hpi
    linarith

/-- Leibniz differentiation under the integral sign with a parameter-dependent upper endpoint. -/
private lemma hasDerivAt_integral_variable_upper {g g' : ℝ → ℝ → ℝ} {φ₀ : ℝ → ℝ}
    {r₀ φ₀' M δ : ℝ} (hδ : 0 < δ)
    (hg_cont : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Continuous (g r))
    (hg'_cont : Continuous (g' r₀))
    (hg_deriv : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ φ, HasDerivAt (fun x ↦ g x φ) (g' r φ) r)
    (hg'_bound : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ φ, ‖g' r φ‖ ≤ M)
    (hφ₀ : HasDerivAt φ₀ φ₀' r₀) :
    HasDerivAt (fun r ↦ ∫ φ in (0 : ℝ)..φ₀ r, g r φ)
      ((∫ φ in (0 : ℝ)..φ₀ r₀, g' r₀ φ) + g r₀ (φ₀ r₀) * φ₀') r₀ := by
  let b₀ := φ₀ r₀
  have hr₀ : r₀ ∈ Ioo (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hs : Ioo (r₀ - δ) (r₀ + δ) ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀.2
  have hF₁ : HasDerivAt (fun r ↦ ∫ φ in (0 : ℝ)..b₀, g r φ) (∫ φ in (0 : ℝ)..b₀, g' r₀ φ) r₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ M) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [hs] with r hr
      exact (hg_cont r hr).aestronglyMeasurable
    · exact (hg_cont r₀ hr₀).intervalIntegrable _ _
    · exact hg'_cont.aestronglyMeasurable
    · exact ae_of_all _ fun φ _ r hr ↦ hg'_bound r hr φ
    · exact ae_of_all _ fun φ _ r hr ↦ hg_deriv r hr φ
  have hF₂ : HasDerivAt (fun r ↦ ∫ φ in b₀..φ₀ r, g r₀ φ) (g r₀ b₀ * φ₀') r₀ := by
    have hbase := intervalIntegral.integral_hasDerivAt_right
      ((hg_cont r₀ hr₀).intervalIntegrable b₀ b₀)
      ((hg_cont r₀ hr₀).stronglyMeasurableAtFilter _ _) (hg_cont r₀ hr₀).continuousAt
    simpa [Function.comp_def, smul_eq_mul] using hbase.comp r₀ hφ₀
  let R : ℝ → ℝ := fun r ↦ ∫ φ in b₀..φ₀ r, (g r φ - g r₀ φ)
  have hR_bound : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ‖R r‖ ≤ M * ‖r - r₀‖ * |φ₀ r - b₀| := by
    intro r hr
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ ↦ ?_
    exact (convex_Ioo _ _).norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (hg_deriv x hx φ).differentiableAt)
      (fun x hx ↦ by rw [(hg_deriv x hx φ).deriv]; exact hg'_bound x hx φ)
      hr₀ hr
  have hR : HasDerivAt R 0 r₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hR0 : R r₀ = 0 := by simp [R]
    simp_rw [hR0, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt (fun x ↦ M * |φ₀ x - b₀|) r₀ :=
      continuousAt_const.mul ((hφ₀.continuousAt.sub continuousAt_const).abs)
    have hadd0 : Tendsto (fun h : ℝ ↦ r₀ + h) (𝓝 0) (𝓝 r₀) := by
      have h0 : r₀ + (0 : ℝ) = r₀ := add_zero r₀
      conv_rhs => rw [← h0]
      exact tendsto_const_nhds.add tendsto_id
    have htend : Tendsto (fun h : ℝ ↦ M * |φ₀ (r₀ + h) - b₀|) (𝓝 0) (𝓝 0) := by
      have h0 : M * |φ₀ r₀ - b₀| = 0 := by simp [b₀]
      have hc' := hcont.tendsto.comp hadd0
      rw [h0] at hc'
      exact hc'
    have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), M * |φ₀ (r₀ + h) - b₀| ≤ c :=
      ((tendsto_order.1 htend).2 c hc).mono fun _ h ↦ h.le
    have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), r₀ + h ∈ Ioo (r₀ - δ) (r₀ + δ) :=
      hadd0.eventually (Ioo_mem_nhds hr₀.1 hr₀.2)
    filter_upwards [hsmall, hmem] with h hh hmem'
    have h1 := hR_bound (r₀ + h) hmem'
    simp only [add_sub_cancel_left] at h1
    calc
      ‖R (r₀ + h) - 0‖ = ‖R (r₀ + h)‖ := by rw [sub_zero]
      _ ≤ M * ‖h‖ * |φ₀ (r₀ + h) - b₀| := h1
      _ = (M * |φ₀ (r₀ + h) - b₀|) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg h)
  have heq : (fun r ↦ ∫ φ in (0 : ℝ)..φ₀ r, g r φ) =ᶠ[𝓝 r₀]
      fun r ↦ (∫ φ in (0 : ℝ)..b₀, g r φ) + (∫ φ in b₀..φ₀ r, g r₀ φ) + R r := by
    filter_upwards [hs] with r hr
    have hi₁ := (hg_cont r hr).intervalIntegrable (μ := volume) 0 b₀
    have hi₂ := (hg_cont r hr).intervalIntegrable (μ := volume) b₀ (φ₀ r)
    have hi₃ := (hg_cont r₀ hr₀).intervalIntegrable (μ := volume) b₀ (φ₀ r)
    rw [add_assoc, ← intervalIntegral.integral_add hi₃ (hi₂.sub hi₃)]
    have hsum : (fun φ ↦ g r₀ φ + (g r φ - g r₀ φ)) = g r := by ext φ; ring
    rw [hsum, intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  have h1 := ((hF₁.add hF₂).add hR).congr_deriv (add_zero _)
  exact h1.congr_of_eventuallyEq heq

/-- Explicit integration-by-parts antiderivative identity for the step-function derivative. -/
private lemma hasDerivAt_bsAntideriv {α r : ℝ} (hα : α ∈ Ioo 0 1) (hr : 0 < r) (φ : ℝ) :
    HasDerivAt
      (fun ψ : ℝ ↦
        (1 / (2 * α)) * (1 + (r ^ 2 - 1) / (1 + r ^ 2 + 2 * r * α * cos ψ)) * sin ψ)
      (r * (1 + (r / α) * cos φ) / (1 + r ^ 2 + 2 * r * α * cos φ) -
        2 * r * sin φ ^ 2 * (1 + r * α * cos φ) / (1 + r ^ 2 + 2 * r * α * cos φ) ^ 2)
      φ := by
  let D : ℝ → ℝ := fun ψ ↦ 1 + r ^ 2 + 2 * r * α * cos ψ
  have hD0 : D φ ≠ 0 := (bsDenom_pos hα hr φ).ne'
  have hD_deriv : HasDerivAt D (-(2 * r * α * sin φ)) φ := by
    have hc := ((hasDerivAt_cos φ).const_mul (2 * r * α)).const_add (1 + r ^ 2)
    refine hc.congr_deriv ?_
    ring
  have hfrac : HasDerivAt (fun ψ ↦ (1 + (r ^ 2 - 1) / D ψ))
      ((r ^ 2 - 1) * (2 * r * α * sin φ) / (D φ) ^ 2) φ := by
    have hdiv := ((hasDerivAt_const φ (r ^ 2 - 1)).div hD_deriv hD0).const_add 1
    refine hdiv.congr_deriv ?_
    ring
  have hprod := (hfrac.const_mul (1 / (2 * α))).mul (hasDerivAt_sin φ)
  refine hprod.congr_deriv ?_
  have hα0 : α ≠ 0 := hα.1.ne'
  have hD0' : 1 + r ^ 2 + 2 * α * r * cos φ ≠ 0 := by
    convert hD0 using 1
    ring
  dsimp [D]
  field_simp [hD0, hD0', hα0]
  have hpyth : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  rw [hpyth]
  ring

/-- For `α ∈ (0, 1)` and threshold `w₀ : ℝ`, the step-function trigonometric integral is
monotone nondecreasing on `Ioi 0`. -/
theorem monotoneOn_J_step_of_lt_one {α : ℝ} (hα : α ∈ Ioo 0 1) (w₀ : ℝ) :
    MonotoneOn
      (fun r : ℝ ↦ ∫ φ in (0 : ℝ)..arccos (max (-1) (min 1 ((w₀ - 1 - r ^ 2) / (2 * r * α)))),
        r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos φ))
      (Ioi 0) := by
  let t₀ : ℝ → ℝ := fun r ↦ (w₀ - 1 - r ^ 2) / (2 * r * α)
  let φ₀ : ℝ → ℝ := fun r ↦ arccos (max (-1) (min 1 (t₀ r)))
  let g : ℝ → ℝ → ℝ := fun r φ ↦ r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos φ)
  let g' : ℝ → ℝ → ℝ :=
    fun r φ ↦ 2 * r * sin φ ^ 2 * (1 + r * α * cos φ) / (1 + r ^ 2 + 2 * r * α * cos φ) ^ 2
  let rt : ℝ := √(α ^ 2 + w₀ - 1)
  let S : Finset ℝ := {-α + rt, α + rt, α - rt}
  have hα0_pos : 0 < α := hα.1
  have ht₀_cont : ContinuousOn t₀ (Ioi 0) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    positivity
  have hφ₀_cont : ContinuousOn φ₀ (Ioi 0) :=
    continuous_arccos.comp_continuousOn
      (continuousOn_const.sup (continuousOn_const.inf ht₀_cont))
  have hf_cont : ContinuousOn (fun r ↦ ∫ φ in (0 : ℝ)..φ₀ r, g r φ) (Ioi 0) := by
    intro r₀ hr₀
    have hr₀_pos : 0 < r₀ := hr₀
    let gext : ℝ → ℝ → ℝ := fun r φ ↦ g (max r (r₀ / 2)) φ
    have hgext_cont : Continuous gext.uncurry := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
      have hmax : 0 < max p.1 (r₀ / 2) := lt_of_lt_of_le (half_pos hr₀_pos) (le_max_right _ _)
      exact (bsDenom_pos hα hmax p.2).ne'
    have hcont_comp : ContinuousWithinAt (fun r ↦ ∫ φ in (0 : ℝ)..φ₀ r, gext r φ) (Ioi 0) r₀ := by
      have hprim := (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
        (a₀ := 0) hgext_cont).continuousAt (x := (r₀, φ₀ r₀))
      exact hprim.tendsto.comp (continuousWithinAt_id.prodMk (hφ₀_cont r₀ hr₀))
    refine hcont_comp.congr_of_eventuallyEq ?_ (by simp [gext, le_of_lt (half_lt_self hr₀_pos)])
    have hnhds : Ioi (r₀ / 2) ∈ 𝓝[Ioi 0] r₀ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hr₀_pos))
    filter_upwards [hnhds] with r hr
    have hmax : max r (r₀ / 2) = r := max_eq_left (le_of_lt hr)
    simp [gext, hmax]
  refine monotoneOn_Ioi_of_continuousOn_of_hasDerivAt_nonneg_diff_finset hf_cont S ?_
  intro r₀ hr₀ hr₀S
  have hr₀_pos : 0 < r₀ := hr₀
  let δ : ℝ := r₀ / 2
  have hδ : 0 < δ := half_pos hr₀_pos
  have hg_cont : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Continuous (g r) := by
    intro r hr
    have hr_pos : 0 < r := by dsimp only [δ] at hr; linarith [hr.1]
    exact Continuous.div (by fun_prop) (by fun_prop) fun φ ↦ (bsDenom_pos hα hr_pos φ).ne'
  have hg'_cont : Continuous (g' r₀) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun φ ↦ ?_
    exact pow_ne_zero 2 (bsDenom_pos hα hr₀_pos φ).ne'
  have hg_deriv : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ φ, HasDerivAt (fun x ↦ g x φ) (g' r φ) r := by
    intro r hr φ
    have hr_pos : 0 < r := by dsimp only [δ] at hr; linarith [hr.1]
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 * sin φ ^ 2) (2 * r * sin φ ^ 2) r := by
      simpa using (hasDerivAt_pow 2 r).mul_const (sin φ ^ 2)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 + 2 * x * α * cos φ)
        (2 * r + 2 * α * cos φ) r := by
      have h1 := ((hasDerivAt_pow 2 r).const_add 1).add
        (((hasDerivAt_id r).const_mul 2).mul_const (α * cos φ))
      have h1' : (fun x : ℝ ↦ 1 + x ^ 2 + 2 * x * α * cos φ) =
          ((fun x ↦ 1 + x ^ 2) + fun y ↦ 2 * id y * (α * cos φ)) := by
        ext x; simp only [Pi.add_apply, id_eq]; ring
      rw [h1']
      refine h1.congr_deriv ?_
      ring
    have hD0 := (bsDenom_pos hα hr_pos φ).ne'
    refine (hnum.div hden hD0).congr_deriv ?_
    dsimp [g']
    field_simp [hD0]
    ring
  let M : ℝ := 2 * (r₀ + δ) * (1 + (r₀ + δ) * α) / (1 - α) ^ 2
  have hg'_bound : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ φ, ‖g' r φ‖ ≤ M := by
    intro r hr φ
    have hr_pos : 0 < r := by dsimp only [δ] at hr; linarith [hr.1]
    have hr_le : r ≤ r₀ + δ := hr.2.le
    have hD_lb : 1 - α ≤ 1 + r ^ 2 + 2 * r * α * cos φ := one_sub_le_bsDenom hα hr_pos φ
    have h1a : 0 < 1 - α := sub_pos.mpr hα.2
    have hD_sq : (1 - α) ^ 2 ≤ (1 + r ^ 2 + 2 * r * α * cos φ) ^ 2 :=
      pow_le_pow_left₀ h1a.le hD_lb 2
    have hnum_abs : |2 * r * sin φ ^ 2 * (1 + r * α * cos φ)| ≤
        2 * (r₀ + δ) * (1 + (r₀ + δ) * α) := by
      have hsin : sin φ ^ 2 ≤ 1 := sin_sq_le_one φ
      have hcos : |cos φ| ≤ 1 := abs_cos_le_one φ
      have h1 : |1 + r * α * cos φ| ≤ 1 + (r₀ + δ) * α := by
        calc
          |1 + r * α * cos φ| ≤ |1| + |r * α * cos φ| := abs_add_le _ _
          _ = 1 + r * α * |cos φ| := by
            rw [abs_one, abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos hα.1]
          _ ≤ 1 + r * α * 1 := by gcongr
          _ ≤ 1 + (r₀ + δ) * α := by nlinarith [hα.1]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r * sin φ ^ 2)]
      calc
        2 * r * sin φ ^ 2 * |1 + r * α * cos φ|
            ≤ 2 * (r₀ + δ) * 1 * (1 + (r₀ + δ) * α) := by
          gcongr
        _ = 2 * (r₀ + δ) * (1 + (r₀ + δ) * α) := by ring
    have hden_abs : |(1 + r ^ 2 + 2 * r * α * cos φ) ^ 2| =
        (1 + r ^ 2 + 2 * r * α * cos φ) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_div, hden_abs]
    exact div_le_div₀ (by positivity) hnum_abs (pow_pos h1a 2) hD_sq
  have ht₀_ne1 : t₀ r₀ ≠ 1 := by
    intro heq
    have h2rα : 2 * r₀ * α ≠ 0 := by positivity
    have hlin : w₀ - 1 - r₀ ^ 2 = 2 * r₀ * α := (div_eq_one_iff_eq h2rα).mp heq
    have hsq : (r₀ + α) ^ 2 = α ^ 2 + w₀ - 1 := by linarith
    have hrt : √(α ^ 2 + w₀ - 1) = r₀ + α := by
      rw [← hsq, sqrt_sq (by linarith [hα.1])]
    have hmem : r₀ ∈ S := by
      simp only [S, rt, Finset.mem_insert, Finset.mem_singleton]
      left
      linarith
    exact hr₀S hmem
  have ht₀_ne_neg1 : t₀ r₀ ≠ -1 := by
    intro heq
    have h2rα : 2 * r₀ * α ≠ 0 := by positivity
    have hlin : w₀ - 1 - r₀ ^ 2 = -(2 * r₀ * α) := by
      have h := (div_eq_iff h2rα).mp heq
      linarith
    have hsq : (r₀ - α) ^ 2 = α ^ 2 + w₀ - 1 := by linarith
    have hrt : √(α ^ 2 + w₀ - 1) = |r₀ - α| := by
      rw [← hsq, sqrt_sq_eq_abs]
    have hmem : r₀ ∈ S := by
      simp only [S, rt, Finset.mem_insert, Finset.mem_singleton]
      rcases abs_cases (r₀ - α) with ⟨habs, _⟩ | ⟨habs, _⟩
      · right; left; linarith
      · right; right; linarith
    exact hr₀S hmem
  rcases lt_trichotomy (t₀ r₀) 1 with ht1 | ht1 | ht1
  · rcases lt_trichotomy (t₀ r₀) (-1) with htn1 | htn1 | htn1
    · -- Regime `t₀ r₀ < -1`, so `φ₀ = π` near `r₀`
      have hnhds : ∀ᶠ r in 𝓝 r₀, t₀ r < -1 :=
        (ht₀_cont.continuousAt (Ioi_mem_nhds hr₀_pos)).eventually (Iio_mem_nhds htn1)
      have hφ₀_ev : φ₀ =ᶠ[𝓝 r₀] fun _ ↦ π := by
        filter_upwards [hnhds] with r hr
        have hmin : min 1 (t₀ r) = t₀ r := min_eq_right (by linarith)
        have hmax : max (-1) (t₀ r) = -1 := max_eq_left hr.le
        simp [φ₀, hmin, hmax]
      have hφ₀_deriv : HasDerivAt φ₀ 0 r₀ :=
        (hasDerivAt_const r₀ π).congr_of_eventuallyEq hφ₀_ev
      have hderiv := hasDerivAt_integral_variable_upper hδ hg_cont hg'_cont hg_deriv hg'_bound
        hφ₀_deriv
      have hφ₀_val : φ₀ r₀ = π := hφ₀_ev.eq_of_nhds
      rw [hφ₀_val, mul_zero, add_zero] at hderiv
      refine ⟨∫ φ in (0 : ℝ)..π, g' r₀ φ, hderiv, ?_⟩
      let F : ℝ → ℝ := fun ψ ↦
        (1 / (2 * α)) * (1 + (r₀ ^ 2 - 1) / (1 + r₀ ^ 2 + 2 * r₀ * α * cos ψ)) * sin ψ
      have hF_deriv : ∀ φ ∈ uIcc 0 π, HasDerivAt F
          (r₀ * (1 + (r₀ / α) * cos φ) / (1 + r₀ ^ 2 + 2 * r₀ * α * cos φ) - g' r₀ φ) φ :=
        fun φ _ ↦ hasDerivAt_bsAntideriv hα hr₀_pos φ
      have hH_cont : Continuous (fun φ ↦ r₀ * (1 + (r₀ / α) * cos φ) /
          (1 + r₀ ^ 2 + 2 * r₀ * α * cos φ)) :=
        Continuous.div (by fun_prop) (by fun_prop) fun φ ↦ (bsDenom_pos hα hr₀_pos φ).ne'
      have hF_int : IntervalIntegrable
          (fun φ ↦ r₀ * (1 + (r₀ / α) * cos φ) / (1 + r₀ ^ 2 + 2 * r₀ * α * cos φ) - g' r₀ φ)
          volume 0 π :=
        (hH_cont.sub hg'_cont).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
      have hF0 : F 0 = 0 := by simp [F]
      have hFpi : F π = 0 := by simp [F]
      rw [hF0, hFpi, sub_zero,
        intervalIntegral.integral_sub (hH_cont.intervalIntegrable _ _)
          (hg'_cont.intervalIntegrable _ _)] at hftc
      have hpi := integral_H_nonneg_pi hα hr₀_pos
      linarith
    · exact absurd htn1 ht₀_ne_neg1
    · -- Regime `-1 < t₀ r₀ < 1`, so `φ₀ r = arccos (t₀ r)` near `r₀`
      have ht_mem : t₀ r₀ ∈ Ioo (-1) 1 := ⟨htn1, ht1⟩
      have hnhds : ∀ᶠ r in 𝓝 r₀, t₀ r ∈ Ioo (-1) 1 :=
        (ht₀_cont.continuousAt (Ioi_mem_nhds hr₀_pos)).eventually (Ioo_mem_nhds htn1 ht1)
      have hφ₀_ev : φ₀ =ᶠ[𝓝 r₀] fun r ↦ arccos (t₀ r) := by
        filter_upwards [hnhds] with r hr
        simp [φ₀, min_eq_right hr.2.le, max_eq_right hr.1.le]
      have ht₀_deriv : HasDerivAt t₀ (-(r₀ + α * t₀ r₀) / (r₀ * α)) r₀ := by
        have h2rα : 2 * r₀ * α ≠ 0 := by positivity
        have hd := ((hasDerivAt_const r₀ (w₀ - 1)).sub (hasDerivAt_pow 2 r₀)).div
          (((hasDerivAt_id r₀).const_mul 2).mul_const α) h2rα
        refine hd.congr_deriv ?_
        dsimp [t₀]
        field_simp [hr₀_pos.ne', hα.1.ne']
        ring
      have hφ₀_deriv : HasDerivAt φ₀
          (-(1 / √(1 - t₀ r₀ ^ 2)) * (-(r₀ + α * t₀ r₀) / (r₀ * α))) r₀ :=
        ((hasDerivAt_arccos ht₀_ne_neg1 ht₀_ne1).comp r₀ ht₀_deriv).congr_of_eventuallyEq
          hφ₀_ev
      have hderiv := hasDerivAt_integral_variable_upper hδ hg_cont hg'_cont hg_deriv hg'_bound
        hφ₀_deriv
      let b₀ := φ₀ r₀
      have hb₀_eq : b₀ = arccos (t₀ r₀) := hφ₀_ev.eq_of_nhds
      have hcos_b₀ : cos b₀ = t₀ r₀ := by
        rw [hb₀_eq]
        exact cos_arccos htn1.le ht1.le
      have hsin_b₀ : sin b₀ = √(1 - t₀ r₀ ^ 2) := by
        rw [hb₀_eq]
        exact sin_arccos (t₀ r₀)
      have hsin_pos : 0 < sin b₀ := by
        rw [hsin_b₀]
        exact sqrt_pos.mpr (by nlinarith [htn1, ht1])
      let F : ℝ → ℝ := fun ψ ↦
        (1 / (2 * α)) * (1 + (r₀ ^ 2 - 1) / (1 + r₀ ^ 2 + 2 * r₀ * α * cos ψ)) * sin ψ
      have hbd_eq : g r₀ b₀ *
          (-(1 / √(1 - t₀ r₀ ^ 2)) * (-(r₀ + α * t₀ r₀) / (r₀ * α))) = F b₀ := by
        dsimp [g, F]
        rw [← hsin_b₀, hcos_b₀]
        have hD0 := (bsDenom_pos hα hr₀_pos b₀).ne'
        rw [hcos_b₀] at hD0
        have h1add : 1 + (r₀ ^ 2 - 1) / (1 + r₀ ^ 2 + 2 * r₀ * α * t₀ r₀) =
            2 * r₀ * (r₀ + α * t₀ r₀) / (1 + r₀ ^ 2 + 2 * r₀ * α * t₀ r₀) := by
          rw [one_add_div hD0]
          ring
        rw [h1add]
        have hα0 : α ≠ 0 := hα.1.ne'
        have hr0 : r₀ ≠ 0 := hr₀_pos.ne'
        have hs0 : sin b₀ ≠ 0 := hsin_pos.ne'
        have hD0' : 1 + r₀ ^ 2 + 2 * r₀ * α * t₀ r₀ ≠ 0 := hD0
        field_simp [hD0', hα0, hr0, hs0]
      have hF_deriv : ∀ φ ∈ uIcc 0 b₀, HasDerivAt F
          (r₀ * (1 + (r₀ / α) * cos φ) / (1 + r₀ ^ 2 + 2 * r₀ * α * cos φ) - g' r₀ φ) φ :=
        fun φ _ ↦ hasDerivAt_bsAntideriv hα hr₀_pos φ
      have hH_cont : Continuous (fun φ ↦ r₀ * (1 + (r₀ / α) * cos φ) /
          (1 + r₀ ^ 2 + 2 * r₀ * α * cos φ)) :=
        Continuous.div (by fun_prop) (by fun_prop) fun φ ↦ (bsDenom_pos hα hr₀_pos φ).ne'
      have hF_int : IntervalIntegrable
          (fun φ ↦ r₀ * (1 + (r₀ / α) * cos φ) / (1 + r₀ ^ 2 + 2 * r₀ * α * cos φ) - g' r₀ φ)
          volume 0 b₀ :=
        (hH_cont.sub hg'_cont).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0, sub_zero,
        intervalIntegral.integral_sub (hH_cont.intervalIntegrable _ _)
          (hg'_cont.intervalIntegrable _ _)] at hftc
      have hderiv_val :
          (∫ φ in (0 : ℝ)..b₀, g' r₀ φ) +
            g r₀ b₀ * (-(1 / √(1 - t₀ r₀ ^ 2)) * (-(r₀ + α * t₀ r₀) / (r₀ * α))) =
          ∫ φ in (0 : ℝ)..b₀,
            r₀ * (1 + (r₀ / α) * cos φ) / (1 + r₀ ^ 2 + 2 * r₀ * α * cos φ) := by
        rw [hbd_eq]
        linarith
      rw [show φ₀ r₀ = b₀ from rfl, hderiv_val] at hderiv
      refine ⟨_, hderiv, integral_H_nonneg hα hr₀_pos ?_⟩
      exact ⟨arccos_nonneg _, arccos_le_pi _⟩
  · exact absurd ht1 ht₀_ne1
  · -- Regime `1 < t₀ r₀`, so `φ₀ = 0` near `r₀`
    have hnhds : ∀ᶠ r in 𝓝 r₀, 1 < t₀ r :=
      (ht₀_cont.continuousAt (Ioi_mem_nhds hr₀_pos)).eventually (Ioi_mem_nhds ht1)
    have hev0 : (fun r ↦ ∫ φ in (0 : ℝ)..φ₀ r, g r φ) =ᶠ[𝓝 r₀] 0 := by
      filter_upwards [hnhds] with r hr
      have hmin : min 1 (t₀ r) = 1 := min_eq_left hr.le
      simp [φ₀, hmin]
    exact ⟨0, (hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq hev0, le_rfl⟩

/-- Uniform bound `0 ≤ r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos φ) ≤ 1` for `α ∈ [-1, 1]`
and `r : ℝ`. -/
private lemma bsKernel_le_one {α r φ : ℝ} (hα : α ^ 2 ≤ 1) :
    0 ≤ r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos φ) ∧
      r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos φ) ≤ 1 := by
  have hden : 0 ≤ 1 + r ^ 2 + 2 * r * α * cos φ := by
    have hcos : (α * cos φ) ^ 2 ≤ 1 := by
      rw [mul_pow]
      nlinarith [sq_nonneg α, cos_sq_le_one φ]
    have hid : 1 + r ^ 2 + 2 * r * α * cos φ =
        (1 + r * α * cos φ) ^ 2 + r ^ 2 * (1 - (α * cos φ) ^ 2) := by
      ring
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcos))
  have hnum : 0 ≤ r ^ 2 * sin φ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨div_nonneg hnum hden, ?_⟩
  rcases eq_or_lt_of_le hden with h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos]
    have hdiff : (1 + r ^ 2 + 2 * r * α * cos φ) - r ^ 2 * sin φ ^ 2 =
        (1 + r * α * cos φ) ^ 2 + r ^ 2 * (1 - α ^ 2) * cos φ ^ 2 := by
      have hpyth : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
      rw [hpyth]
      ring
    have hdiff_nn : 0 ≤ (1 + r ^ 2 + 2 * r * α * cos φ) - r ^ 2 * sin φ ^ 2 := by
      rw [hdiff]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hα))
        (sq_nonneg _))
    linarith

/-- Limiting case `α = 1` of `monotoneOn_J_step_of_lt_one`, obtained via dominated convergence as
`α → 1⁻`. -/
theorem monotoneOn_J_step_one (w₀ : ℝ) :
    MonotoneOn
      (fun r : ℝ ↦ ∫ φ in (0 : ℝ)..arccos (max (-1) (min 1 ((w₀ - 1 - r ^ 2) / (2 * r)))),
        r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * cos φ))
      (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  let αseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hαseq_mem : ∀ n : ℕ, αseq n ∈ Ioo (0 : ℝ) 1 := by
    intro n
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hαseq_tend : Tendsto αseq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [αseq] using tendsto_const_nhds.sub h0
  have hlim : ∀ r : ℝ, 0 < r → Tendsto
      (fun n : ℕ ↦ ∫ φ in (0 : ℝ)..arccos (max (-1) (min 1 ((w₀ - 1 - r ^ 2) / (2 * r * αseq n)))),
        r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * αseq n * cos φ))
      atTop
      (𝓝 (∫ φ in (0 : ℝ)..arccos (max (-1) (min 1 ((w₀ - 1 - r ^ 2) / (2 * r)))),
        r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * cos φ))) := by
    intro r hr
    let φ₀ : ℝ → ℝ := fun α ↦ arccos (max (-1) (min 1 ((w₀ - 1 - r ^ 2) / (2 * r * α))))
    let F : ℕ → ℝ → ℝ := fun n φ ↦
      (Iio (φ₀ (αseq n))).indicator
        (fun ψ ↦ r ^ 2 * sin ψ ^ 2 / (1 + r ^ 2 + 2 * r * αseq n * cos ψ)) φ
    let f : ℝ → ℝ := fun φ ↦
      (Iio (φ₀ 1)).indicator (fun ψ ↦ r ^ 2 * sin ψ ^ 2 / (1 + r ^ 2 + 2 * r * cos ψ)) φ
    have heq_int : ∀ α ∈ Ioc (0 : ℝ) 1,
        (∫ φ in (0 : ℝ)..φ₀ α, r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos φ)) =
          ∫ φ in Ioo (0 : ℝ) π,
            (Iio (φ₀ α)).indicator (fun ψ ↦ r ^ 2 * sin ψ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos ψ))
              φ := by
      intro α _
      have h0le : 0 ≤ φ₀ α := arccos_nonneg _
      have hlepi : φ₀ α ≤ π := arccos_le_pi _
      have hinter : Ioo (0 : ℝ) π ∩ Iio (φ₀ α) = Ioo 0 (φ₀ α) := by
        ext φ
        simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_of_lt_of_le h2 hlepi⟩, h2⟩⟩
      rw [intervalIntegral.integral_of_le h0le, integral_Ioc_eq_integral_Ioo,
        ← hinter, ← setIntegral_indicator measurableSet_Iio]
    have hF_eq : ∀ n : ℕ,
        (∫ φ in (0 : ℝ)..φ₀ (αseq n),
          r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * αseq n * cos φ)) =
        ∫ φ in Ioo (0 : ℝ) π, F n φ := fun n ↦
      heq_int (αseq n) ⟨(hαseq_mem n).1, (hαseq_mem n).2.le⟩
    have hf_eq :
        (∫ φ in (0 : ℝ)..arccos (max (-1) (min 1 ((w₀ - 1 - r ^ 2) / (2 * r)))),
          r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * cos φ)) =
        ∫ φ in Ioo (0 : ℝ) π, f φ := by
      have h := heq_int 1 ⟨zero_lt_one, le_rfl⟩
      simpa [φ₀, f] using h
    rw [hf_eq]
    have hF_tend : Tendsto (fun n ↦ ∫ φ in Ioo (0 : ℝ) π, F n φ) atTop
        (𝓝 (∫ φ in Ioo (0 : ℝ) π, f φ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro n
        refine (Measurable.indicator ?_ measurableSet_Iio).aestronglyMeasurable
        fun_prop
      · exact integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := eNorm_lt_top.ne)
      · intro n
        filter_upwards with φ
        have hαsq : (αseq n) ^ 2 ≤ 1 := by
          have hmem := hαseq_mem n
          nlinarith [hmem.1, hmem.2]
        have hbd := bsKernel_le_one (r := r) (φ := φ) hαsq
        by_cases hφ : φ ∈ Iio (φ₀ (αseq n))
        · dsimp [F]
          rw [indicator_of_mem hφ]
          exact abs_le.mpr ⟨by linarith [hbd.1], hbd.2⟩
        · simp [F, hφ]
      · have hae : ∀ᵐ φ ∂volume.restrict (Ioo (0 : ℝ) π), φ ∈ Ioo (0 : ℝ) π ∧ φ ≠ φ₀ 1 :=
          (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae (volume.ae_ne (φ₀ 1)))
        filter_upwards [hae] with φ ⟨hφ_Ioo, hφ_ne⟩
        have hcos_lt : cos φ < 1 := by
          have := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨hφ_Ioo.1.le, hφ_Ioo.2.le⟩ hφ_Ioo.1
          simpa using this
        have hcos_gt : -1 < cos φ := by
          have := strictAntiOn_cos ⟨hφ_Ioo.1.le, hφ_Ioo.2.le⟩ (right_mem_Icc.mpr pi_pos.le) hφ_Ioo.2
          simpa using this
        have hD1_pos : 0 < 1 + r ^ 2 + 2 * r * 1 * cos φ := by
          have hid : 1 + r ^ 2 + 2 * r * 1 * cos φ = (1 - r) ^ 2 + 2 * r * (1 + cos φ) := by ring
          rw [hid]
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (by linarith))
        have hφ₀_cont : ContinuousAt φ₀ 1 := by
          refine (continuous_arccos.continuousAt.comp
            (continuousAt_const.max (continuousAt_const.min ?_)))
          refine ContinuousAt.div continuousAt_const ?_ (by positivity)
          exact (continuousAt_const.mul continuousAt_id)
        have hφ₀_tend : Tendsto (fun n : ℕ ↦ φ₀ (αseq n)) atTop (𝓝 (φ₀ 1)) :=
          hφ₀_cont.tendsto.comp hαseq_tend
        have hkern_tend : Tendsto
            (fun n : ℕ ↦ r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * αseq n * cos φ))
            atTop (𝓝 (r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * cos φ))) := by
          have hden : Tendsto (fun n : ℕ ↦ 1 + r ^ 2 + 2 * r * αseq n * cos φ)
              atTop (𝓝 (1 + r ^ 2 + 2 * r * 1 * cos φ)) :=
            tendsto_const_nhds.add ((tendsto_const_nhds.mul hαseq_tend).mul_const _)
          simp_rw [div_eq_mul_inv]
          simpa only [mul_one] using tendsto_const_nhds.mul (hden.inv₀ hD1_pos.ne')
        rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
        · have hev : ∀ᶠ n in atTop, φ < φ₀ (αseq n) :=
            (tendsto_order.1 hφ₀_tend).1 φ hlt
          have hF_ev : (fun n ↦ F n φ) =ᶠ[atTop] fun n ↦
              r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * αseq n * cos φ) := by
            filter_upwards [hev] with n hn
            simp [F, hn]
          simpa [f, hlt] using hkern_tend.congr' hF_ev.symm
        · have hev : ∀ᶠ n in atTop, φ₀ (αseq n) < φ :=
            (tendsto_order.1 hφ₀_tend).2 φ hgt
          have hF_ev : (fun n ↦ F n φ) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hev] with n hn
            simp [F, not_lt.mpr hn.le]
          simpa [f, not_lt.mpr hgt.le] using tendsto_const_nhds.congr' hF_ev.symm
    exact hF_tend.congr fun n ↦ (hF_eq n).symm
  refine le_of_tendsto_of_tendsto' (hlim r₁ hr₁) (hlim r₂ hr₂) fun n ↦ ?_
  exact monotoneOn_J_step_of_lt_one (hαseq_mem n) w₀ hr₁ hr₂ hr₁₂

/-- Positivity and linear lower bound `2 * r * α * (1 + s) ≤ 1 + r ^ 2 + 2 * r * α * s` for
`α ∈ (0, 1]`, `r > 0`, and `s ∈ (-1, 1)`. -/
theorem bsDenom_s_pos {α r s : ℝ} (hα : α ∈ Ioc 0 1) (hr : 0 < r)
    (hs : s ∈ Ioo (-1) 1) :
    2 * r * α * (1 + s) ≤ 1 + r ^ 2 + 2 * r * α * s ∧ 0 < 1 + r ^ 2 + 2 * r * α * s := by
  have hα0 : 0 < α := hα.1
  have hid : 1 + r ^ 2 + 2 * r * α * s =
      (1 - r * α) ^ 2 + r ^ 2 * (1 - α ^ 2) + 2 * r * α * (1 + s) := by ring
  have h1a : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hrem : 0 ≤ (1 - r * α) ^ 2 + r ^ 2 * (1 - α ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) h1a)
  have hpos : 0 < 2 * r * α * (1 + s) := by
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    positivity
  exact ⟨by linarith, by linarith⟩

/-- Integrability of `s ↦ √(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s))` on `(-1, 1)` for
all `α ∈ (0, 1]` and `r > 0`. -/
theorem integrableOn_sqrt_one_sub_sq_div_bsDenom {α r : ℝ} (hα : α ∈ Ioc 0 1) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ √(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)))
      (Ioo (-1) 1) := by
  have hpow_int : IntervalIntegrable
      (fun s : ℝ ↦ |s - (-1 : ℝ)| ^ (-(1 / 2 : ℝ)) * |s - 1| ^ (1 / 2 : ℝ)) volume (-1) 1 :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by norm_num) (by norm_num)
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ (r / (2 * α)) * (|s - (-1 : ℝ)| ^ (-(1 / 2 : ℝ)) * |s - 1| ^ (1 / 2 : ℝ)))
      (Ioo (-1) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hpow_int).const_mul _
  refine hdom_int.mono'
    (((continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable.mul
      (measurable_const.div (by fun_prop))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hD := bsDenom_s_pos hα hr hs
  have hs1 : 0 < 1 + s := by linarith [hs.1]
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hα0 : 0 < α := hα.1
  have hnn : 0 ≤ √(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)) :=
    mul_nonneg (sqrt_nonneg _) (div_nonneg (sq_nonneg _) hD.2.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle1 : √(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)) ≤
      √(1 - s ^ 2) * (r ^ 2 / (2 * r * α * (1 + s))) := by
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hD.1
  refine hle1.trans_eq ?_
  have hsq : √(1 - s ^ 2) = √(1 + s) * √(1 - s) := by
    rw [show 1 - s ^ 2 = (1 + s) * (1 - s) by ring, sqrt_mul hs1.le]
  have hsqrt1 : √(1 + s) / (1 + s) = |s - (-1 : ℝ)| ^ (-(1 / 2 : ℝ)) := by
    have habs : |s - (-1 : ℝ)| = 1 + s := by rw [sub_neg_eq_add, add_comm, abs_of_pos hs1]
    calc
      √(1 + s) / (1 + s) = √(1 + s) / (√(1 + s) * √(1 + s)) := by rw [mul_self_sqrt hs1.le]
      _ = (√(1 + s))⁻¹ := by rw [div_mul_cancel_left₀ (sqrt_pos.mpr hs1).ne']
      _ = |s - (-1 : ℝ)| ^ (-(1 / 2 : ℝ)) := by rw [habs, sqrt_eq_rpow, rpow_neg hs1.le]
  have hsqrt2 : √(1 - s) = |s - 1| ^ (1 / 2 : ℝ) := by
    have habs : |s - 1| = 1 - s := by rw [abs_of_neg (by linarith [hs.2]), neg_sub]
    rw [habs, sqrt_eq_rpow]
  rw [hsq]
  calc
    √(1 + s) * √(1 - s) * (r ^ 2 / (2 * r * α * (1 + s)))
        = (r / (2 * α)) * ((√(1 + s) / (1 + s)) * √(1 - s)) := by
      field_simp [hr.ne', hα0.ne', hs1.ne']
    _ = (r / (2 * α)) * (|s - (-1 : ℝ)| ^ (-(1 / 2 : ℝ)) * |s - 1| ^ (1 / 2 : ℝ)) := by
      rw [hsqrt1, hsqrt2]

/-- Change of variables `s = cos φ` turning the `s`-integral on `(-1, 1)` with cutoff `t₀ < s`
into the `φ`-integral on `0..arccos (max (-1) (min 1 t₀))`. -/
theorem integral_J_step_cos_subst (α r t₀ : ℝ) :
    (∫ s in Ioo (-1 : ℝ) 1,
        (if t₀ < s then (1 : ℝ) else 0) * (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)))) =
      ∫ φ in (0 : ℝ)..arccos (max (-1) (min 1 t₀)),
        r ^ 2 * sin φ ^ 2 / (1 + r ^ 2 + 2 * r * α * cos φ) := by
  let g : ℝ → ℝ := fun s ↦
    (if t₀ < s then (1 : ℝ) else 0) * (√(1 - s ^ 2) * (r ^ 2 / (1 + r ^ 2 + 2 * r * α * s)))
  let φ₀ : ℝ := arccos (max (-1) (min 1 t₀))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g)
    (a := 0) (b := π) (f := cos) (f' := fun φ ↦ -sin φ)
    continuous_cos.continuousOn
    (fun φ _ ↦ hasDerivAt_cos φ)
    (fun φ hφ ↦ by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at hφ
      exact neg_nonpos.mpr (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le)
  rw [cos_zero, cos_pi, intervalIntegral.integral_symm (-1) 1,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at hsub
  simp_rw [mul_neg, intervalIntegral.integral_neg] at hsub
  have hg_eq : (∫ s in Ioo (-1 : ℝ) 1, g s) = ∫ φ in (0 : ℝ)..π, g (cos φ) * sin φ := by
    simpa [Function.comp_apply] using neg_inj.mp hsub.symm
  rw [hg_eq]
  have h0le : 0 ≤ φ₀ := arccos_nonneg _
  have hlepi : φ₀ ≤ π := arccos_le_pi _
  have hinter : Ioo (0 : ℝ) π ∩ Iio φ₀ = Ioo 0 φ₀ := by
    ext φ
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_of_lt_of_le h2 hlepi⟩, h2⟩⟩
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le h0le, integral_Ioc_eq_integral_Ioo,
    ← hinter, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
  have hsin_nn : 0 ≤ sin φ := sin_nonneg_of_mem_Icc ⟨hφ.1.le, hφ.2.le⟩
  have hsqrt_cos : √(1 - cos φ ^ 2) * sin φ = sin φ ^ 2 := by
    have hpyth : 1 - cos φ ^ 2 = sin φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
    rw [hpyth, sqrt_sq hsin_nn, sq]
  have hcut : t₀ < cos φ ↔ φ ∈ Iio φ₀ := by
    rw [mem_Iio]
    by_cases ht_ge : 1 ≤ t₀
    · have hmin : min 1 t₀ = 1 := min_eq_left ht_ge
      have hφ₀_0 : φ₀ = 0 := by simp [φ₀, hmin]
      have hcos_lt : cos φ < 1 := by
        simpa using strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨hφ.1.le, hφ.2.le⟩ hφ.1
      rw [hφ₀_0]
      constructor
      · intro hlt; linarith
      · intro hlt; linarith [hφ.1]
    · push Not at ht_ge
      by_cases ht_le : t₀ ≤ -1
      · have hmin : min 1 t₀ = t₀ := min_eq_right ht_ge.le
        have hmax : max (-1) t₀ = -1 := max_eq_left ht_le
        have hφ₀_pi : φ₀ = π := by simp [φ₀, hmin, hmax]
        have hcos_gt : -1 < cos φ := by
          simpa using strictAntiOn_cos ⟨hφ.1.le, hφ.2.le⟩ (right_mem_Icc.mpr pi_pos.le) hφ.2
        rw [hφ₀_pi]
        exact ⟨fun _ ↦ hφ.2, fun _ ↦ by linarith⟩
      · push Not at ht_le
        have hmin : min 1 t₀ = t₀ := min_eq_right ht_ge.le
        have hmax : max (-1) t₀ = t₀ := max_eq_right ht_le.le
        have hφ₀_eq : φ₀ = arccos t₀ := by simp [φ₀, hmin, hmax]
        have hφ₀_mem : φ₀ ∈ Icc 0 π := ⟨h0le, hlepi⟩
        have hcos_φ₀ : cos φ₀ = t₀ := by rw [hφ₀_eq]; exact cos_arccos ht_le.le ht_ge.le
        rw [← hcos_φ₀]
        exact strictAntiOn_cos.lt_iff_gt hφ₀_mem ⟨hφ.1.le, hφ.2.le⟩
  by_cases hmem : φ ∈ Iio φ₀
  · have ht : t₀ < cos φ := hcut.mpr hmem
    dsimp [g]
    rw [indicator_of_mem hmem, ite_eq_left ht, one_mul, mul_assoc, mul_comm (r ^ 2 / _),
      ← mul_assoc, hsqrt_cos]
    ring
  · have ht : ¬(t₀ < cos φ) := mt hcut.mp hmem
    dsimp [g]
    rw [indicator_of_notMem hmem, ite_eq_right ht, zero_mul, zero_mul]

end Helpers

end Papers.arxiv_2102_13083

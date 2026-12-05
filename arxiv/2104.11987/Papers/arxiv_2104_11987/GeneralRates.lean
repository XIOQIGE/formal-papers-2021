module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_11987.Foundations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Value Convergence Rates for (TRIGS) Dynamics

This module develops the Lyapunov convergence-rate analysis for the Tikhonov-regularized inertial
gradient system (TRIGS)
$$\ddot{x}(t) + \delta \sqrt{\varepsilon(t)}\, \dot{x}(t) + \nabla f(x(t))
  + \varepsilon(t)\, x(t) = 0$$
on an arbitrary complete real Hilbert space `H` for general vanishing regularization schedules
`ε : ℝ → ℝ` satisfying the controlled decay condition `(CD)_K`, together with the polynomial
specializations `ε(t) = c / t^2` (`α > 3`) and `ε(t) = 1 / t^r` (`0 < r < 2`, in particular
`2 / 3 < r < 2`).

## Main declarations

* Controlled decay parameters and integrating factor:
  `Papers.«arxiv-2104.11987».IsAdmissibleCDParam`,
  `Papers.«arxiv-2104.11987».isAdmissibleCDParam_def`,
  `Papers.«arxiv-2104.11987».isAdmissibleCDParam_iff`,
  `Papers.«arxiv-2104.11987».IsAdmissibleCDParam.half_lt`,
  `Papers.«arxiv-2104.11987».IsAdmissibleCDParam.lt_delta`,
  `Papers.«arxiv-2104.11987».IsAdmissibleCDParam.pos`,
  `Papers.«arxiv-2104.11987».IsAdmissibleCDParam.quad_nonpos`,
  `Papers.«arxiv-2104.11987».IsAdmissibleCDParam.min_pos`,
  `Papers.«arxiv-2104.11987».exists_isAdmissibleCDParam`,
  `Papers.«arxiv-2104.11987».HasControlledDecay`,
  `Papers.«arxiv-2104.11987».hasControlledDecay_def`,
  `Papers.«arxiv-2104.11987».hasControlledDecay_iff`,
  `Papers.«arxiv-2104.11987».HasControlledDecay.deriv_nonpos`,
  `Papers.«arxiv-2104.11987».HasControlledDecay.continuousOn_eps`,
  `Papers.«arxiv-2104.11987».trigsMu`, `Papers.«arxiv-2104.11987».trigsMu_def`,
  `Papers.«arxiv-2104.11987».trigsMu_apply`, `Papers.«arxiv-2104.11987».trigsMu_nonneg`,
  `Papers.«arxiv-2104.11987».continuousOn_trigsMu`,
  `Papers.«arxiv-2104.11987».trigsFactor`, `Papers.«arxiv-2104.11987».trigsFactor_def`,
  `Papers.«arxiv-2104.11987».trigsFactor_apply`, `Papers.«arxiv-2104.11987».trigsFactor_pos`,
  `Papers.«arxiv-2104.11987».trigsFactor_self`, `Papers.«arxiv-2104.11987».trigsFactor_eq`,
  `Papers.«arxiv-2104.11987».continuousOn_trigsFactor`,
  `Papers.«arxiv-2104.11987».monotoneOn_trigsFactor`,
  `Papers.«arxiv-2104.11987».hasDerivAt_trigsFactor`,
  `Papers.«arxiv-2104.11987».trigs_controlled_decay_lower_bound`.
* General Lyapunov differential inequalities and convergence rates:
  `Papers.«arxiv-2104.11987».trigsLyapunov`, `Papers.«arxiv-2104.11987».trigsLyapunov_def`,
  `Papers.«arxiv-2104.11987».trigsLyapunov_apply`,
  `Papers.«arxiv-2104.11987».trigs_lyapunov_deriv_le`,
  `Papers.«arxiv-2104.11987».trigs_shifted_energy_deriv_le`,
  `Papers.«arxiv-2104.11987».trigs_general_energy_rate`,
  `Papers.«arxiv-2104.11987».trigs_general_value_rate`,
  `Papers.«arxiv-2104.11987».trigs_general_factor_tendsto_atTop`,
  `Papers.«arxiv-2104.11987».trigs_general_value_tendsto_min`.
* Polynomial schedules `ε(t) = c / t^2` and `ε(t) = 1 / t^r`:
  `Papers.«arxiv-2104.11987».hasControlledDecay_inv_rpow`,
  `Papers.«arxiv-2104.11987».trigs_inv_sq_value_rate`,
  `Papers.«arxiv-2104.11987».trigs_inv_rpow_value_rate_sharp`,
  `Papers.«arxiv-2104.11987».trigs_inv_rpow_value_rate`.

## Source correspondence

* `main.tex` (`arXiv:2104.11987v1`, Sections 2.2–2.3):
  - Controlled decay property `(CD)_K`: `Papers.«arxiv-2104.11987».IsAdmissibleCDParam`,
    `Papers.«arxiv-2104.11987».HasControlledDecay`,
    `Papers.«arxiv-2104.11987».exists_isAdmissibleCDParam`,
    `Papers.«arxiv-2104.11987».hasControlledDecay_inv_rpow`.
  - `\label{RateConvergenceResult-a}`, `\label{basic-Lyap}`, `\label{forgronwal1-b}`,
    `\label{Basic1}`, `\label{energyrate}`, `\label{valuerate}`:
    `Papers.«arxiv-2104.11987».trigsMu`, `Papers.«arxiv-2104.11987».trigsFactor`,
    `Papers.«arxiv-2104.11987».trigsLyapunov`,
    `Papers.«arxiv-2104.11987».trigs_lyapunov_deriv_le`,
    `Papers.«arxiv-2104.11987».trigs_general_energy_rate`,
    `Papers.«arxiv-2104.11987».trigs_general_value_rate`.
  - `\label{strforgronwal1}` (reusable shifted energy differential inequality):
    `Papers.«arxiv-2104.11987».trigs_shifted_energy_deriv_le`.
  - `\label{formepsilon}`, `\label{formeps}`:
    `Papers.«arxiv-2104.11987».trigs_controlled_decay_lower_bound`.
  - `\label{gen_cor_1}`, `\label{rem_min_1}`, `\label{rem_min_2}`:
    `Papers.«arxiv-2104.11987».trigsFactor_eq`,
    `Papers.«arxiv-2104.11987».trigs_general_factor_tendsto_atTop`,
    `Papers.«arxiv-2104.11987».trigs_general_value_tendsto_min`.
  - `\label{RateConvergenceResult-b}`: `Papers.«arxiv-2104.11987».trigs_inv_sq_value_rate`.
  - `\label{RateConvergenceResult-bb}`: `Papers.«arxiv-2104.11987».trigs_inv_rpow_value_rate_sharp`,
    `Papers.«arxiv-2104.11987».trigs_inv_rpow_value_rate`.

## Formalization notes

None (all theorem statements hold unconditionally as stated; for `ε(t) = c / t^2` with `α > 3` and
arbitrary `c > 0`, `trigs_inv_sq_value_rate` is proved directly for all `c > 0`—covering even
the regime `α - 1 ≤ c < α ^ 2 / 4` where `(CD)_K` does not directly apply to `c / t^2`—and for
`ε(t) = 1 / t^r` with `0 < r < 2`, the weighted integral yields the sharper rate `O(1 / t^r)` in
`trigs_inv_rpow_value_rate_sharp`, which directly implies `O(1 / t^(3r / 2 - 1))` in
`trigs_inv_rpow_value_rate`).
-/

public section

namespace Papers.arxiv_2104_11987

open Asymptotics Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Controlled decay property `(CD)_K` and integrating factor -/

section ControlledDecay

/-- Admissibility condition on the Lyapunov parameter `K` relative to the damping parameter `δ > 0`
in the controlled decay property `(CD)_K`:
* `δ / 2 < K < δ` when `δ ≤ 2`, and
* `(δ + √(δ² - 4)) / 2 < K < δ` when `δ > 2`. -/
def IsAdmissibleCDParam (δ K : ℝ) : Prop :=
  K < δ ∧ (δ ≤ 2 → δ / 2 < K) ∧ (2 < δ → (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < K)

/-- Definitional characterization of `IsAdmissibleCDParam`. -/
theorem isAdmissibleCDParam_def (δ K : ℝ) :
    IsAdmissibleCDParam δ K ↔
      K < δ ∧ (δ ≤ 2 → δ / 2 < K) ∧ (2 < δ → (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < K) :=
  Iff.rfl

/-- Simp characterization of `IsAdmissibleCDParam`. -/
@[simp, grind =]
theorem isAdmissibleCDParam_iff {δ K : ℝ} :
    IsAdmissibleCDParam δ K ↔
      K < δ ∧ (δ ≤ 2 → δ / 2 < K) ∧ (2 < δ → (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < K) :=
  Iff.rfl

/-- Every admissible parameter `K` satisfies `K < δ`. -/
theorem IsAdmissibleCDParam.lt_delta {δ K : ℝ} (hK : IsAdmissibleCDParam δ K) : K < δ :=
  hK.1

/-- Every admissible parameter `K` satisfies `δ / 2 < K`. -/
theorem IsAdmissibleCDParam.half_lt {δ K : ℝ} (hK : IsAdmissibleCDParam δ K) : δ / 2 < K := by
  by_cases hδ2 : δ ≤ 2
  · exact hK.2.1 hδ2
  · push Not at hδ2
    linarith [hK.2.2 hδ2, Real.sqrt_nonneg (δ ^ 2 - 4)]

/-- For `δ > 0`, every admissible parameter `K` is strictly positive. -/
theorem IsAdmissibleCDParam.pos {δ K : ℝ} (hδ : 0 < δ) (hK : IsAdmissibleCDParam δ K) : 0 < K := by
  linarith [hK.half_lt]

/-- Every admissible parameter `K` satisfies the quadratic inequality `δ * K - K ^ 2 - 1 ≤ 0`. -/
theorem IsAdmissibleCDParam.quad_nonpos {δ K : ℝ} (hK : IsAdmissibleCDParam δ K) :
    δ * K - K ^ 2 - 1 ≤ 0 := by
  by_cases hδ2 : δ ≤ 2
  · by_cases hK_nonneg : 0 ≤ K
    · nlinarith [sq_nonneg (K - 1)]
    · push Not at hK_nonneg
      have h1 : δ * K - K ^ 2 = K * (δ - K) := by ring
      linarith [mul_nonpos_of_nonpos_of_nonneg hK_nonneg.le (by linarith [hK.1] : 0 ≤ δ - K)]
  · push Not at hδ2
    have hgt : (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < K := hK.2.2 hδ2
    have hdisc : 0 ≤ δ ^ 2 - 4 := by nlinarith
    have hsq : Real.sqrt (δ ^ 2 - 4) ^ 2 ≤ (2 * K - δ) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (δ ^ 2 - 4)]
    rw [Real.sq_sqrt hdisc] at hsq; nlinarith

/-- For every admissible parameter `K`, the controlled-decay ceiling `min (2 * K - δ) (δ - K)` is
strictly positive. -/
theorem IsAdmissibleCDParam.min_pos {δ K : ℝ} (hK : IsAdmissibleCDParam δ K) :
    0 < min (2 * K - δ) (δ - K) :=
  lt_min (by linarith [hK.half_lt]) (by linarith [hK.lt_delta])

/-- For every `δ > 0`, there exists an admissible parameter `K` satisfying
`IsAdmissibleCDParam δ K`. -/
theorem exists_isAdmissibleCDParam {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, IsAdmissibleCDParam δ K := by
  by_cases hδ2 : δ ≤ 2
  · refine ⟨3 * δ / 4, ?_, fun _ ↦ ?_, fun h ↦ absurd h (not_lt.mpr hδ2)⟩ <;> linarith
  · push Not at hδ2
    set r : ℝ := (δ + Real.sqrt (δ ^ 2 - 4)) / 2
    have hsqrt_lt : Real.sqrt (δ ^ 2 - 4) < δ := by
      simpa only [Real.sqrt_sq hδ.le] using
        Real.sqrt_lt_sqrt (by nlinarith : 0 ≤ δ ^ 2 - 4) (by linarith : δ ^ 2 - 4 < δ ^ 2)
    have hr_lt : r < δ := by simp only [r]; linarith
    refine ⟨(r + δ) / 2, by linarith, fun h ↦ absurd h (not_le.mpr hδ2), fun _ ↦ ?_⟩
    change r < (r + δ) / 2; linarith

/-- Controlled decay property `(CD)_K` for a `C¹` nonincreasing positive schedule `ε` on `[t₁, +∞)`
(with `t₀ ≤ t₁` and derivative `ε'` on `Ici t₁`):
`(1 / √(ε(t)))' = -ε'(t) / (2 * ε(t)^(3 / 2)) ≤ min (2 * K - δ) (δ - K)` for all `t ≥ t₁`. -/
def HasControlledDecay (δ K t₀ t₁ : ℝ) (ε ε' : ℝ → ℝ) : Prop :=
  t₀ ≤ t₁ ∧ IsAdmissibleCDParam δ K ∧ AntitoneOn ε (Ici t₀) ∧
    (∀ t ∈ Ici t₁, 0 < ε t) ∧ (∀ t ∈ Ici t₁, HasDerivWithinAt ε (ε' t) (Ici t₁) t) ∧
    ContinuousOn ε' (Ici t₁) ∧
    ∀ t ∈ Ici t₁, -(ε' t) / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ min (2 * K - δ) (δ - K)

/-- Definitional characterization of `HasControlledDecay`. -/
theorem hasControlledDecay_def (δ K t₀ t₁ : ℝ) (ε ε' : ℝ → ℝ) :
    HasControlledDecay δ K t₀ t₁ ε ε' ↔
      t₀ ≤ t₁ ∧ IsAdmissibleCDParam δ K ∧ AntitoneOn ε (Ici t₀) ∧
        (∀ t ∈ Ici t₁, 0 < ε t) ∧ (∀ t ∈ Ici t₁, HasDerivWithinAt ε (ε' t) (Ici t₁) t) ∧
        ContinuousOn ε' (Ici t₁) ∧
        ∀ t ∈ Ici t₁, -(ε' t) / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ min (2 * K - δ) (δ - K) :=
  Iff.rfl

/-- Simp characterization of `HasControlledDecay`. -/
@[simp, grind =]
theorem hasControlledDecay_iff {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ} :
    HasControlledDecay δ K t₀ t₁ ε ε' ↔
      t₀ ≤ t₁ ∧ IsAdmissibleCDParam δ K ∧ AntitoneOn ε (Ici t₀) ∧
        (∀ t ∈ Ici t₁, 0 < ε t) ∧ (∀ t ∈ Ici t₁, HasDerivWithinAt ε (ε' t) (Ici t₁) t) ∧
        ContinuousOn ε' (Ici t₁) ∧
        ∀ t ∈ Ici t₁, -(ε' t) / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ min (2 * K - δ) (δ - K) :=
  Iff.rfl

private lemma rpow_three_halves_eq {y : ℝ} (hy : 0 ≤ y) :
    y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (lt_of_le_of_ne hy (Ne.symm hy0)), Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma hasDerivWithinAt_inv_sqrt {ε ε' : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hε_pos : 0 < ε t) (hε_d : HasDerivWithinAt ε (ε' t) s t) :
    HasDerivWithinAt (fun τ ↦ 1 / Real.sqrt (ε τ))
      (-(ε' t) / (2 * (ε t) ^ (3 / 2 : ℝ))) s t := by
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hε_pos
  have hsqrt_d : HasDerivWithinAt (fun τ ↦ Real.sqrt (ε τ))
      (1 / (2 * Real.sqrt (ε t)) * ε' t) s t :=
    (Real.hasDerivAt_sqrt hε_pos.ne').comp_hasDerivWithinAt t hε_d
  have hinv_d := hsqrt_d.fun_inv hsqrt_pos.ne'
  have hfn : (fun τ ↦ (Real.sqrt (ε τ))⁻¹) = fun τ ↦ 1 / Real.sqrt (ε τ) := by ext τ; rw [one_div]
  have hval : -(1 / (2 * Real.sqrt (ε t)) * ε' t) / (Real.sqrt (ε t)) ^ 2 =
      -(ε' t) / (2 * (ε t) ^ (3 / 2 : ℝ)) := by
    rw [Real.sq_sqrt hε_pos.le, rpow_three_halves_eq hε_pos.le]
    field_simp [hε_pos.ne', hsqrt_pos.ne']
  rwa [hfn, hval] at hinv_d

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, the derivative `ε' t` is nonpositive on `[t₁, +∞)`.
-/
theorem HasControlledDecay.deriv_nonpos {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') {t : ℝ} (ht : t ∈ Ici t₁) :
    ε' t ≤ 0 := by
  have hanti : AntitoneOn ε (Ici t₁) := hcd.2.2.1.mono (Ici_subset_Ici.mpr hcd.1)
  have hd : HasDerivWithinAt ε (ε' t) (Ici t₁) t := hcd.2.2.2.2.1 t ht
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hslope_lim : Tendsto (slope ε t) (𝓝[Ioi t] t) (𝓝 (ε' t)) :=
    hd.mono_left (nhdsWithin_mono t fun τ hτ ↦
      ⟨le_trans (mem_Ici.mp ht) (le_of_lt hτ), ne_of_gt hτ⟩)
  refine le_of_tendsto hslope_lim ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hanti ht (le_trans (mem_Ici.mp ht) (mem_Ioi.mp hτ).le) (mem_Ioi.mp hτ).le))
    (sub_pos.mpr (mem_Ioi.mp hτ)).le

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, the function `ε` is continuous on `[t₁, +∞)`. -/
theorem HasControlledDecay.continuousOn_eps {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') : ContinuousOn ε (Ici t₁) :=
  fun t ht ↦ (hcd.2.2.2.2.1 t ht).continuousWithinAt

/-- Lower bound on `ε(t)` under `(CD)_K`: writing `M₁ = min (2 * K - δ) (δ - K)` and
`C₁ = 1 / √(ε(t₁)) - M₁ * t₁`, every `t ≥ t₁` satisfies
`1 / (M₁ * t + C₁) ^ 2 ≤ ε t` and `ε t ≤ ε t₁`. -/
theorem trigs_controlled_decay_lower_bound {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') {t : ℝ} (ht : t₁ ≤ t) :
    let M₁ : ℝ := min (2 * K - δ) (δ - K)
    let C₁ : ℝ := 1 / Real.sqrt (ε t₁) - M₁ * t₁
    1 / (M₁ * t + C₁) ^ 2 ≤ ε t ∧ ε t ≤ ε t₁ := by
  intro M₁ C₁
  set g : ℝ → ℝ := fun τ ↦ 1 / Real.sqrt (ε τ) - M₁ * τ
  have hg_d : ∀ τ ∈ Ici t₁, HasDerivWithinAt g
      (-(ε' τ) / (2 * (ε τ) ^ (3 / 2 : ℝ)) - M₁) (Ici t₁) τ := fun τ hτ ↦ by
    refine (hasDerivWithinAt_inv_sqrt (hcd.2.2.2.1 τ hτ) (hcd.2.2.2.2.1 τ hτ)).fun_sub ?_
    simpa only [mul_one] using ((hasDerivAt_id' τ).const_mul M₁).hasDerivWithinAt
  have hg_anti : AntitoneOn g (Ici t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁)
      (fun τ hτ ↦ (hg_d τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hg_d τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ ↦ sub_nonpos.mpr (hcd.2.2.2.2.2.2 τ (interior_subset hτ)))
  have hgt_le : g t ≤ g t₁ := hg_anti self_mem_Ici ht ht
  have hinv_le : 1 / Real.sqrt (ε t) ≤ M₁ * t + C₁ := by simp only [g, C₁] at hgt_le ⊢; linarith
  have hεt_pos : 0 < ε t := hcd.2.2.2.1 t ht
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hεt_pos
  have hden_pos : 0 < M₁ * t + C₁ := lt_of_lt_of_le (by positivity) hinv_le
  have hmul : 1 ≤ (M₁ * t + C₁) * Real.sqrt (ε t) := by
    simpa only [one_div, inv_mul_cancel₀ hsqrt_pos.ne'] using
      mul_le_mul_of_nonneg_right hinv_le hsqrt_pos.le
  have hsq : 1 ^ 2 ≤ ((M₁ * t + C₁) * Real.sqrt (ε t)) ^ 2 := by nlinarith
  rw [one_pow, mul_pow, Real.sq_sqrt hεt_pos.le] at hsq
  exact ⟨(div_le_iff₀ (sq_pos_of_pos hden_pos)).mpr (by linarith),
    hcd.2.2.1 hcd.1 (hcd.1.trans ht) ht⟩

/-- The integrating-factor rate function
`μ(t) = -ε'(t) / (2 * ε(t)) + (δ - K) * √(ε(t))`. -/
noncomputable def trigsMu (δ K : ℝ) (ε ε' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(ε' t) / (2 * ε t) + (δ - K) * Real.sqrt (ε t)

/-- Definitional equality for `trigsMu`. -/
theorem trigsMu_def (δ K : ℝ) (ε ε' : ℝ → ℝ) :
    trigsMu δ K ε ε' = fun t ↦ -(ε' t) / (2 * ε t) + (δ - K) * Real.sqrt (ε t) := by
  unfold trigsMu; rfl

/-- Evaluation lemma for `trigsMu`. -/
@[simp, grind =]
theorem trigsMu_apply (δ K : ℝ) (ε ε' : ℝ → ℝ) (t : ℝ) :
    trigsMu δ K ε ε' t = -(ε' t) / (2 * ε t) + (δ - K) * Real.sqrt (ε t) := by
  rw [trigsMu_def]

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, `trigsMu δ K ε ε' t` is nonnegative on `[t₁, +∞)`.
-/
theorem trigsMu_nonneg {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') {t : ℝ} (ht : t ∈ Ici t₁) :
    0 ≤ trigsMu δ K ε ε' t := by
  rw [trigsMu_apply]
  exact add_nonneg
    (div_nonneg (neg_nonneg.mpr (hcd.deriv_nonpos ht)) (by linarith [hcd.2.2.2.1 t ht]))
    (mul_nonneg (sub_nonneg.mpr hcd.2.1.lt_delta.le) (Real.sqrt_nonneg _))

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, `trigsMu δ K ε ε'` is continuous on `[t₁, +∞)`. -/
theorem continuousOn_trigsMu {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') :
    ContinuousOn (trigsMu δ K ε ε') (Ici t₁) := by
  rw [trigsMu_def]
  exact (hcd.2.2.2.2.2.1.neg.div (continuousOn_const.mul hcd.continuousOn_eps)
    fun t ht ↦ mul_ne_zero two_ne_zero (hcd.2.2.2.1 t ht).ne').add
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hcd.continuousOn_eps))

/-- The integrating factor `M(t) = exp (∫ s in t₁..t, trigsMu δ K ε ε' s)` for the general
Lyapunov analysis of (TRIGS). -/
noncomputable def trigsFactor (δ K t₁ : ℝ) (ε ε' : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in t₁..t, trigsMu δ K ε ε' s)

/-- Definitional equality for `trigsFactor`. -/
theorem trigsFactor_def (δ K t₁ : ℝ) (ε ε' : ℝ → ℝ) :
    trigsFactor δ K t₁ ε ε' = fun t ↦ Real.exp (∫ s in t₁..t, trigsMu δ K ε ε' s) := by
  unfold trigsFactor; rfl

/-- Evaluation lemma for `trigsFactor`. -/
@[simp, grind =]
theorem trigsFactor_apply (δ K t₁ : ℝ) (ε ε' : ℝ → ℝ) (t : ℝ) :
    trigsFactor δ K t₁ ε ε' t = Real.exp (∫ s in t₁..t, trigsMu δ K ε ε' s) := by
  rw [trigsFactor_def]

/-- `trigsFactor` is strictly positive everywhere. -/
theorem trigsFactor_pos (δ K t₁ : ℝ) (ε ε' : ℝ → ℝ) (t : ℝ) :
    0 < trigsFactor δ K t₁ ε ε' t :=
  Real.exp_pos _

/-- At the base point `t₁`, `trigsFactor δ K t₁ ε ε' t₁ = 1`. -/
@[grind =]
theorem trigsFactor_self (δ K t₁ : ℝ) (ε ε' : ℝ → ℝ) :
    trigsFactor δ K t₁ ε ε' t₁ = 1 := by
  simp [trigsFactor_apply]

/-- Closed-form factorization of `trigsFactor`: under `HasControlledDecay δ K t₀ t₁ ε ε'`, for all
`t ≥ t₁`,
`trigsFactor δ K t₁ ε ε' t = (√(ε t₁) / √(ε t)) * exp (∫ s in t₁..t, (δ - K) * √(ε s))`. -/
theorem trigsFactor_eq {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') {t : ℝ} (ht : t₁ ≤ t) :
    trigsFactor δ K t₁ ε ε' t =
      (Real.sqrt (ε t₁) / Real.sqrt (ε t)) *
        Real.exp (∫ s in t₁..t, (δ - K) * Real.sqrt (ε s)) := by
  have hsub : Icc t₁ t ⊆ Ici t₁ := fun s hs ↦ hs.1
  have h1_cont : ContinuousOn (fun s ↦ -(ε' s) / (2 * ε s)) (Ici t₁) :=
    hcd.2.2.2.2.2.1.neg.div (continuousOn_const.mul hcd.continuousOn_eps) fun s hs ↦
      mul_ne_zero two_ne_zero (hcd.2.2.2.1 s hs).ne'
  have h2_cont : ContinuousOn (fun s ↦ (δ - K) * Real.sqrt (ε s)) (Ici t₁) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hcd.continuousOn_eps)
  have hint1 : IntervalIntegrable (fun s ↦ -(ε' s) / (2 * ε s)) volume t₁ t :=
    (h1_cont.mono (by rw [uIcc_of_le ht]; exact hsub)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ (δ - K) * Real.sqrt (ε s)) volume t₁ t :=
    (h2_cont.mono (by rw [uIcc_of_le ht]; exact hsub)).intervalIntegrable
  have hlog_int : (∫ s in t₁..t, -(ε' s) / (2 * ε s)) =
      (-(1 / 2 : ℝ)) * Real.log (ε t) - (-(1 / 2 : ℝ)) * Real.log (ε t₁) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun τ ↦ (-(1 / 2 : ℝ)) * Real.log (ε τ)) ht
      (continuousOn_const.mul
        ((hcd.continuousOn_eps.mono hsub).log fun s hs ↦ (hcd.2.2.2.1 s (hsub hs)).ne'))
      (fun s hs ↦ ?_) hint1
    have hlog_at := (((hcd.2.2.2.2.1 s (le_of_lt hs.1)).hasDerivAt
      (Ici_mem_nhds hs.1)).log (hcd.2.2.2.1 s (le_of_lt hs.1)).ne').const_mul (-(1 / 2 : ℝ))
    have halg : (-(1 / 2 : ℝ)) * (ε' s / ε s) = -(ε' s) / (2 * ε s) := by ring
    rwa [halg] at hlog_at
  have hεt₁_pos : 0 < ε t₁ := hcd.2.2.2.1 t₁ self_mem_Ici
  have hεt_pos : 0 < ε t := hcd.2.2.2.1 t ht
  have hexp_log : Real.exp (∫ s in t₁..t, -(ε' s) / (2 * ε s)) =
      Real.sqrt (ε t₁) / Real.sqrt (ε t) := by
    rw [hlog_int, show (-(1 / 2 : ℝ)) * Real.log (ε t) - (-(1 / 2 : ℝ)) * Real.log (ε t₁) =
        Real.log (Real.sqrt (ε t₁) / Real.sqrt (ε t)) by
      rw [Real.log_div (Real.sqrt_pos.mpr hεt₁_pos).ne' (Real.sqrt_pos.mpr hεt_pos).ne',
        Real.log_sqrt hεt₁_pos.le, Real.log_sqrt hεt_pos.le]; ring,
      Real.exp_log (div_pos (Real.sqrt_pos.mpr hεt₁_pos) (Real.sqrt_pos.mpr hεt_pos))]
  have hadd : (∫ s in t₁..t, trigsMu δ K ε ε' s) =
      (∫ s in t₁..t, -(ε' s) / (2 * ε s)) + ∫ s in t₁..t, (δ - K) * Real.sqrt (ε s) :=
    intervalIntegral.integral_add hint1 hint2
  rw [trigsFactor_apply, hadd, Real.exp_add, hexp_log]

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, `trigsFactor δ K t₁ ε ε'` is continuous on
`[t₁, +∞)`. -/
theorem continuousOn_trigsFactor {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') :
    ContinuousOn (trigsFactor δ K t₁ ε ε') (Ici t₁) := by
  have hμ_cont : ContinuousOn (trigsMu δ K ε ε') (Ici t₁) := continuousOn_trigsMu hcd
  rw [trigsFactor_def]
  refine Real.continuous_exp.comp_continuousOn fun t ht ↦ ?_
  have hle : t₁ ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hint : IntegrableOn (trigsMu δ K ε ε') (uIcc t₁ (t + 1)) volume := by
    rw [uIcc_of_le hle]
    exact (hμ_cont.mono fun s (hs : s ∈ Icc t₁ (t + 1)) ↦ hs.1).integrableOn_Icc
  have hcont_Icc : ContinuousOn (fun τ ↦ ∫ s in t₁..τ, trigsMu δ K ε ε' s) (Icc t₁ (t + 1)) := by
    simpa only [uIcc_of_le hle] using intervalIntegral.continuousOn_primitive_interval hint
  refine (hcont_Icc t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s hs ↦ ⟨hs.2, (mem_Iio.mp hs.1).le⟩⟩

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, `trigsFactor δ K t₁ ε ε'` is nondecreasing on
`[t₁, +∞)`. -/
theorem monotoneOn_trigsFactor {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') :
    MonotoneOn (trigsFactor δ K t₁ ε ε') (Ici t₁) := by
  intro a ha b hb hab
  rw [trigsFactor_apply, trigsFactor_apply, Real.exp_le_exp]
  have hμ_cont : ContinuousOn (trigsMu δ K ε ε') (Ici t₁) := continuousOn_trigsMu hcd
  have h1 : IntervalIntegrable (trigsMu δ K ε ε') volume t₁ a :=
    (hμ_cont.mono (by rw [uIcc_of_le ha]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have h2 : IntervalIntegrable (trigsMu δ K ε ε') volume a b :=
    (hμ_cont.mono (by rw [uIcc_of_le hab]; exact fun s hs ↦ ha.trans hs.1)).intervalIntegrable
  have hsplit : (∫ s in t₁..b, trigsMu δ K ε ε' s) =
      (∫ s in t₁..a, trigsMu δ K ε ε' s) + ∫ s in a..b, trigsMu δ K ε ε' s :=
    (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hnonneg : 0 ≤ ∫ s in a..b, trigsMu δ K ε ε' s :=
    intervalIntegral.integral_nonneg hab fun s hs ↦ trigsMu_nonneg hcd (ha.trans hs.1)
  linarith

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, `trigsFactor δ K t₁ ε ε'` has derivative
`trigsMu δ K ε ε' t * trigsFactor δ K t₁ ε ε' t` at every `t ∈ Ioi t₁`. -/
theorem hasDerivAt_trigsFactor {δ K t₀ t₁ t : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') (ht : t ∈ Ioi t₁) :
    HasDerivAt (trigsFactor δ K t₁ ε ε') (trigsMu δ K ε ε' t * trigsFactor δ K t₁ ε ε' t) t := by
  have hμ_cont : ContinuousOn (trigsMu δ K ε ε') (Ici t₁) := continuousOn_trigsMu hcd
  have hint : IntervalIntegrable (trigsMu δ K ε ε') volume t₁ t :=
    (hμ_cont.mono (by rw [uIcc_of_le (le_of_lt ht)]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hexp := (intervalIntegral.integral_hasDerivAt_right hint
    ((hμ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hμ_cont.continuousAt (Ici_mem_nhds ht))).exp
  rwa [mul_comm] at hexp

end ControlledDecay

/-! ### Section 2: General Lyapunov energy, differential inequalities, and value rate -/

section LyapunovDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The general Lyapunov energy functional for (TRIGS) with scaling `c(t) = K * √(ε(t))`:
`ℰ(t) = (f (x t) - f xStar) + (ε t / 2) * ‖x t‖ ^ 2`
`+ (1 / 2) * ‖(K * √(ε t)) • (x t - xStar) + v t‖ ^ 2`. -/
noncomputable def trigsLyapunov (f : H → ℝ) (xStar : H) (K : ℝ) (ε : ℝ → ℝ)
    (x v : ℝ → H) (t : ℝ) : ℝ :=
  (f (x t) - f xStar) + (ε t / 2) * ‖x t‖ ^ 2 +
    (1 / 2) * ‖(K * Real.sqrt (ε t)) • (x t - xStar) + v t‖ ^ 2

/-- Definitional equality for `trigsLyapunov`. -/
theorem trigsLyapunov_def (f : H → ℝ) (xStar : H) (K : ℝ) (ε : ℝ → ℝ) (x v : ℝ → H) :
    trigsLyapunov f xStar K ε x v = fun t ↦
      (f (x t) - f xStar) + (ε t / 2) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖(K * Real.sqrt (ε t)) • (x t - xStar) + v t‖ ^ 2 := by
  unfold trigsLyapunov; rfl

/-- Evaluation lemma for `trigsLyapunov`. -/
@[simp, grind =]
theorem trigsLyapunov_apply (f : H → ℝ) (xStar : H) (K : ℝ) (ε : ℝ → ℝ)
    (x v : ℝ → H) (t : ℝ) :
    trigsLyapunov f xStar K ε x v t =
      (f (x t) - f xStar) + (ε t / 2) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖(K * Real.sqrt (ε t)) • (x t - xStar) + v t‖ ^ 2 := by
  rw [trigsLyapunov_def]

private lemma hasDerivWithinAt_half_norm_sq {w : ℝ → H} {w' : H} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖w τ‖ ^ 2) ⟪w', w t⟫_ℝ s t := by
  have hinner : HasDerivWithinAt (fun τ ↦ ⟪w τ, w τ⟫_ℝ) (⟪w t, w'⟫_ℝ + ⟪w', w t⟫_ℝ) s t :=
    hw.inner ℝ hw
  have hhalf := hinner.const_mul (1 / 2 : ℝ)
  have hfn : (fun τ ↦ (1 / 2 : ℝ) * ⟪w τ, w τ⟫_ℝ) = fun τ ↦ (1 / 2 : ℝ) * ‖w τ‖ ^ 2 := by
    ext τ; rw [real_inner_self_eq_norm_sq]
  rw [hfn] at hhalf
  have hval : (1 / 2 : ℝ) * (⟪w t, w'⟫_ℝ + ⟪w', w t⟫_ℝ) = ⟪w', w t⟫_ℝ := by
    rw [real_inner_comm (w t)]; ring
  rwa [hval] at hhalf

private lemma inner_lincomb_expansion (a b c : ℝ) (u v y : H) :
    ⟪a • u + b • v - y, c • u + v⟫_ℝ =
      (a * c) * ‖u‖ ^ 2 + (a + b * c) * ⟪v, u⟫_ℝ + b * ‖v‖ ^ 2 -
        c * ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ := by
  simp only [inner_sub_left, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

end LyapunovDefs

section GeneralLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivWithinAt_scaledLyapunov {f : H → ℝ} {g : H → H} {xStar : H}
    {γt ε't b't : ℝ} {ε b : ℝ → ℝ} {x v : ℝ → H} {s : Set ℝ} {t : ℝ}
    (hg : HasGradientAt f (g (x t)) (x t))
    (hε_d : HasDerivWithinAt ε ε't s t)
    (hb_d : HasDerivWithinAt b b't s t)
    (hx_d : HasDerivWithinAt x (v t) s t)
    (hv_d : HasDerivWithinAt v (-γt • v t - g (x t) - ε t • x t) s t) :
    HasDerivWithinAt
      (fun τ ↦ (f (x τ) - f xStar) + (ε τ / 2) * ‖x τ‖ ^ 2 +
        (1 / 2) * ‖b τ • (x τ - xStar) + v τ‖ ^ 2)
      (⟪g (x t), v t⟫_ℝ + (ε't / 2) * ‖x t‖ ^ 2 + ε t * ⟪v t, x t⟫_ℝ +
        ⟪b't • (x t - xStar) + (b t - γt) • v t - (ε t • x t + g (x t)),
          b t • (x t - xStar) + v t⟫_ℝ) s t := by
  set w' : H := b't • (x t - xStar) + (b t - γt) • v t - (ε t • x t + g (x t))
  have hf_d : HasDerivWithinAt (fun τ ↦ f (x τ) - f xStar) ⟪g (x t), v t⟫_ℝ s t := by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivWithinAt t hx_d
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, sub_zero] using
      hfd.sub_const (f xStar)
  have hquad_d : HasDerivWithinAt (fun τ ↦ (ε τ / 2) * ‖x τ‖ ^ 2)
      ((ε't / 2) * ‖x t‖ ^ 2 + ε t * ⟪v t, x t⟫_ℝ) s t := by
    have hmul := hε_d.fun_mul (hasDerivWithinAt_half_norm_sq hx_d)
    have hfn : (fun τ ↦ ε τ * ((1 / 2 : ℝ) * ‖x τ‖ ^ 2)) =
        fun τ ↦ (ε τ / 2) * ‖x τ‖ ^ 2 := by ext τ; ring
    rw [hfn] at hmul
    have hval : ε't * ((1 / 2 : ℝ) * ‖x t‖ ^ 2) + ε t * ⟪v t, x t⟫_ℝ =
        (ε't / 2) * ‖x t‖ ^ 2 + ε t * ⟪v t, x t⟫_ℝ := by ring
    rwa [hval] at hmul
  have hw_d : HasDerivWithinAt (fun τ ↦ b τ • (x τ - xStar) + v τ) w' s t := by
    have hsum := (hb_d.smul (hx_d.sub_const xStar)).fun_add hv_d
    have hvec : b t • v t + b't • (x t - xStar) + (-γt • v t - g (x t) - ε t • x t) = w' := by
      simp only [w']; module
    rw [hvec] at hsum; exact hsum
  have htotal := (hf_d.fun_add hquad_d).fun_add (hasDerivWithinAt_half_norm_sq hw_d)
  have hval : ⟪g (x t), v t⟫_ℝ + ((ε't / 2) * ‖x t‖ ^ 2 + ε t * ⟪v t, x t⟫_ℝ) +
      ⟪w', b t • (x t - xStar) + v t⟫_ℝ =
      ⟪g (x t), v t⟫_ℝ + (ε't / 2) * ‖x t‖ ^ 2 + ε t * ⟪v t, x t⟫_ℝ +
        ⟪w', b t • (x t - xStar) + v t⟫_ℝ := by ring
  rwa [hval] at htotal

private lemma scaledLyapunov_deriv_add_mul_le {f : H → ℝ} {g : H → H} {xStar x v : H}
    {γt εt ε't bt b't μt : ℝ} (hbt : 0 ≤ bt) (hcross : b't + bt ^ 2 - γt * bt + μt * bt = 0)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg : HasGradientAt f (g x) x) :
    let w : H := bt • (x - xStar) + v
    let w' : H := b't • (x - xStar) + (bt - γt) • v - (εt • x + g x)
    let E : ℝ := (f x - f xStar) + (εt / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖w‖ ^ 2
    let E' : ℝ := ⟪g x, v⟫_ℝ + (ε't / 2) * ‖x‖ ^ 2 + εt * ⟪v, x⟫_ℝ + ⟪w', w⟫_ℝ
    E' + μt * E ≤
      (μt - bt) * (f x - f xStar) +
        (ε't / 2 - bt * (εt / 2) + μt * εt / 2) * ‖x‖ ^ 2 +
        (b't * bt - bt * (εt / 2) + μt * bt ^ 2 / 2) * ‖x - xStar‖ ^ 2 +
        (bt - γt + μt / 2) * ‖v‖ ^ 2 +
        bt * ((εt / 2) * ‖xStar‖ ^ 2) := by
  intro w w' E E'
  have hgrad := tikhonovObj_sub_ge_grad (ε := εt) hf_conv hg xStar
  simp only [tikhonovObj_apply] at hgrad
  have hneg_inner : ⟪g x + εt • x, xStar - x⟫_ℝ = -⟪εt • x + g x, x - xStar⟫_ℝ := by
    rw [add_comm (g x), ← neg_sub x xStar, inner_neg_right]
  rw [hneg_inner, norm_sub_rev xStar x] at hgrad
  have hgrad_bound : -⟪εt • x + g x, x - xStar⟫_ℝ ≤
      -(f x - f xStar) + (εt / 2) * ‖xStar‖ ^ 2 -
        (εt / 2) * ‖x‖ ^ 2 - (εt / 2) * ‖x - xStar‖ ^ 2 := by linarith
  have hw_inner := inner_lincomb_expansion b't (bt - γt) bt (x - xStar) v (εt • x + g x)
  have hy_v : ⟪εt • x + g x, v⟫_ℝ = εt * ⟪v, x⟫_ℝ + ⟪g x, v⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm x v]
  have hE'_eq : E' = (ε't / 2) * ‖x‖ ^ 2 + (b't * bt) * ‖x - xStar‖ ^ 2 +
      (b't + bt ^ 2 - γt * bt) * ⟪v, x - xStar⟫_ℝ + (bt - γt) * ‖v‖ ^ 2 -
      bt * ⟪εt • x + g x, x - xStar⟫_ℝ := by
    simp only [E', w', w]; rw [hw_inner, hy_v]; ring
  have hw_sq : ‖w‖ ^ 2 = bt ^ 2 * ‖x - xStar‖ ^ 2 + 2 * bt * ⟪v, x - xStar⟫_ℝ + ‖v‖ ^ 2 := by
    simp only [w, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hbt, mul_pow,
      real_inner_smul_left, real_inner_comm (x - xStar) v]; ring
  have hμE_eq : μt * E = μt * (f x - f xStar) + (μt * εt / 2) * ‖x‖ ^ 2 +
      (μt * bt ^ 2 / 2) * ‖x - xStar‖ ^ 2 + (μt / 2) * ‖v‖ ^ 2 +
      (μt * bt) * ⟪v, x - xStar⟫_ℝ := by
    simp only [E, hw_sq]; ring
  have hmul_grad := mul_le_mul_of_nonneg_left hgrad_bound hbt
  have hsum_eq : E' + μt * E =
      (μt * (f x - f xStar) + (ε't / 2 + μt * εt / 2) * ‖x‖ ^ 2 +
        (b't * bt + μt * bt ^ 2 / 2) * ‖x - xStar‖ ^ 2 + (bt - γt + μt / 2) * ‖v‖ ^ 2 +
        (b't + bt ^ 2 - γt * bt + μt * bt) * ⟪v, x - xStar⟫_ℝ) +
        bt * (-⟪εt • x + g x, x - xStar⟫_ℝ) := by
    rw [hE'_eq, hμE_eq]; ring
  rw [hsum_eq, hcross, zero_mul, add_zero]
  linarith only [hmul_grad]

private lemma hasDerivWithinAt_trigsLyapunov {f : H → ℝ} {g : H → H} {xStar : H}
    {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ} {x v : ℝ → H}
    (hg : ∀ u, HasGradientAt f (g u) u) (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₁) :
    let c : ℝ := K * Real.sqrt (ε t)
    let c' : ℝ := K * ε' t / (2 * Real.sqrt (ε t))
    let w : H := c • (x t - xStar) + v t
    let w' : H := c' • (x t - xStar) + (c - δ * Real.sqrt (ε t)) • v t - (ε t • x t + g (x t))
    HasDerivWithinAt (trigsLyapunov f xStar K ε x v)
      (⟪g (x t), v t⟫_ℝ + (ε' t / 2) * ‖x t‖ ^ 2 + ε t * ⟪v t, x t⟫_ℝ + ⟪w', w⟫_ℝ)
      (Ici t₁) t := by
  intro c c' w w'
  have hsub : Ici t₁ ⊆ Ici t₀ := Ici_subset_Ici.mpr hcd.1
  have hε_pos : 0 < ε t := hcd.2.2.2.1 t ht
  have hε_d : HasDerivWithinAt ε (ε' t) (Ici t₁) t := hcd.2.2.2.2.1 t ht
  have hc_d : HasDerivWithinAt (fun τ ↦ K * Real.sqrt (ε τ)) c' (Ici t₁) t := by
    have hscaled := ((Real.hasDerivAt_sqrt hε_pos.ne').comp_hasDerivWithinAt t hε_d).const_mul K
    have hval : K * (1 / (2 * Real.sqrt (ε t)) * ε' t) = c' := by simp only [c']; ring
    rwa [hval] at hscaled
  simpa only [trigsLyapunov_def] using hasDerivWithinAt_scaledLyapunov (hg (x t)) hε_d hc_d
    ((hderiv t (hsub ht)).1.mono hsub) ((hderiv t (hsub ht)).2.mono hsub)

/-- Core Lyapunov differential inequality for `trigsLyapunov`: for a convex differentiable
function `f` with gradient `g`, `xStar ∈ argminSet f`, and a classical solution `(x, v)` of (TRIGS)
with `HasControlledDecay δ K t₀ t₁ ε ε'`, the Lyapunov energy `ℰ = trigsLyapunov f xStar K ε x v`
admits a derivative `ℰ' t` on `Ici t₁` satisfying the sharp inequality (keeping the `‖x t‖²` term):
`ℰ' t + trigsMu δ K ε ε' t * ℰ t ≤`
`(1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t)^(3 / 2)) * ‖x t‖ ^ 2`
`+ (K * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2)`.
In particular, `ℰ' t + trigsMu δ K ε ε' t * ℰ t ≤ (K * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2)`. -/
theorem trigs_lyapunov_deriv_le {f : H → ℝ} {g : H → H} {xStar : H} {δ K t₀ t₁ : ℝ}
    {ε ε' : ℝ → ℝ} {x v : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Ici t₀) t) :
    ∃ E' : ℝ → ℝ,
      (∀ t ∈ Ici t₁, HasDerivWithinAt (trigsLyapunov f xStar K ε x v) (E' t) (Ici t₁) t) ∧
      (∀ t ∈ Ici t₁,
        E' t + trigsMu δ K ε ε' t * trigsLyapunov f xStar K ε x v t ≤
          (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 +
            (K * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ)) ∧
      (∀ t ∈ Ici t₁,
        E' t + trigsMu δ K ε ε' t * trigsLyapunov f xStar K ε x v t ≤
          (K * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ)) := by
  set c : ℝ → ℝ := fun t ↦ K * Real.sqrt (ε t)
  set c' : ℝ → ℝ := fun t ↦ K * ε' t / (2 * Real.sqrt (ε t))
  set w : ℝ → H := fun t ↦ c t • (x t - xStar) + v t
  set w' : ℝ → H := fun t ↦
    c' t • (x t - xStar) + (c t - δ * Real.sqrt (ε t)) • v t - (ε t • x t + g (x t))
  set E' : ℝ → ℝ := fun t ↦
    ⟪g (x t), v t⟫_ℝ + (ε' t / 2) * ‖x t‖ ^ 2 + ε t * ⟪v t, x t⟫_ℝ + ⟪w' t, w t⟫_ℝ
  have hE_d : ∀ t ∈ Ici t₁, HasDerivWithinAt (trigsLyapunov f xStar K ε x v) (E' t) (Ici t₁) t :=
    fun t ht ↦ hasDerivWithinAt_trigsLyapunov hg hcd hderiv ht
  have hmain : ∀ t ∈ Ici t₁,
      E' t + trigsMu δ K ε ε' t * trigsLyapunov f xStar K ε x v t ≤
        (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 +
          (K * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) := by
    intro t ht
    have hε_pos : 0 < ε t := hcd.2.2.2.1 t ht
    have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hε_pos
    have hsq : Real.sqrt (ε t) ^ 2 = ε t := Real.sq_sqrt hε_pos.le
    have h32 : (ε t) ^ (3 / 2 : ℝ) = ε t * Real.sqrt (ε t) := rpow_three_halves_eq hε_pos.le
    have hK_pos : 0 < K := hcd.2.1.pos hδ
    have hc_nonneg : 0 ≤ c t := by simp only [c]; positivity
    have hcd_le : -(ε' t) / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ min (2 * K - δ) (δ - K) :=
      hcd.2.2.2.2.2.2 t ht
    have hden32 : 0 < 2 * (ε t) ^ (3 / 2 : ℝ) := by rw [h32]; positivity
    have hcd1 : -(ε' t) + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
      linarith [(div_le_iff₀ hden32).mp (hcd_le.trans (min_le_left _ _))]
    have hcd3 : -(ε' t) + 2 * (K - δ) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
      linarith [(div_le_iff₀ hden32).mp (hcd_le.trans (min_le_right _ _))]
    have hcd2 : K * ε' t + 2 * (δ * K - K ^ 2 - 1) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
      have hterm1 : K * ε' t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_pos.le (hcd.deriv_nonpos ht)
      have hterm2 : 2 * (δ * K - K ^ 2 - 1) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
        nlinarith [hcd.2.1.quad_nonpos, show 0 ≤ (ε t) ^ (3 / 2 : ℝ) by rw [h32]; positivity]
      linarith
    set μt : ℝ := trigsMu δ K ε ε' t
    have hc_sq : c t ^ 2 = K ^ 2 * ε t := by simp only [c, mul_pow, hsq]
    have hcsqrt : c t * Real.sqrt (ε t) = K * ε t := by simp only [c]; rw [mul_assoc, ← sq, hsq]
    have hc'_mul_c : c' t * c t = K ^ 2 * ε' t / 2 := by
      simp only [c, c']; field_simp [hsqrt_pos.ne']
    have hcoef_cross : c' t + c t ^ 2 - (δ * Real.sqrt (ε t)) * c t + μt * c t = 0 := by
      have h1 : μt * c t = -(K * ε' t / (2 * Real.sqrt (ε t))) + (δ - K) * K * ε t := by
        simp only [μt, trigsMu_apply, c]
        rw [add_mul, mul_assoc (δ - K), ← mul_assoc (Real.sqrt (ε t)) K,
          mul_comm (Real.sqrt (ε t)) K, mul_assoc K, ← sq, hsq]
        have hfrac : -(ε' t) / (2 * ε t) * (K * Real.sqrt (ε t)) =
            -(K * ε' t / (2 * Real.sqrt (ε t))) := by
          have hmul_den : 2 * ε t = 2 * Real.sqrt (ε t) * Real.sqrt (ε t) := by
            rw [mul_assoc, ← sq, hsq]
          rw [hmul_den]; field_simp [hsqrt_pos.ne']
        rw [hfrac]; ring
      have h2 : (δ * Real.sqrt (ε t)) * c t = δ * K * ε t := by
        rw [mul_comm (δ * Real.sqrt (ε t)) (c t), ← mul_assoc, mul_comm (c t) δ, mul_assoc, hcsqrt]
        ring
      rw [hc_sq, h2, h1]; simp only [c']; ring
    have hcomb := scaledLyapunov_deriv_add_mul_le (xStar := xStar) (x := x t) (v := v t)
      (γt := δ * Real.sqrt (ε t)) (εt := ε t) (ε't := ε' t) (bt := c t) (b't := c' t) (μt := μt)
      hc_nonneg hcoef_cross hf_conv (hg (x t))
    change E' t + μt * trigsLyapunov f xStar K ε x v t ≤ _ at hcomb
    have hcoef_f : μt - c t =
        (-(ε' t) + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) / (2 * ε t) := by
      simp only [c, μt, trigsMu_apply, h32]; field_simp [hε_pos.ne']; ring
    have hcoef_x : ε' t / 2 - c t * (ε t / 2) + μt * ε t / 2 =
        (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) := by
      simp only [c, μt, trigsMu_apply, h32]; field_simp [hε_pos.ne']; ring
    have hcoef_diff : c' t * c t - c t * (ε t / 2) + μt * c t ^ 2 / 2 =
        (K / 4) * (K * ε' t + 2 * (δ * K - K ^ 2 - 1) * (ε t) ^ (3 / 2 : ℝ)) := by
      rw [hc'_mul_c, hc_sq]; simp only [c, μt, trigsMu_apply, h32]; field_simp [hε_pos.ne']; ring
    have hcoef_v : c t - δ * Real.sqrt (ε t) + μt / 2 =
        (-(ε' t) + 2 * (K - δ) * (ε t) ^ (3 / 2 : ℝ)) / (4 * ε t) := by
      simp only [c, μt, trigsMu_apply, h32]; field_simp [hε_pos.ne']; ring
    have hcoef_rhs : c t * ((ε t / 2) * ‖xStar‖ ^ 2) =
        (K * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) := by simp only [c, h32]; ring
    rw [hcoef_f, hcoef_x, hcoef_diff, hcoef_v, hcoef_rhs] at hcomb
    have hterm_f : (-(ε' t) + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) / (2 * ε t) *
        (f (x t) - f xStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hcd1 (by linarith))
        (sub_nonneg.mpr (hxStar (mem_univ (x t))))
    have hterm_diff : (K / 4) * (K * ε' t + 2 * (δ * K - K ^ 2 - 1) * (ε t) ^ (3 / 2 : ℝ)) *
        ‖x t - xStar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcd2)
        (sq_nonneg _)
    have hterm_v : (-(ε' t) + 2 * (K - δ) * (ε t) ^ (3 / 2 : ℝ)) / (4 * ε t) * ‖v t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hcd3 (by linarith))
        (sq_nonneg _)
    linarith only [hcomb, hterm_f, hterm_diff, hterm_v]
  refine ⟨E', hE_d, hmain, fun t ht ↦ ?_⟩
  have hε_pos : 0 < ε t := hcd.2.2.2.1 t ht
  have h32 : (ε t) ^ (3 / 2 : ℝ) = ε t * Real.sqrt (ε t) := rpow_three_halves_eq hε_pos.le
  have hden : 0 < 2 * (ε t) ^ (3 / 2 : ℝ) := by rw [h32]; positivity
  have hcd1 : -(ε' t) + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
    linarith [(div_le_iff₀ hden).mp ((hcd.2.2.2.2.2.2 t ht).trans (min_le_left _ _))]
  have hx_term : (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hcd.deriv_nonpos ht]) (sq_nonneg _)
  linarith [hmain t ht]

/-- Shifted energy differential inequality for strong-convergence analysis: setting
`E(t) = trigsLyapunov f xStar K ε x v t - (ε t / 2) * ‖xStar‖ ^ 2`, under
`HasControlledDecay δ K t₀ t₁ ε ε'` the shifted energy admits a derivative `E' t` on `Ici t₁`
satisfying
`E' t + trigsMu δ K ε ε' t * E t ≤`
`(1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t)^(3 / 2)) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2)`,
where the leading coefficient `(1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t)^(3 / 2))` is nonpositive.
-/
theorem trigs_shifted_energy_deriv_le {f : H → ℝ} {g : H → H} {xStar : H} {δ K t₀ t₁ : ℝ}
    {ε ε' : ℝ → ℝ} {x v : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Ici t₀) t) :
    ∃ E' : ℝ → ℝ,
      (∀ t ∈ Ici t₁,
        HasDerivWithinAt (fun τ ↦ trigsLyapunov f xStar K ε x v τ - (ε τ / 2) * ‖xStar‖ ^ 2)
          (E' t) (Ici t₁) t) ∧
      (∀ t ∈ Ici t₁,
        (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) ≤ 0 ∧
        E' t + trigsMu δ K ε ε' t *
            (trigsLyapunov f xStar K ε x v t - (ε t / 2) * ‖xStar‖ ^ 2) ≤
          (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) *
            (‖x t‖ ^ 2 - ‖xStar‖ ^ 2)) := by
  obtain ⟨L', hL'_d, hL'_sharp, -⟩ := trigs_lyapunov_deriv_le hδ hf_conv hg hxStar hcd hderiv
  refine ⟨fun t ↦ L' t - (ε' t / 2) * ‖xStar‖ ^ 2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hε_d : HasDerivWithinAt (fun τ ↦ (ε τ / 2) * ‖xStar‖ ^ 2)
        ((ε' t / 2) * ‖xStar‖ ^ 2) (Ici t₁) t :=
      ((hcd.2.2.2.2.1 t ht).div_const 2).mul_const (‖xStar‖ ^ 2)
    exact (hL'_d t ht).fun_sub hε_d
  · have hε_pos : 0 < ε t := hcd.2.2.2.1 t ht
    have h32 : (ε t) ^ (3 / 2 : ℝ) = ε t * Real.sqrt (ε t) := rpow_three_halves_eq hε_pos.le
    have hε'_nonpos : ε' t ≤ 0 := hcd.deriv_nonpos ht
    have hcoef_nonpos : (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) ≤ 0 := by
      have hK_half : δ - 2 * K < 0 := by linarith [hcd.2.1.half_lt]
      have h32_pos : 0 < (ε t) ^ (3 / 2 : ℝ) := by rw [h32]; positivity
      nlinarith
    have hshift_alg :
        -(ε' t / 2) * ‖xStar‖ ^ 2 - trigsMu δ K ε ε' t * ((ε t / 2) * ‖xStar‖ ^ 2) +
          (K * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) =
        -((1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) * ‖xStar‖ ^ 2) := by
      rw [trigsMu_apply, h32]
      field_simp [hε_pos.ne']
      ring
    exact ⟨hcoef_nonpos, by linarith [hL'_sharp t ht]⟩

/-- **General Lyapunov energy convergence rate for (TRIGS).** Under
`HasControlledDecay δ K t₀ t₁ ε ε'` and a classical (TRIGS) trajectory `(x, v)`, for every
`t ≥ t₁`,
`trigsLyapunov f xStar K ε x v t ≤ (K * ‖xStar‖ ^ 2 / 2) * (1 / M t) *`
`(∫ s in t₁..t, (ε s)^(3/2) * M s) + trigsLyapunov f xStar K ε x v t₁ / M t`,
where `M = trigsFactor δ K t₁ ε ε'`. -/
theorem trigs_general_energy_rate {f : H → ℝ} {g : H → H} {xStar : H} {δ K t₀ t₁ : ℝ}
    {ε ε' : ℝ → ℝ} {x v : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(δ * Real.sqrt (ε t)) • v t - g (x t) - ε t • x t) (Ici t₀) t)
    {t : ℝ} (ht : t₁ ≤ t) :
    trigsLyapunov f xStar K ε x v t ≤
      (K * ‖xStar‖ ^ 2 / 2) * (1 / trigsFactor δ K t₁ ε ε' t) *
          (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * trigsFactor δ K t₁ ε ε' s) +
        trigsLyapunov f xStar K ε x v t₁ / trigsFactor δ K t₁ ε ε' t := by
  obtain ⟨E', hE'_d, -, hE'_le⟩ := trigs_lyapunov_deriv_le hδ hf_conv hg hxStar hcd hderiv
  have hμ_cont : ContinuousOn (trigsMu δ K ε ε') (Ici t₁) := continuousOn_trigsMu hcd
  have hr_cont : ContinuousOn (fun s ↦ (K * ‖xStar‖ ^ 2 / 2) * (ε s) ^ (3 / 2 : ℝ)) (Ici t₁) :=
    continuousOn_const.mul
      (hcd.continuousOn_eps.rpow_const fun s hs ↦ Or.inl (hcd.2.2.2.1 s hs).ne')
  have hgron := le_of_hasDerivWithinAt_add_mul_le hE'_d hμ_cont hr_cont hE'_le ht
  have hint_const : (∫ s in t₁..t, (K * ‖xStar‖ ^ 2 / 2) * (ε s) ^ (3 / 2 : ℝ) *
      Real.exp (∫ u in t₁..s, trigsMu δ K ε ε' u)) =
      (K * ‖xStar‖ ^ 2 / 2) *
        ∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * Real.exp (∫ u in t₁..s, trigsMu δ K ε ε' u) := by
    rw [show (fun s ↦ (K * ‖xStar‖ ^ 2 / 2) * (ε s) ^ (3 / 2 : ℝ) *
        Real.exp (∫ u in t₁..s, trigsMu δ K ε ε' u)) =
        fun s ↦ (K * ‖xStar‖ ^ 2 / 2) *
          ((ε s) ^ (3 / 2 : ℝ) * Real.exp (∫ u in t₁..s, trigsMu δ K ε ε' u)) by ext s; ring,
      intervalIntegral.integral_const_mul]
  rw [hint_const] at hgron
  simp only [trigsFactor_apply] at ⊢
  linarith [show (trigsLyapunov f xStar K ε x v t₁ +
      K * ‖xStar‖ ^ 2 / 2 *
        ∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * Real.exp (∫ u in t₁..s, trigsMu δ K ε ε' u)) /
      Real.exp (∫ u in t₁..t, trigsMu δ K ε ε' u) =
      (K * ‖xStar‖ ^ 2 / 2) * (1 / Real.exp (∫ u in t₁..t, trigsMu δ K ε ε' u)) *
        (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * Real.exp (∫ u in t₁..s, trigsMu δ K ε ε' u)) +
      trigsLyapunov f xStar K ε x v t₁ / Real.exp (∫ u in t₁..t, trigsMu δ K ε ε' u) by ring]

/-- **General value convergence rate for (TRIGS).** Let `f : H → ℝ` be convex with gradient `g`
and global minimizer `xStar`, let `δ > 0`, and suppose `ε` satisfies
`HasControlledDecay δ K t₀ t₁ ε ε'`. Then for every classical solution `x` of (TRIGS) on
`[t₀, +∞)`, for all `t ≥ t₁`,
`f (x t) - f xStar ≤ (K * ‖xStar‖ ^ 2 / 2) * (1 / M t) * ∫ s in t₁..t, (ε s)^(3/2) * M s + C / M t`,
where `M = trigsFactor δ K t₁ ε ε'` and
`C = trigsLyapunov f xStar K ε x (derivWithin x (Ici t₀)) t₁`. -/
theorem trigs_general_value_rate {f : H → ℝ} {g : H → H} {xStar : H} {δ K t₀ t₁ : ℝ}
    {ε ε' : ℝ → ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hsol : IsTrigsSol g δ ε t₀ x) :
    let C : ℝ := trigsLyapunov f xStar K ε x (derivWithin x (Ici t₀)) t₁
    ∀ t ≥ t₁,
      f (x t) - f xStar ≤
        (K * ‖xStar‖ ^ 2 / 2) * (1 / trigsFactor δ K t₁ ε ε' t) *
            (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * trigsFactor δ K t₁ ε ε' s) +
          C / trigsFactor δ K t₁ ε ε' t := by
  intro C t ht
  obtain ⟨v, -, hderiv⟩ := hsol
  have hv_eq : derivWithin x (Ici t₀) t₁ = v t₁ :=
    (hderiv t₁ hcd.1).1.derivWithin (uniqueDiffOn_Ici t₀ t₁ hcd.1)
  have hC_eq : C = trigsLyapunov f xStar K ε x v t₁ := by simp only [C, trigsLyapunov_apply, hv_eq]
  have hE := trigs_general_energy_rate hδ hf_conv hg hxStar hcd hderiv ht
  have hεt_pos : 0 < ε t := hcd.2.2.2.1 t ht
  have hle_E : f (x t) - f xStar ≤ trigsLyapunov f xStar K ε x v t := by
    rw [trigsLyapunov_apply]
    linarith [show 0 ≤ (ε t / 2) * ‖x t‖ ^ 2 by positivity,
      show 0 ≤ (1 / 2 : ℝ) * ‖(K * Real.sqrt (ε t)) • (x t - xStar) + v t‖ ^ 2 by positivity]
  exact hC_eq ▸ hle_E.trans hE

/-! ### Section 3: Divergence of the integrating factor and value convergence -/

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'` and `ε(t) → 0` as `t → +∞`, the integrating factor
`trigsFactor δ K t₁ ε ε' t` diverges to `+∞`. -/
theorem trigs_general_factor_tendsto_atTop {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (trigsFactor δ K t₁ ε ε') atTop atTop := by
  have hsqrt_t₁ : 0 < Real.sqrt (ε t₁) := Real.sqrt_pos.mpr (hcd.2.2.2.1 t₁ self_mem_Ici)
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (ε t)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hε_lim)
      ((eventually_ge_atTop t₁).mono fun t ht ↦ Real.sqrt_pos.mpr (hcd.2.2.2.1 t ht))
  have hinv_top : Tendsto (fun t ↦ Real.sqrt (ε t₁) / Real.sqrt (ε t)) atTop atTop := by
    simpa only [Function.comp_def, div_eq_mul_inv] using
      Tendsto.const_mul_atTop hsqrt_t₁ (tendsto_inv_nhdsGT_zero.comp hsqrt_lim)
  refine tendsto_atTop_mono' atTop ?_ hinv_top
  filter_upwards [eventually_ge_atTop t₁] with t ht
  rw [trigsFactor_eq hcd ht]
  have hexp_ge : 1 ≤ Real.exp (∫ s in t₁..t, (δ - K) * Real.sqrt (ε s)) :=
    Real.one_le_exp (intervalIntegral.integral_nonneg ht fun s _ ↦
      mul_nonneg (sub_nonneg.mpr hcd.2.1.lt_delta.le) (Real.sqrt_nonneg _))
  nlinarith [show 0 ≤ Real.sqrt (ε t₁) / Real.sqrt (ε t) by positivity]

/-- **Asymptotic minimization of values for (TRIGS).** Under the hypotheses of
`trigs_general_value_rate` together with `ε(t) → 0` as `t → +∞` and
`IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀)`, every classical solution `x` satisfies
`f (x t) → f xStar` as `t → +∞`. -/
theorem trigs_general_value_tendsto_min {f : H → ℝ} {g : H → H} {xStar : H} {δ K t₀ t₁ : ℝ}
    {ε ε' : ℝ → ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_int : IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀))
    (hsol : IsTrigsSol g δ ε t₀ x) :
    Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xStar)) := by
  set M : ℝ → ℝ := trigsFactor δ K t₁ ε ε'
  set C : ℝ := trigsLyapunov f xStar K ε x (derivWithin x (Ici t₀)) t₁
  have hM_top : Tendsto M atTop atTop := trigs_general_factor_tendsto_atTop hcd hε_lim
  have hh_cont : ContinuousOn (fun s ↦ (ε s) ^ (3 / 2 : ℝ)) (Ici t₁) :=
    hcd.continuousOn_eps.rpow_const fun s hs ↦ Or.inl (hcd.2.2.2.1 s hs).ne'
  have hterm1 : Tendsto (fun t ↦
      (K * ‖xStar‖ ^ 2 / 2) * ((∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * M s) / M t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_div_integral_mul_zero (continuousOn_trigsFactor hcd)
      (monotoneOn_trigsFactor hcd) (fun t _ ↦ trigsFactor_pos δ K t₁ ε ε' t) hM_top hh_cont
      (fun s hs ↦ Real.rpow_nonneg (hcd.2.2.2.1 s hs).le _)
      (hε_int.mono_set (Ici_subset_Ici.mpr hcd.1))).const_mul (K * ‖xStar‖ ^ 2 / 2)
  have hterm2 : Tendsto (fun t ↦ C / M t) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hM_top).const_mul C
  have hupper : Tendsto (fun t ↦
      (K * ‖xStar‖ ^ 2 / 2) * (1 / M t) * (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * M s) + C / M t)
      atTop (𝓝 0) := by
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    exact hsum.congr fun t ↦ by ring
  have hval_rate := trigs_general_value_rate hδ hf_conv hg hxStar hcd hsol
  have hdiff_lim : Tendsto (fun t ↦ f (x t) - f xStar) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun t ↦ sub_nonneg.mpr (hxStar (mem_univ (x t))))
      ((eventually_ge_atTop t₁).mono fun t ht ↦ hval_rate t ht)
  simpa only [sub_add_cancel, zero_add] using hdiff_lim.add_const (f xStar)

end GeneralLyapunov

/-! ### Section 4: Particular cases `ε(t) = c / t^2` and `ε(t) = 1 / t^r` -/

section InvRpowCD

/-- Every power-law schedule `ε(t) = 1 / t^r` with `0 < r < 2` and `0 < t₀` satisfies the
controlled decay property `HasControlledDecay δ K t₀ t₁` for any admissible parameter `K` once
`t₁ ≥ max t₀ 1` is sufficiently large. -/
theorem hasControlledDecay_inv_rpow {δ K r t₀ : ℝ}
    (hK : IsAdmissibleCDParam δ K) (hr_pos : 0 < r) (hr_lt : r < 2) (ht₀ : 0 < t₀) :
    ∃ t₁ ≥ max t₀ 1,
      HasControlledDecay δ K t₀ t₁ (fun t ↦ 1 / t ^ r) (fun t ↦ -r * t ^ (-r - 1)) := by
  have hlim_pow : Tendsto (fun t : ℝ ↦ (r / 2) * t ^ (-(1 - r / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - r / 2)).const_mul _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim_pow.eventually (Iio_mem_nhds hK.min_pos))
  set t₁ : ℝ := max (max t₀ 1) T₁
  have ht₀₁ : t₀ ≤ t₁ := (le_max_left t₀ 1).trans (le_max_left _ _)
  have h1_le : 1 ≤ t₁ := (le_max_right t₀ 1).trans (le_max_left _ _)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one h1_le
  refine ⟨t₁, le_max_left _ _, ht₀₁, hK, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha _ _ hab
    have ha_pos : 0 < a := lt_of_lt_of_le ht₀ ha
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha_pos r)
      (Real.rpow_le_rpow ha_pos.le hab hr_pos.le)
  · intro t ht
    exact one_div_pos.mpr (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₁_pos ht) r)
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht
    refine ((Real.hasDerivAt_rpow_const (x := t) (p := -r)
      (Or.inl ht_pos.ne')).hasDerivWithinAt (s := Ici t₁)).congr
      (fun τ hτ ↦ by simp only [one_div, Real.rpow_neg (lt_of_lt_of_le ht₁_pos hτ).le])
      (by simp only [one_div, Real.rpow_neg ht_pos.le])
  · exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ht₁_pos ht).ne')
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht
    have hsimp : -(-r * t ^ (-r - 1)) / (2 * (1 / t ^ r) ^ (3 / 2 : ℝ)) =
        (r / 2) * t ^ (-(1 - r / 2)) := by
      have h1 : (1 / t ^ r) ^ (3 / 2 : ℝ) = t ^ (-(3 * r / 2)) := by
        rw [one_div, ← Real.rpow_neg ht_pos.le, ← Real.rpow_mul ht_pos.le]; ring_nf
      rw [h1]
      have hmul : -(-r * t ^ (-r - 1)) / (2 * t ^ (-(3 * r / 2))) =
          (r / 2) * (t ^ (-r - 1) / t ^ (-(3 * r / 2))) := by ring
      rw [hmul, ← Real.rpow_sub ht_pos]; congr 2; ring
    rw [hsimp]
    exact (mem_Iio.mp (hT₁ t ((le_max_right _ _).trans ht))).le

end InvRpowCD

section ParticularCases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma inv_sq_lyapunov_deriv_le {f : H → ℝ} {g : H → H} {xStar : H} {α c K t₀ : ℝ}
    {x v : ℝ → H} (hc : 0 < c) (ht₀ : 0 < t₀) (hK_gt : (α + 1) / 2 < K) (hK_lt : K < α - 1)
    (hK_pos : 0 < K) (hK_quad : (α - K - 1) * K ^ 2 - K * c ≤ 0)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v
        (-(α / Real.sqrt c * Real.sqrt (c / t ^ 2)) • v t - g (x t) - (c / t ^ 2) • x t)
        (Ici t₀) t) :
    let E : ℝ → ℝ := fun t ↦ (f (x t) - f xStar) + (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 +
      (1 / 2) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2
    ∃ E' : ℝ → ℝ,
      (∀ t ∈ Ici t₀, HasDerivWithinAt E (E' t) (Ici t₀) t) ∧
      ∀ t ∈ Ici t₀, E' t + ((α - K + 1) / t) * E t ≤ (c * K * ‖xStar‖ ^ 2 / 2) / t ^ 3 := by
  intro E
  set p : ℝ := α - K + 1
  set w : ℝ → H := fun t ↦ (K / t) • (x t - xStar) + v t
  set w' : ℝ → H := fun t ↦
    (-(K / t ^ 2)) • (x t - xStar) + ((K - α) / t) • v t - ((c / t ^ 2) • x t + g (x t))
  set E' : ℝ → ℝ := fun t ↦
    ⟪g (x t), v t⟫_ℝ - (c / t ^ 3) * ‖x t‖ ^ 2 + (c / t ^ 2) * ⟪v t, x t⟫_ℝ + ⟪w' t, w t⟫_ℝ
  refine ⟨E', fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    obtain ⟨hx_d, hv_d⟩ := hderiv t ht
    have hsimp_damp : (α / Real.sqrt c) * Real.sqrt (c / t ^ 2) = α / t := by
      rw [Real.sqrt_div hc.le, Real.sqrt_sq ht_pos.le]
      field_simp [(Real.sqrt_pos.mpr hc).ne', ht_pos.ne']
    rw [hsimp_damp] at hv_d
    have hinv2_d : HasDerivWithinAt (fun τ : ℝ ↦ c / τ ^ 2) (-2 * c / t ^ 3) (Ici t₀) t := by
      have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 t
      have hdiv := (hasDerivAt_const t c).fun_div hpow (pow_ne_zero 2 ht_pos.ne')
      have hval : (0 * t ^ 2 - c * (2 * t)) / (t ^ 2) ^ 2 = -2 * c / t ^ 3 := by
        field_simp [ht_pos.ne']; ring
      exact (hval ▸ hdiv).hasDerivWithinAt
    have hb_d : HasDerivWithinAt (fun τ : ℝ ↦ K / τ) (-(K / t ^ 2)) (Ici t₀) t := by
      have hinv := (hasDerivAt_inv ht_pos.ne').const_mul K
      have hfn : (fun τ : ℝ ↦ K * τ⁻¹) = fun τ : ℝ ↦ K / τ := by ext τ; rw [div_eq_mul_inv]
      rw [hfn] at hinv
      have hval : K * -(t ^ 2)⁻¹ = -(K / t ^ 2) := by ring
      exact (hval ▸ hinv).hasDerivWithinAt
    have hscaled := hasDerivWithinAt_scaledLyapunov (xStar := xStar)
      (hg (x t)) hinv2_d hb_d hx_d hv_d
    have hfn : (fun τ ↦ (f (x τ) - f xStar) + ((c / τ ^ 2) / 2) * ‖x τ‖ ^ 2 +
        (1 / 2) * ‖(K / τ) • (x τ - xStar) + v τ‖ ^ 2) = E := by
      ext τ; simp only [E]; ring
    have hval : ⟪g (x t), v t⟫_ℝ + ((-2 * c / t ^ 3) / 2) * ‖x t‖ ^ 2 +
        (c / t ^ 2) * ⟪v t, x t⟫_ℝ +
        ⟪(-(K / t ^ 2)) • (x t - xStar) + (K / t - α / t) • v t -
          ((c / t ^ 2) • x t + g (x t)), (K / t) • (x t - xStar) + v t⟫_ℝ = E' t := by
      have hw' : (-(K / t ^ 2)) • (x t - xStar) + (K / t - α / t) • v t -
          ((c / t ^ 2) • x t + g (x t)) = w' t := by simp only [w', sub_div]
      rw [hw']; simp only [E', w]; ring
    rwa [hfn, hval] at hscaled
  · have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hbt : 0 ≤ K / t := div_nonneg hK_pos.le ht_pos.le
    have hcross : -(K / t ^ 2) + (K / t) ^ 2 - (α / t) * (K / t) + (p / t) * (K / t) = 0 := by
      simp only [p]; field_simp [ht_pos.ne']; ring
    have hcomb := scaledLyapunov_deriv_add_mul_le (xStar := xStar) (x := x t) (v := v t)
      (γt := α / t) (εt := c / t ^ 2) (ε't := -2 * c / t ^ 3) (bt := K / t)
      (b't := -(K / t ^ 2)) (μt := p / t) hbt hcross hf_conv (hg (x t))
    have hE_eq : (f (x t) - f xStar) + ((c / t ^ 2) / 2) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2 = E t := by simp only [E]; ring
    have hE'_eq : ⟪g (x t), v t⟫_ℝ + ((-2 * c / t ^ 3) / 2) * ‖x t‖ ^ 2 +
        (c / t ^ 2) * ⟪v t, x t⟫_ℝ +
        ⟪(-(K / t ^ 2)) • (x t - xStar) + (K / t - α / t) • v t -
          ((c / t ^ 2) • x t + g (x t)), (K / t) • (x t - xStar) + v t⟫_ℝ = E' t := by
      have hw' : (-(K / t ^ 2)) • (x t - xStar) + (K / t - α / t) • v t -
          ((c / t ^ 2) • x t + g (x t)) = w' t := by simp only [w', sub_div]
      rw [hw']; simp only [E', w]; ring
    change (⟪g (x t), v t⟫_ℝ + ((-2 * c / t ^ 3) / 2) * ‖x t‖ ^ 2 +
        (c / t ^ 2) * ⟪v t, x t⟫_ℝ +
        ⟪(-(K / t ^ 2)) • (x t - xStar) + (K / t - α / t) • v t -
          ((c / t ^ 2) • x t + g (x t)), (K / t) • (x t - xStar) + v t⟫_ℝ) +
      (p / t) * ((f (x t) - f xStar) + ((c / t ^ 2) / 2) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2) ≤ _ at hcomb
    rw [hE'_eq, hE_eq] at hcomb
    have hcf : p / t - K / t = (α - 2 * K + 1) / t := by
      simp only [p]; field_simp [ht_pos.ne']; ring
    have hcx : (-2 * c / t ^ 3) / 2 - (K / t) * ((c / t ^ 2) / 2) +
        (p / t) * (c / t ^ 2) / 2 = (α - 2 * K - 1) * c / (2 * t ^ 3) := by
      simp only [p]; field_simp [ht_pos.ne']; ring
    have hcdiff : -(K / t ^ 2) * (K / t) - (K / t) * ((c / t ^ 2) / 2) +
        (p / t) * (K / t) ^ 2 / 2 = ((α - K - 1) * K ^ 2 - K * c) / (2 * t ^ 3) := by
      simp only [p]; field_simp [ht_pos.ne']; ring
    have hcv : K / t - α / t + (p / t) / 2 = (K - α + 1) / (2 * t) := by
      simp only [p]; field_simp [ht_pos.ne']; ring
    have hcrhs : (K / t) * (((c / t ^ 2) / 2) * ‖xStar‖ ^ 2) =
        (c * K * ‖xStar‖ ^ 2 / 2) / t ^ 3 := by field_simp [ht_pos.ne']
    rw [hcf, hcx, hcdiff, hcv, hcrhs] at hcomb
    have ht1 : ((α - 2 * K + 1) / t) * (f (x t) - f xStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)
        (sub_nonneg.mpr (hxStar (mem_univ (x t))))
    have ht2 : ((α - 2 * K - 1) * c / (2 * t ^ 3)) * ‖x t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
          (by positivity)) (sq_nonneg _)
    have ht3 : (((α - K - 1) * K ^ 2 - K * c) / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hK_quad (by positivity))
        (sq_nonneg _)
    have ht4 : ((K - α + 1) / (2 * t)) * ‖v t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        (sq_nonneg _)
    linarith only [hcomb, ht1, ht2, ht3, ht4]

/-- **Value convergence rate for the inverse-square schedule `ε(t) = c / t^2` with `α > 3`.**
For any `3 < α`, `0 < c`, and `0 < t₀`, every classical solution `x` on `[t₀, +∞)` of
`x''(t) + (α / t) • x'(t) + g(x(t)) + (c / t^2) • x(t) = 0` satisfies
`f (x t) - f xStar = O(1 / t^2)` as `t → +∞`. -/
theorem trigs_inv_sq_value_rate {f : H → ℝ} {g : H → H} {xStar : H} {α c t₀ : ℝ} {x : ℝ → H}
    (hα : 3 < α) (hc : 0 < c) (ht₀ : 0 < t₀)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f)
    (hsol : IsTrigsSol g (α / Real.sqrt c) (fun t ↦ c / t ^ 2) t₀ x) :
    (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ 1 / t ^ 2) := by
  obtain ⟨v, -, hderiv⟩ := hsol
  set K : ℝ := max ((3 * α - 1) / 4) (α - 1 - c / (2 * (α - 1)))
  have hα1_pos : 0 < α - 1 := by linarith
  have hK_gt_half : (α + 1) / 2 < K :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hK_lt : K < α - 1 :=
    max_lt (by linarith) (by linarith [div_pos hc (mul_pos zero_lt_two hα1_pos)])
  have hK_pos : 0 < K := by linarith
  have hK_quad : (α - K - 1) * K ^ 2 - K * c ≤ 0 := by
    have hgap : α - K - 1 ≤ c / (2 * (α - 1)) := by
      linarith [le_max_right ((3 * α - 1) / 4) (α - 1 - c / (2 * (α - 1)))]
    have h1 : (α - K - 1) * K ≤ c / (2 * (α - 1)) * (α - 1) :=
      mul_le_mul hgap hK_lt.le hK_pos.le (by positivity)
    have h2 : c / (2 * (α - 1)) * (α - 1) = c / 2 := by field_simp [hα1_pos.ne']
    have h4 : (α - K - 1) * K ^ 2 - K * c = K * ((α - K - 1) * K - c) := by ring
    rw [h4]
    exact mul_nonpos_of_nonneg_of_nonpos hK_pos.le (by linarith)
  set p : ℝ := α - K + 1
  have hp_gt2 : 2 < p := by simp only [p]; linarith
  set E : ℝ → ℝ := fun t ↦ (f (x t) - f xStar) + (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 +
    (1 / 2) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2
  obtain ⟨E', hE_d, hE_ineq⟩ := inv_sq_lyapunov_deriv_le hc ht₀ hK_gt_half hK_lt hK_pos hK_quad
    hf_conv hg hxStar hderiv
  set M : ℝ → ℝ := fun t ↦ t ^ p
  have hM_cont : ContinuousOn M (Ici t₀) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ht₀ ht).ne'
  have hM_deriv : ∀ t ∈ Ioi t₀, HasDerivAt M ((p / t) * M t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans ht₀ ht
    have hd := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht_pos.ne')
    have hval : p * t ^ (p - 1) = (p / t) * t ^ p := by
      rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring
    rwa [hval] at hd
  have hM_pos : ∀ t ∈ Ici t₀, 0 < M t := fun t ht ↦ Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) p
  set A : ℝ := c * K * ‖xStar‖ ^ 2 / 2
  have hA_nonneg : 0 ≤ A := by positivity
  have hr_cont : ContinuousOn (fun s : ℝ ↦ A / s ^ 3) (Ici t₀) :=
    continuousOn_const.div (continuousOn_id.pow 3) fun s hs ↦
      pow_ne_zero 3 (lt_of_lt_of_le ht₀ hs).ne'
  set C0 : ℝ := A / (p - 2) + |t₀ ^ p * E t₀| / t₀ ^ (p - 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C0, ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hgron := le_of_hasDerivWithinAt_add_mul_le_of_factor hE_d hM_cont hM_deriv hM_pos
    hr_cont hE_ineq ht
  have hint_eq : (∫ s in t₀..t, (A / s ^ 3) * s ^ p) =
      A * ((t ^ (p - 2) - t₀ ^ (p - 2)) / (p - 2)) := by
    have hcongr : EqOn (fun s : ℝ ↦ (A / s ^ 3) * s ^ p) (fun s : ℝ ↦ A * s ^ (p - 3))
        (uIcc t₀ t) := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs.1
      change (A / s ^ 3) * s ^ p = A * s ^ (p - 3)
      rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast s 3, ← Real.rpow_sub hs_pos]
      norm_num
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hpow := integral_rpow (a := t₀) (b := t) (r := p - 3) (Or.inl (by linarith))
    have hexp : p - 3 + 1 = p - 2 := by ring
    rw [hexp] at hpow; rw [hpow]
  rw [hint_eq] at hgron
  have hval_nonneg : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
  have hval_le_E : f (x t) - f xStar ≤ E t := by
    simp only [E]
    have h1 : 0 ≤ (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2 := by positivity
    linarith
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
  have ht2_eq : t ^ (p - 2) / t ^ p = 1 / t ^ 2 := by
    rw [Real.rpow_sub ht_pos, Real.rpow_two]; field_simp [htp_pos.ne', ht_pos.ne']
  have htp_ge : t₀ ^ (p - 2) * t ^ 2 ≤ t ^ p := by
    have hmul : t₀ ^ (p - 2) * t ^ 2 ≤ t ^ (p - 2) * t ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht₀.le ht (by linarith)) (sq_nonneg t)
    have hmerge : t ^ (p - 2) * t ^ 2 = t ^ p := by
      rw [← Real.rpow_two t, ← Real.rpow_add ht_pos]; ring_nf
    linarith
  have hterm1_le : A * ((t ^ (p - 2) - t₀ ^ (p - 2)) / (p - 2)) / t ^ p ≤
      (A / (p - 2)) * (1 / t ^ 2) := by
    have hnum : A * ((t ^ (p - 2) - t₀ ^ (p - 2)) / (p - 2)) ≤ A * (t ^ (p - 2) / (p - 2)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos ht₀ (p - 2)]) (by linarith))
        hA_nonneg
    have hdiv := div_le_div_of_nonneg_right hnum htp_pos.le
    have hrew : A * (t ^ (p - 2) / (p - 2)) / t ^ p = (A / (p - 2)) * (t ^ (p - 2) / t ^ p) := by
      ring
    rwa [hrew, ht2_eq] at hdiv
  have hterm2_le : t₀ ^ p * E t₀ / t ^ p ≤ (|t₀ ^ p * E t₀| / t₀ ^ (p - 2)) * (1 / t ^ 2) := by
    have h1 : t₀ ^ p * E t₀ / t ^ p ≤ |t₀ ^ p * E t₀| / t ^ p :=
      div_le_div_of_nonneg_right (le_abs_self _) htp_pos.le
    have h2 : |t₀ ^ p * E t₀| / t ^ p ≤ |t₀ ^ p * E t₀| / (t₀ ^ (p - 2) * t ^ 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _)
        (mul_pos (Real.rpow_pos_of_pos ht₀ _) (sq_pos_of_pos ht_pos)) htp_ge
    have hrew : |t₀ ^ p * E t₀| / (t₀ ^ (p - 2) * t ^ 2) =
        (|t₀ ^ p * E t₀| / t₀ ^ (p - 2)) * (1 / t ^ 2) := by ring
    exact h1.trans (hrew ▸ h2)
  have hsplit : (t₀ ^ p * E t₀ + A * ((t ^ (p - 2) - t₀ ^ (p - 2)) / (p - 2))) / t ^ p =
      t₀ ^ p * E t₀ / t ^ p + A * ((t ^ (p - 2) - t₀ ^ (p - 2)) / (p - 2)) / t ^ p := by ring
  simp only [M] at hgron
  rw [hsplit] at hgron
  change E t ≤ _ at hgron
  rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ 2)]
  simp only [C0]
  linarith

private lemma inv_rpow_weighted_integral_bound {δ K r t₀ t₁ : ℝ}
    (hK : IsAdmissibleCDParam δ K) (hr_lt : r < 2) (ht₁_pos : 0 < t₁)
    (hcd : HasControlledDecay δ K t₀ t₁ (fun t ↦ 1 / t ^ r) (fun t ↦ -r * t ^ (-r - 1))) :
    ∃ t₂ ≥ t₁, ∀ t ≥ t₂,
      (∫ s in t₂..t, (1 / s ^ r) ^ (3 / 2 : ℝ) *
          trigsFactor δ K t₁ (fun τ ↦ 1 / τ ^ r) (fun τ ↦ -r * τ ^ (-r - 1)) s) ≤
        (2 / (δ - K)) *
          trigsFactor δ K t₁ (fun τ ↦ 1 / τ ^ r) (fun τ ↦ -r * τ ^ (-r - 1)) t * t ^ (-r) := by
  set ε : ℝ → ℝ := fun τ ↦ 1 / τ ^ r
  set ε' : ℝ → ℝ := fun τ ↦ -r * τ ^ (-r - 1)
  set M : ℝ → ℝ := trigsFactor δ K t₁ ε ε'
  have hδK_pos : 0 < δ - K := sub_pos.mpr hK.lt_delta
  have hq_pos : 0 < 1 - r / 2 := by linarith
  have hM_pos : ∀ t, 0 < M t := fun t ↦ trigsFactor_pos δ K t₁ ε ε' t
  have hM_cont : ContinuousOn M (Ici t₁) := continuousOn_trigsFactor hcd
  have hM_deriv : ∀ t ∈ Ioi t₁, HasDerivAt M (trigsMu δ K ε ε' t * M t) t :=
    fun _ ht ↦ hasDerivAt_trigsFactor hcd ht
  have hμ_simp : ∀ t ∈ Ici t₁,
      trigsMu δ K ε ε' t = r / (2 * t) + (δ - K) * t ^ (-(r / 2)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht
    simp only [trigsMu_apply, ε, ε']
    have h1 : -(-r * t ^ (-r - 1)) / (2 * (1 / t ^ r)) = r / (2 * t) := by
      have hpow : t ^ (-r - 1) * t ^ r = t⁻¹ := by
        rw [← Real.rpow_add ht_pos, show -r - 1 + r = -1 by ring, Real.rpow_neg_one]
      calc
        -(-r * t ^ (-r - 1)) / (2 * (1 / t ^ r)) = (r / 2) * (t ^ (-r - 1) * t ^ r) := by
          field_simp [(Real.rpow_pos_of_pos ht_pos r).ne']
        _ = (r / 2) * t⁻¹ := by rw [hpow]
        _ = r / (2 * t) := by ring
    have h2 : Real.sqrt (1 / t ^ r) = t ^ (-(r / 2)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg ht_pos.le, ← Real.rpow_mul ht_pos.le]
      congr 1; ring
    rw [h1, h2]
  have hlim_aux : Tendsto (fun t : ℝ ↦ (r / (δ - K)) * t ^ (-(1 - r / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hq_pos).const_mul (r / (δ - K))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlim_aux.eventually (Iio_mem_nhds zero_lt_one))
  set t₂ : ℝ := max t₁ T₂
  have ht₁₂ : t₁ ≤ t₂ := le_max_left t₁ T₂
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht₁₂
  refine ⟨t₂, ht₁₂, fun t ht ↦ ?_⟩
  set u : ℝ → ℝ := fun τ ↦ (2 / (δ - K)) * M τ * τ ^ (-r)
  set u' : ℝ → ℝ := fun s ↦
    (2 / (δ - K)) * (trigsMu δ K ε ε' s * M s * s ^ (-r) + M s * (-r * s ^ (-r - 1)))
  have hsub2 : Icc t₂ t ⊆ Ici t₁ := fun s hs ↦ ht₁₂.trans hs.1
  have hint_lhs : IntervalIntegrable (fun s ↦ (ε s) ^ (3 / 2 : ℝ) * M s) volume t₂ t := by
    have hcont : ContinuousOn (fun s ↦ (ε s) ^ (3 / 2 : ℝ) * M s) (Ici t₁) :=
      (hcd.continuousOn_eps.rpow_const fun s hs ↦ Or.inl (hcd.2.2.2.1 s hs).ne').mul hM_cont
    exact (hcont.mono (by rw [uIcc_of_le ht]; exact hsub2)).intervalIntegrable
  have hu'_cont : ContinuousOn u' (Ici t₁) := by
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact ((continuousOn_trigsMu hcd).mul hM_cont).mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ht₁_pos hs).ne')
    · exact hM_cont.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ht₁_pos hs).ne'))
  have hint_u' : IntervalIntegrable u' volume t₂ t :=
    (hu'_cont.mono (by rw [uIcc_of_le ht]; exact hsub2)).intervalIntegrable
  have hu_cont : ContinuousOn u (Icc t₂ t) :=
    (continuousOn_const.mul (hM_cont.mono hsub2)).mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ht₁_pos (hsub2 hs)).ne')
  have hu_deriv : ∀ s ∈ Ioo t₂ t, HasDerivAt u (u' s) s := by
    intro s hs
    have hs_gt1 : s ∈ Ioi t₁ := lt_of_le_of_lt ht₁₂ hs.1
    have hs_pos : 0 < s := lt_trans ht₁_pos hs_gt1
    have hsc := ((hM_deriv s hs_gt1).fun_mul
      (Real.hasDerivAt_rpow_const (x := s) (p := -r) (Or.inl hs_pos.ne'))).const_mul (2 / (δ - K))
    have hfn : (fun τ ↦ 2 / (δ - K) * (M τ * τ ^ (-r))) = u := by ext τ; simp only [u]; ring
    rwa [hfn] at hsc
  have hint_u'_eq :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hu_cont hu_deriv hint_u'
  have hmono_int : (∫ s in t₂..t, (ε s) ^ (3 / 2 : ℝ) * M s) ≤ ∫ s in t₂..t, u' s := by
    refine intervalIntegral.integral_mono_on ht hint_lhs hint_u' fun s hs ↦ ?_
    have hs1 : s ∈ Ici t₁ := ht₁₂.trans hs.1
    have hs_pos : 0 < s := lt_of_lt_of_le ht₁_pos hs1
    have hε32 : (ε s) ^ (3 / 2 : ℝ) = s ^ (-(3 * r / 2)) := by
      simp only [ε, one_div, ← Real.rpow_neg hs_pos.le, ← Real.rpow_mul hs_pos.le]; ring_nf
    have hu'_eq : u' s =
        M s * s ^ (-(3 * r / 2)) * (2 - (r / (δ - K)) * s ^ (-(1 - r / 2))) := by
      simp only [u', hμ_simp s hs1]
      have hp1 : s ^ (-(r / 2)) * s ^ (-r) = s ^ (-(3 * r / 2)) := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      have hp2 : s ^ (-r) / s = s ^ (-r - 1) := by rw [Real.rpow_sub hs_pos, Real.rpow_one]
      have hp3 : s ^ (-r - 1) = s ^ (-(3 * r / 2)) * s ^ (-(1 - r / 2)) := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      have h1 : (r / (2 * s) + (δ - K) * s ^ (-(r / 2))) * M s * s ^ (-r) +
          M s * (-r * s ^ (-r - 1)) =
          M s * ((δ - K) * (s ^ (-(r / 2)) * s ^ (-r)) - (r / 2) * s ^ (-r - 1)) := by
        have hdiv : r / (2 * s) * M s * s ^ (-r) = (r / 2) * M s * (s ^ (-r) / s) := by ring
        rw [add_mul, add_mul, hdiv, hp2]; ring
      rw [h1, hp1, hp3]; field_simp [hδK_pos.ne']
    have hsmall : (r / (δ - K)) * s ^ (-(1 - r / 2)) ≤ 1 :=
      (mem_Iio.mp (hT₂ s ((le_max_right t₁ T₂).trans hs.1))).le
    have hMs_pos : 0 < M s * s ^ (-(3 * r / 2)) :=
      mul_pos (hM_pos s) (Real.rpow_pos_of_pos hs_pos _)
    rw [hε32, hu'_eq, mul_comm (s ^ (-(3 * r / 2))) (M s)]
    nlinarith
  have hu2_nonneg : 0 ≤ u t₂ :=
    mul_nonneg (mul_nonneg (by positivity) (hM_pos t₂).le) (Real.rpow_nonneg ht₂_pos.le _)
  linarith

private lemma tendsto_rpow_div_trigsFactor_inv_rpow {δ K r t₀ t₁ : ℝ}
    (hK : IsAdmissibleCDParam δ K) (hr_lt : r < 2) (ht₁_pos : 0 < t₁)
    (hcd : HasControlledDecay δ K t₀ t₁ (fun t ↦ 1 / t ^ r) (fun t ↦ -r * t ^ (-r - 1))) :
    Tendsto (fun t : ℝ ↦
      t ^ r / trigsFactor δ K t₁ (fun τ ↦ 1 / τ ^ r) (fun τ ↦ -r * τ ^ (-r - 1)) t)
      atTop (𝓝 0) := by
  set ε : ℝ → ℝ := fun τ ↦ 1 / τ ^ r
  set ε' : ℝ → ℝ := fun τ ↦ -r * τ ^ (-r - 1)
  set M : ℝ → ℝ := trigsFactor δ K t₁ ε ε'
  have hδK_pos : 0 < δ - K := sub_pos.mpr hK.lt_delta
  have hq_pos : 0 < 1 - r / 2 := by linarith
  set A : ℝ := (δ - K) / (1 - r / 2)
  have hlim_exp : Tendsto (fun t : ℝ ↦ (t ^ (1 - r / 2)) ^ (r / (2 * (1 - r / 2))) *
      Real.exp (-A * t ^ (1 - r / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / (2 * (1 - r / 2))) A
      (div_pos hδK_pos hq_pos)).comp (tendsto_rpow_atTop hq_pos)
  have hscale := hlim_exp.const_mul (Real.exp (A * t₁ ^ (1 - r / 2)) / Real.sqrt (ε t₁))
  rw [mul_zero] at hscale
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale ?_ ?_
  · filter_upwards [eventually_ge_atTop t₁] with t ht
    exact div_nonneg (Real.rpow_nonneg (lt_of_lt_of_le ht₁_pos ht).le _)
      (trigsFactor_pos δ K t₁ ε ε' t).le
  · filter_upwards [eventually_ge_atTop t₁] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht
    have hMeq : M t = Real.sqrt (ε t₁) * t ^ (r / 2) *
        Real.exp (A * (t ^ (1 - r / 2) - t₁ ^ (1 - r / 2))) := by
      change trigsFactor δ K t₁ ε ε' t = _
      rw [trigsFactor_eq hcd ht]
      have hsqrt_t : Real.sqrt (ε t) = (t ^ (r / 2))⁻¹ := by
        simp only [ε, Real.sqrt_eq_rpow, one_div, Real.inv_rpow (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_mul ht_pos.le]; ring_nf
      have hint_sqrt : (∫ s in t₁..t, (δ - K) * Real.sqrt (ε s)) =
          A * (t ^ (1 - r / 2) - t₁ ^ (1 - r / 2)) := by
        have hcongr : EqOn (fun s ↦ (δ - K) * Real.sqrt (ε s))
            (fun s ↦ (δ - K) * s ^ (-(r / 2))) (uIcc t₁ t) := by
          intro s hs
          rw [uIcc_of_le ht] at hs
          have hs_pos : 0 < s := lt_of_lt_of_le ht₁_pos hs.1
          simp only [ε, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs_pos.le,
            ← Real.rpow_mul hs_pos.le]
          congr 2; ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
        have hpow := integral_rpow (a := t₁) (b := t) (r := -(r / 2)) (Or.inl (by linarith))
        have hexp : -(r / 2) + 1 = 1 - r / 2 := by ring
        rw [hexp] at hpow; rw [hpow]; simp only [A]; ring
      rw [hsqrt_t, div_inv_eq_mul, hint_sqrt]
    rw [hMeq]
    have hp_comb : (t ^ (1 - r / 2)) ^ (r / (2 * (1 - r / 2))) = t ^ (r / 2) := by
      rw [← Real.rpow_mul ht_pos.le]; congr 1; field_simp [hq_pos.ne']
    have hdiv_pow : t ^ r / t ^ (r / 2) = t ^ (r / 2) := by
      rw [← Real.rpow_sub ht_pos]; congr 1; ring
    have hexp_inv : (Real.exp (A * (t ^ (1 - r / 2) - t₁ ^ (1 - r / 2))))⁻¹ =
        Real.exp (A * t₁ ^ (1 - r / 2)) * Real.exp (-A * t ^ (1 - r / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have heq_rhs : t ^ r / (Real.sqrt (ε t₁) * t ^ (r / 2) *
        Real.exp (A * (t ^ (1 - r / 2) - t₁ ^ (1 - r / 2)))) =
        Real.exp (A * t₁ ^ (1 - r / 2)) / Real.sqrt (ε t₁) *
          ((t ^ (1 - r / 2)) ^ (r / (2 * (1 - r / 2))) * Real.exp (-A * t ^ (1 - r / 2))) := by
      rw [hp_comb, show t ^ r / (Real.sqrt (ε t₁) * t ^ (r / 2) *
          Real.exp (A * (t ^ (1 - r / 2) - t₁ ^ (1 - r / 2)))) =
          (t ^ r / t ^ (r / 2)) / Real.sqrt (ε t₁) *
            (Real.exp (A * (t ^ (1 - r / 2) - t₁ ^ (1 - r / 2))))⁻¹ by ring,
        hdiv_pow, hexp_inv]
      ring
    exact heq_rhs.le

/-- **Sharp value convergence rate `O(1 / t^r)` for the power-law schedule `ε(t) = 1 / t^r`
(`0 < r < 2`, `δ > 0`).** For any `0 < r < 2`, `0 < δ`, and `0 < t₀`, every classical solution `x`
on `[t₀, +∞)` of `x''(t) + (δ / t^(r/2)) • x'(t) + g(x(t)) + (1 / t^r) • x(t) = 0` satisfies
`f (x t) - f xStar = O(1 / t^r)` as `t → +∞`. -/
theorem trigs_inv_rpow_value_rate_sharp {f : H → ℝ} {g : H → H} {xStar : H} {δ r t₀ : ℝ}
    {x : ℝ → H} (hδ : 0 < δ) (hr_pos : 0 < r) (hr_lt : r < 2) (ht₀ : 0 < t₀)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f)
    (hsol : IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x) :
    (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ 1 / t ^ r) := by
  obtain ⟨K, hK⟩ := exists_isAdmissibleCDParam hδ
  have hK_pos : 0 < K := hK.pos hδ
  have hδK_pos : 0 < δ - K := sub_pos.mpr hK.lt_delta
  obtain ⟨t₁, ht₁_ge, hcd⟩ := hasControlledDecay_inv_rpow hK hr_pos hr_lt ht₀
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one ((le_max_right t₀ 1).trans ht₁_ge)
  set ε : ℝ → ℝ := fun t ↦ 1 / t ^ r
  set ε' : ℝ → ℝ := fun t ↦ -r * t ^ (-r - 1)
  set M : ℝ → ℝ := trigsFactor δ K t₁ ε ε'
  obtain ⟨t₂, ht₁₂, hu_bound⟩ := inv_rpow_weighted_integral_bound hK hr_lt ht₁_pos hcd
  have htr_div_M_zero := tendsto_rpow_div_trigsFactor_inv_rpow hK hr_lt ht₁_pos hcd
  set C_init : ℝ := trigsLyapunov f xStar K ε x (derivWithin x (Ici t₀)) t₁
  set C_head : ℝ := ∫ s in t₁..t₂, (ε s) ^ (3 / 2 : ℝ) * M s
  set B_const : ℝ := (K * ‖xStar‖ ^ 2 / 2) * (|C_head| + 2 / (δ - K)) + |C_init|
  have hval_rate := trigs_general_value_rate hδ hf_conv hg hxStar hcd hsol
  rw [Asymptotics.isBigO_iff]
  refine ⟨B_const, ?_⟩
  filter_upwards [eventually_ge_atTop t₂,
    htr_div_M_zero.eventually (Iio_mem_nhds zero_lt_one)] with t ht htr_lt
  have ht₁_le : t₁ ≤ t := ht₁₂.trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht₁_le
  have htr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht_pos r
  have hMt_pos : 0 < M t := trigsFactor_pos δ K t₁ ε ε' t
  have hinv_M_le : 1 / M t ≤ 1 / t ^ r :=
    one_div_le_one_div_of_le htr_pos ((div_le_one hMt_pos).mp (mem_Iio.mp htr_lt).le)
  have hcont_int : ContinuousOn (fun s ↦ (ε s) ^ (3 / 2 : ℝ) * M s) (Ici t₁) :=
    (hcd.continuousOn_eps.rpow_const fun s hs ↦ Or.inl (hcd.2.2.2.1 s hs).ne').mul
      (continuousOn_trigsFactor hcd)
  have hint1 : IntervalIntegrable (fun s ↦ (ε s) ^ (3 / 2 : ℝ) * M s) volume t₁ t₂ :=
    (hcont_int.mono (by rw [uIcc_of_le ht₁₂]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ (ε s) ^ (3 / 2 : ℝ) * M s) volume t₂ t :=
    (hcont_int.mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ ht₁₂.trans hs.1)).intervalIntegrable
  have hsplit : (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * M s) =
      C_head + ∫ s in t₂..t, (ε s) ^ (3 / 2 : ℝ) * M s :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpiece_bound : (1 / M t) * (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * M s) ≤
      (|C_head| + 2 / (δ - K)) * (1 / t ^ r) := by
    rw [hsplit, mul_add]
    have hp1 : (1 / M t) * C_head ≤ |C_head| * (1 / t ^ r) := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self C_head) (by positivity : (0 : ℝ) ≤ 1 / M t)
      have h2 := mul_le_mul_of_nonneg_right hinv_M_le (abs_nonneg C_head)
      linarith
    have hp2 : (1 / M t) * (∫ s in t₂..t, (ε s) ^ (3 / 2 : ℝ) * M s) ≤
        (2 / (δ - K)) * (1 / t ^ r) := by
      have h1 := mul_le_mul_of_nonneg_left (hu_bound t ht) (by positivity : (0 : ℝ) ≤ 1 / M t)
      have h2 : (1 / M t) * ((2 / (δ - K)) * M t * t ^ (-r)) = (2 / (δ - K)) * (1 / t ^ r) := by
        rw [Real.rpow_neg ht_pos.le]; field_simp [hMt_pos.ne']
      rwa [h2] at h1
    linarith
  have hC_bound : C_init / M t ≤ |C_init| * (1 / t ^ r) := by
    have h1 : C_init * (1 / M t) ≤ |C_init| * (1 / M t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : |C_init| * (1 / M t) ≤ |C_init| * (1 / t ^ r) :=
      mul_le_mul_of_nonneg_left hinv_M_le (abs_nonneg _)
    linarith [show C_init / M t = C_init * (1 / M t) by ring]
  have hrate := hval_rate t ht₁_le
  have hmul_piece : (K * ‖xStar‖ ^ 2 / 2) * (1 / M t) *
      (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * M s) ≤
      (K * ‖xStar‖ ^ 2 / 2) * (|C_head| + 2 / (δ - K)) * (1 / t ^ r) := by
    linarith [mul_le_mul_of_nonneg_left hpiece_bound
      (by positivity : (0 : ℝ) ≤ K * ‖xStar‖ ^ 2 / 2)]
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hxStar (mem_univ (x t)))),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ r)]
  simp only [B_const]; linarith

/-- **Value convergence rate for the power-law schedule `ε(t) = 1 / t^r` (`2 / 3 < r < 2`,
`δ > 0`).** For any `2 / 3 < r < 2`, `0 < δ`, and `0 < t₀`, every classical solution `x` on
`[t₀, +∞)` of `x''(t) + (δ / t^(r/2)) • x'(t) + g(x(t)) + (1 / t^r) • x(t) = 0` satisfies
`f (x t) - f xStar = O(1 / t^(3 * r / 2 - 1))` as `t → +∞`. -/
theorem trigs_inv_rpow_value_rate {f : H → ℝ} {g : H → H} {xStar : H} {δ r t₀ : ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hr_gt : (2 : ℝ) / 3 < r) (hr_lt : r < 2) (ht₀ : 0 < t₀)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f)
    (hsol : IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x) :
    (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ 1 / t ^ (3 * r / 2 - 1)) := by
  refine (trigs_inv_rpow_value_rate_sharp hδ (by linarith) hr_lt ht₀ hf_conv hg hxStar hsol).trans
    (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ r),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t ^ (3 * r / 2 - 1)), one_mul]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one ht) _)
    (Real.rpow_le_rpow_of_exponent_le ht (by linarith))

end ParticularCases

end Papers.arxiv_2104_11987

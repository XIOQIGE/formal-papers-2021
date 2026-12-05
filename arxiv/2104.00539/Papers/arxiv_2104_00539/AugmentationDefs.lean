module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Sample Radial Augmentation Families: Definitions and Gradients

Formalization of the three radial augmentation families on an arbitrary real inner product space `E`
(`radialPowerAug`, `hingePowerAug`, `expTaylorAug`) together with their evaluation API,
global differentiability (`Differentiable ℝ`), explicit gradients (`gradient α x`), and radial inner
products `⟪x, gradient α x⟫_ℝ`.

## Main declarations

- **Definitions and basic API**:
  `Papers.arxiv_2104_00539.radialPowerAug`, `radialPowerAug_def`,
  `radialPowerAug_zero`, `radialPowerAug_nonneg`,
  `Papers.arxiv_2104_00539.hingePowerAug`, `hingePowerAug_def`,
  `hingePowerAug_of_lt`, `hingePowerAug_of_le`, `hingePowerAug_eq_zero_of_norm_eq`,
  `hingePowerAug_zero`, `hingePowerAug_nonneg`,
  `Papers.arxiv_2104_00539.expTaylorAug`, `expTaylorAug_def`,
  `expTaylorAug_of_lt`, `expTaylorAug_of_le`, `expTaylorAug_eq_zero_of_norm_eq`,
  `expTaylorAug_zero`, `expTaylorAug_nonneg`.
- **Differentiability and explicit gradients**:
  `hasGradientAt_radialPowerAug`, `differentiable_radialPowerAug`, `gradient_radialPowerAug`,
  `inner_self_gradient_radialPowerAug`,
  `hasGradientAt_hingePowerAug`, `differentiable_hingePowerAug`, `gradient_hingePowerAug`,
  `inner_self_gradient_hingePowerAug`,
  `hasGradientAt_expTaylorAug`, `differentiable_expTaylorAug`, `gradient_expTaylorAug`,
  `inner_self_gradient_expTaylorAug`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00539v1`):

- `` (lines 478–494) and `` (lines 715–731):
  radial augmentation families `α₁, α₂, α₃`, differentiability, and gradient formulas.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2104_00539

/-! ### Definitions and basic evaluation API -/

section Definitions

variable {E : Type*} [Norm E]

/-- Radial power augmentation `α₁(x) = δ * ‖x‖ ^ t`. -/
def radialPowerAug (δ t : ℝ) (x : E) : ℝ :=
  δ * ‖x‖ ^ t

/-- Defining formula for `radialPowerAug`. -/
theorem radialPowerAug_def (δ t : ℝ) (x : E) :
    radialPowerAug δ t x = δ * ‖x‖ ^ t := by rfl

/-- Hinge power augmentation `α₂(x) = 0` for `‖x‖ < r` and `δ * (‖x‖ - r) ^ t` for `r ≤ ‖x‖`. -/
def hingePowerAug (δ r t : ℝ) (x : E) : ℝ :=
  if ‖x‖ < r then 0 else δ * (‖x‖ - r) ^ t

/-- Defining formula for `hingePowerAug`. -/
theorem hingePowerAug_def (δ r t : ℝ) (x : E) :
    hingePowerAug δ r t x = if ‖x‖ < r then 0 else δ * (‖x‖ - r) ^ t := by rfl

/-- Exponential Taylor-tail augmentation `α₃(x) = 0` for `‖x‖ < r` and
`Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range (q + 1), (‖x‖ - r) ^ p / p!` for `r ≤ ‖x‖`. -/
def expTaylorAug (r : ℝ) (q : ℕ) (x : E) : ℝ :=
  if ‖x‖ < r then 0 else
    Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range (q + 1), (‖x‖ - r) ^ p / (p.factorial : ℝ)

/-- Defining formula for `expTaylorAug`. -/
theorem expTaylorAug_def (r : ℝ) (q : ℕ) (x : E) :
    expTaylorAug r q x =
      if ‖x‖ < r then 0 else
        Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range (q + 1), (‖x‖ - r) ^ p / (p.factorial : ℝ) := by
  rfl

/-- Inside the open ball of radius `r`, `hingePowerAug` vanishes. -/
@[simp]
theorem hingePowerAug_of_lt {δ r t : ℝ} {x : E} (hx : ‖x‖ < r) :
    hingePowerAug δ r t x = 0 := by
  simp [hingePowerAug_def, hx]

/-- Outside the open ball of radius `r`, `hingePowerAug` equals `δ * (‖x‖ - r) ^ t`. -/
theorem hingePowerAug_of_le {δ r t : ℝ} {x : E} (hx : r ≤ ‖x‖) :
    hingePowerAug δ r t x = δ * (‖x‖ - r) ^ t := by
  simp [hingePowerAug_def, not_lt.mpr hx]

/-- On the sphere `‖x‖ = r`, `hingePowerAug` vanishes whenever `t ≠ 0`. -/
theorem hingePowerAug_eq_zero_of_norm_eq {δ r t : ℝ} (ht : t ≠ 0) {x : E} (hx : ‖x‖ = r) :
    hingePowerAug δ r t x = 0 := by
  rw [hingePowerAug_of_le hx.ge, hx, sub_self, Real.zero_rpow ht, mul_zero]

/-- Inside the open ball of radius `r`, `expTaylorAug` vanishes. -/
@[simp]
theorem expTaylorAug_of_lt {r : ℝ} {q : ℕ} {x : E} (hx : ‖x‖ < r) :
    expTaylorAug r q x = 0 := by
  simp [expTaylorAug_def, hx]

/-- Outside the open ball of radius `r`, `expTaylorAug` equals the Taylor remainder of `exp` at
`‖x‖ - r` of degree `q`. -/
theorem expTaylorAug_of_le {r : ℝ} {q : ℕ} {x : E} (hx : r ≤ ‖x‖) :
    expTaylorAug r q x =
      Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range (q + 1), (‖x‖ - r) ^ p / (p.factorial : ℝ) := by
  simp [expTaylorAug_def, not_lt.mpr hx]

end Definitions

section NormedProps

variable {E : Type*} [NormedAddCommGroup E]

/-- At the origin, `radialPowerAug` vanishes whenever `t ≠ 0`. -/
@[simp]
theorem radialPowerAug_zero (δ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    radialPowerAug δ t (0 : E) = 0 := by
  simp [radialPowerAug_def, Real.zero_rpow ht]

/-- When `0 ≤ δ`, `radialPowerAug` is nonnegative everywhere. -/
theorem radialPowerAug_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) (x : E) :
    0 ≤ radialPowerAug δ t x := by
  rw [radialPowerAug_def]
  exact mul_nonneg hδ (Real.rpow_nonneg (norm_nonneg x) t)

/-- At the origin, `hingePowerAug` vanishes whenever `0 < r`. -/
theorem hingePowerAug_zero (δ : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    hingePowerAug δ r t (0 : E) = 0 :=
  hingePowerAug_of_lt (by simpa using hr)

/-- When `0 ≤ δ`, `hingePowerAug` is nonnegative everywhere. -/
theorem hingePowerAug_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (r t : ℝ) (x : E) :
    0 ≤ hingePowerAug δ r t x := by
  by_cases hx : ‖x‖ < r
  · rw [hingePowerAug_of_lt hx]
  · rw [hingePowerAug_of_le (not_lt.mp hx)]
    exact mul_nonneg hδ (Real.rpow_nonneg (sub_nonneg.mpr (not_lt.mp hx)) t)

/-- At the origin, `expTaylorAug` vanishes whenever `0 < r`. -/
theorem expTaylorAug_zero {r : ℝ} (hr : 0 < r) (q : ℕ) :
    expTaylorAug r q (0 : E) = 0 :=
  expTaylorAug_of_lt (by simpa using hr)

/-- On the sphere `‖x‖ = r`, `expTaylorAug` vanishes. -/
theorem expTaylorAug_eq_zero_of_norm_eq {r : ℝ} (q : ℕ) {x : E} (hx : ‖x‖ = r) :
    expTaylorAug r q x = 0 := by
  rw [expTaylorAug_of_le hx.ge, hx, sub_self, Real.exp_zero, Finset.sum_range_succ']
  simp

/-- `expTaylorAug` is nonnegative everywhere. -/
theorem expTaylorAug_nonneg (r : ℝ) (q : ℕ) (x : E) :
    0 ≤ expTaylorAug r q x := by
  by_cases hx : ‖x‖ < r
  · rw [expTaylorAug_of_lt hx]
  · rw [expTaylorAug_of_le (not_lt.mp hx)]
    exact sub_nonneg.mpr (Real.sum_le_exp_of_nonneg (sub_nonneg.mpr (not_lt.mp hx)) (q + 1))

end NormedProps

/-! ### Shared Taylor-exponential derivative helper -/

section TaylorHelpers

/-- At `0`, the Taylor remainder `exp 0 - ∑_{p ≤ q} 0^p / p!` vanishes. -/
lemma exp_sub_sum_zero (q : ℕ) :
    Real.exp 0 - ∑ p ∈ Finset.range (q + 1), (0 : ℝ) ^ p / (p.factorial : ℝ) = 0 := by
  rw [Real.exp_zero, Finset.sum_range_succ']
  simp

/-- Derivative of `s ↦ exp s - ∑_{p < q} s^p / p!`. -/
lemma hasDerivAt_exp_sub_sum (q : ℕ) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Real.exp s - ∑ p ∈ Finset.range q, s ^ p / (p.factorial : ℝ))
      (Real.exp u - ∑ p ∈ Finset.range (q - 1), u ^ p / (p.factorial : ℝ)) u := by
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ p ∈ Finset.range q, s ^ p / (p.factorial : ℝ))
      (∑ p ∈ Finset.range (q - 1), u ^ p / (p.factorial : ℝ)) u := by
    have hterm : ∀ p ∈ Finset.range q,
        HasDerivAt (fun s : ℝ ↦ s ^ p / (p.factorial : ℝ))
          ((p : ℝ) * u ^ (p - 1) / (p.factorial : ℝ)) u :=
      fun p _ ↦ (hasDerivAt_pow p u).div_const (p.factorial : ℝ)
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    cases q with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
  exact (Real.hasDerivAt_exp u).sub hsum

private lemma hasGradientAt_radial_piecewise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {r : ℝ} (hr : 0 < r) {g g' : ℝ → ℝ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (x : E) :
    HasGradientAt (fun y : E ↦ if ‖y‖ < r then 0 else g (‖y‖ - r))
      (if ‖x‖ < r then 0 else (g' (‖x‖ - r) / ‖x‖) • x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hzero : (fun y : E ↦ if ‖y‖ < r then 0 else g (‖y‖ - r)) =ᶠ[𝓝 (0 : E)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with y hy
      rw [mem_ball_zero_iff] at hy
      simp [hy]
    simpa [hr] using (hasGradientAt_const (0 : E) (0 : ℝ)).congr_of_eventuallyEq hzero
  · have hglue : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ if 0 ≤ s then g s else 0)
        (if 0 ≤ u then g' u else 0) u :=
      TauCeti.hasDerivAt_if_nonneg hg (fun u ↦ hasDerivAt_const u (0 : ℝ)) hg0 hg'0
    have hshift : HasDerivAt (fun s : ℝ ↦ if s < r then 0 else g (s - r))
        (if ‖x‖ < r then 0 else g' (‖x‖ - r)) ‖x‖ := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - r) 1 ‖x‖ := (hasDerivAt_id ‖x‖).sub_const r
      have hcomp := (hglue (‖x‖ - r)).comp ‖x‖ hsub
      have hfun : ((fun s : ℝ ↦ if 0 ≤ s then g s else 0) ∘ fun s : ℝ ↦ s - r) =
          (fun s : ℝ ↦ if s < r then 0 else g (s - r)) := by
        ext s
        by_cases hs : s < r
        · simp [hs, not_le.mpr hs]
        · simp [hs, not_lt.mp hs]
      rw [hfun, mul_one] at hcomp
      refine hcomp.congr_deriv ?_
      by_cases hxr : ‖x‖ < r
      · simp [hxr, not_le.mpr hxr]
      · simp [hxr, not_lt.mp hxr]
    have hnorm : HasGradientAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv ?_
      ext v
      simp
    have hgrad := hshift.comp_hasGradientAt hnorm
    have heq : (if ‖x‖ < r then 0 else g' (‖x‖ - r)) • (‖x‖⁻¹ • x) =
        if ‖x‖ < r then 0 else (g' (‖x‖ - r) / ‖x‖) • x := by
      by_cases hxr : ‖x‖ < r
      · simp [hxr]
      · simp [hxr, smul_smul, div_eq_mul_inv]
    rwa [heq] at hgrad

end TaylorHelpers

/-! ### Differentiability and explicit gradient formulas -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `radialPowerAug δ t` has gradient `(δ * t * ‖x‖ ^ (t - 2)) • x` at every `x : E` when
`1 < t`. -/
theorem hasGradientAt_radialPowerAug (δ : ℝ) {t : ℝ} (ht : 1 < t) (x : E) :
    HasGradientAt (radialPowerAug δ t) ((δ * t * ‖x‖ ^ (t - 2)) • x) x := by
  have hfun : radialPowerAug (E := E) δ t = fun y : E ↦ δ * ‖y‖ ^ t :=
    funext (radialPowerAug_def δ t)
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun y : E ↦ δ * ‖y‖ ^ t) (δ • (t * ‖x‖ ^ (t - 2)) • innerSL ℝ x) x :=
    (hasFDerivAt_norm_rpow x ht).const_mul δ
  refine hf.congr_fderiv ?_
  ext v
  simp [smul_smul, mul_assoc]

/-- `radialPowerAug δ t` is everywhere differentiable on `E` when `1 < t`. -/
theorem differentiable_radialPowerAug (δ : ℝ) {t : ℝ} (ht : 1 < t) :
    Differentiable ℝ (radialPowerAug (E := E) δ t) :=
  fun x ↦ (hasGradientAt_radialPowerAug δ ht x).differentiableAt

/-- Explicit gradient formula for `radialPowerAug δ t` when `1 < t`. -/
theorem gradient_radialPowerAug (δ : ℝ) {t : ℝ} (ht : 1 < t) (x : E) :
    gradient (radialPowerAug δ t) x = (δ * t * ‖x‖ ^ (t - 2)) • x :=
  (hasGradientAt_radialPowerAug δ ht x).gradient

/-- Radial inner product `⟪x, ∇(radialPowerAug δ t) x⟫_ℝ = δ * t * ‖x‖ ^ t` when `1 < t`. -/
theorem inner_self_gradient_radialPowerAug (δ : ℝ) {t : ℝ} (ht : 1 < t) (x : E) :
    ⟪x, gradient (radialPowerAug δ t) x⟫_ℝ = δ * t * ‖x‖ ^ t := by
  rw [gradient_radialPowerAug δ ht x, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (zero_lt_one.trans ht).ne']
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc δ * t * ‖x‖ ^ (t - 2) * ‖x‖ ^ 2
        = δ * t * (‖x‖ ^ (t - 2) * ‖x‖ ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = δ * t * ‖x‖ ^ t := by
          rw [← Real.rpow_add hx0]; ring_nf

/-- `hingePowerAug δ r t` has gradient `0` inside `‖x‖ < r` and
`(δ * t * (‖x‖ - r) ^ (t - 1) / ‖x‖) • x` for `r ≤ ‖x‖`, when `0 < r` and `1 < t`. -/
theorem hasGradientAt_hingePowerAug (δ : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 1 < t) (x : E) :
    HasGradientAt (hingePowerAug δ r t)
      (if ‖x‖ < r then 0 else (δ * t * (‖x‖ - r) ^ (t - 1) / ‖x‖) • x) x := by
  have hfun : hingePowerAug (E := E) δ r t = fun y : E ↦ if ‖y‖ < r then 0 else δ * (‖y‖ - r) ^ t :=
    funext (hingePowerAug_def δ r t)
  rw [hfun]
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have ht1 : t - 1 ≠ 0 := (sub_pos.mpr ht).ne'
  have hg : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ δ * s ^ t) (δ * t * u ^ (t - 1)) u := by
    intro u
    simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inr ht.le)).const_mul δ
  exact hasGradientAt_radial_piecewise hr hg
    (by simp [Real.zero_rpow ht0]) (by simp [Real.zero_rpow ht1]) x

/-- `hingePowerAug δ r t` is everywhere differentiable on `E` when `0 < r` and `1 < t`. -/
theorem differentiable_hingePowerAug (δ : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 1 < t) :
    Differentiable ℝ (hingePowerAug (E := E) δ r t) :=
  fun x ↦ (hasGradientAt_hingePowerAug δ hr ht x).differentiableAt

/-- Explicit gradient formula for `hingePowerAug δ r t` when `0 < r` and `1 < t`. -/
theorem gradient_hingePowerAug (δ : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 1 < t) (x : E) :
    gradient (hingePowerAug δ r t) x =
      if ‖x‖ < r then 0 else (δ * t * (‖x‖ - r) ^ (t - 1) / ‖x‖) • x :=
  (hasGradientAt_hingePowerAug δ hr ht x).gradient

/-- Radial inner product `⟪x, ∇(hingePowerAug δ r t) x⟫_ℝ = δ * t * (‖x‖ - r) ^ (t - 1) * ‖x‖`
whenever `r ≤ ‖x‖`, `0 < r`, and `1 < t`. -/
theorem inner_self_gradient_hingePowerAug (δ : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 1 < t) {x : E}
    (hx : r ≤ ‖x‖) :
    ⟪x, gradient (hingePowerAug δ r t) x⟫_ℝ = δ * t * (‖x‖ - r) ^ (t - 1) * ‖x‖ := by
  have hx0 : ‖x‖ ≠ 0 := (hr.trans_le hx).ne'
  rw [gradient_hingePowerAug δ hr ht x, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx)),
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- `expTaylorAug r q` has gradient `0` inside `‖x‖ < r` and
`((Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / p!) / ‖x‖) • x` for `r ≤ ‖x‖`,
when `0 < r` and `1 ≤ q`. -/
theorem hasGradientAt_expTaylorAug {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) (x : E) :
    HasGradientAt (expTaylorAug r q)
      (if ‖x‖ < r then 0 else
        ((Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ)) /
          ‖x‖) • x)
      x := by
  have hfun : expTaylorAug (E := E) r q = fun y : E ↦
      if ‖y‖ < r then 0 else
        Real.exp (‖y‖ - r) - ∑ p ∈ Finset.range (q + 1), (‖y‖ - r) ^ p / (p.factorial : ℝ) :=
    funext (expTaylorAug_def r q)
  rw [hfun]
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun s : ℝ ↦ Real.exp s - ∑ p ∈ Finset.range (q + 1), s ^ p / (p.factorial : ℝ))
      (Real.exp u - ∑ p ∈ Finset.range q, u ^ p / (p.factorial : ℝ)) u := by
    intro u
    simpa [Nat.add_sub_cancel] using hasDerivAt_exp_sub_sum (q + 1) u
  have hg'0 : Real.exp 0 - ∑ p ∈ Finset.range q, (0 : ℝ) ^ p / (p.factorial : ℝ) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
    exact exp_sub_sum_zero m
  exact hasGradientAt_radial_piecewise hr hderiv (exp_sub_sum_zero q) hg'0 x

/-- `expTaylorAug r q` is everywhere differentiable on `E` when `0 < r` and `1 ≤ q`. -/
theorem differentiable_expTaylorAug {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) :
    Differentiable ℝ (expTaylorAug (E := E) r q) :=
  fun x ↦ (hasGradientAt_expTaylorAug hr hq x).differentiableAt

/-- Explicit gradient formula for `expTaylorAug r q` when `0 < r` and `1 ≤ q`. -/
theorem gradient_expTaylorAug {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) (x : E) :
    gradient (expTaylorAug r q) x =
      if ‖x‖ < r then 0 else
        ((Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ)) /
          ‖x‖) • x :=
  (hasGradientAt_expTaylorAug hr hq x).gradient

/-- Radial inner product
`⟪x, ∇(expTaylorAug r q) x⟫_ℝ = (exp(‖x‖ - r) - ∑_{p < q} (‖x‖ - r)^p / p!) * ‖x‖` whenever
`r ≤ ‖x‖`, `0 < r`, and `1 ≤ q`. -/
theorem inner_self_gradient_expTaylorAug {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) {x : E}
    (hx : r ≤ ‖x‖) :
    ⟪x, gradient (expTaylorAug r q) x⟫_ℝ =
      (Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ)) * ‖x‖ := by
  have hx0 : ‖x‖ ≠ 0 := (hr.trans_le hx).ne'
  rw [gradient_expTaylorAug hr hq x, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx)),
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

end Gradient

end Papers.arxiv_2104_00539

end

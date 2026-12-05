module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. G. Bostrem, E. G. Ekomasov, J. Kishine,
   A. S. Ovchinnikov, V. E. Sinitsyn, "Dark discrete breather modes in monoaxial chiral
   helimagnet with easy-plane anisotropy", arXiv:2112.04341 (v1),
   https://arxiv.org/abs/2112.04341, DOI: https://doi.org/10.1103/PhysRevB.104.214420. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Duffing Equation, First Integral, and Single Breather Solutions

This module formalizes the classical cubic Duffing ODE `ψ'' - α ψ + β ψ³ = 0`,
its conserved first integral `c = (ψ')² - α ψ² + (β / 2) ψ⁴`, and the two
separatrix single-breather solutions: the single bright sech-mode and the
single dark tanh-kink.

## Main declarations

* `SolvesDuffing`: predicate stating that `ψ : ℝ → ℝ` solves `ψ'' - α ψ + β ψ³ = 0` on `ℝ`.
* `duffingFirstIntegral`, `duffingFirstIntegral_const`: conserved energy-like first integral.
* `singleBrightBreather`, `solvesDuffing_singleBrightBreather`,
  `duffingFirstIntegral_singleBrightBreather`, `abs_singleBrightBreather_lt_one_iff`: single
  bright breather (`sech`) solution, its zero first integral, and the amplitude bound `2 α < β`.
* `singleDarkBreather`, `solvesDuffing_singleDarkBreather`,
  `duffingFirstIntegral_singleDarkBreather`, `singleDarkBreather_asymptotic_lt_one_iff`: single
  dark kink breather (`tanh`) solution, its first integral `-α² / (2 β)`, asymptotics, and the
  amplitude bound `β < α`.

## Source correspondence

* `DarkBreathers.tex`: Sec. II, Sec. III (`\label{FirstInt}`, amplitude bounds).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04341

open Filter Real Topology

/-! ### Duffing ODE and First Integral Conservation -/

/-- The cubic **Duffing differential equation** `ψ''(z) - α ψ(z) + β ψ(z)³ = 0`
on `ℝ`. -/
def SolvesDuffing (α β : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, HasDerivAt ψ (deriv ψ z) z ∧ HasDerivAt (deriv ψ) (α * ψ z - β * ψ z ^ 3) z

theorem solvesDuffing_def (α β : ℝ) (ψ : ℝ → ℝ) :
    SolvesDuffing α β ψ =
      ∀ z : ℝ, HasDerivAt ψ (deriv ψ z) z ∧ HasDerivAt (deriv ψ) (α * ψ z - β * ψ z ^ 3) z := by
  rfl

/-- Characterization of `SolvesDuffing` via an explicit first-derivative curve `ψ'`. -/
theorem solvesDuffing_of_hasDerivAt {α β : ℝ} {ψ ψ' : ℝ → ℝ}
    (h1 : ∀ z : ℝ, HasDerivAt ψ (ψ' z) z)
    (h2 : ∀ z : ℝ, HasDerivAt ψ' (α * ψ z - β * ψ z ^ 3) z) :
    SolvesDuffing α β ψ := fun z ↦ by
  have hderiv : deriv ψ = ψ' := funext fun w ↦ (h1 w).deriv
  refine ⟨?_, ?_⟩
  · rw [hderiv]; exact h1 z
  · rw [hderiv]; exact h2 z

/-- Negating a solution of the cubic Duffing ODE produces another solution. -/
theorem SolvesDuffing.neg {α β : ℝ} {ψ : ℝ → ℝ} (h : SolvesDuffing α β ψ) :
    SolvesDuffing α β (-ψ) := by
  refine solvesDuffing_of_hasDerivAt (ψ' := fun z ↦ -deriv ψ z)
    (fun z ↦ (h z).1.neg) (fun z ↦ ?_)
  refine (h z).2.neg.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- Translating the spatial variable preserves `SolvesDuffing`. -/
theorem SolvesDuffing.comp_sub {α β : ℝ} {ψ : ℝ → ℝ} (h : SolvesDuffing α β ψ) (z0 : ℝ) :
    SolvesDuffing α β (fun z ↦ ψ (z - z0)) := by
  refine solvesDuffing_of_hasDerivAt (ψ' := fun z ↦ deriv ψ (z - z0)) ?_ ?_
  · intro z
    have hlin : HasDerivAt (fun w : ℝ ↦ w - z0) 1 z := by
      simpa using (hasDerivAt_id z).sub_const z0
    exact (((h (z - z0)).1.comp z hlin).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  · intro z
    have hlin : HasDerivAt (fun w : ℝ ↦ w - z0) 1 z := by
      simpa using (hasDerivAt_id z).sub_const z0
    exact (((h (z - z0)).2.comp z hlin).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)

/-- First integral `I(z) = (ψ'(z))² - α ψ(z)² + (β / 2) ψ(z)⁴` of the Duffing ODE. -/
noncomputable def duffingFirstIntegral (α β : ℝ) (ψ : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv ψ z ^ 2 - α * ψ z ^ 2 + (β / 2) * ψ z ^ 4

theorem duffingFirstIntegral_def (α β : ℝ) (ψ : ℝ → ℝ) (z : ℝ) :
    duffingFirstIntegral α β ψ z = deriv ψ z ^ 2 - α * ψ z ^ 2 + (β / 2) * ψ z ^ 4 := by
  rfl

/-- Along any solution `ψ` of `ψ'' - α ψ + β ψ³ = 0`, `duffingFirstIntegral α β ψ` has
zero derivative everywhere. -/
theorem hasDerivAt_duffingFirstIntegral {α β : ℝ} {ψ : ℝ → ℝ} (h : SolvesDuffing α β ψ)
    (z : ℝ) : HasDerivAt (duffingFirstIntegral α β ψ) 0 z := by
  have h1 := (h z).1
  have h2 := (h z).2
  have hd : HasDerivAt (fun w ↦ deriv ψ w ^ 2 - α * ψ w ^ 2 + (β / 2) * ψ w ^ 4)
      ((2 * deriv ψ z ^ 1 * (α * ψ z - β * ψ z ^ 3)) -
        α * (2 * ψ z ^ 1 * deriv ψ z) +
        (β / 2) * (4 * ψ z ^ 3 * deriv ψ z)) z :=
    (((h2.pow 2).sub ((h1.pow 2).const_mul α)).add ((h1.pow 4).const_mul (β / 2)))
  refine hd.congr_deriv ?_
  ring

/-- **Conservation of the Duffing first integral**: for any solution `ψ` of `SolvesDuffing α β ψ`,
`duffingFirstIntegral α β ψ` is constant on `ℝ`. -/
theorem duffingFirstIntegral_const {α β : ℝ} {ψ : ℝ → ℝ} (h : SolvesDuffing α β ψ)
    (z₁ z₂ : ℝ) : duffingFirstIntegral α β ψ z₁ = duffingFirstIntegral α β ψ z₂ := by
  exact is_const_of_deriv_eq_zero (fun z ↦ (hasDerivAt_duffingFirstIntegral h z).differentiableAt)
    (fun z ↦ (hasDerivAt_duffingFirstIntegral h z).deriv) z₁ z₂

/-! ### Single Bright Breather Solution (`sech`) -/

/-- Single bright breather solution:
`ψ_b(z) = √(2 α / β) / cosh(√α (z - z₀))`. -/
noncomputable def singleBrightBreather (α β z0 z : ℝ) : ℝ :=
  √(2 * α / β) * (Real.cosh (√α * (z - z0)))⁻¹

theorem singleBrightBreather_def (α β z0 z : ℝ) :
    singleBrightBreather α β z0 z = √(2 * α / β) * (Real.cosh (√α * (z - z0)))⁻¹ := by
  rfl

@[simp]
theorem singleBrightBreather_center (α β z0 : ℝ) :
    singleBrightBreather α β z0 z0 = √(2 * α / β) := by
  simp [singleBrightBreather_def]

/-- First derivative of `singleBrightBreather α β z0`. -/
theorem hasDerivAt_singleBrightBreather (α β z0 z : ℝ) :
    HasDerivAt (singleBrightBreather α β z0)
      (-√(2 * α / β) * √α * Real.tanh (√α * (z - z0)) *
        (Real.cosh (√α * (z - z0)))⁻¹) z := by
  have hlin : HasDerivAt (fun w : ℝ ↦ √α * (w - z0)) √α z := by
    simpa using ((hasDerivAt_id z).sub_const z0).const_mul (√α)
  have hinv := (Real.hasDerivAt_inv_cosh (√α * (z - z0))).comp z hlin
  have hmul := hinv.const_mul √(2 * α / β)
  refine (hmul.congr_of_eventuallyEq (.of_forall fun w ↦ by
    dsimp [Function.comp_def]; rw [singleBrightBreather_def])).congr_deriv ?_
  ring

/-- The single bright breather `ψ_b(z)` solves the Duffing ODE
`ψ'' - α ψ + β ψ³ = 0` for `α > 0`, `β > 0`. -/
theorem solvesDuffing_singleBrightBreather {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z0 : ℝ) :
    SolvesDuffing α β (singleBrightBreather α β z0) := by
  refine solvesDuffing_of_hasDerivAt
    (ψ' := fun z ↦ -√(2 * α / β) * √α * Real.tanh (√α * (z - z0)) *
      (Real.cosh (√α * (z - z0)))⁻¹)
    (hasDerivAt_singleBrightBreather α β z0) (fun z ↦ ?_)
  set A := √(2 * α / β)
  set w := √α
  set u := w * (z - z0)
  have hu : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
    simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
  have htanh := (Real.hasDerivAt_tanh u).comp z hu
  have hcosh := (Real.hasDerivAt_inv_cosh u).comp z hu
  have hprod := (htanh.mul hcosh).const_mul (-A * w)
  refine (hprod.congr_of_eventuallyEq (.of_forall fun t ↦ by
    dsimp [Function.comp_def]; ring)).congr_deriv ?_
  have hw2 : w ^ 2 = α := Real.sq_sqrt hα.le
  have hA2 : A ^ 2 = 2 * α / β := Real.sq_sqrt (by positivity)
  have hsech2 : 1 - Real.tanh u ^ 2 = 1 / Real.cosh u ^ 2 := Real.one_sub_tanh_sq u
  have htanh2 : Real.tanh u ^ 2 = 1 - (Real.cosh u)⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div]
    linarith [hsech2]
  have hcoef : β * A ^ 2 = 2 * α := by rw [hA2]; field_simp [hβ.ne']
  rw [singleBrightBreather_def]
  change (-A * w) * ((1 / Real.cosh u ^ 2 * w) * (Real.cosh u)⁻¹ +
      Real.tanh u * (-Real.tanh u * (Real.cosh u)⁻¹ * w)) =
    α * (A * (Real.cosh u)⁻¹) - β * (A * (Real.cosh u)⁻¹) ^ 3
  calc
    (-A * w) * ((1 / Real.cosh u ^ 2 * w) * (Real.cosh u)⁻¹ +
        Real.tanh u * (-Real.tanh u * (Real.cosh u)⁻¹ * w))
      = -A * w ^ 2 * (Real.cosh u)⁻¹ * (1 / Real.cosh u ^ 2 - Real.tanh u ^ 2) := by ring
    _ = -A * α * (Real.cosh u)⁻¹ * (2 * (Real.cosh u)⁻¹ ^ 2 - 1) := by
          rw [hw2, htanh2, inv_pow, ← one_div]
          ring
    _ = α * (A * (Real.cosh u)⁻¹) - (2 * α) * A * (Real.cosh u)⁻¹ ^ 3 := by ring
    _ = α * (A * (Real.cosh u)⁻¹) - (β * A ^ 2) * A * (Real.cosh u)⁻¹ ^ 3 := by rw [hcoef]
    _ = α * (A * (Real.cosh u)⁻¹) - β * (A * (Real.cosh u)⁻¹) ^ 3 := by ring

/-- The single bright breather has first integral `duffingFirstIntegral α β ψ_b z = 0`. -/
theorem duffingFirstIntegral_singleBrightBreather {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (z0 z : ℝ) : duffingFirstIntegral α β (singleBrightBreather α β z0) z = 0 := by
  rw [duffingFirstIntegral_const (solvesDuffing_singleBrightBreather hα hβ z0) z z0]
  rw [duffingFirstIntegral_def, (hasDerivAt_singleBrightBreather α β z0 z0).deriv,
    singleBrightBreather_center]
  have hA2 : √(2 * α / β) ^ 2 = 2 * α / β := Real.sq_sqrt (by positivity)
  simp only [sub_self, mul_zero, Real.tanh_zero, Real.cosh_zero, inv_one, mul_one]
  calc
    0 ^ 2 - α * √(2 * α / β) ^ 2 + β / 2 * √(2 * α / β) ^ 4
      = -α * (√(2 * α / β) ^ 2) + (β / 2) * (√(2 * α / β) ^ 2) ^ 2 := by ring
    _ = -α * (2 * α / β) + (β / 2) * (2 * α / β) ^ 2 := by rw [hA2]
    _ = 0 := by field_simp [hβ.ne']; ring

/-- Peak bound and amplitude-smallness criterion `2 α < β` for the single bright breather:
`|ψ_b(z)| ≤ √(2 α / β)` everywhere, and `∀ z, |ψ_b(z)| < 1 ↔ 2 α < β`. -/
theorem abs_singleBrightBreather_le {α β : ℝ} (z0 z : ℝ) :
    |singleBrightBreather α β z0 z| ≤ √(2 * α / β) := by
  rw [singleBrightBreather_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_inv, abs_of_pos (Real.cosh_pos _)]
  have hle : (Real.cosh (√α * (z - z0)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hle

theorem abs_singleBrightBreather_lt_one_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z0 : ℝ) :
    (∀ z : ℝ, |singleBrightBreather α β z0 z| < 1) ↔ 2 * α < β := by
  constructor
  · intro h
    have h0 := h z0
    rw [singleBrightBreather_center, abs_of_nonneg (Real.sqrt_nonneg _)] at h0
    have hsq : 2 * α / β < 1 := by
      have := pow_lt_pow_left₀ h0 (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity), one_pow] at this
    exact (div_lt_one hβ).mp hsq
  · intro h2 z
    have hsq : √(2 * α / β) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact (div_lt_one hβ).mpr h2
    exact (abs_singleBrightBreather_le z0 z).trans_lt hsq

/-- Spatial localization of the single bright breather: `ψ_b(z) → 0` as `z → +∞` and `z → -∞`. -/
theorem tendsto_singleBrightBreather_atTop {α β : ℝ} (hα : 0 < α) (z0 : ℝ) :
    Tendsto (singleBrightBreather α β z0) atTop (𝓝 0) := by
  have hsub : Tendsto (fun z : ℝ ↦ z - z0) atTop atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right atTop (-z0) tendsto_id
  have harg : Tendsto (fun z : ℝ ↦ √α * (z - z0)) atTop atTop :=
    hsub.const_mul_atTop (Real.sqrt_pos.mpr hα)
  have hinv : Tendsto (fun z : ℝ ↦ (Real.cosh (√α * (z - z0)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atTop.comp harg)
  have hfn : singleBrightBreather α β z0 =
      fun z ↦ √(2 * α / β) * (Real.cosh (√α * (z - z0)))⁻¹ :=
    funext fun z ↦ singleBrightBreather_def α β z0 z
  rw [hfn]
  simpa using hinv.const_mul √(2 * α / β)

theorem tendsto_singleBrightBreather_atBot {α β : ℝ} (hα : 0 < α) (z0 : ℝ) :
    Tendsto (singleBrightBreather α β z0) atBot (𝓝 0) := by
  have hsub : Tendsto (fun z : ℝ ↦ z - z0) atBot atBot := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atBot_add_const_right atBot (-z0) tendsto_id
  have harg : Tendsto (fun z : ℝ ↦ √α * (z - z0)) atBot atBot :=
    hsub.const_mul_atBot (Real.sqrt_pos.mpr hα)
  have hinv : Tendsto (fun z : ℝ ↦ (Real.cosh (√α * (z - z0)))⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atBot.comp harg)
  have hfn : singleBrightBreather α β z0 =
      fun z ↦ √(2 * α / β) * (Real.cosh (√α * (z - z0)))⁻¹ :=
    funext fun z ↦ singleBrightBreather_def α β z0 z
  rw [hfn]
  simpa using hinv.const_mul √(2 * α / β)

/-! ### Single Dark Breather Solution (`tanh`) -/

/-- Single dark kink breather solution:
`ψ_d(z) = √(α / β) tanh(√(-α / 2) (z - z₀))` (for `α < 0`, `β < 0`). -/
noncomputable def singleDarkBreather (α β z0 z : ℝ) : ℝ :=
  √(α / β) * Real.tanh (√(-α / 2) * (z - z0))

theorem singleDarkBreather_def (α β z0 z : ℝ) :
    singleDarkBreather α β z0 z = √(α / β) * Real.tanh (√(-α / 2) * (z - z0)) := by
  rfl

/-- First derivative of `singleDarkBreather α β z0`. -/
theorem hasDerivAt_singleDarkBreather (α β z0 z : ℝ) :
    HasDerivAt (singleDarkBreather α β z0)
      (√(α / β) * √(-α / 2) * (1 / Real.cosh (√(-α / 2) * (z - z0)) ^ 2)) z := by
  have hlin : HasDerivAt (fun w : ℝ ↦ √(-α / 2) * (w - z0)) √(-α / 2) z := by
    simpa using ((hasDerivAt_id z).sub_const z0).const_mul (√(-α / 2))
  have ht := (Real.hasDerivAt_tanh (√(-α / 2) * (z - z0))).comp z hlin
  refine ((ht.const_mul √(α / β)).congr_of_eventuallyEq (.of_forall fun w ↦ by
    dsimp [Function.comp_def]; rw [singleDarkBreather_def])).congr_deriv ?_
  ring

/-- Both branches `±singleDarkBreather α β z0` solve the Duffing ODE
`ψ'' - α ψ + β ψ³ = 0` for `α < 0`, `β < 0`. -/
theorem solvesDuffing_singleDarkBreather {α β : ℝ} (hα : α < 0) (hβ : β < 0) (z0 : ℝ) :
    SolvesDuffing α β (singleDarkBreather α β z0) := by
  refine solvesDuffing_of_hasDerivAt
    (ψ' := fun z ↦ √(α / β) * √(-α / 2) * (1 / Real.cosh (√(-α / 2) * (z - z0)) ^ 2))
    (hasDerivAt_singleDarkBreather α β z0) (fun z ↦ ?_)
  set A := √(α / β)
  set w := √(-α / 2)
  set u := w * (z - z0)
  have hu : HasDerivAt (fun t : ℝ ↦ w * (t - z0)) w z := by
    simpa using ((hasDerivAt_id z).sub_const z0).const_mul w
  have hinv := (Real.hasDerivAt_inv_cosh u).comp z hu
  have hsq : HasDerivAt (fun t : ℝ ↦ (Real.cosh (w * (t - z0)))⁻¹ ^ 2)
      (2 * (Real.cosh u)⁻¹ ^ 1 * (-Real.tanh u * (Real.cosh u)⁻¹ * w)) z :=
    hinv.pow 2
  have hfull := hsq.const_mul (A * w)
  refine (hfull.congr_of_eventuallyEq (.of_forall fun t ↦ by
    dsimp [Function.comp_def]; rw [one_div, inv_pow, mul_assoc])).congr_deriv ?_
  have hw2 : w ^ 2 = -α / 2 := Real.sq_sqrt (by linarith)
  have hA2 : A ^ 2 = α / β := Real.sq_sqrt (div_pos_of_neg_of_neg hα hβ).le
  have hsech2 : 1 / Real.cosh u ^ 2 = 1 - Real.tanh u ^ 2 := (Real.one_sub_tanh_sq u).symm
  have hcoef : β * A ^ 2 = α := by rw [hA2]; exact mul_div_cancel₀ α hβ.ne
  rw [singleDarkBreather_def]
  change (A * w) * (2 * (Real.cosh u)⁻¹ ^ 1 * (-Real.tanh u * (Real.cosh u)⁻¹ * w)) =
    α * (A * Real.tanh u) - β * (A * Real.tanh u) ^ 3
  calc
    (A * w) * (2 * (Real.cosh u)⁻¹ ^ 1 * (-Real.tanh u * (Real.cosh u)⁻¹ * w))
      = -2 * A * w ^ 2 * Real.tanh u * (1 / Real.cosh u ^ 2) := by
          rw [one_div, inv_pow]; ring
    _ = -2 * A * (-α / 2) * Real.tanh u * (1 - Real.tanh u ^ 2) := by rw [hw2, hsech2]
    _ = α * (A * Real.tanh u) - α * A * Real.tanh u ^ 3 := by ring
    _ = α * (A * Real.tanh u) - (β * A ^ 2) * A * Real.tanh u ^ 3 := by rw [hcoef]
    _ = α * (A * Real.tanh u) - β * (A * Real.tanh u) ^ 3 := by ring

theorem solvesDuffing_neg_singleDarkBreather {α β : ℝ} (hα : α < 0) (hβ : β < 0) (z0 : ℝ) :
    SolvesDuffing α β (-singleDarkBreather α β z0) :=
  (solvesDuffing_singleDarkBreather hα hβ z0).neg

/-- The single dark breather has first integral `duffingFirstIntegral α β ψ_d z = -α² / (2 β)`. -/
theorem duffingFirstIntegral_singleDarkBreather {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    (z0 z : ℝ) : duffingFirstIntegral α β (singleDarkBreather α β z0) z = -(α ^ 2 / (2 * β)) := by
  rw [duffingFirstIntegral_const (solvesDuffing_singleDarkBreather hα hβ z0) z z0]
  rw [duffingFirstIntegral_def, (hasDerivAt_singleDarkBreather α β z0 z0).deriv,
    singleDarkBreather_def]
  simp only [sub_self, mul_zero, Real.tanh_zero, Real.cosh_zero, one_pow, div_one, mul_one,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), sub_zero, add_zero]
  have hw2 : √(-α / 2) ^ 2 = -α / 2 := Real.sq_sqrt (by linarith)
  have hA2 : √(α / β) ^ 2 = α / β := Real.sq_sqrt (div_pos_of_neg_of_neg hα hβ).le
  calc
    (√(α / β) * √(-α / 2)) ^ 2 = √(α / β) ^ 2 * √(-α / 2) ^ 2 := by ring
    _ = (α / β) * (-α / 2) := by rw [hA2, hw2]
    _ = -(α ^ 2 / (2 * β)) := by ring

/-- Pointwise bound `|ψ_d(z)| < √(α / β)` and asymptotic limits `±√(α / β)` as `z → ±∞`,
together with the amplitude-smallness threshold `β < α` (for `α < 0`, `β < 0`). -/
theorem abs_singleDarkBreather_lt {α β : ℝ} (hα : α < 0) (hβ : β < 0) (z0 z : ℝ) :
    |singleDarkBreather α β z0 z| < √(α / β) := by
  rw [singleDarkBreather_def, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (div_pos_of_neg_of_neg hα hβ))]
  have ht : |Real.tanh (√(-α / 2) * (z - z0))| < 1 := abs_lt.mpr ⟨neg_one_lt_tanh _, tanh_lt_one _⟩
  exact mul_lt_of_lt_one_right (Real.sqrt_pos.mpr (div_pos_of_neg_of_neg hα hβ)) ht

theorem singleDarkBreather_asymptotic_lt_one_iff {α β : ℝ} (hα : α < 0) (hβ : β < 0) :
    √(α / β) < 1 ↔ β < α := by
  have hpos : 0 < α / β := div_pos_of_neg_of_neg hα hβ
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one_of_neg hβ]

theorem tendsto_singleDarkBreather_atTop {α β : ℝ} (hα : α < 0) (z0 : ℝ) :
    Tendsto (singleDarkBreather α β z0) atTop (𝓝 √(α / β)) := by
  have hw : 0 < √(-α / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsub : Tendsto (fun z : ℝ ↦ z - z0) atTop atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right atTop (-z0) tendsto_id
  have harg : Tendsto (fun z : ℝ ↦ √(-α / 2) * (z - z0)) atTop atTop := hsub.const_mul_atTop hw
  have hfn : singleDarkBreather α β z0 =
      fun z ↦ √(α / β) * Real.tanh (√(-α / 2) * (z - z0)) :=
    funext fun z ↦ singleDarkBreather_def α β z0 z
  rw [hfn]
  simpa using (Real.tendsto_tanh_atTop.comp harg).const_mul √(α / β)

theorem tendsto_singleDarkBreather_atBot {α β : ℝ} (hα : α < 0) (z0 : ℝ) :
    Tendsto (singleDarkBreather α β z0) atBot (𝓝 (-√(α / β))) := by
  have hw : 0 < √(-α / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsub : Tendsto (fun z : ℝ ↦ z - z0) atBot atBot := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atBot_add_const_right atBot (-z0) tendsto_id
  have harg : Tendsto (fun z : ℝ ↦ √(-α / 2) * (z - z0)) atBot atBot := hsub.const_mul_atBot hw
  have hfn : singleDarkBreather α β z0 =
      fun z ↦ √(α / β) * Real.tanh (√(-α / 2) * (z - z0)) :=
    funext fun z ↦ singleDarkBreather_def α β z0 z
  rw [hfn]
  simpa using (Real.tendsto_tanh_atBot.comp harg).const_mul √(α / β)

end Papers.arxiv_2112_04341

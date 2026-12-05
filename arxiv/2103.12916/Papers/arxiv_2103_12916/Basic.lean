module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2103_12916.Defs

import PaperLib.Analysis.SpecialFunctions.Gudermannian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Foundational Lemmas: Vacua, Linearisation, Reflection, Lorentz Factor, and Hyperbolic Integrals

This module proves the basic results built directly upon `Papers.arxiv_2103_12916.Defs`:
constant vacuum solutions of Klein–Gordon, Sine–Gordon, and `φ⁴` equations; the linearised
Sine–Gordon dispersion relation; spatial reflection taking kinks to antikinks; analytical
properties of the Lorentz factor `lorentzGamma`; topological charge boundary evaluation; and
closed-form hyperbolic integrals for `sech`, `sech²`, and `sech⁴`.

## Main declarations

* `Papers.arxiv_2103_12916.isKleinGordonSol_const_vacuum`,
  `Papers.arxiv_2103_12916.isSineGordonSol_const_two_pi_mul_int`,
  `Papers.arxiv_2103_12916.isPhi4Sol_const_one`,
  `Papers.arxiv_2103_12916.isPhi4Sol_const_neg_one`: constant vacuum PDE solutions.
* `Papers.arxiv_2103_12916.linearizedSG_planeWave_iff`: dispersion relation `ω² = 1 + κ²`.
* `Papers.arxiv_2103_12916.isAntikink_reflectX_iff`, `Papers.arxiv_2103_12916.IsKink.reflectX`:
  kink-to-antikink spatial reflection.
* `Papers.arxiv_2103_12916.topologicalCharge_eq_of_tendsto`: boundary-limit formula for
  topological charge.
* `Papers.arxiv_2103_12916.lorentzGamma_pos`, `Papers.arxiv_2103_12916.lorentzGamma_sq_mul`,
  `Papers.arxiv_2103_12916.hasDerivAt_lorentzGamma`: basic Lorentz factor calculus.
* `Papers.arxiv_2103_12916.integral_inv_cosh`, `Papers.arxiv_2103_12916.integral_inv_cosh_sq`,
  `Papers.arxiv_2103_12916.integral_inv_cosh_pow_four`: closed-form `sech` integrals.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 2 (`\label{s:kgequ}`), Section 3
  (`\label{s:s:sG}`, `\label{s:linsg}`), Section 4.1, Section 4.2.1 (\eqref{sechsqiden}),
  Section 4.2.2 (\eqref{engphi}), and Section 4.5 (\eqref{gamma}).

## Notes

* Section 2 (line 76) infers `V'(u₀) = 0` from `V(u₀) = 0` using the nonnegativity assumption
  `V ≥ 0` stated in Sections 3–4; `isKleinGordonSol_const_vacuum` makes `∀ w, 0 ≤ V w` explicit.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

/-! ### Constant Vacuum Solutions and Linearised Sine–Gordon -/

section VacuumAndLinearised

/-- A constant field at a nonnegative-potential vacuum `u₀` (so `u₀` is a global minimum and
`V'(u₀) = 0`) solves the Klein–Gordon equation everywhere. -/
theorem isKleinGordonSol_const_vacuum {V : ℝ → ℝ} {u₀ : ℝ}
    (hV_nonneg : ∀ w, 0 ≤ V w) (hvac : IsVacuum V u₀)
    (hV_diff : DifferentiableAt ℝ V u₀) :
    IsKleinGordonSol V (fun _ _ ↦ u₀) := by
  have hmin : IsLocalMin V u₀ := Filter.Eventually.of_forall fun w ↦ by
    rw [(isVacuum_iff V u₀).mp hvac]
    exact hV_nonneg w
  have hV' : deriv V u₀ = 0 := hmin.deriv_eq_zero
  rw [isKleinGordonSol_iff]
  intro x t
  refine ⟨differentiableAt_const u₀, ?_, differentiableAt_const u₀, ?_, hV_diff, ?_⟩
  · simp
  · simp
  · simp [hV']

/-- Constant vacuum solutions `u_n(x, t) = 2πn` (`n ∈ ℤ`) of the Sine–Gordon equation. -/
theorem isSineGordonSol_const_two_pi_mul_int (n : ℤ) :
    IsSineGordonSol (fun _ _ ↦ 2 * Real.pi * n) := by
  rw [isSineGordonSol_def]
  exact isKleinGordonSol_const_vacuum sgPotential_nonneg
    ((isVacuum_iff _ _).mpr (sgPotential_eq_zero_iff.mpr ⟨n, rfl⟩))
    (hasDerivAt_sgPotential _).differentiableAt

/-- Constant vacuum solutions `u = ±1` of the `φ⁴` equation. -/
theorem isPhi4Sol_const_one : IsPhi4Sol (fun _ _ ↦ 1) := by
  rw [isPhi4Sol_def]
  exact isKleinGordonSol_const_vacuum phi4Potential_nonneg
    ((isVacuum_iff _ _).mpr (phi4Potential_eq_zero_iff.mpr (Or.inr rfl)))
    (hasDerivAt_phi4Potential _).differentiableAt

theorem isPhi4Sol_const_neg_one : IsPhi4Sol (fun _ _ ↦ -1) := by
  rw [isPhi4Sol_def]
  exact isKleinGordonSol_const_vacuum phi4Potential_nonneg
    ((isVacuum_iff _ _).mpr (phi4Potential_eq_zero_iff.mpr (Or.inl rfl)))
    (hasDerivAt_phi4Potential _).differentiableAt

/-- Cubic remainder bound justifying the linearisation `V'(u) = sin u ≈ u` for small `|u|`
(Section 3.1, lines 93–101). -/
theorem abs_deriv_sgPotential_sub_self_le (u : ℝ) :
    |deriv sgPotential u - u| ≤ |u| ^ 3 / 6 := by
  rw [deriv_sgPotential, abs_sub_comm]
  exact Real.abs_sub_sin_le u

/-- **Linearised Sine–Gordon dispersion relation** (eq. \eqref{clindisprel}): for `A ≠ 0`, the
complex plane wave `u(x, t) = A exp(i (κ x - ω t))` solves the linearised Sine–Gordon equation
if and only if `ω² = 1 + κ²`. -/
theorem linearizedSG_planeWave_iff {A : ℂ} (hA : A ≠ 0) (κ ω : ℝ) :
    IsLinearizedSGSol (fun x t ↦ A * Complex.exp (Complex.I * (κ * x - ω * t))) ↔
      ω ^ 2 = 1 + κ ^ 2 := by
  let u : ℝ → ℝ → ℂ := fun x t ↦ A * Complex.exp (Complex.I * (κ * x - ω * t))
  have harg_x (y t : ℝ) :
      HasDerivAt (fun z : ℝ ↦ Complex.I * (κ * (z : ℂ) - ω * t)) (Complex.I * κ) y := by
    have hz : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    convert ((hz.const_mul (κ : ℂ)).sub_const ((ω : ℂ) * t)).const_mul Complex.I using 1
    simp
  have harg_t (x s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ Complex.I * (κ * (x : ℂ) - ω * r)) (-Complex.I * ω) s := by
    have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    convert (((hasDerivAt_const s ((κ : ℂ) * x)).sub (hr.const_mul (ω : ℂ))).const_mul
      Complex.I) using 1
    simp [mul_comm]
  have hux (y t : ℝ) :
      HasDerivAt (fun z ↦ u z t) (Complex.I * κ * u y t) y := by
    have hcexp := ((harg_x y t).cexp).const_mul A
    convert hcexp using 1
    simp only [u]
    ring
  have hux_eq (t : ℝ) :
      (fun y ↦ deriv (fun z ↦ u z t) y) = fun y ↦ Complex.I * κ * u y t :=
    funext fun y ↦ (hux y t).deriv
  have huxx (x t : ℝ) :
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (-(κ : ℂ) ^ 2 * u x t) x := by
    rw [hux_eq t]
    convert (hux x t).const_mul (Complex.I * κ) using 1
    symm
    calc Complex.I * κ * (Complex.I * κ * u x t)
        = Complex.I ^ 2 * κ ^ 2 * u x t := by ring
      _ = -(κ : ℂ) ^ 2 * u x t := by rw [Complex.I_sq]; ring
  have hut (x s : ℝ) :
      HasDerivAt (fun r ↦ u x r) (-Complex.I * ω * u x s) s := by
    have hcexp := ((harg_t x s).cexp).const_mul A
    convert hcexp using 1
    simp only [u]
    ring
  have hut_eq (x : ℝ) :
      (fun s ↦ deriv (fun r ↦ u x r) s) = fun s ↦ -Complex.I * ω * u x s :=
    funext fun s ↦ (hut x s).deriv
  have hutt (x t : ℝ) :
      HasDerivAt (fun s ↦ deriv (fun r ↦ u x r) s) (-(ω : ℂ) ^ 2 * u x t) t := by
    rw [hut_eq x]
    convert (hut x t).const_mul (-Complex.I * ω) using 1
    symm
    calc -Complex.I * ω * (-Complex.I * ω * u x t)
        = Complex.I ^ 2 * ω ^ 2 * u x t := by ring
      _ = -(ω : ℂ) ^ 2 * u x t := by rw [Complex.I_sq]; ring
  have hu_ne (x t : ℝ) : u x t ≠ 0 :=
    mul_ne_zero hA (Complex.exp_ne_zero _)
  change IsLinearizedSGSol u ↔ ω ^ 2 = 1 + κ ^ 2
  rw [isLinearizedSGSol_iff]
  constructor
  · intro hsol
    have h0 := (hsol 0 0).2.2.2.2
    rw [(hutt 0 0).deriv, (huxx 0 0).deriv] at h0
    have hfac : (-((ω : ℂ) ^ 2) + (κ : ℂ) ^ 2 + 1) * u 0 0 = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp hfac with hc | hzero
    · have hc' : ((ω ^ 2 : ℝ) : ℂ) = ((1 + κ ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination -hc
      exact Complex.ofReal_injective hc'
    · exact absurd hzero (hu_ne 0 0)
  · intro hdisp x t
    refine ⟨(hux x t).differentiableAt, (huxx x t).differentiableAt,
      (hut x t).differentiableAt, (hutt x t).differentiableAt, ?_⟩
    rw [(hutt x t).deriv, (huxx x t).deriv]
    have hdispC : ((ω : ℂ) ^ 2) = 1 + (κ : ℂ) ^ 2 := by exact_mod_cast hdisp
    linear_combination -u x t * hdispC

end VacuumAndLinearised

/-! ### Kink–Antikink Spatial Reflection -/

section Reflection

private theorem deriv_reflectX {f : ℝ → ℝ} (x : ℝ) :
    deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
  by_cases hf : DifferentiableAt ℝ f (-x)
  · have h := (hf.hasDerivAt.comp x (hasDerivAt_neg x)).deriv
    simpa [Function.comp_def] using h
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ f (-y)) x := by
      intro hcomp
      have hcomp' : DifferentiableAt ℝ (fun y ↦ f (-y)) (- -x) := by simpa using hcomp
      have hdiff : DifferentiableAt ℝ (fun z ↦ (fun y ↦ f (-y)) (-z)) (-x) :=
        hcomp'.comp (-x) (hasDerivAt_neg (-x)).differentiableAt
      have heq : (fun z ↦ (fun y ↦ f (-y)) (-z)) = f := by ext z; simp
      rw [heq] at hdiff
      exact hf hdiff
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, neg_zero]

/-- Spatial reflection preserves classical solutions of any nonlinear Klein–Gordon equation. -/
theorem isKleinGordonSol_reflectX_iff (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsKleinGordonSol V (reflectX u) ↔ IsKleinGordonSol V u := by
  suffices h : ∀ w, IsKleinGordonSol V w → IsKleinGordonSol V (reflectX w) by
    refine ⟨fun hr ↦ ?_, h u⟩
    simpa [reflectX_reflectX] using h (reflectX u) hr
  intro w hw
  rw [isKleinGordonSol_iff] at hw ⊢
  simp_rw [reflectX_apply]
  intro x t
  obtain ⟨hx1, hx2, ht1, ht2, hV, hpde⟩ := hw (-x) t
  have hdx1 : HasDerivAt (fun y ↦ w (-y) t) (-deriv (fun z ↦ w z t) (-x)) x := by
    convert hx1.hasDerivAt.comp x (hasDerivAt_neg x) using 1
    · rfl
    · ring
  have hdx_eq : (fun y ↦ deriv (fun z ↦ w (-z) t) y) =
      fun y ↦ -deriv (fun z ↦ w z t) (-y) :=
    funext fun y ↦ deriv_reflectX (f := fun z ↦ w z t) y
  have hdx2 : HasDerivAt (fun y ↦ deriv (fun z ↦ w (-z) t) y)
      (deriv (fun y ↦ deriv (fun z ↦ w z t) y) (-x)) x := by
    rw [hdx_eq]
    convert (hx2.hasDerivAt.comp x (hasDerivAt_neg x)).neg using 1
    · rfl
    · ring
  refine ⟨hdx1.differentiableAt, hdx2.differentiableAt, ht1, ht2, hV, ?_⟩
  rw [hdx2.deriv]
  exact hpde

/-- Spatial reflection maps kink boundary conditions to antikink boundary conditions and vice
versa. -/
theorem isAntikinkBoundary_reflectX_iff (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsAntikinkBoundary (reflectX u) u₀ u₁ ↔ IsKinkBoundary u u₀ u₁ := by
  simp only [isAntikinkBoundary_iff, isKinkBoundary_iff, reflectX_apply]
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def] using h2.comp Filter.tendsto_neg_atBot_atTop
    · simpa [Function.comp_def] using h1.comp Filter.tendsto_neg_atTop_atBot
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def] using h2.comp Filter.tendsto_neg_atBot_atTop
    · simpa [Function.comp_def] using h1.comp Filter.tendsto_neg_atTop_atBot

/-- **Kink–antikink reflection theorem** (Section 4.1, lines 157–168): if `u_K` is a kink
solution of the Klein–Gordon equation, then `u_{K̄}(x, t) = u_K(-x, t)` is an antikink solution. -/
theorem isAntikink_reflectX_iff (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsAntikink V (reflectX u) u₀ u₁ ↔ IsKink V u u₀ u₁ := by
  simp only [isAntikink_iff, isKink_iff, isKleinGordonSol_reflectX_iff,
    isAntikinkBoundary_reflectX_iff]

theorem IsKink.reflectX {V : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ}
    (h : IsKink V u u₀ u₁) : IsAntikink V (reflectX u) u₀ u₁ :=
  (isAntikink_reflectX_iff V u u₀ u₁).mpr h

end Reflection

/-! ### Topological Charge and Lorentz Factor Calculus -/

section TopologicalChargeAndLorentz

/-- Evaluation of topological charge from asymptotic boundary limits `u_bot` and `u_top`. -/
theorem topologicalCharge_eq_of_tendsto {u : ℝ → ℝ → ℝ} {t u_bot u_top : ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hint : Integrable (fun x ↦ deriv (fun y ↦ u y t) x))
    (hbot : Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds u_bot))
    (htop : Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds u_top)) :
    topologicalCharge u t = (u_top - u_bot) / (2 * Real.pi) := by
  rw [topologicalCharge_def,
    MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun x ↦ (hdiff x).hasDerivAt) hint hbot htop,
    div_eq_inv_mul]

theorem lorentzGamma_pos {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) : 0 < lorentzGamma v := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [lorentzGamma_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr h1)

theorem lorentzGamma_ne_zero {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) : lorentzGamma v ≠ 0 :=
  (lorentzGamma_pos hv).ne'

theorem one_le_lorentzGamma {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) : 1 ≤ lorentzGamma v := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hle : Real.sqrt (1 - v ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  rw [lorentzGamma_def]
  exact one_le_inv₀ (Real.sqrt_pos.mpr h1) |>.mpr hle

theorem one_lt_lorentzGamma {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) (hv0 : v ≠ 0) :
    1 < lorentzGamma v := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hlt : Real.sqrt (1 - v ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_ne_zero hv0]
  rw [lorentzGamma_def]
  exact one_lt_inv₀ (Real.sqrt_pos.mpr h1) |>.mpr hlt

@[simp]
theorem lorentzGamma_zero : lorentzGamma 0 = 1 := by
  simp [lorentzGamma_def]

@[simp]
theorem lorentzGamma_neg (v : ℝ) : lorentzGamma (-v) = lorentzGamma v := by
  simp [lorentzGamma_def]

/-- Fundamental Lorentz identity: `γ² (1 - v²) = 1` for `v ∈ (-1, 1)`. -/
theorem lorentzGamma_sq_mul {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    lorentzGamma v ^ 2 * (1 - v ^ 2) = 1 := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [lorentzGamma_def, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

theorem lorentzGamma_sq_sub_mul_sq {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    lorentzGamma v ^ 2 - (lorentzGamma v * v) ^ 2 = 1 := by
  calc lorentzGamma v ^ 2 - (lorentzGamma v * v) ^ 2
      = lorentzGamma v ^ 2 * (1 - v ^ 2) := by ring
    _ = 1 := lorentzGamma_sq_mul hv

theorem lorentzGamma_eq_rpow {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    lorentzGamma v = (1 - v ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have h1 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [lorentzGamma_def, Real.sqrt_eq_rpow, ← Real.rpow_neg h1]

/-- Derivative of the Lorentz factor `γ(v) = (1 - v²)⁻¹/²` for `v ∈ (-1, 1)`. -/
theorem hasDerivAt_lorentzGamma {v : ℝ} (hv : v ∈ Set.Ioo (-1) 1) :
    HasDerivAt lorentzGamma (v * lorentzGamma v ^ 3) v := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hf : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-2 * v) v := by
    convert (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v) using 1
    ring
  have hsqrt : HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2))
      ((-2 * v) / (2 * Real.sqrt (1 - v ^ 2))) v :=
    hf.sqrt h1.ne'
  have hinv : HasDerivAt (fun w : ℝ ↦ (Real.sqrt (1 - w ^ 2))⁻¹)
      (-(-2 * v / (2 * Real.sqrt (1 - v ^ 2))) / Real.sqrt (1 - v ^ 2) ^ 2) v :=
    hsqrt.inv (Real.sqrt_pos.mpr h1).ne'
  have hloc : (fun w : ℝ ↦ (Real.sqrt (1 - w ^ 2))⁻¹) = lorentzGamma :=
    funext fun w ↦ (lorentzGamma_def w).symm
  rw [hloc] at hinv
  convert hinv using 1
  rw [lorentzGamma_def]
  have hs : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  field_simp

end TopologicalChargeAndLorentz

/-! ### Hyperbolic Integrals and Affine Change of Variables -/

section HyperbolicAndIntegrals

/-- Exponential identity for `sech² x = (cosh x)⁻²` (eq. \eqref{sechsqiden}):
`(cosh x)⁻² = 4 / (exp (2 x) + exp (-2 x) + 2)`. -/
theorem inv_cosh_sq_eq_exp (x : ℝ) :
    (Real.cosh x)⁻¹ ^ 2 = 4 / (Real.exp (2 * x) + Real.exp (-2 * x) + 2) := by
  rw [Real.cosh_eq, inv_div, div_pow]
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp x ^ 2 = Real.exp (2 * x) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by rw [sq, ← Real.exp_add]; ring_nf
  have hden : Real.exp x + Real.exp (-x) ≠ 0 :=
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'
  have hden2 : Real.exp (2 * x) + Real.exp (-2 * x) + 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (pow_ne_zero 2 hden) hden2]
  calc (2 : ℝ) ^ 2 * (Real.exp (2 * x) + Real.exp (-2 * x) + 2)
      = 4 * (Real.exp x ^ 2 + Real.exp (-x) ^ 2 + 2 * (Real.exp x * Real.exp (-x))) := by
          rw [h1, h2, h3]; ring
    _ = 4 * (Real.exp x + Real.exp (-x)) ^ 2 := by ring

/-- Upper exponential bound `(cosh x)⁻¹ ≤ 2 * exp (-|x|)`. -/
theorem inv_cosh_le_two_mul_exp_neg_abs (x : ℝ) :
    (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-|x|) := by
  have hcosh : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_abs_le x]
  have hpos : 0 < Real.exp |x| / 2 := by positivity
  calc (Real.cosh x)⁻¹ ≤ (Real.exp |x| / 2)⁻¹ := inv_anti₀ hpos hcosh
    _ = 2 * Real.exp (-|x|) := by rw [inv_div, Real.exp_neg]; ring

/-- Integrability of `exp (-a * |x|)` on `ℝ` for `a > 0`. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * |x|)) := by
  have hbot : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]
    ring_nf
  have htop : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hbot.union htop

/-- Integrability of `(cosh x)⁻¹` on `ℝ`. -/
theorem integrable_inv_cosh : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹) := by
  have hdom : Integrable (fun x : ℝ ↦ 2 * Real.exp (-1 * |x|)) :=
    (integrable_exp_neg_mul_abs zero_lt_one).const_mul 2
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le)]
  simpa using inv_cosh_le_two_mul_exp_neg_abs x

/-- `∫_{-∞}^∞ (cosh x)⁻¹ dx = π`. -/
theorem integral_inv_cosh : ∫ x : ℝ, (Real.cosh x)⁻¹ = Real.pi := by
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto Real.hasDerivAt_gudermannian
    integrable_inv_cosh
    (Real.tendsto_gudermannian_atBot.mono_right nhdsWithin_le_nhds)
    (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds)
  linarith

/-- Integrability of `(cosh x)⁻²` on `ℝ`. -/
theorem integrable_inv_cosh_sq : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2) := by
  refine integrable_inv_cosh.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc1 : (Real.cosh x)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  have hpos : 0 ≤ (Real.cosh x)⁻¹ := inv_nonneg.mpr (Real.cosh_pos x).le
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right hpos hc1

/-- `∫_{-∞}^∞ sech² x dx = 2`. -/
theorem integral_inv_cosh_sq : ∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 = 2 := by
  have hderiv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := fun x ↦ by
    convert Real.hasDerivAt_tanh x using 1
    rw [one_div, inv_pow]
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    integrable_inv_cosh_sq Real.tendsto_tanh_atBot Real.tendsto_tanh_atTop
  linarith

/-- Integrability of `(cosh x)⁻⁴` on `ℝ`. -/
theorem integrable_inv_cosh_pow_four : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 4) := by
  refine integrable_inv_cosh_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc1 : (Real.cosh x)⁻¹ ^ 2 ≤ 1 := by
    have : (Real.cosh x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
    nlinarith [inv_nonneg.mpr (Real.cosh_pos x).le]
  have hpos : 0 ≤ (Real.cosh x)⁻¹ ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le) 4),
    show (Real.cosh x)⁻¹ ^ 4 = (Real.cosh x)⁻¹ ^ 2 * (Real.cosh x)⁻¹ ^ 2 by ring]
  exact mul_le_of_le_one_right hpos hc1

/-- `∫_{-∞}^∞ sech⁴ x dx = 4 / 3` (eq. \eqref{engphi}). -/
theorem integral_inv_cosh_pow_four : ∫ x : ℝ, (Real.cosh x)⁻¹ ^ 4 = 4 / 3 := by
  let G : ℝ → ℝ := fun x ↦ Real.tanh x - Real.tanh x ^ 3 / 3
  have hderiv : ∀ x : ℝ, HasDerivAt G ((Real.cosh x)⁻¹ ^ 4) x := fun x ↦ by
    have ht := Real.hasDerivAt_tanh x
    have hc3 : HasDerivAt (fun y : ℝ ↦ Real.tanh y ^ 3 / 3)
        (Real.tanh x ^ 2 * (1 / Real.cosh x ^ 2)) x := by
      convert ((ht.pow 3).div_const 3) using 1
      ring
    convert ht.sub hc3 using 1
    have h1 : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := Real.one_sub_tanh_sq x
    symm
    calc 1 / Real.cosh x ^ 2 - Real.tanh x ^ 2 * (1 / Real.cosh x ^ 2)
        = (1 - Real.tanh x ^ 2) * (1 / Real.cosh x ^ 2) := by ring
      _ = (1 / Real.cosh x ^ 2) * (1 / Real.cosh x ^ 2) := by rw [h1]
      _ = (Real.cosh x)⁻¹ ^ 4 := by ring
  have hbot : Filter.Tendsto G Filter.atBot (nhds (-2 / 3 : ℝ)) := by
    have := Real.tendsto_tanh_atBot.sub ((Real.tendsto_tanh_atBot.pow 3).div_const 3)
    convert this using 2
    norm_num
  have htop : Filter.Tendsto G Filter.atTop (nhds (2 / 3 : ℝ)) := by
    have := Real.tendsto_tanh_atTop.sub ((Real.tendsto_tanh_atTop.pow 3).div_const 3)
    convert this using 2
    norm_num
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    integrable_inv_cosh_pow_four hbot htop
  linarith

/-- Integrability is preserved under nondegenerate affine reparametrization `x ↦ f (a * x + b)`. -/
theorem integrable_comp_affine_iff {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (fun x : ℝ ↦ f (a * x + b)) ↔ Integrable f := by
  have h1 : (fun x : ℝ ↦ f (a * x + b)) = fun x : ℝ ↦ (fun y ↦ f (y + b)) (a * x) := rfl
  rw [h1, MeasureTheory.integrable_comp_mul_left_iff (fun y ↦ f (y + b)) ha]
  exact (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) b).integrable_comp_emb
    (MeasurableEquiv.addRight b).measurableEmbedding

/-- Affine change of variables for Lebesgue integrals on `ℝ`:
`∫ x, f (a * x + b) = |a|⁻¹ * ∫ y, f y`. -/
theorem integral_comp_affine (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x : ℝ, f (a * x + b) = |a|⁻¹ * ∫ y : ℝ, f y := by
  calc ∫ x : ℝ, f (a * x + b)
      = ∫ x : ℝ, (fun y ↦ f (y + b)) (a * x) := rfl
    _ = |a|⁻¹ * ∫ y : ℝ, f (y + b) := by
          rw [MeasureTheory.Measure.integral_comp_mul_left (fun y ↦ f (y + b)) a]
          simp [smul_eq_mul]
    _ = |a|⁻¹ * ∫ y : ℝ, f y := by
          rw [MeasureTheory.integral_add_right_eq_self f b]

end HyperbolicAndIntegrals

end Papers.arxiv_2103_12916

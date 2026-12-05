module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import PaperLib.Analysis.Complex.PeriodicCauchy.RHP
public import Papers.arxiv_2103_03601.Defs
public import Papers.arxiv_2103_03601.PeriodicCauchyOp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Contour.Primitive

/-!
# Szegő Logarithmic Weight and Outer Factors

Formalization of the holomorphic periodic logarithm `analyticWeightLog` on `{|Im z| < ρ}`,
Szegő integral `szegoGamma` (`Γ(z)`), Szegő constant `szegoConst` (`C`), outer factors
`szegoDPlus` / `szegoDMinus` (`D^±(z)`), and analytic strip extensions `szegoDExtPlus` /
`szegoDExtMinus` (`𝔇^±(z)`) from Section 3.1 (`lines 565-629`) of *The Strong Asymptotic Analysis
of the first kind Orthogonal Trigonometric Polynomial* (`main.tex`,
`arXiv:2103.03601`).

## Source correspondence

* Eq. `(3.2)`--`(3.6)` (`lines 565-602`): `szegoGamma`, `szegoConst`, `szegoDPlus`,
  `szegoDMinus`, holomorphy, `2π`-periodicity, nonvanishing, boundary limits, and `±∞ i` limits.
* Eq. `(3.8)`--`(3.10)` (`lines 604-628`): `szegoDExtPlus`, `szegoDExtMinus`, contour-shift
  invariance, analyticity on `{-ρ < Im z}` and `{Im z < ρ}`, strip factorization, `±∞ i` limits.
* Concrete witnesses: `w = 1`, `w = 2` (`C ≠ 0`), and `w(z) = 2 + cos z`.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Holomorphic Periodic Logarithm on the Strip -/

private lemma isOpen_abs_im_lt (ρ : ℝ) : IsOpen {z : ℂ | |z.im| < ρ} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma convex_abs_im_lt (ρ : ℝ) : Convex ℝ {z : ℂ | |z.im| < ρ} := by
  have heq : {z : ℂ | |z.im| < ρ} = {z : ℂ | -ρ < z.im} ∩ {z : ℂ | z.im < ρ} :=
    Set.ext fun z ↦ by simp [abs_lt]
  exact heq ▸ (convex_halfSpace_im_gt (-ρ)).inter (convex_halfSpace_im_lt ρ)

private lemma eq_const_on_strip_of_exp_eq_one {ρ : ℝ} (hρ : 0 < ρ) {D : ℂ → ℂ}
    (hD_diff : DifferentiableOn ℂ D {z : ℂ | |z.im| < ρ})
    (hD_exp : ∀ z : ℂ, |z.im| < ρ → Complex.exp (D z) = 1) (hD0 : D 0 = 0)
    {z : ℂ} (hz : |z.im| < ρ) : D z = 0 := by
  let S : Set ℂ := {w : ℂ | |w.im| < ρ}
  have hS_open : IsOpen S := isOpen_abs_im_lt ρ
  have hderiv : S.EqOn (deriv D) 0 := fun w hw ↦ by
    have hexp_d : HasDerivAt (fun u : ℂ ↦ Complex.exp (D u))
        (Complex.exp (D w) * deriv D w) w := (Complex.hasDerivAt_exp (D w)).comp w
      (hD_diff.differentiableAt (hS_open.mem_nhds hw)).hasDerivAt
    have hconst_d : HasDerivAt (fun u : ℂ ↦ Complex.exp (D u)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (Eventually.mono (hS_open.mem_nhds hw) fun u hu ↦ hD_exp u hu)
    exact (mul_eq_zero.mp (hexp_d.unique hconst_d)).resolve_left (Complex.exp_ne_zero _)
  rw [← hD0]
  exact hS_open.is_const_of_deriv_eq_zero (convex_abs_im_lt ρ).isPreconnected
    hD_diff hderiv hz (by simp [S, hρ])

private lemma hasDerivAt_im_comp_ofReal {f : ℂ → ℂ} {f' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' (s : ℂ)) : HasDerivAt (fun u : ℝ ↦ (f (u : ℂ)).im) f'.im s := by
  refine hasDerivAt_iff_tendsto_slope.mpr
    ((Complex.continuous_im.continuousAt.tendsto.comp
      (hasDerivAt_iff_tendsto_slope.mp hf.comp_ofReal)).congr fun u ↦ ?_)
  simp only [Function.comp_apply, slope_def_module, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, smul_eq_mul]; ring

/-- Existence of a normalized holomorphic `2π`-periodic logarithm on the analyticity strip of an
analytic periodic weight. -/
theorem exists_analyticWeightLog_strip {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {z : ℂ | |z.im| < ρ} ∧
      (∀ z : ℂ, |z.im| < ρ → Complex.exp (L z) = w z) ∧
      (∀ x : ℝ, L (x : ℂ) = (Real.log (w x).re : ℂ)) ∧
      (∀ z : ℂ, |z.im| < ρ → L (z + 2 * Real.pi) = L z) := by
  let S : Set ℂ := {z : ℂ | |z.im| < ρ}
  have hS_open : IsOpen S := isOpen_abs_im_lt ρ
  have h0S : (0 : ℂ) ∈ S := by simp [S, hw.rho_pos]
  have hlogDeriv : DifferentiableOn ℂ (logDeriv w) S :=
    ((hw.differentiableOn.deriv hS_open).div hw.differentiableOn
      fun z hz ↦ hw.ne_zero hz).congr fun z _ ↦ logDeriv_apply w z
  obtain ⟨L₀, hL₀_diff, hL₀_exp⟩ :=
    TauCeti.Contour.exists_differentiableOn_eqOn_exp_comp_of_isExactOn hS_open
      hw.differentiableOn (by rintro ⟨z, hz, hz0⟩; exact hw.ne_zero hz hz0)
      (TauCeti.Contour.isExactOn_of_starConvex hS_open
        ((convex_abs_im_lt ρ).starConvex h0S) hlogDeriv)
  let L : ℂ → ℂ := fun z ↦ L₀ z - L₀ 0 + (Real.log (w 0).re : ℂ)
  have hL_diff : DifferentiableOn ℂ L S :=
    (hL₀_diff.sub (differentiableOn_const _)).add (differentiableOn_const _)
  have hL_exp : ∀ z : ℂ, |z.im| < ρ → Complex.exp (L z) = w z := fun z hz ↦ by
    have hlog0 : Complex.exp (Real.log (w 0).re : ℂ) = w 0 := by
      rw [← Complex.ofReal_exp, show (w (0 : ℂ)).re = (w (0 : ℝ)).re by simp,
        Real.exp_log (hw.re_pos 0)]
      exact Complex.ext (Complex.ofReal_re _) (by simpa using (hw.im_eq_zero 0).symm)
    dsimp [L]
    rw [Complex.exp_add, Complex.exp_sub, show Complex.exp (L₀ z) = w z from hL₀_exp hz,
      show Complex.exp (L₀ 0) = w 0 from hL₀_exp h0S, hlog0, div_mul_cancel₀ _ (hw.ne_zero h0S)]
  have hL0 : L 0 = (Real.log (w 0).re : ℂ) := by simp [L]
  have hL_real : ∀ x : ℝ, L (x : ℂ) = (Real.log (w x).re : ℂ) := fun x ↦ by
    have hphi : ∀ t : ℝ, (L (t : ℂ)).im = 0 := fun t ↦ by
      have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (L (u : ℂ)).im) 0 s := fun s ↦ by
        have hsS : (s : ℂ) ∈ S := by simp [S, hw.rho_pos]
        have hLs := (hL_diff.differentiableAt (hS_open.mem_nhds hsS)).hasDerivAt
        have hws := (hw.differentiableOn.differentiableAt (hS_open.mem_nhds hsS)).hasDerivAt
        have hmul : w (s : ℂ) * deriv L (s : ℂ) = deriv w (s : ℂ) := by
          rw [← hL_exp (s : ℂ) hsS]
          exact ((Complex.hasDerivAt_exp (L (s : ℂ))).comp (s : ℂ) hLs).unique
            (hws.congr_of_eventuallyEq (Eventually.mono (hS_open.mem_nhds hsS) hL_exp) :
              HasDerivAt (fun u : ℂ ↦ Complex.exp (L u)) (deriv w (s : ℂ)) (s : ℂ))
        have hdw_im : (deriv w (s : ℂ)).im = 0 := (hasDerivAt_im_comp_ofReal hws).unique
          ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall hw.im_eq_zero))
        have him := congrArg Complex.im hmul
        rw [Complex.mul_im, hw.im_eq_zero s, zero_mul, add_zero, hdw_im] at him
        have hdL_im : (deriv L (s : ℂ)).im = 0 :=
          (mul_eq_zero.mp him).resolve_left (hw.re_pos s).ne'
        simpa [hdL_im] using hasDerivAt_im_comp_ofReal hLs
      simpa [hL0] using is_const_of_deriv_eq_zero
        (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    have hre : (L (x : ℂ)).re = Real.log (w x).re := by
      have hwx : w (x : ℂ) = ((w (x : ℂ)).re : ℂ) :=
        Complex.ext (Complex.ofReal_re _).symm (by simp [hw.im_eq_zero x])
      have hnorm : Real.exp (L (x : ℂ)).re = (w x).re := by
        rw [← Complex.norm_exp, hL_exp x (by simp [hw.rho_pos])]; conv_lhs => rw [hwx]
        rw [Complex.norm_real, Real.norm_of_nonneg (hw.re_pos x).le]
      rw [← hnorm, Real.log_exp]
    exact Complex.ext (by simp [hre]) (by simp [hphi x])
  have hL_per : ∀ z : ℂ, |z.im| < ρ → L (z + 2 * Real.pi) = L z := fun z hz ↦ by
    let D : ℂ → ℂ := fun u ↦ L (u + 2 * Real.pi) - L u
    have hD_diff : DifferentiableOn ℂ D S :=
      (hL_diff.comp (differentiable_id.add (differentiable_const _)).differentiableOn
        fun u hu ↦ by simpa [S] using hu).sub hL_diff
    have hD_exp : ∀ u : ℂ, |u.im| < ρ → Complex.exp (D u) = 1 := fun u hu ↦ by
      dsimp [D]; rw [Complex.exp_sub, hL_exp _ (by simpa using hu), hL_exp _ hu,
        hw.periodic u, div_self (hw.ne_zero hu)]
    have hD0 : D 0 = 0 := by
      dsimp [D]
      rw [zero_add, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        hL_real (2 * Real.pi), show w ((2 * Real.pi : ℝ) : ℂ) = w (0 : ℂ) by
          simpa [Complex.ofReal_mul] using hw.periodic 0, hL0, sub_self]
    exact sub_eq_zero.mp (eq_const_on_strip_of_exp_eq_one hw.rho_pos hD_diff hD_exp hD0 hz)
  exact ⟨L, hL_diff, hL_exp, hL_real, hL_per⟩

/-- Holomorphic `2π`-periodic logarithm of `w` on `{z : ℂ | |Im z| < ρ}` (extended by `0`
outside the strip). -/
noncomputable def analyticWeightLog (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  @dite ℂ (IsAnalyticPeriodicWeight w ρ ∧ |z.im| < ρ) (Classical.propDecidable _)
    (fun h ↦ (exists_analyticWeightLog_strip h.1).choose z) (fun _ ↦ 0)
theorem analyticWeightLog_def (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : analyticWeightLog w ρ z =
    @dite ℂ (IsAnalyticPeriodicWeight w ρ ∧ |z.im| < ρ) (Classical.propDecidable _)
      (fun h ↦ (exists_analyticWeightLog_strip h.1).choose z) (fun _ ↦ 0) := by rfl

/-- Complex differentiability of `analyticWeightLog w ρ` on `{z : ℂ | |Im z| < ρ}`. -/
theorem analyticWeightLog_differentiableOn (w : ℂ → ℂ) (ρ : ℝ) :
    DifferentiableOn ℂ (analyticWeightLog w ρ) {z : ℂ | |z.im| < ρ} := by
  by_cases hw : IsAnalyticPeriodicWeight w ρ
  · refine (exists_analyticWeightLog_strip hw).choose_spec.1.congr fun z hz ↦ ?_
    rw [analyticWeightLog_def]; split_ifs with h <;> [rfl; exact absurd ⟨hw, hz⟩ h]
  · refine (differentiableOn_const (0 : ℂ)).congr fun z _ ↦ ?_
    rw [analyticWeightLog_def]; split_ifs with h <;> [exact absurd h.1 hw; rfl]

/-- Exponential identity `exp (analyticWeightLog w ρ z) = w z` on `{z : ℂ | |Im z| < ρ}`. -/
theorem exp_analyticWeightLog_eq {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    {z : ℂ} (hz : |z.im| < ρ) : Complex.exp (analyticWeightLog w ρ z) = w z := by
  rw [analyticWeightLog_def]; split_ifs with h
  · exact (exists_analyticWeightLog_strip h.1).choose_spec.2.1 z hz
  · exact absurd ⟨hw, hz⟩ h

/-- Real-axis values of `analyticWeightLog`: `analyticWeightLog w ρ x = Real.log (w x).re`. -/
theorem analyticWeightLog_ofReal {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    (x : ℝ) : analyticWeightLog w ρ (x : ℂ) = (Real.log (w x).re : ℂ) := by
  rw [analyticWeightLog_def]; split_ifs with h
  · exact (exists_analyticWeightLog_strip h.1).choose_spec.2.2.1 x
  · exact absurd ⟨hw, by simpa using hw.rho_pos⟩ h

/-- Global `2π`-periodicity of `analyticWeightLog w ρ` on `ℂ`. -/
theorem periodic_analyticWeightLog (w : ℂ → ℂ) (ρ : ℝ) :
    Function.Periodic (analyticWeightLog w ρ) (2 * Real.pi) := fun z ↦ by
  rw [analyticWeightLog_def, analyticWeightLog_def]; split_ifs with h₁ h₂ h₂
  · exact (exists_analyticWeightLog_strip h₁.1).choose_spec.2.2.2 z h₂.2
  · exact absurd (by simpa using h₁) h₂
  · exact absurd (by simpa using h₂) h₁
  · rfl
@[simp, grind =] theorem analyticWeightLog_add_two_pi (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    analyticWeightLog w ρ (z + 2 * Real.pi) = analyticWeightLog w ρ z :=
  periodic_analyticWeightLog w ρ z
@[simp, grind =] theorem analyticWeightLog_sub_two_pi (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    analyticWeightLog w ρ (z - 2 * Real.pi) = analyticWeightLog w ρ z :=
  (periodic_analyticWeightLog w ρ).sub_eq z

/-- Uniqueness of the normalized holomorphic strip logarithm. -/
theorem eq_analyticWeightLog_of_differentiableOn {w L : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hL_diff : DifferentiableOn ℂ L {z : ℂ | |z.im| < ρ})
    (hL_exp : ∀ z : ℂ, |z.im| < ρ → Complex.exp (L z) = w z)
    (hL0 : L 0 = (Real.log (w 0).re : ℂ)) {z : ℂ} (hz : |z.im| < ρ) :
    L z = analyticWeightLog w ρ z := by
  refine sub_eq_zero.mp (eq_const_on_strip_of_exp_eq_one hw.rho_pos
    (hL_diff.sub (analyticWeightLog_differentiableOn w ρ)) (fun u hu ↦ ?_) ?_ hz)
  · rw [Pi.sub_apply, Complex.exp_sub, hL_exp u hu, exp_analyticWeightLog_eq hw hu,
      div_self (hw.ne_zero hu)]
  · rw [Pi.sub_apply, hL0, ← Complex.ofReal_zero, analyticWeightLog_ofReal hw 0]; simp

/-! ### 2. Szegő Integral, Constant, and Outer Factors -/

/-- The Szegő constant `C = (4π)⁻¹ ∫₀^{2π} log w(τ) dτ`. -/
noncomputable def szegoConst (w : ℝ → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.log (w τ)
theorem szegoConst_def (w : ℝ → ℝ) :
    szegoConst w = (4 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.log (w τ) := by rfl
/-- The Szegő Cauchy integral `Γ(z) = (4π i)⁻¹ ∫₀^{2π} log w(τ) cot ((τ - z)/2) dτ`. -/
noncomputable def szegoGamma (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.periodicCauchyTransform (fun τ : ℝ ↦ (Real.log (w τ) : ℂ)) z
theorem szegoGamma_def (w : ℝ → ℝ) (z : ℂ) : szegoGamma w z =
    Complex.periodicCauchyTransform (fun τ : ℝ ↦ (Real.log (w τ) : ℂ)) z := by rfl
/-- The upper outer factor `D^+(z) = exp (Γ(z) - C)`. -/
noncomputable def szegoDPlus (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (szegoGamma w z - (szegoConst w : ℂ))
theorem szegoDPlus_def (w : ℝ → ℝ) (z : ℂ) :
    szegoDPlus w z = Complex.exp (szegoGamma w z - (szegoConst w : ℂ)) := by rfl
/-- The lower outer factor `D^-(z) = exp (-Γ(z) - C)`. -/
noncomputable def szegoDMinus (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-szegoGamma w z - (szegoConst w : ℂ))
theorem szegoDMinus_def (w : ℝ → ℝ) (z : ℂ) :
    szegoDMinus w z = Complex.exp (-szegoGamma w z - (szegoConst w : ℂ)) := by rfl

/-- Integrability of `τ ↦ log (w τ).re` on `[0, 2π]` for an analytic periodic weight. -/
theorem IsAnalyticPeriodicWeight.intervalIntegrable_log_ofReal {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) :
    IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ).re) MeasureTheory.volume 0 (2 * Real.pi) :=
  (hw.continuous_ofReal.log fun τ ↦ (hw.re_pos τ).ne').intervalIntegrable _ _

private lemma intervalIntegrable_complex_log {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun τ : ℝ ↦ (Real.log (w τ) : ℂ)) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hw ⊢
  exact Complex.ofRealCLM.integrable_comp hw

@[simp, grind =] theorem szegoGamma_add_two_pi (w : ℝ → ℝ) (z : ℂ) :
    szegoGamma w (z + 2 * Real.pi) = szegoGamma w z := by
  rw [szegoGamma_def, szegoGamma_def, Complex.periodicCauchyTransform_add_two_pi]
@[simp, grind =] theorem szegoGamma_sub_two_pi (w : ℝ → ℝ) (z : ℂ) :
    szegoGamma w (z - 2 * Real.pi) = szegoGamma w z := by
  rw [szegoGamma_def, szegoGamma_def, Complex.periodicCauchyTransform_sub_two_pi]
theorem periodic_szegoGamma (w : ℝ → ℝ) : Function.Periodic (szegoGamma w) (2 * Real.pi) :=
  szegoGamma_add_two_pi w
@[simp, grind =] theorem szegoDPlus_add_two_pi (w : ℝ → ℝ) (z : ℂ) :
    szegoDPlus w (z + 2 * Real.pi) = szegoDPlus w z := by
  simp only [szegoDPlus_def, szegoGamma_add_two_pi]
@[simp, grind =] theorem szegoDPlus_sub_two_pi (w : ℝ → ℝ) (z : ℂ) :
    szegoDPlus w (z - 2 * Real.pi) = szegoDPlus w z := by
  simp only [szegoDPlus_def, szegoGamma_sub_two_pi]
theorem periodic_szegoDPlus (w : ℝ → ℝ) : Function.Periodic (szegoDPlus w) (2 * Real.pi) :=
  szegoDPlus_add_two_pi w
@[simp, grind =] theorem szegoDMinus_add_two_pi (w : ℝ → ℝ) (z : ℂ) :
    szegoDMinus w (z + 2 * Real.pi) = szegoDMinus w z := by
  simp only [szegoDMinus_def, szegoGamma_add_two_pi]
@[simp, grind =] theorem szegoDMinus_sub_two_pi (w : ℝ → ℝ) (z : ℂ) :
    szegoDMinus w (z - 2 * Real.pi) = szegoDMinus w z := by
  simp only [szegoDMinus_def, szegoGamma_sub_two_pi]
theorem periodic_szegoDMinus (w : ℝ → ℝ) : Function.Periodic (szegoDMinus w) (2 * Real.pi) :=
  szegoDMinus_add_two_pi w
theorem szegoDPlus_ne_zero (w : ℝ → ℝ) (z : ℂ) : szegoDPlus w z ≠ 0 := by
  rw [szegoDPlus_def]; exact Complex.exp_ne_zero _
theorem szegoDMinus_ne_zero (w : ℝ → ℝ) (z : ℂ) : szegoDMinus w z ≠ 0 := by
  rw [szegoDMinus_def]; exact Complex.exp_ne_zero _

/-- Complex differentiability of `szegoGamma w` off `ℝ`. -/
theorem differentiableOn_szegoGamma {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (szegoGamma w) {z : ℂ | z.im ≠ 0} := by
  simpa only [show szegoGamma w = _ from funext (szegoGamma_def w)] using
    Complex.differentiableOn_periodicCauchyTransform (intervalIntegrable_complex_log hw)

/-- Complex differentiability of `szegoDPlus w` off `ℝ`, on `{0 < Im z}`, and
`upperHalfStrip 0`. -/
theorem differentiableOn_szegoDPlus {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (szegoDPlus w) {z : ℂ | z.im ≠ 0} := by
  rw [show szegoDPlus w = fun z ↦ Complex.exp (szegoGamma w z - (szegoConst w : ℂ)) from
    funext (szegoDPlus_def w)]
  exact ((differentiableOn_szegoGamma hw).sub (differentiableOn_const _)).cexp
theorem differentiableOn_szegoDPlus_im_pos {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (szegoDPlus w) {z : ℂ | 0 < z.im} :=
  (differentiableOn_szegoDPlus hw).mono fun _ hz ↦ ne_of_gt hz
theorem differentiableOn_szegoDPlus_upperHalfStrip {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (szegoDPlus w) (upperHalfStrip 0) :=
  (differentiableOn_szegoDPlus_im_pos hw).mono fun _ hz ↦ (mem_upperHalfStrip.mp hz).2

/-- Complex differentiability of `szegoDMinus w` off `ℝ`, on `{Im z < 0}`, and
`lowerHalfStrip 0`. -/
theorem differentiableOn_szegoDMinus {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (szegoDMinus w) {z : ℂ | z.im ≠ 0} := by
  rw [show szegoDMinus w = fun z ↦ Complex.exp (-szegoGamma w z - (szegoConst w : ℂ)) from
    funext (szegoDMinus_def w)]
  exact (((differentiableOn_szegoGamma hw).neg).sub (differentiableOn_const _)).cexp
theorem differentiableOn_szegoDMinus_im_neg {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (szegoDMinus w) {z : ℂ | z.im < 0} :=
  (differentiableOn_szegoDMinus hw).mono fun _ hz ↦ ne_of_lt hz
theorem differentiableOn_szegoDMinus_lowerHalfStrip {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (szegoDMinus w) (lowerHalfStrip 0) :=
  (differentiableOn_szegoDMinus_im_neg hw).mono fun _ hz ↦ (mem_lowerHalfStrip.mp hz).2

private lemma four_pi_inv_smul_integral_log (w : ℝ → ℝ) :
    (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), (Real.log (w τ) : ℂ) =
      (szegoConst w : ℂ) := by
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, szegoConst_def]

/-- Upper and lower vertical `±∞ i` limits of `Γ(z)`, `D^+(z)`, and `D^-(z)`. -/
theorem tendsto_szegoGamma_im_atTop {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    Tendsto (szegoGamma w) (Filter.comap Complex.im Filter.atTop) (𝓝 (szegoConst w : ℂ)) := by
  simpa only [show szegoGamma w = _ from funext (szegoGamma_def w),
    four_pi_inv_smul_integral_log] using
    Complex.tendsto_periodicCauchyTransform_im_atTop (intervalIntegrable_complex_log hw)
theorem tendsto_szegoGamma_im_atBot {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    Tendsto (szegoGamma w) (Filter.comap Complex.im Filter.atBot) (𝓝 (-(szegoConst w : ℂ))) := by
  simpa only [show szegoGamma w = _ from funext (szegoGamma_def w), neg_smul,
    four_pi_inv_smul_integral_log] using
    Complex.tendsto_periodicCauchyTransform_im_atBot (intervalIntegrable_complex_log hw)
theorem tendsto_szegoDPlus_im_atTop {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    Tendsto (szegoDPlus w) (Filter.comap Complex.im Filter.atTop) (𝓝 1) := by
  have h := Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_szegoGamma_im_atTop hw).sub (tendsto_const_nhds (x := (szegoConst w : ℂ))))
  simpa [Function.comp_def, show szegoDPlus w = _ from funext (szegoDPlus_def w)] using h
theorem tendsto_szegoDMinus_im_atBot {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun τ : ℝ ↦ Real.log (w τ)) MeasureTheory.volume 0 (2 * Real.pi)) :
    Tendsto (szegoDMinus w) (Filter.comap Complex.im Filter.atBot) (𝓝 1) := by
  have h := Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_szegoGamma_im_atBot hw).neg.sub (tendsto_const_nhds (x := (szegoConst w : ℂ))))
  simpa [Function.comp_def, show szegoDMinus w = _ from funext (szegoDMinus_def w)] using h

/-! ### 3. Analytic Strip Extensions `𝔇^+(z)` and `𝔇^-(z)` -/

/-- Analytic strip extension `𝔇^+(z)` of `D^+(z)` across `ℝ` onto `{z : ℂ | -ρ < Im z}`. -/
noncomputable def szegoDExtPlus (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  let r : ℝ := (ρ + max 0 (-z.im)) / 2
  Complex.exp (Complex.periodicLineCauchyTransform (-r)
      (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) - (r : ℂ) * Complex.I)) z -
    (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ))
theorem szegoDExtPlus_def (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : szegoDExtPlus w ρ z = Complex.exp
    (Complex.periodicLineCauchyTransform (-((ρ + max 0 (-z.im)) / 2))
        (fun x : ℝ ↦
          analyticWeightLog w ρ ((x : ℂ) - (((ρ + max 0 (-z.im)) / 2 : ℝ) : ℂ) * Complex.I)) z -
      (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) := by rfl

/-- Analytic strip extension `𝔇^-(z)` of `D^-(z)` across `ℝ` onto `{z : ℂ | Im z < ρ}`. -/
noncomputable def szegoDExtMinus (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  let r : ℝ := (ρ + max 0 z.im) / 2
  Complex.exp (-Complex.periodicLineCauchyTransform r
      (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) + (r : ℂ) * Complex.I)) z -
    (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ))
theorem szegoDExtMinus_def (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : szegoDExtMinus w ρ z = Complex.exp
    (-Complex.periodicLineCauchyTransform ((ρ + max 0 z.im) / 2)
        (fun x : ℝ ↦
          analyticWeightLog w ρ ((x : ℂ) + (((ρ + max 0 z.im) / 2 : ℝ) : ℂ) * Complex.I)) z -
      (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) := by rfl

private lemma stripExt_bounds {ρ t : ℝ} (hρ : 0 < ρ) (ht : t < ρ) :
    0 < (ρ + max 0 t) / 2 ∧ (ρ + max 0 t) / 2 < ρ ∧ t < (ρ + max 0 t) / 2 :=
  ⟨by linarith [le_max_left 0 t], by linarith [max_lt hρ ht], by linarith [le_max_right 0 t]⟩

private lemma periodicLineCauchyTransform_analyticWeightLog_eq_of_band
    {w : ℂ → ℂ} {ρ a b y₁ y₂ : ℝ} {z : ℂ} (ha : -ρ ≤ a) (hb : b ≤ ρ)
    (hz : z.im ≤ a ∨ b ≤ z.im) (hy₁ : a < y₁ ∧ y₁ < b) (hy₂ : a < y₂ ∧ y₂ < b) :
    Complex.periodicLineCauchyTransform y₁
        (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) + (y₁ : ℂ) * Complex.I)) z =
      Complex.periodicLineCauchyTransform y₂
        (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) + (y₂ : ℂ) * Complex.I)) z := by
  let L := analyticWeightLog w ρ
  have hL_diff : DifferentiableOn ℂ L {u : ℂ | a < u.im ∧ u.im < b} :=
    (analyticWeightLog_differentiableOn w ρ).mono fun u hu ↦
      abs_lt.mpr ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
  have hFz_per : Function.Periodic (fun τ : ℂ ↦ Complex.cotHalfKernel τ z * L τ) (2 * Real.pi) :=
    fun τ ↦ by
      dsimp only [L]; rw [Complex.cotHalfKernel_add_two_pi_left, periodic_analyticWeightLog]
  have hFz_diff : DifferentiableOn ℂ (fun τ : ℂ ↦ Complex.cotHalfKernel τ z * L τ)
      {τ : ℂ | a < τ.im ∧ τ.im < b} := fun τ hτ ↦ by
    have hne : z.im ≠ τ.im := by rcases hz with hza | hzb <;> linarith [hτ.1, hτ.2]
    have hker : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.cotHalfKernel u z) τ := by
      rw [show (fun u : ℂ ↦ Complex.cotHalfKernel u z) = fun u ↦ -Complex.cotHalfKernel z u from
        funext (Complex.cotHalfKernel_swap z)]
      exact (Complex.hasDerivAt_cotHalfKernel_right hne).differentiableAt.neg
    exact hker.differentiableWithinAt.mul (hL_diff τ hτ)
  have hint := Complex.integral_horizontal_eq_of_differentiableOn hFz_per hFz_diff
    hy₁.1 hy₁.2 hy₂.1 hy₂.2
  rw [Complex.periodicLineCauchyTransform_def, Complex.periodicLineCauchyTransform_def]
  simp_rw [smul_eq_mul, ← Complex.cotHalfKernel_def] at hint ⊢
  exact congrArg ((4 * Real.pi * Complex.I : ℂ)⁻¹ * ·) hint

/-- Master contour-shift invariance for `szegoDExtPlus` along any line `Im τ = -r` with
`0 < r < ρ` and `-r < Im z`. -/
theorem szegoDExtPlus_eq_exp_lineTransform {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hr : 0 < r) (hrρ : r < ρ) {z : ℂ} (hz : -r < z.im) :
    szegoDExtPlus w ρ z = Complex.exp (Complex.periodicLineCauchyTransform (-r)
        (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) - (r : ℂ) * Complex.I)) z -
      (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) := by
  have hrb := stripExt_bounds hw.rho_pos (by linarith : -z.im < ρ)
  have hband := periodicLineCauchyTransform_analyticWeightLog_eq_of_band (w := w) (ρ := ρ)
    (a := -ρ) (b := min ρ z.im) (y₁ := -((ρ + max 0 (-z.im)) / 2)) (y₂ := -r) (z := z)
    le_rfl (min_le_left _ _) (Or.inr (min_le_right _ _))
    ⟨by linarith [hrb.2.1], lt_min (by linarith [hrb.1]) (neg_lt.mp hrb.2.2)⟩
    ⟨by linarith, lt_min (by linarith) hz⟩
  have hfun (s : ℝ) : (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) + ((-s : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) - (s : ℂ) * Complex.I) :=
    funext fun x ↦ by rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  rw [hfun _, hfun r] at hband; rw [szegoDExtPlus_def, hband]

/-- Master contour-shift invariance for `szegoDExtMinus` along any line `Im τ = r` with
`0 < r < ρ` and `Im z < r`. -/
theorem szegoDExtMinus_eq_exp_lineTransform {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hr : 0 < r) (hrρ : r < ρ) {z : ℂ} (hz : z.im < r) :
    szegoDExtMinus w ρ z = Complex.exp (-Complex.periodicLineCauchyTransform r
        (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) + (r : ℂ) * Complex.I)) z -
      (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) := by
  have hrb := stripExt_bounds hw.rho_pos (hz.trans hrρ)
  have hband := periodicLineCauchyTransform_analyticWeightLog_eq_of_band (w := w) (ρ := ρ)
    (a := max (-ρ) z.im) (b := ρ) (y₁ := (ρ + max 0 z.im) / 2) (y₂ := r) (z := z)
    (le_max_left _ _) le_rfl (Or.inl (le_max_right _ _))
    ⟨max_lt (by linarith [hw.rho_pos, hrb.1]) hrb.2.2, hrb.2.1⟩
    ⟨max_lt (by linarith [hw.rho_pos]) hz, hrρ⟩
  rw [szegoDExtMinus_def, hband]

/-- Complex differentiability of `szegoDExtPlus w ρ` on `{z : ℂ | -ρ < Im z}` and
`upperHalfStrip (-ρ)`. -/
theorem differentiableOn_szegoDExtPlus {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ (szegoDExtPlus w ρ) {z : ℂ | -ρ < z.im} := fun z₀ hz₀ ↦ by
  have hrb := stripExt_bounds hw.rho_pos (by linarith [show -ρ < z₀.im from hz₀] : -z₀.im < ρ)
  let r : ℝ := (ρ + max 0 (-z₀.im)) / 2
  have hz₀r : -r < z₀.im := neg_lt.mp hrb.2.2
  have hint : IntervalIntegrable (fun x : ℝ ↦
      analyticWeightLog w ρ ((x : ℂ) - (r : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    ((analyticWeightLog_differentiableOn w ρ).continuousOn.comp (by fun_prop) fun x _ ↦ by
      simpa [r, abs_of_pos hrb.1] using hrb.2.1).intervalIntegrable
  have hopen : IsOpen {z : ℂ | -r < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine (((((Complex.differentiableOn_periodicLineCauchyTransform hint).mono fun _ hz ↦
    ne_of_gt hz).sub (differentiableOn_const _)).cexp.differentiableAt
      (hopen.mem_nhds hz₀r)).congr_of_eventuallyEq (Eventually.mono (hopen.mem_nhds hz₀r)
        fun z hz ↦ szegoDExtPlus_eq_exp_lineTransform hw hrb.1 hrb.2.1 hz)).differentiableWithinAt
theorem differentiableOn_szegoDExtPlus_upperHalfStrip {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ (szegoDExtPlus w ρ) (upperHalfStrip (-ρ)) :=
  (differentiableOn_szegoDExtPlus hw).mono fun _ hz ↦ (mem_upperHalfStrip.mp hz).2

/-- Complex differentiability of `szegoDExtMinus w ρ` on `{z : ℂ | Im z < ρ}` and
`lowerHalfStrip ρ`. -/
theorem differentiableOn_szegoDExtMinus {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ (szegoDExtMinus w ρ) {z : ℂ | z.im < ρ} := fun z₀ hz₀ ↦ by
  let r : ℝ := (ρ + max 0 z₀.im) / 2
  have hrb := stripExt_bounds hw.rho_pos hz₀
  have hr : 0 < r := hrb.1; have hrρ : r < ρ := hrb.2.1; have hz₀r : z₀.im < r := hrb.2.2
  have hint : IntervalIntegrable (fun x : ℝ ↦
      analyticWeightLog w ρ ((x : ℂ) + (r : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    ((analyticWeightLog_differentiableOn w ρ).continuousOn.comp (by fun_prop) fun x _ ↦ by
      simp [abs_of_pos hr, hrρ]).intervalIntegrable
  have hopen : IsOpen {z : ℂ | z.im < r} := isOpen_lt Complex.continuous_im continuous_const
  refine (((((Complex.differentiableOn_periodicLineCauchyTransform hint).mono fun _ hz ↦
    ne_of_lt hz).neg.sub (differentiableOn_const _)).cexp.differentiableAt
      (hopen.mem_nhds hz₀r)).congr_of_eventuallyEq (Eventually.mono (hopen.mem_nhds hz₀r)
        fun z hz ↦ szegoDExtMinus_eq_exp_lineTransform hw hr hrρ hz)).differentiableWithinAt
theorem differentiableOn_szegoDExtMinus_lowerHalfStrip {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) :
    DifferentiableOn ℂ (szegoDExtMinus w ρ) (lowerHalfStrip ρ) :=
  (differentiableOn_szegoDExtMinus hw).mono fun _ hz ↦ (mem_lowerHalfStrip.mp hz).2

@[simp, grind =] theorem szegoDExtPlus_add_two_pi (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    szegoDExtPlus w ρ (z + 2 * Real.pi) = szegoDExtPlus w ρ z := by
  rw [szegoDExtPlus_def, szegoDExtPlus_def, show (z + 2 * (Real.pi : ℂ)).im = z.im by simp,
    Complex.periodicLineCauchyTransform_add_two_pi]
@[simp, grind =] theorem szegoDExtPlus_sub_two_pi (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    szegoDExtPlus w ρ (z - 2 * Real.pi) = szegoDExtPlus w ρ z := by
  rw [szegoDExtPlus_def, szegoDExtPlus_def, show (z - 2 * (Real.pi : ℂ)).im = z.im by simp,
    Complex.periodicLineCauchyTransform_sub_two_pi]
theorem periodic_szegoDExtPlus (w : ℂ → ℂ) (ρ : ℝ) :
    Function.Periodic (szegoDExtPlus w ρ) (2 * Real.pi) := szegoDExtPlus_add_two_pi w ρ
@[simp, grind =] theorem szegoDExtMinus_add_two_pi (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    szegoDExtMinus w ρ (z + 2 * Real.pi) = szegoDExtMinus w ρ z := by
  rw [szegoDExtMinus_def, szegoDExtMinus_def, show (z + 2 * (Real.pi : ℂ)).im = z.im by simp,
    Complex.periodicLineCauchyTransform_add_two_pi]
@[simp, grind =] theorem szegoDExtMinus_sub_two_pi (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    szegoDExtMinus w ρ (z - 2 * Real.pi) = szegoDExtMinus w ρ z := by
  rw [szegoDExtMinus_def, szegoDExtMinus_def, show (z - 2 * (Real.pi : ℂ)).im = z.im by simp,
    Complex.periodicLineCauchyTransform_sub_two_pi]
theorem periodic_szegoDExtMinus (w : ℂ → ℂ) (ρ : ℝ) :
    Function.Periodic (szegoDExtMinus w ρ) (2 * Real.pi) := szegoDExtMinus_add_two_pi w ρ
theorem szegoDExtPlus_ne_zero (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : szegoDExtPlus w ρ z ≠ 0 := by
  rw [szegoDExtPlus_def]; exact Complex.exp_ne_zero _
theorem szegoDExtMinus_ne_zero (w : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : szegoDExtMinus w ρ z ≠ 0 := by
  rw [szegoDExtMinus_def]; exact Complex.exp_ne_zero _

/-- Agreement of `𝔇^±(z)` with `D^±(z)` on `{0 < Im z}` and `{Im z < 0}`. -/
theorem szegoDExtPlus_eq_szegoDPlus_of_im_pos {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {z : ℂ} (hz : 0 < z.im) :
    szegoDExtPlus w ρ z = szegoDPlus (fun x : ℝ ↦ (w x).re) z := by
  have hext := (Complex.periodicCauchyTransform_analytic_extension (half_pos hw.rho_pos)
    (half_lt_self hw.rho_pos) (periodic_analyticWeightLog w ρ)
    (analyticWeightLog_differentiableOn w ρ)).2.2.1 z hz
  rw [szegoDExtPlus_eq_exp_lineTransform hw (half_pos hw.rho_pos) (half_lt_self hw.rho_pos)
      (by linarith [hw.rho_pos]), ← hext, show (fun x : ℝ ↦ analyticWeightLog w ρ (x : ℂ)) =
      fun x : ℝ ↦ (Real.log (w x).re : ℂ) from funext (analyticWeightLog_ofReal hw),
    szegoDPlus_def, szegoGamma_def]
theorem szegoDExtMinus_eq_szegoDMinus_of_im_neg {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {z : ℂ} (hz : z.im < 0) :
    szegoDExtMinus w ρ z = szegoDMinus (fun x : ℝ ↦ (w x).re) z := by
  have hext := (Complex.periodicCauchyTransform_analytic_extension (half_pos hw.rho_pos)
    (half_lt_self hw.rho_pos) (periodic_analyticWeightLog w ρ)
    (analyticWeightLog_differentiableOn w ρ)).2.2.2.1 z hz
  rw [szegoDExtMinus_eq_exp_lineTransform hw (half_pos hw.rho_pos) (half_lt_self hw.rho_pos)
      (by linarith [hw.rho_pos]), ← hext, show (fun x : ℝ ↦ analyticWeightLog w ρ (x : ℂ)) =
      fun x : ℝ ↦ (Real.log (w x).re : ℂ) from funext (analyticWeightLog_ofReal hw),
    szegoDMinus_def, szegoGamma_def]

/-- Global strip factorization `𝔇^+(z) * 𝔇^-(z) = exp(-2C) * w(z)` on `{z : ℂ | |Im z| < ρ}`. -/
theorem szegoDExtPlus_mul_szegoDExtMinus {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {z : ℂ} (hz : |z.im| < ρ) :
    szegoDExtPlus w ρ z * szegoDExtMinus w ρ z =
      Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) * w z := by
  let r : ℝ := (|z.im| + ρ) / 2
  have hr : 0 < r := half_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hw.rho_pos)
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hzr : |z.im| < r := by dsimp [r]; linarith
  have hjump := (Complex.periodicCauchyTransform_analytic_extension hr hrρ
    (periodic_analyticWeightLog w ρ) (analyticWeightLog_differentiableOn w ρ)).2.2.2.2 z hzr
  rw [szegoDExtPlus_eq_exp_lineTransform hw hr hrρ (abs_lt.mp hzr).1,
    szegoDExtMinus_eq_exp_lineTransform hw hr hrρ (abs_lt.mp hzr).2, ← Complex.exp_add,
    show (Complex.periodicLineCauchyTransform (-r)
          (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) - (r : ℂ) * Complex.I)) z -
        (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) + (-Complex.periodicLineCauchyTransform r
          (fun x : ℝ ↦ analyticWeightLog w ρ ((x : ℂ) + (r : ℂ) * Complex.I)) z -
        (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) =
        -2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ) + analyticWeightLog w ρ z by
      linear_combination hjump, Complex.exp_add, exp_analyticWeightLog_eq hw hz]

/-- Off-axis strip inversion formulas for `𝔇^+(z)` on `-ρ < Im z < 0` and `𝔇^-(z)` on
`0 < Im z < ρ`. -/
theorem szegoDExtPlus_eq_of_im_neg {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {z : ℂ} (hz₁ : -ρ < z.im) (hz₂ : z.im < 0) :
    szegoDExtPlus w ρ z = Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) * w z *
      (szegoDMinus (fun x : ℝ ↦ (w x).re) z)⁻¹ := by
  have hfac := szegoDExtPlus_mul_szegoDExtMinus hw (abs_lt.mpr ⟨hz₁, hz₂.trans hw.rho_pos⟩)
  rw [← hfac, szegoDExtMinus_eq_szegoDMinus_of_im_neg hw hz₂,
    mul_inv_cancel_right₀ (szegoDMinus_ne_zero _ z)]
theorem szegoDExtMinus_eq_of_im_pos {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {z : ℂ} (hz₁ : 0 < z.im) (hz₂ : z.im < ρ) :
    szegoDExtMinus w ρ z = Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) * w z *
      (szegoDPlus (fun x : ℝ ↦ (w x).re) z)⁻¹ := by
  have hfac := szegoDExtPlus_mul_szegoDExtMinus hw
    (abs_lt.mpr ⟨(neg_lt_zero.mpr hw.rho_pos).trans hz₁, hz₂⟩)
  rw [← hfac, szegoDExtPlus_eq_szegoDPlus_of_im_pos hw hz₁, mul_comm,
    inv_mul_cancel_left₀ (szegoDPlus_ne_zero _ z)]

/-- Vertical `±∞ i` limits `𝔇^+(z) → 1` (`Im z → +∞`) and `𝔇^-(z) → 1` (`Im z → -∞`). -/
theorem tendsto_szegoDExtPlus_im_atTop {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    Tendsto (szegoDExtPlus w ρ) (Filter.comap Complex.im Filter.atTop) (𝓝 1) := by
  refine (tendsto_szegoDPlus_im_atTop hw.intervalIntegrable_log_ofReal).congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
  exact (szegoDExtPlus_eq_szegoDPlus_of_im_pos hw hz).symm
theorem tendsto_szegoDExtMinus_im_atBot {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ) :
    Tendsto (szegoDExtMinus w ρ) (Filter.comap Complex.im Filter.atBot) (𝓝 1) := by
  refine (tendsto_szegoDMinus_im_atBot hw.intervalIntegrable_log_ofReal).congr' ?_
  filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
  exact (szegoDExtMinus_eq_szegoDMinus_of_im_neg hw hz).symm

/-- Real-axis boundary limits of `D^±(z)` and real-axis factorization
`𝔇^+(x) * 𝔇^-(x) = exp(-2C) * w(x)`. -/
theorem tendsto_szegoDPlus_nhdsWithin {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    (x : ℝ) : Tendsto (szegoDPlus (fun t : ℝ ↦ (w t).re)) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (szegoDExtPlus w ρ (x : ℂ))) :=
  (((differentiableOn_szegoDExtPlus hw).continuousOn.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by simpa using neg_lt_zero.mpr hw.rho_pos))).tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Eventually.mono self_mem_nhdsWithin fun z hz ↦ szegoDExtPlus_eq_szegoDPlus_of_im_pos hw hz)
theorem tendsto_szegoDMinus_nhdsWithin {w : ℂ → ℂ} {ρ : ℝ} (hw : IsAnalyticPeriodicWeight w ρ)
    (x : ℝ) : Tendsto (szegoDMinus (fun t : ℝ ↦ (w t).re)) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝 (szegoDExtMinus w ρ (x : ℂ))) :=
  (((differentiableOn_szegoDExtMinus hw).continuousOn.continuousAt
      ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds
        (by simpa using hw.rho_pos))).tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Eventually.mono self_mem_nhdsWithin fun z hz ↦ szegoDExtMinus_eq_szegoDMinus_of_im_neg hw hz)
theorem szegoDExtPlus_mul_szegoDExtMinus_ofReal {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (x : ℝ) :
    szegoDExtPlus w ρ (x : ℂ) * szegoDExtMinus w ρ (x : ℂ) =
      Complex.exp (-2 * (szegoConst (fun t : ℝ ↦ (w t).re) : ℂ)) * ((w (x : ℂ)).re : ℂ) := by
  rw [szegoDExtPlus_mul_szegoDExtMinus hw (by simpa using hw.rho_pos)]
  congr 1; exact Complex.ext rfl (by simp [hw.im_eq_zero x])

/-! ### 4. Non-Vacuity and Concrete Weight Witnesses -/

/-- Positive real constant weight `c`: `C = (1/2) * log c`, strip logarithm `log c`, and
`𝔇^± = 1`. -/
theorem isAnalyticPeriodicWeight_const {c : ℝ} (hc : 0 < c) :
    IsAnalyticPeriodicWeight (fun _ : ℂ ↦ (c : ℂ)) 1 :=
  ⟨one_pos, fun _ ↦ rfl, (differentiable_const (c : ℂ)).differentiableOn,
    fun _ _ ↦ Complex.ofReal_ne_zero.mpr hc.ne', fun _ ↦ ⟨hc, rfl⟩⟩
theorem szegoConst_const (c : ℝ) : szegoConst (fun _ : ℝ ↦ c) = (2 : ℝ)⁻¹ * Real.log c := by
  rw [szegoConst_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring
theorem analyticWeightLog_const {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : |z.im| < 1) :
    analyticWeightLog (fun _ : ℂ ↦ (c : ℂ)) 1 z = (Real.log c : ℂ) := by
  refine (eq_analyticWeightLog_of_differentiableOn (isAnalyticPeriodicWeight_const hc)
    (differentiableOn_const _) (fun u _ ↦ ?_) (by simp) hz).symm
  rw [← Complex.ofReal_exp, Real.exp_log hc]
theorem szegoDExtPlus_const {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : -1 < z.im) :
    szegoDExtPlus (fun _ : ℂ ↦ (c : ℂ)) 1 z = 1 := by
  let r : ℝ := (1 + max 0 (-z.im)) / 2
  have hrb := stripExt_bounds one_pos (by linarith : -z.im < 1)
  have hr : 0 < r := hrb.1; have hr1 : r < 1 := hrb.2.1; have hzr : -r < z.im := neg_lt.mp hrb.2.2
  have hlog : (fun x : ℝ ↦ analyticWeightLog (fun _ : ℂ ↦ (c : ℂ)) 1
      ((x : ℂ) - (r : ℂ) * Complex.I)) = fun _ : ℝ ↦ (Real.log c : ℂ) :=
    funext fun x ↦ analyticWeightLog_const hc (by simpa [abs_of_pos hr] using hr1)
  rw [szegoDExtPlus_eq_exp_lineTransform (isAnalyticPeriodicWeight_const hc) hr hr1 hzr, hlog,
    Complex.periodicLineCauchyTransform_eq_periodicCauchyTransform,
    Complex.periodicCauchyTransform_const_of_im_pos _ (by simp; linarith),
    smul_eq_mul, szegoConst_const]; simp
theorem szegoDExtMinus_const {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z.im < 1) :
    szegoDExtMinus (fun _ : ℂ ↦ (c : ℂ)) 1 z = 1 := by
  let r : ℝ := (1 + max 0 z.im) / 2
  have hrb := stripExt_bounds one_pos hz
  have hr : 0 < r := hrb.1; have hr1 : r < 1 := hrb.2.1; have hzr : z.im < r := hrb.2.2
  have hlog : (fun x : ℝ ↦ analyticWeightLog (fun _ : ℂ ↦ (c : ℂ)) 1
      ((x : ℂ) + (r : ℂ) * Complex.I)) = fun _ : ℝ ↦ (Real.log c : ℂ) :=
    funext fun x ↦ analyticWeightLog_const hc (by simpa [abs_of_pos hr] using hr1)
  rw [szegoDExtMinus_eq_exp_lineTransform (isAnalyticPeriodicWeight_const hc) hr hr1 hzr, hlog,
    Complex.periodicLineCauchyTransform_eq_periodicCauchyTransform,
    Complex.periodicCauchyTransform_const_of_im_neg _ (by simp; linarith),
    smul_eq_mul, szegoConst_const]; simp

/-- Constant weight witnesses for `w = 1` and `w = 2` (showing `C ≠ 0` and `exp (-2C) = 1/2`). -/
theorem szegoConst_one : szegoConst (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
  rw [szegoConst_const, Real.log_one, mul_zero]
theorem szegoDExtPlus_one {z : ℂ} (hz : -1 < z.im) :
    szegoDExtPlus (fun _ : ℂ ↦ (1 : ℂ)) 1 z = 1 := by simpa using szegoDExtPlus_const one_pos hz
theorem szegoDExtMinus_one {z : ℂ} (hz : z.im < 1) :
    szegoDExtMinus (fun _ : ℂ ↦ (1 : ℂ)) 1 z = 1 := by simpa using szegoDExtMinus_const one_pos hz
theorem szegoConst_two : szegoConst (fun _ : ℝ ↦ (2 : ℝ)) = (2 : ℝ)⁻¹ * Real.log 2 :=
  szegoConst_const 2
theorem szegoConst_two_ne_zero : szegoConst (fun _ : ℝ ↦ (2 : ℝ)) ≠ 0 := by
  rw [szegoConst_two]; exact mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne'
theorem exp_neg_two_mul_szegoConst_two :
    Real.exp (-2 * szegoConst (fun _ : ℝ ↦ (2 : ℝ))) = 1 / 2 := by
  rw [szegoConst_two, show -2 * ((2 : ℝ)⁻¹ * Real.log 2) = -Real.log 2 by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
theorem szegoDExtPlus_two {z : ℂ} (hz : -1 < z.im) :
    szegoDExtPlus (fun _ : ℂ ↦ (2 : ℂ)) 1 z = 1 := by
  simpa using szegoDExtPlus_const (c := (2 : ℝ)) (by norm_num) hz
theorem szegoDExtMinus_two {z : ℂ} (hz : z.im < 1) :
    szegoDExtMinus (fun _ : ℂ ↦ (2 : ℂ)) 1 z = 1 := by
  simpa using szegoDExtMinus_const (c := (2 : ℝ)) (by norm_num) hz

/-- Non-constant analytic weight witnesses for `w(z) = 2 + cos z`. -/
theorem differentiableOn_szegoDExtPlus_two_add_cos :
    DifferentiableOn ℂ (szegoDExtPlus (fun z : ℂ ↦ 2 + Complex.cos z) (1 / 2))
      {z : ℂ | -(1 / 2 : ℝ) < z.im} :=
  differentiableOn_szegoDExtPlus isAnalyticPeriodicWeight_two_add_cos
theorem differentiableOn_szegoDExtMinus_two_add_cos :
    DifferentiableOn ℂ (szegoDExtMinus (fun z : ℂ ↦ 2 + Complex.cos z) (1 / 2))
      {z : ℂ | z.im < (1 / 2 : ℝ)} :=
  differentiableOn_szegoDExtMinus isAnalyticPeriodicWeight_two_add_cos
theorem szegoDExtPlus_mul_szegoDExtMinus_two_add_cos {z : ℂ} (hz : |z.im| < 1 / 2) :
    szegoDExtPlus (fun z : ℂ ↦ 2 + Complex.cos z) (1 / 2) z *
        szegoDExtMinus (fun z : ℂ ↦ 2 + Complex.cos z) (1 / 2) z =
      Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ 2 + Real.cos x) : ℂ)) * (2 + Complex.cos z) := by
  have h := szegoDExtPlus_mul_szegoDExtMinus isAnalyticPeriodicWeight_two_add_cos hz
  rwa [show (fun x : ℝ ↦ ((2 : ℂ) + Complex.cos (x : ℂ)).re) = fun x : ℝ ↦ 2 + Real.cos x by
    ext x; rw [show (2 : ℂ) + Complex.cos (x : ℂ) = ((2 + Real.cos x : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]] at h

end Papers.arxiv_2103_03601

end

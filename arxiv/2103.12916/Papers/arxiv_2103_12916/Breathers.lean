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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2103_12916.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2103_12916.Basic
import Papers.arxiv_2103_12916.ConservationAndLorentz
import Papers.arxiv_2103_12916.SingleKinks
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Static Sine–Gordon Breathers, Energy, and Momentum

This module formalizes Section 5.2.1 and the static breather energy-momentum analysis of
Section 5.2.2 of *Solitons: Kinks, Collisions and Breathers* (`arXiv:2103.12916v1`), covering:

* Separation-of-variables ODE verification for the breather ansatz `u(x, t) = 4 arctan(F(x) / G(t))`
  with `q ≠ 0` and `p ∈ (0, 1)` (eqs. \eqref{ode44}–\eqref{fgbreather}).
* The static Sine–Gordon breather `sgBreather ω x t` (eq. \eqref{breathersol}), its time
  periodicity `T = 2π / ω`, degeneracies at `t = 0` and `ω = ±1`, spatial evenness and temporal
  oddness, amplitude bound `|u(x, t)| ≤ 4 arctan(√(1 - ω²) / |ω|)`, global classical PDE
  verification `IsSineGordonSol (sgBreather ω)`, spatial decay, and zero topological charge `N = 0`.
* Exact energy density at `t = 0`, global integrability, conserved total energy
  `E = 16 √(1 - ω²)`, and zero total momentum `P = 0` at every time `t`.

Boosted moving breathers (`movingSGBreather`), their energy, momentum, relativistic dispersion,
and binding energy are formalized in `Papers.arxiv_2103_12916.MovingBreathers`.

## Main declarations

* `Papers.arxiv_2103_12916.sgBreather`: static Sine–Gordon breather solution.
* `Papers.arxiv_2103_12916.breatherProfileX_ode`,
  `Papers.arxiv_2103_12916.breatherProfileT_ode`: separation-of-variables ODEs.
* `Papers.arxiv_2103_12916.isSineGordonSol_sgBreather`,
  `Papers.arxiv_2103_12916.contDiff_sgBreather`,
  `Papers.arxiv_2103_12916.topologicalCharge_sgBreather`: PDE, regularity, and zero-charge
  theorems.
* `Papers.arxiv_2103_12916.energyDensity_sgBreather_zero`,
  `Papers.arxiv_2103_12916.integrable_energyDensity_sgBreather`,
  `Papers.arxiv_2103_12916.totalEnergy_sgBreather_zero`,
  `Papers.arxiv_2103_12916.totalEnergy_sgBreather`,
  `Papers.arxiv_2103_12916.totalMomentum_sgBreather`: static breather energy and momentum.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 5.2.1 (lines 990–1057,
  eqs. \eqref{ode44}–\eqref{breathersol}) and static energy/momentum analysis from Section 5.2.2
  (lines 1058–1083).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

private theorem one_sub_sq_pos {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) : 0 < 1 - ω ^ 2 := by
  nlinarith [hω.1, hω.2]

theorem breatherDenom_pos {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    0 < ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
      (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω0
  have hcosh : 0 < Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 := by positivity
  have hsin : 0 ≤ (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 :=
    mul_nonneg (one_sub_sq_pos hω).le (sq_nonneg _)
  positivity

theorem abs_sinh_le_cosh (y : ℝ) : |Real.sinh y| ≤ Real.cosh y := by
  rw [abs_le]
  have h1 : 0 < Real.exp y := Real.exp_pos y
  have h2 : 0 < Real.exp (-y) := Real.exp_pos (-y)
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith

private theorem hasDerivAt_breatherDenom_x (ω x t : ℝ) :
    HasDerivAt
      (fun y ↦ ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * y) ^ 2 +
        (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)
      (2 * ω ^ 2 * Real.sqrt (1 - ω ^ 2) * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) *
        Real.sinh (Real.sqrt (1 - ω ^ 2) * x)) x := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hlin : HasDerivAt (fun y : ℝ ↦ p * y) p x := by
    simpa using (hasDerivAt_id' x).const_mul p
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (p * y)) (Real.sinh (p * x) * p) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (p * x)).comp x hlin
  have hsq : HasDerivAt (fun y : ℝ ↦ Real.cosh (p * y) ^ 2)
      (2 * Real.cosh (p * x) * (Real.sinh (p * x) * p)) x := by
    convert hcosh.pow 2 using 1; ring
  convert (hsq.const_mul (ω ^ 2)).add_const ((1 - ω ^ 2) * Real.sin (ω * t) ^ 2) using 1
  ring

private theorem hasDerivAt_breatherDenom_t (ω x t : ℝ) :
    HasDerivAt
      (fun s ↦ ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
        (1 - ω ^ 2) * Real.sin (ω * s) ^ 2)
      (2 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) ^ 2)
      (2 * Real.sin (ω * t) * (Real.cos (ω * t) * ω)) t := by
    convert hsin.pow 2 using 1; ring
  convert (hasDerivAt_const t (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2)).add
    (hsq.const_mul (1 - ω ^ 2)) using 1
  ring

/-! ### Section 5.2.1: Static Continuous Breathers -/

section StaticBreather

/-- The static continuous Sine–Gordon breather solution (eq. \eqref{breathersol}):
`u(x, t) = 4 arctan((√(1 - ω²) / ω) * (sin(ω t) / cosh(√(1 - ω²) x)))`. -/
def sgBreather (ω x t : ℝ) : ℝ :=
  4 * Real.arctan
    ((Real.sqrt (1 - ω ^ 2) / ω) * (Real.sin (ω * t) / Real.cosh (Real.sqrt (1 - ω ^ 2) * x)))

/-- Explicit formula for `sgBreather`. -/
theorem sgBreather_apply (ω x t : ℝ) :
    sgBreather ω x t =
      4 * Real.arctan
        ((Real.sqrt (1 - ω ^ 2) / ω) *
          (Real.sin (ω * t) / Real.cosh (Real.sqrt (1 - ω ^ 2) * x))) := (rfl)

/-- Spatial derivative of the separated breather profile `F(x) = (p / q) sech(p x)`. -/
theorem hasDerivAt_breatherProfileX (q p x : ℝ) :
    HasDerivAt (fun y ↦ (p / q) * (Real.cosh (p * y))⁻¹)
      (-(p ^ 2 / q) * Real.tanh (p * x) * (Real.cosh (p * x))⁻¹) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ p * y) p x := by
    simpa using (hasDerivAt_id' x).const_mul p
  have hsech : HasDerivAt (fun y : ℝ ↦ (Real.cosh (p * y))⁻¹)
      (-Real.tanh (p * x) * (Real.cosh (p * x))⁻¹ * p) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_inv_cosh (p * x)).comp x hlin
  convert hsech.const_mul (p / q) using 1
  ring

/-- Separation-of-variables spatial ODE (eq. \eqref{ode44}): for `q ≠ 0` and `p ∈ ℝ`,
`F(x) = (p / q) sech(p x)` solves `(F_x)² = -q² F⁴ + p² F²`. -/
theorem breatherProfileX_ode {q : ℝ} (hq : q ≠ 0) (p x : ℝ) :
    (deriv (fun y ↦ (p / q) * (Real.cosh (p * y))⁻¹) x) ^ 2 =
      -q ^ 2 * ((p / q) * (Real.cosh (p * x))⁻¹) ^ 4 +
        p ^ 2 * ((p / q) * (Real.cosh (p * x))⁻¹) ^ 2 := by
  rw [(hasDerivAt_breatherProfileX q p x).deriv, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh (p * x) ≠ 0 := (Real.cosh_pos (p * x)).ne'
  have hsq : Real.cosh (p * x) ^ 2 - Real.sinh (p * x) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (p * x)
  field_simp
  linear_combination -p ^ 4 * hsq

/-- Temporal derivative of the separated breather profile
`G(t) = (√(1 - p²) / q) / sin(√(1 - p²) t)` away from zeros of `sin(√(1 - p²) t)`. -/
theorem hasDerivAt_breatherProfileT (q p : ℝ) {t : ℝ}
    (hsin : Real.sin (Real.sqrt (1 - p ^ 2) * t) ≠ 0) :
    HasDerivAt (fun s ↦ (Real.sqrt (1 - p ^ 2) / q) / Real.sin (Real.sqrt (1 - p ^ 2) * s))
      (-((1 - p ^ 2) / q) * Real.cos (Real.sqrt (1 - p ^ 2) * t) /
        Real.sin (Real.sqrt (1 - p ^ 2) * t) ^ 2) t := by
  set ω := Real.sqrt (1 - p ^ 2)
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hsin' : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hdiv : HasDerivAt (fun s ↦ (ω / q) / Real.sin (ω * s))
      (-(ω / q * (Real.cos (ω * t) * ω)) / Real.sin (ω * t) ^ 2) t := by
    convert (hasDerivAt_const t (ω / q)).div hsin' hsin using 1
    ring
  convert hdiv using 1
  have hω_sq : ω ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by
    by_cases h : 0 ≤ 1 - p ^ 2
    · exact h
    · push Not at h
      exfalso
      have : ω = 0 := Real.sqrt_eq_zero_of_nonpos h.le
      simp [ω, this] at hsin)
  calc -((1 - p ^ 2) / q) * Real.cos (ω * t) / Real.sin (ω * t) ^ 2
      = -(ω ^ 2 / q) * Real.cos (ω * t) / Real.sin (ω * t) ^ 2 := by rw [hω_sq]
    _ = -(ω / q * (Real.cos (ω * t) * ω)) / Real.sin (ω * t) ^ 2 := by ring

/-- Separation-of-variables temporal ODE (eq. \eqref{ode44}): for `q ≠ 0` and `p ∈ (0, 1)`,
`G(t) = (√(1 - p²) / q) / sin(√(1 - p²) t)` solves `(G_t)² = q² G⁴ + (p² - 1) G²` wherever
`sin(√(1 - p²) t) ≠ 0`. -/
theorem breatherProfileT_ode {q p : ℝ} (hq : q ≠ 0) (hp : p ∈ Set.Ioo 0 1) {t : ℝ}
    (hsin : Real.sin (Real.sqrt (1 - p ^ 2) * t) ≠ 0) :
    (deriv (fun s ↦ (Real.sqrt (1 - p ^ 2) / q) / Real.sin (Real.sqrt (1 - p ^ 2) * s)) t) ^ 2 =
      q ^ 2 * ((Real.sqrt (1 - p ^ 2) / q) / Real.sin (Real.sqrt (1 - p ^ 2) * t)) ^ 4 +
        (p ^ 2 - 1) * ((Real.sqrt (1 - p ^ 2) / q) / Real.sin (Real.sqrt (1 - p ^ 2) * t)) ^ 2 := by
  set ω := Real.sqrt (1 - p ^ 2)
  have hp2 : 0 < 1 - p ^ 2 := one_sub_sq_pos ⟨by linarith [hp.1], hp.2⟩
  have hω_sq : ω ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hp2.le
  rw [(hasDerivAt_breatherProfileT q p hsin).deriv]
  have htrig : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
  change (-((1 - p ^ 2) / q) * Real.cos (ω * t) / Real.sin (ω * t) ^ 2) ^ 2 =
    q ^ 2 * ((ω / q) / Real.sin (ω * t)) ^ 4 + (p ^ 2 - 1) * ((ω / q) / Real.sin (ω * t)) ^ 2
  field_simp
  rw [hω_sq]
  linear_combination (1 - p ^ 2) ^ 2 * htrig

/-- Substitution of the separated profiles `F(x)` and `G(t)` with `ω = √(1 - p²)` recovers
`sgBreather ω x t` (eqs. \eqref{fgbreather}–\eqref{breathersol}). -/
theorem sgBreather_eq_four_arctan_div {q p : ℝ} (hq : q ≠ 0) (hp : p ∈ Set.Ioo 0 1) (x t : ℝ) :
    4 * Real.arctan
        (((p / q) * (Real.cosh (p * x))⁻¹) /
          ((Real.sqrt (1 - p ^ 2) / q) / Real.sin (Real.sqrt (1 - p ^ 2) * t))) =
      sgBreather (Real.sqrt (1 - p ^ 2)) x t := by
  set ω := Real.sqrt (1 - p ^ 2)
  have hp2 : 0 < 1 - p ^ 2 := one_sub_sq_pos ⟨by linarith [hp.1], hp.2⟩
  have hω_sq : ω ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hp2.le
  have hp_eq : Real.sqrt (1 - ω ^ 2) = p := by
    rw [hω_sq, show 1 - (1 - p ^ 2) = p ^ 2 by ring, Real.sqrt_sq hp.1.le]
  rw [sgBreather, hp_eq]
  congr 1
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
  have hcosh : Real.cosh (p * x) ≠ 0 := (Real.cosh_pos (p * x)).ne'
  field_simp

/-- Time periodicity of the static breather: `u(x, t + 2π / ω) = u(x, t)` for `ω ≠ 0`. -/
theorem sgBreather_periodic_t {ω : ℝ} (hω : ω ≠ 0) (x t : ℝ) :
    sgBreather ω x (t + 2 * Real.pi / ω) = sgBreather ω x t := by
  simp only [sgBreather]
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hω]
  rw [harg, Real.sin_add_two_pi]

/-- At `t = 0`, the static breather vanishes identically: `u(x, 0) = 0`. -/
theorem sgBreather_zero_t (ω x : ℝ) : sgBreather ω x 0 = 0 := by
  simp [sgBreather]

/-- At the upper frequency limit `ω = 1`, the static breather vanishes identically:
`u(x, t) = 0`. -/
theorem sgBreather_one (x t : ℝ) : sgBreather 1 x t = 0 := by
  simp [sgBreather]

/-- At the lower frequency limit `ω = -1`, the static breather vanishes identically:
`u(x, t) = 0`. -/
theorem sgBreather_neg_one (x t : ℝ) : sgBreather (-1) x t = 0 := by
  simp [sgBreather]

/-- Spatial evenness of the static breather: `u(-x, t) = u(x, t)`. -/
theorem sgBreather_space_even (ω x t : ℝ) : sgBreather ω (-x) t = sgBreather ω x t := by
  simp [sgBreather, Real.cosh_neg]

/-- Temporal oddness of the static breather: `u(x, -t) = -u(x, t)`. -/
theorem sgBreather_time_odd (ω x t : ℝ) : sgBreather ω x (-t) = -sgBreather ω x t := by
  simp [sgBreather, Real.sin_neg, neg_div, mul_neg, Real.arctan_neg]

/-- Uniform amplitude bound `|u(x, t)| ≤ 4 arctan(√(1 - ω²) / |ω|)` for the static breather. -/
theorem abs_sgBreather_le (ω x t : ℝ) :
    |sgBreather ω x t| ≤ 4 * Real.arctan (Real.sqrt (1 - ω ^ 2) / |ω|) := by
  rw [sgBreather, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have habs_arctan : ∀ z : ℝ, |Real.arctan z| = Real.arctan |z| := fun z ↦ by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz, abs_of_nonneg (Real.arctan_nonneg.mpr hz)]
    · have hle0 : Real.arctan z ≤ 0 := by
        linarith [Real.arctan_nonneg.mpr (neg_nonneg.mpr hz), Real.arctan_neg z]
      rw [abs_of_nonpos hz, abs_of_nonpos hle0, Real.arctan_neg]
  rw [habs_arctan]
  refine Real.arctan_mono ?_
  rw [abs_mul, abs_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.cosh_pos _)]
  have hratio : |Real.sin (ω * t)| / Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ≤ 1 := by
    rw [div_le_one (Real.cosh_pos _)]
    exact (Real.abs_sin_le_one _).trans (Real.one_le_cosh _)
  calc (Real.sqrt (1 - ω ^ 2) / |ω|) *
          (|Real.sin (ω * t)| / Real.cosh (Real.sqrt (1 - ω ^ 2) * x))
      ≤ (Real.sqrt (1 - ω ^ 2) / |ω|) * 1 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = Real.sqrt (1 - ω ^ 2) / |ω| := mul_one _

/-- First spatial partial derivative of the static Sine–Gordon breather:
`u_x(x, t) = -4 ω (1 - ω²) sin(ω t) sinh(p x) / (ω² cosh²(p x) + (1 - ω²) sin²(ω t))`
where `p = √(1 - ω²)`. -/
theorem hasDerivAt_sgBreather_x {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    HasDerivAt (fun y ↦ sgBreather ω y t)
      ((-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (Real.sqrt (1 - ω ^ 2) * x)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) x := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  have hcosh_ne : Real.cosh (p * x) ≠ 0 := (Real.cosh_pos (p * x)).ne'
  have hden_pos := breatherDenom_pos hω hω0 x t
  have hlin : HasDerivAt (fun y : ℝ ↦ p * y) p x := by
    simpa using (hasDerivAt_id' x).const_mul p
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (p * y)) (Real.sinh (p * x) * p) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (p * x)).comp x hlin
  have hquot : HasDerivAt (fun y ↦ Real.sin (ω * t) / Real.cosh (p * y))
      (-Real.sin (ω * t) * (Real.sinh (p * x) * p) / Real.cosh (p * x) ^ 2) x := by
    convert (hasDerivAt_const x (Real.sin (ω * t))).div hcosh hcosh_ne using 1
    ring
  have hz : HasDerivAt (fun y ↦ (p / ω) * (Real.sin (ω * t) / Real.cosh (p * y)))
      ((p / ω) * (-Real.sin (ω * t) * (Real.sinh (p * x) * p) / Real.cosh (p * x) ^ 2)) x :=
    hquot.const_mul (p / ω)
  have hatan := hz.arctan.const_mul 4
  have hfn : (fun y ↦ 4 * Real.arctan ((p / ω) * (Real.sin (ω * t) / Real.cosh (p * y)))) =
      fun y ↦ sgBreather ω y t := rfl
  rw [hfn] at hatan
  convert hatan using 1
  have h1z : 1 + ((p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) ^ 2 ≠ 0 := by positivity
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hden_ne : ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 ≠ 0 :=
    hden_pos.ne'
  rw [← hp2] at hden_ne ⊢
  field_simp

/-- First temporal partial derivative of the static Sine–Gordon breather:
`u_t(x, t) = 4 ω² p cos(ω t) cosh(p x) / (ω² cosh²(p x) + (1 - ω²) sin²(ω t))`
where `p = √(1 - ω²)`. -/
theorem hasDerivAt_sgBreather_t {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    HasDerivAt (fun s ↦ sgBreather ω x s)
      ((4 * ω ^ 2 * Real.sqrt (1 - ω ^ 2) * Real.cos (ω * t) *
          Real.cosh (Real.sqrt (1 - ω ^ 2) * x)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) t := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  have hcosh_ne : Real.cosh (p * x) ≠ 0 := (Real.cosh_pos (p * x)).ne'
  have hden_pos := breatherDenom_pos hω hω0 x t
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hz : HasDerivAt (fun s ↦ (p / ω) * (Real.sin (ω * s) / Real.cosh (p * x)))
      ((p / ω) * (Real.cos (ω * t) * ω / Real.cosh (p * x))) t :=
    (hsin.div_const (Real.cosh (p * x))).const_mul (p / ω)
  have hatan := hz.arctan.const_mul 4
  have hfn : (fun s ↦ 4 * Real.arctan ((p / ω) * (Real.sin (ω * s) / Real.cosh (p * x)))) =
      fun s ↦ sgBreather ω x s := rfl
  rw [hfn] at hatan
  convert hatan using 1
  have h1z : 1 + ((p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) ^ 2 ≠ 0 := by positivity
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hden_ne : ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 ≠ 0 :=
    hden_pos.ne'
  rw [← hp2] at hden_ne ⊢
  field_simp

/-- Second spatial partial derivative of the static Sine–Gordon breather. -/
theorem hasDerivAt_sgBreather_xx {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ sgBreather ω z t) y)
      ((-4 * ω * (1 - ω ^ 2) * Real.sqrt (1 - ω ^ 2) * Real.sin (ω * t) *
          Real.cosh (Real.sqrt (1 - ω ^ 2) * x) *
          ((ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
              (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) -
            2 * ω ^ 2 * Real.sinh (Real.sqrt (1 - ω ^ 2) * x) ^ 2)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) ^ 2) x := by
  set p := Real.sqrt (1 - ω ^ 2)
  set D : ℝ → ℝ := fun y ↦
    ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2
  have hD_ne : D x ≠ 0 := (breatherDenom_pos hω hω0 x t).ne'
  have hderiv_eq : (fun y ↦ deriv (fun z ↦ sgBreather ω z t) y) =
      fun y ↦ (-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t)) * (Real.sinh (p * y) / D y) := by
    ext y
    rw [(hasDerivAt_sgBreather_x hω hω0 y t).deriv]
    ring
  rw [hderiv_eq]
  have hlin : HasDerivAt (fun y : ℝ ↦ p * y) p x := by
    simpa using (hasDerivAt_id' x).const_mul p
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (p * y)) (Real.cosh (p * x) * p) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (p * x)).comp x hlin
  have hD : HasDerivAt D (2 * ω ^ 2 * p * Real.cosh (p * x) * Real.sinh (p * x)) x :=
    hasDerivAt_breatherDenom_x ω x t
  have hquot := (hsinh.div hD hD_ne).const_mul (-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t))
  convert hquot using 1
  dsimp only [D] at *
  field_simp

/-- Second temporal partial derivative of the static Sine–Gordon breather. -/
theorem hasDerivAt_sgBreather_tt {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ sgBreather ω x r) s)
      ((-4 * ω ^ 3 * Real.sqrt (1 - ω ^ 2) * Real.sin (ω * t) *
          Real.cosh (Real.sqrt (1 - ω ^ 2) * x) *
          ((ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
              (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) +
            2 * (1 - ω ^ 2) * Real.cos (ω * t) ^ 2)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) ^ 2) t := by
  set p := Real.sqrt (1 - ω ^ 2)
  set D : ℝ → ℝ := fun s ↦
    ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2
  have hD_ne : D t ≠ 0 := (breatherDenom_pos hω hω0 x t).ne'
  have hderiv_eq : (fun s ↦ deriv (fun r ↦ sgBreather ω x r) s) =
      fun s ↦ (4 * ω ^ 2 * p * Real.cosh (p * x)) * (Real.cos (ω * s) / D s) := by
    ext s
    rw [(hasDerivAt_sgBreather_t hω hω0 x s).deriv]
    ring
  rw [hderiv_eq]
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have hD : HasDerivAt D (2 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.cos (ω * t)) t :=
    hasDerivAt_breatherDenom_t ω x t
  have hquot := (hcos.div hD hD_ne).const_mul (4 * ω ^ 2 * p * Real.cosh (p * x))
  convert hquot using 1
  dsimp only [D] at *
  field_simp
  ring

private theorem sin_sgBreather_eq {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    Real.sin (sgBreather ω x t) =
      (4 * ω * Real.sqrt (1 - ω ^ 2) * Real.sin (ω * t) * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) *
          (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 -
            (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) ^ 2 := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  have hcosh_ne : Real.cosh (p * x) ≠ 0 := (Real.cosh_pos (p * x)).ne'
  have hω_ne : ω ≠ 0 := hω0
  have hden_ne : ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 ≠ 0 :=
    (breatherDenom_pos hω hω0 x t).ne'
  rw [sgBreather, sin_four_mul_arctan]
  have h1z : ((p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) ^ 2 + 1 ≠ 0 := by positivity
  dsimp only [p] at *
  field_simp
  rw [hp2]
  ring

/-- **Static Sine–Gordon breather PDE theorem**: for every frequency `ω ∈ (-1, 1) \ {0}`,
`sgBreather ω` is a global classical solution of `u_tt - u_xx + sin u = 0` on `ℝ × ℝ`. -/
theorem isSineGordonSol_sgBreather {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) :
    IsSineGordonSol (sgBreather ω) := by
  rw [isSineGordonSol_def, isKleinGordonSol_def]
  refine isKleinGordonSolOn_of_hasDerivAt
    (fun x t _ ↦ hasDerivAt_sgBreather_x hω hω0 x t)
    (fun x t _ ↦ hasDerivAt_sgBreather_xx hω hω0 x t)
    (fun x t _ ↦ hasDerivAt_sgBreather_t hω hω0 x t)
    (fun x t _ ↦ hasDerivAt_sgBreather_tt hω hω0 x t)
    (fun x t _ ↦ hasDerivAt_sgPotential (sgBreather ω x t))
    (fun x t _ ↦ ?_)
  set p := Real.sqrt (1 - ω ^ 2)
  set X := Real.cosh (p * x)
  set S := Real.sinh (p * x)
  set s := Real.sin (ω * t)
  set k := Real.cos (ω * t)
  set D := ω ^ 2 * X ^ 2 + (1 - ω ^ 2) * s ^ 2
  have hD_ne : D ≠ 0 := (breatherDenom_pos hω hω0 x t).ne'
  have hcosh_hyp : X ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (p * x)
  have htrig : s ^ 2 + k ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
  rw [sin_sgBreather_eq hω hω0 x t]
  change (-4 * ω ^ 3 * p * s * X * (D + 2 * (1 - ω ^ 2) * k ^ 2)) / D ^ 2 -
      (-4 * ω * (1 - ω ^ 2) * p * s * X * (D - 2 * ω ^ 2 * S ^ 2)) / D ^ 2 +
      (4 * ω * p * s * X * (ω ^ 2 * X ^ 2 - (1 - ω ^ 2) * s ^ 2)) / D ^ 2 = 0
  rw [← sub_div, ← add_div, div_eq_zero_iff]
  left
  dsimp [D]
  linear_combination
    8 * ω ^ 3 * (1 - ω ^ 2) * p * s * X * hcosh_hyp -
      8 * ω ^ 3 * (1 - ω ^ 2) * p * s * X * htrig

/-- Smoothness (`C²`) of the static Sine–Gordon breather on `ℝ × ℝ`. -/
theorem contDiff_sgBreather (ω : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (sgBreather ω)) := by
  have heq : Function.uncurry (sgBreather ω) = fun q : ℝ × ℝ ↦
      4 * Real.arctan
        ((Real.sqrt (1 - ω ^ 2) / ω) *
          (Real.sin (ω * q.2) / Real.cosh (Real.sqrt (1 - ω ^ 2) * q.1))) := by
    ext ⟨x, t⟩
    simp [sgBreather]
  rw [heq]
  have hcosh : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Real.cosh (Real.sqrt (1 - ω ^ 2) * q.1)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)
  have hsin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Real.sin (ω * q.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hdiv : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      Real.sin (ω * q.2) / Real.cosh (Real.sqrt (1 - ω ^ 2) * q.1)) :=
    hsin.div hcosh fun q ↦ (Real.cosh_pos _).ne'
  exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul hdiv))

/-- Left spatial decay of the static breather: `lim_{x → -∞} sgBreather ω x t = 0`. -/
theorem tendsto_sgBreather_atBot {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ sgBreather ω x t) Filter.atBot (nhds 0) := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  have hlin : Filter.Tendsto (fun x : ℝ ↦ p * x) Filter.atBot Filter.atBot :=
    Filter.tendsto_id.const_mul_atBot hp
  have hcosh : Filter.Tendsto (fun x : ℝ ↦ Real.cosh (p * x)) Filter.atBot Filter.atTop :=
    Real.tendsto_cosh_atBot.comp hlin
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.cosh (p * x))⁻¹) Filter.atBot (nhds 0) :=
    tendsto_inv_atTop_zero.comp hcosh
  have harg : Filter.Tendsto
      (fun x : ℝ ↦ (p / ω) * (Real.sin (ω * t) / Real.cosh (p * x)))
      Filter.atBot (nhds 0) := by
    simpa [div_eq_mul_inv] using (hinv.const_mul (Real.sin (ω * t))).const_mul (p / ω)
  simpa [sgBreather] using (Real.continuousAt_arctan.tendsto.comp harg).const_mul 4

/-- Right spatial decay of the static breather: `lim_{x → +∞} sgBreather ω x t = 0`. -/
theorem tendsto_sgBreather_atTop {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (t : ℝ) :
    Filter.Tendsto (fun x ↦ sgBreather ω x t) Filter.atTop (nhds 0) := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  have hlin : Filter.Tendsto (fun x : ℝ ↦ p * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hp
  have hcosh : Filter.Tendsto (fun x : ℝ ↦ Real.cosh (p * x)) Filter.atTop Filter.atTop :=
    Real.tendsto_cosh_atTop.comp hlin
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.cosh (p * x))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hcosh
  have harg : Filter.Tendsto
      (fun x : ℝ ↦ (p / ω) * (Real.sin (ω * t) / Real.cosh (p * x)))
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hinv.const_mul (Real.sin (ω * t))).const_mul (p / ω)
  simpa [sgBreather] using (Real.continuousAt_arctan.tendsto.comp harg).const_mul 4

theorem integrable_inv_cosh_mul {p : ℝ} (hp : p ≠ 0) :
    Integrable (fun x : ℝ ↦ (Real.cosh (p * x))⁻¹) := by
  have heq : (fun x : ℝ ↦ (Real.cosh (p * x))⁻¹) = fun x : ℝ ↦ (Real.cosh (p * x + 0))⁻¹ := by
    ext x; simp
  rw [heq]
  exact (integrable_comp_affine_iff hp 0).mpr integrable_inv_cosh

theorem integrable_inv_cosh_sq_mul {p : ℝ} (hp : p ≠ 0) :
    Integrable (fun x : ℝ ↦ (Real.cosh (p * x))⁻¹ ^ 2) := by
  have heq : (fun x : ℝ ↦ (Real.cosh (p * x))⁻¹ ^ 2) =
      fun x : ℝ ↦ (Real.cosh (p * x + 0))⁻¹ ^ 2 := by
    ext x; simp
  rw [heq]
  exact (integrable_comp_affine_iff hp 0).mpr integrable_inv_cosh_sq

/-- **Topological charge of the static breather**: `N = 0` at every time `t`. -/
theorem topologicalCharge_sgBreather {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (t : ℝ) :
    topologicalCharge (sgBreather ω) t = 0 := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  have h1ω : 0 < 1 - ω ^ 2 := one_sub_sq_pos hω
  have hdiff : ∀ x, DifferentiableAt ℝ (fun y ↦ sgBreather ω y t) x :=
    fun x ↦ (hasDerivAt_sgBreather_x hω hω0 x t).differentiableAt
  have hint : Integrable (fun x ↦ deriv (fun y ↦ sgBreather ω y t) x) := by
    have hderiv_eq : (fun x ↦ deriv (fun y ↦ sgBreather ω y t) x) =
        fun x ↦ (-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)) /
          (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) :=
      funext fun x ↦ (hasDerivAt_sgBreather_x hω hω0 x t).deriv
    have hcont : Continuous (fun x ↦ deriv (fun y ↦ sgBreather ω y t) x) := by
      rw [hderiv_eq]
      exact Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ (breatherDenom_pos hω hω0 x t).ne')
    have hdom : Integrable (fun x : ℝ ↦ (4 * |ω| * (1 - ω ^ 2) / ω ^ 2) * (Real.cosh (p * x))⁻¹) :=
      (integrable_inv_cosh_mul hp.ne').const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, (hasDerivAt_sgBreather_x hω hω0 x t).deriv]
    have hden_pos := breatherDenom_pos hω hω0 x t
    have hcosh_pos : 0 < Real.cosh (p * x) := Real.cosh_pos (p * x)
    have hden_lo : ω ^ 2 * Real.cosh (p * x) ^ 2 ≤
        ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 := by
      have : 0 ≤ (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 :=
        mul_nonneg h1ω.le (sq_nonneg _)
      linarith
    have hnum_hi : |-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)| ≤
        4 * |ω| * (1 - ω ^ 2) * Real.cosh (p * x) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        show |-4| = (4 : ℝ) by norm_num, abs_of_pos h1ω]
      have hsin1 : |Real.sin (ω * t)| ≤ 1 := Real.abs_sin_le_one _
      have hsinh1 : |Real.sinh (p * x)| ≤ Real.cosh (p * x) := abs_sinh_le_cosh _
      calc 4 * |ω| * (1 - ω ^ 2) * |Real.sin (ω * t)| * |Real.sinh (p * x)|
          ≤ 4 * |ω| * (1 - ω ^ 2) * 1 * Real.cosh (p * x) := by
            gcongr
        _ = 4 * |ω| * (1 - ω ^ 2) * Real.cosh (p * x) := by ring
    have hlo_pos : 0 < ω ^ 2 * Real.cosh (p * x) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden_pos]
    calc |-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)| /
          (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)
        ≤ (4 * |ω| * (1 - ω ^ 2) * Real.cosh (p * x)) / (ω ^ 2 * Real.cosh (p * x) ^ 2) :=
          div_le_div₀ (by positivity) hnum_hi hlo_pos hden_lo
      _ = (4 * |ω| * (1 - ω ^ 2) / ω ^ 2) * (Real.cosh (p * x))⁻¹ := by
          have hcosh_ne : Real.cosh (p * x) ≠ 0 := hcosh_pos.ne'
          field_simp
  rw [topologicalCharge_eq_of_tendsto hdiff hint
    (tendsto_sgBreather_atBot hω t) (tendsto_sgBreather_atTop hω t)]
  ring

end StaticBreather

/-! ### Static Breather Energy and Momentum -/

section StaticBreatherEnergyMomentum

/-- Exact energy density of the static breather at `t = 0`:
`ℰ(x, 0) = 8 (1 - ω²) sech²(√(1 - ω²) x)`. -/
theorem energyDensity_sgBreather_zero {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x : ℝ) :
    energyDensity sgPotential (sgBreather ω) x 0 =
      8 * (1 - ω ^ 2) * (Real.cosh (Real.sqrt (1 - ω ^ 2) * x))⁻¹ ^ 2 := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  rw [energyDensity_apply, (hasDerivAt_sgBreather_t hω hω0 x 0).deriv,
    (hasDerivAt_sgBreather_x hω hω0 x 0).deriv, sgBreather_zero_t, sgPotential_apply]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, mul_zero, zero_mul,
    add_zero, zero_div, sub_self]
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hcosh_ne : Real.cosh (p * x) ≠ 0 := (Real.cosh_pos (p * x)).ne'
  dsimp only [p]
  field_simp
  rw [hp2]
  ring

/-- Integrability of the static breather energy density at every time `t`. -/
theorem integrable_energyDensity_sgBreather {ω : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (t : ℝ) :
    Integrable (fun x ↦ energyDensity sgPotential (sgBreather ω) x t) := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  set C : ℝ := 8 * p ^ 2 + 8 * p ^ 4 / ω ^ 2 + 8 * p ^ 2 / ω ^ 2
  have hdom : Integrable (fun x : ℝ ↦ C * (Real.cosh (p * x))⁻¹ ^ 2) :=
    (integrable_inv_cosh_sq_mul hp.ne').const_mul C
  have hfn_eq : (fun x ↦ energyDensity sgPotential (sgBreather ω) x t) =
      fun x ↦ (1 / 2 : ℝ) *
          ((4 * ω ^ 2 * p * Real.cos (ω * t) * Real.cosh (p * x)) /
            (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2 +
        (1 / 2 : ℝ) *
          ((-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)) /
            (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2 +
        8 * ((p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) ^ 2 /
          (((p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) ^ 2 + 1) ^ 2 := by
    ext x
    rw [energyDensity_apply, (hasDerivAt_sgBreather_t hω hω0 x t).deriv,
      (hasDerivAt_sgBreather_x hω hω0 x t).deriv, sgBreather, sgPotential_four_mul_arctan]
  have hcont : Continuous (fun x ↦ energyDensity sgPotential (sgBreather ω) x t) := by
    rw [hfn_eq]
    have hd1 : Continuous (fun x : ℝ ↦
        (4 * ω ^ 2 * p * Real.cos (ω * t) * Real.cosh (p * x)) /
          (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ (breatherDenom_pos hω hω0 x t).ne')
    have hd2 : Continuous (fun x : ℝ ↦
        (-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)) /
          (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ (breatherDenom_pos hω hω0 x t).ne')
    have hd3 : Continuous (fun x : ℝ ↦
        (p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) :=
      continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop)
        (fun x ↦ (Real.cosh_pos _).ne'))
    exact ((continuous_const.mul (hd1.pow 2)).add (continuous_const.mul (hd2.pow 2))).add
      (Continuous.div (continuous_const.mul (hd3.pow 2)) ((hd3.pow 2).add continuous_const |>.pow 2)
        (fun x ↦ by positivity))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ energyDensity sgPotential (sgBreather ω) x t := by
    rw [energyDensity_apply]
    have hV := sgPotential_nonneg (sgBreather ω x t)
    positivity
  rw [Real.norm_of_nonneg hnonneg, congrFun hfn_eq x]
  have hden_pos := breatherDenom_pos hω hω0 x t
  have hcosh_pos : 0 < Real.cosh (p * x) := Real.cosh_pos (p * x)
  have hden_lo : ω ^ 2 * Real.cosh (p * x) ^ 2 ≤
      ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 := by
    have : 0 ≤ (1 - ω ^ 2) * Real.sin (ω * t) ^ 2 :=
      mul_nonneg (one_sub_sq_pos hω).le (sq_nonneg _)
    linarith
  have hlo_pos : 0 < ω ^ 2 * Real.cosh (p * x) ^ 2 := by positivity
  have hut_bound : (1 / 2 : ℝ) *
      ((4 * ω ^ 2 * p * Real.cos (ω * t) * Real.cosh (p * x)) /
        (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2 ≤
      8 * p ^ 2 * (Real.cosh (p * x))⁻¹ ^ 2 := by
    have hnum_sq : (4 * ω ^ 2 * p * Real.cos (ω * t) * Real.cosh (p * x)) ^ 2 ≤
        (4 * ω ^ 2 * p * Real.cosh (p * x)) ^ 2 := by
      have hcos_sq : Real.cos (ω * t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      calc (4 * ω ^ 2 * p * Real.cos (ω * t) * Real.cosh (p * x)) ^ 2
          = (4 * ω ^ 2 * p * Real.cosh (p * x)) ^ 2 * Real.cos (ω * t) ^ 2 := by ring
        _ ≤ (4 * ω ^ 2 * p * Real.cosh (p * x)) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hcos_sq (sq_nonneg _)
        _ = (4 * ω ^ 2 * p * Real.cosh (p * x)) ^ 2 := mul_one _
    have hdiv_le : ((4 * ω ^ 2 * p * Real.cos (ω * t) * Real.cosh (p * x)) /
        (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2 ≤
        ((4 * ω ^ 2 * p * Real.cosh (p * x)) / (ω ^ 2 * Real.cosh (p * x) ^ 2)) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div₀ (sq_nonneg _) hnum_sq (sq_pos_of_pos hlo_pos)
        (pow_le_pow_left₀ hlo_pos.le hden_lo 2)
    have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
    have hc_ne : Real.cosh (p * x) ≠ 0 := hcosh_pos.ne'
    calc (1 / 2 : ℝ) *
          ((4 * ω ^ 2 * p * Real.cos (ω * t) * Real.cosh (p * x)) /
            (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2
        ≤ (1 / 2 : ℝ) *
            ((4 * ω ^ 2 * p * Real.cosh (p * x)) / (ω ^ 2 * Real.cosh (p * x) ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      _ = 8 * p ^ 2 * (Real.cosh (p * x))⁻¹ ^ 2 := by field_simp; ring
  have hux_bound : (1 / 2 : ℝ) *
      ((-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)) /
        (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2 ≤
      (8 * p ^ 4 / ω ^ 2) * (Real.cosh (p * x))⁻¹ ^ 2 := by
    have hsinh_sq : Real.sinh (p * x) ^ 2 ≤ Real.cosh (p * x) ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq (p * x)]
    have hsin_sq : Real.sin (ω * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hnum_sq : (-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)) ^ 2 ≤
        (4 * ω * p ^ 2 * Real.cosh (p * x)) ^ 2 := by
      rw [← hp2]
      calc (-4 * ω * p ^ 2 * Real.sin (ω * t) * Real.sinh (p * x)) ^ 2
          = 16 * ω ^ 2 * p ^ 4 * Real.sin (ω * t) ^ 2 * Real.sinh (p * x) ^ 2 := by ring
        _ ≤ 16 * ω ^ 2 * p ^ 4 * 1 * Real.cosh (p * x) ^ 2 := by gcongr
        _ = (4 * ω * p ^ 2 * Real.cosh (p * x)) ^ 2 := by ring
    have hdiv_le : ((-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)) /
        (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2 ≤
        ((4 * ω * p ^ 2 * Real.cosh (p * x)) / (ω ^ 2 * Real.cosh (p * x) ^ 2)) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div₀ (sq_nonneg _) hnum_sq (sq_pos_of_pos hlo_pos)
        (pow_le_pow_left₀ hlo_pos.le hden_lo 2)
    have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
    have hc_ne : Real.cosh (p * x) ≠ 0 := hcosh_pos.ne'
    calc (1 / 2 : ℝ) *
          ((-4 * ω * (1 - ω ^ 2) * Real.sin (ω * t) * Real.sinh (p * x)) /
            (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2)) ^ 2
        ≤ (1 / 2 : ℝ) *
            ((4 * ω * p ^ 2 * Real.cosh (p * x)) / (ω ^ 2 * Real.cosh (p * x) ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      _ = (8 * p ^ 4 / ω ^ 2) * (Real.cosh (p * x))⁻¹ ^ 2 := by field_simp; ring
  have hpot_bound :
      8 * ((p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) ^ 2 /
        (((p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))) ^ 2 + 1) ^ 2 ≤
      (8 * p ^ 2 / ω ^ 2) * (Real.cosh (p * x))⁻¹ ^ 2 := by
    set z := (p / ω) * (Real.sin (ω * t) / Real.cosh (p * x))
    have hden1 : 1 ≤ (z ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg z]
    have hsin_sq : Real.sin (ω * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    calc 8 * z ^ 2 / (z ^ 2 + 1) ^ 2
        ≤ 8 * z ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
      _ = 8 * (p ^ 2 / ω ^ 2) * (Real.cosh (p * x))⁻¹ ^ 2 * Real.sin (ω * t) ^ 2 := by
          dsimp [z]; ring
      _ ≤ 8 * (p ^ 2 / ω ^ 2) * (Real.cosh (p * x))⁻¹ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hsin_sq (by positivity)
      _ = (8 * p ^ 2 / ω ^ 2) * (Real.cosh (p * x))⁻¹ ^ 2 := by ring
  dsimp [C]
  linarith

/-- Total energy of the static Sine–Gordon breather at `t = 0`:
`E(0) = 16 √(1 - ω²)`. -/
theorem totalEnergy_sgBreather_zero {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) :
    totalEnergy sgPotential (sgBreather ω) 0 = 16 * Real.sqrt (1 - ω ^ 2) := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  rw [totalEnergy_def,
    show (fun x ↦ energyDensity sgPotential (sgBreather ω) x 0) =
      fun x ↦ 8 * (1 - ω ^ 2) * (Real.cosh (p * x))⁻¹ ^ 2 from
    funext fun x ↦ energyDensity_sgBreather_zero hω hω0 x,
    MeasureTheory.integral_const_mul]
  have hint_eq : (∫ x : ℝ, (Real.cosh (p * x))⁻¹ ^ 2) = p⁻¹ * 2 := by
    have haff : (fun x : ℝ ↦ (Real.cosh (p * x))⁻¹ ^ 2) =
        fun x : ℝ ↦ (Real.cosh (p * x + 0))⁻¹ ^ 2 := by ext x; simp
    rw [haff, integral_comp_affine (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 2) p 0,
      abs_of_pos hp, integral_inv_cosh_sq]
  rw [hint_eq, ← hp2]
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp
  ring

private theorem energyFlux_sgBreather_eq {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    deriv (fun s ↦ sgBreather ω x s) t * deriv (fun y ↦ sgBreather ω y t) x =
      (-16 * ω ^ 3 * (1 - ω ^ 2) * Real.sqrt (1 - ω ^ 2) *
          Real.sin (ω * t) * Real.cos (ω * t) *
          Real.cosh (Real.sqrt (1 - ω ^ 2) * x) * Real.sinh (Real.sqrt (1 - ω ^ 2) * x)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) ^ 2 := by
  set p := Real.sqrt (1 - ω ^ 2)
  rw [(hasDerivAt_sgBreather_t hω hω0 x t).deriv, (hasDerivAt_sgBreather_x hω hω0 x t).deriv]
  dsimp only [p]
  rw [div_mul_div_comm, ← sq]
  congr 1
  ring

private theorem deriv_energyFlux_sgBreather_eq {ω : ℝ}
    (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (x t : ℝ) :
    deriv (fun y ↦ deriv (fun s ↦ sgBreather ω y s) t * deriv (fun z ↦ sgBreather ω z t) y) x =
      (-16 * ω ^ 3 * (1 - ω ^ 2) ^ 2 * Real.sin (ω * t) * Real.cos (ω * t) *
          ((Real.sinh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
              Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2) *
            (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
              (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) -
            4 * ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 *
              Real.sinh (Real.sqrt (1 - ω ^ 2) * x) ^ 2)) /
        (ω ^ 2 * Real.cosh (Real.sqrt (1 - ω ^ 2) * x) ^ 2 +
          (1 - ω ^ 2) * Real.sin (ω * t) ^ 2) ^ 3 := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  set D : ℝ → ℝ := fun y ↦
    ω ^ 2 * Real.cosh (p * y) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * t) ^ 2
  have hD_ne : D x ≠ 0 := (breatherDenom_pos hω hω0 x t).ne'
  have hfn : (fun y ↦ deriv (fun s ↦ sgBreather ω y s) t * deriv (fun z ↦ sgBreather ω z t) y) =
      fun y ↦ (-16 * ω ^ 3 * (1 - ω ^ 2) * p * Real.sin (ω * t) * Real.cos (ω * t)) *
        ((Real.cosh (p * y) * Real.sinh (p * y)) / D y ^ 2) := by
    ext y
    rw [energyFlux_sgBreather_eq hω hω0 y t]
    ring
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ ↦ p * y) p x := by
    simpa using (hasDerivAt_id' x).const_mul p
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (p * y)) (Real.sinh (p * x) * p) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (p * x)).comp x hlin
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (p * y)) (Real.cosh (p * x) * p) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (p * x)).comp x hlin
  have hnum : HasDerivAt (fun y : ℝ ↦ Real.cosh (p * y) * Real.sinh (p * y))
      (p * (Real.sinh (p * x) ^ 2 + Real.cosh (p * x) ^ 2)) x := by
    convert hcosh.mul hsinh using 1; ring
  have hD : HasDerivAt D (2 * ω ^ 2 * p * Real.cosh (p * x) * Real.sinh (p * x)) x :=
    hasDerivAt_breatherDenom_x ω x t
  have hD2 : HasDerivAt (fun y ↦ D y ^ 2)
      (4 * ω ^ 2 * p * D x * Real.cosh (p * x) * Real.sinh (p * x)) x := by
    convert hD.pow 2 using 1; ring
  have hquot := (hnum.div hD2 (pow_ne_zero 2 hD_ne)).const_mul
    (-16 * ω ^ 3 * (1 - ω ^ 2) * p * Real.sin (ω * t) * Real.cos (ω * t))
  convert hquot.deriv using 1
  dsimp only [D] at *
  field_simp
  rw [hp2]
  ring

/-- **Conserved total energy of the static Sine–Gordon breather**: `E(t) = 16 √(1 - ω²)`
for all `t ∈ ℝ` (via energy conservation `totalEnergy_eq_of_isKleinGordonSol`). -/
theorem totalEnergy_sgBreather {ω : ℝ} (hω : ω ∈ Set.Ioo (-1) 1) (hω0 : ω ≠ 0) (t : ℝ) :
    totalEnergy sgPotential (sgBreather ω) t = 16 * Real.sqrt (1 - ω ^ 2) := by
  set p := Real.sqrt (1 - ω ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr (one_sub_sq_pos hω)
  have hp2 : p ^ 2 = 1 - ω ^ 2 := Real.sq_sqrt (one_sub_sq_pos hω).le
  have hcons := totalEnergy_eq_of_isKleinGordonSol
    (contDiff_sgBreather ω) contDiff_sgPotential
    ((isSineGordonSol_def _).mp (isSineGordonSol_sgBreather hω hω0))
    (integrable_energyDensity_sgBreather hω hω0)
    (fun _ ↦ ⟨1, zero_lt_one,
      fun x ↦ (16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) / |ω| ^ 6) *
        (Real.cosh (p * x))⁻¹ ^ 2,
      (integrable_inv_cosh_sq_mul hp.ne').const_mul _,
      fun x s _ ↦ ?_⟩)
    (fun s ↦ ?_) t 0
  · exact hcons.trans (totalEnergy_sgBreather_zero hω hω0)
  · rw [deriv_energyFlux_sgBreather_eq hω hω0 x s]
    have hden_pos := breatherDenom_pos hω hω0 x s
    have hcosh_pos : 0 < Real.cosh (p * x) := Real.cosh_pos (p * x)
    have hlo_pos : 0 < ω ^ 2 * Real.cosh (p * x) ^ 2 := by positivity
    have hden_lo : ω ^ 2 * Real.cosh (p * x) ^ 2 ≤
        ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 := by
      have : 0 ≤ (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 :=
        mul_nonneg (one_sub_sq_pos hω).le (sq_nonneg _)
      linarith
    have hden_hi : ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 ≤
        Real.cosh (p * x) ^ 2 := by
      have h1 : 1 ≤ Real.cosh (p * x) ^ 2 := by nlinarith [Real.one_le_cosh (p * x)]
      have hsin1 : Real.sin (ω * s) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [one_sub_sq_pos hω]
    have hsinh_sq : Real.sinh (p * x) ^ 2 ≤ Real.cosh (p * x) ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq (p * x)]
    have hmid_abs :
        |(Real.sinh (p * x) ^ 2 + Real.cosh (p * x) ^ 2) *
            (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) -
          4 * ω ^ 2 * Real.cosh (p * x) ^ 2 * Real.sinh (p * x) ^ 2| ≤
        (2 + 4 * ω ^ 2) * Real.cosh (p * x) ^ 4 := by
      refine (abs_sub _ _).trans ?_
      have hterm1 :
          |(Real.sinh (p * x) ^ 2 + Real.cosh (p * x) ^ 2) *
              (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2)| ≤
            2 * Real.cosh (p * x) ^ 4 := by
        rw [abs_of_nonneg (by positivity)]
        calc (Real.sinh (p * x) ^ 2 + Real.cosh (p * x) ^ 2) *
              (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2)
            ≤ (2 * Real.cosh (p * x) ^ 2) * Real.cosh (p * x) ^ 2 := by gcongr; linarith
          _ = 2 * Real.cosh (p * x) ^ 4 := by ring
      have hterm2 : |4 * ω ^ 2 * Real.cosh (p * x) ^ 2 * Real.sinh (p * x) ^ 2| ≤
          4 * ω ^ 2 * Real.cosh (p * x) ^ 4 := by
        rw [abs_of_nonneg (by positivity)]
        calc 4 * ω ^ 2 * Real.cosh (p * x) ^ 2 * Real.sinh (p * x) ^ 2
            ≤ 4 * ω ^ 2 * Real.cosh (p * x) ^ 2 * Real.cosh (p * x) ^ 2 := by gcongr
          _ = 4 * ω ^ 2 * Real.cosh (p * x) ^ 4 := by ring
      linarith
    have hnum_hi :
        |-16 * ω ^ 3 * (1 - ω ^ 2) ^ 2 * Real.sin (ω * s) * Real.cos (ω * s) *
            ((Real.sinh (p * x) ^ 2 + Real.cosh (p * x) ^ 2) *
                (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) -
              4 * ω ^ 2 * Real.cosh (p * x) ^ 2 * Real.sinh (p * x) ^ 2)| ≤
        16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) * Real.cosh (p * x) ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        show |-16| = (16 : ℝ) by norm_num, abs_pow,
        abs_of_pos (sq_pos_of_pos (one_sub_sq_pos hω))]
      have hsin1 : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
      have hcos1 : |Real.cos (ω * s)| ≤ 1 := Real.abs_cos_le_one _
      calc 16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * |Real.sin (ω * s)| * |Real.cos (ω * s)| *
            |(Real.sinh (p * x) ^ 2 + Real.cosh (p * x) ^ 2) *
                (ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2) -
              4 * ω ^ 2 * Real.cosh (p * x) ^ 2 * Real.sinh (p * x) ^ 2|
          ≤ 16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * 1 * 1 *
              ((2 + 4 * ω ^ 2) * Real.cosh (p * x) ^ 4) := by gcongr
        _ = 16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) * Real.cosh (p * x) ^ 4 := by ring
    rw [abs_div, abs_of_pos (pow_pos hden_pos 3)]
    calc _ ≤ (16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) * Real.cosh (p * x) ^ 4) /
            (ω ^ 2 * Real.cosh (p * x) ^ 2) ^ 3 :=
          div_le_div₀ (by positivity) hnum_hi (pow_pos hlo_pos 3)
            (pow_le_pow_left₀ hlo_pos.le hden_lo 3)
      _ = (16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) / |ω| ^ 6) *
            (Real.cosh (p * x))⁻¹ ^ 2 := by
          have habs_ω : |ω| ≠ 0 := abs_ne_zero.mpr hω0
          have hc_ne : Real.cosh (p * x) ≠ 0 := hcosh_pos.ne'
          have hω6 : (ω ^ 2) ^ 3 = |ω| ^ 6 := by
            rw [← sq_abs ω, ← pow_mul]
          calc (16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) * Real.cosh (p * x) ^ 4) /
                (ω ^ 2 * Real.cosh (p * x) ^ 2) ^ 3
              = (16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) * Real.cosh (p * x) ^ 4) /
                  (|ω| ^ 6 * Real.cosh (p * x) ^ 6) := by
                rw [mul_pow, hω6]; ring
            _ = (16 * |ω| ^ 3 * (1 - ω ^ 2) ^ 2 * (2 + 4 * ω ^ 2) / |ω| ^ 6) *
                  (Real.cosh (p * x))⁻¹ ^ 2 := by field_simp
  · have hflux_bound : ∀ x : ℝ,
        ‖deriv (fun r ↦ sgBreather ω x r) s * deriv (fun y ↦ sgBreather ω y s) x‖ ≤
          (16 * |ω| ^ 3 * (1 - ω ^ 2) * p / ω ^ 4) * (Real.cosh (p * x))⁻¹ ^ 2 := fun x ↦ by
      rw [Real.norm_eq_abs, energyFlux_sgBreather_eq hω hω0 x s, abs_div]
      have hden_pos := breatherDenom_pos hω hω0 x s
      have hcosh_pos : 0 < Real.cosh (p * x) := Real.cosh_pos (p * x)
      have hlo_pos : 0 < ω ^ 2 * Real.cosh (p * x) ^ 2 := by positivity
      have hden_lo : ω ^ 2 * Real.cosh (p * x) ^ 2 ≤
          ω ^ 2 * Real.cosh (p * x) ^ 2 + (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 := by
        have : 0 ≤ (1 - ω ^ 2) * Real.sin (ω * s) ^ 2 :=
          mul_nonneg (one_sub_sq_pos hω).le (sq_nonneg _)
        linarith
      have h1ω := one_sub_sq_pos hω
      have hnum_hi :
          |-16 * ω ^ 3 * (1 - ω ^ 2) * p * Real.sin (ω * s) * Real.cos (ω * s) *
              Real.cosh (p * x) * Real.sinh (p * x)| ≤
          16 * |ω| ^ 3 * (1 - ω ^ 2) * p * Real.cosh (p * x) ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          show |-16| = (16 : ℝ) by norm_num, abs_pow,
          abs_of_pos h1ω, abs_of_pos hp, abs_of_pos hcosh_pos]
        have hsin1 : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
        have hcos1 : |Real.cos (ω * s)| ≤ 1 := Real.abs_cos_le_one _
        have hsinh1 : |Real.sinh (p * x)| ≤ Real.cosh (p * x) := abs_sinh_le_cosh _
        have hpref_nonneg : 0 ≤ 16 * |ω| ^ 3 * (1 - ω ^ 2) * p := by positivity
        calc 16 * |ω| ^ 3 * (1 - ω ^ 2) * p * |Real.sin (ω * s)| * |Real.cos (ω * s)| *
              Real.cosh (p * x) * |Real.sinh (p * x)|
            ≤ 16 * |ω| ^ 3 * (1 - ω ^ 2) * p * 1 * 1 * Real.cosh (p * x) * Real.cosh (p * x) := by
              gcongr
          _ = 16 * |ω| ^ 3 * (1 - ω ^ 2) * p * Real.cosh (p * x) ^ 2 := by ring
      rw [abs_of_pos (sq_pos_of_pos hden_pos)]
      calc _ ≤ (16 * |ω| ^ 3 * (1 - ω ^ 2) * p * Real.cosh (p * x) ^ 2) /
              (ω ^ 2 * Real.cosh (p * x) ^ 2) ^ 2 :=
            div_le_div₀ (by positivity) hnum_hi (sq_pos_of_pos hlo_pos)
              (pow_le_pow_left₀ hlo_pos.le hden_lo 2)
        _ = (16 * |ω| ^ 3 * (1 - ω ^ 2) * p / ω ^ 4) * (Real.cosh (p * x))⁻¹ ^ 2 := by
            have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
            have hc_ne : Real.cosh (p * x) ≠ 0 := hcosh_pos.ne'
            field_simp
    have hbot : Tendsto (fun x : ℝ ↦
        (16 * |ω| ^ 3 * (1 - ω ^ 2) * p / ω ^ 4) * (Real.cosh (p * x))⁻¹ ^ 2)
        atBot (nhds 0) := by
      have hcosh := Real.tendsto_cosh_atBot.comp (Filter.tendsto_id.const_mul_atBot hp)
      simpa using ((tendsto_inv_atTop_zero.comp hcosh).pow 2).const_mul _
    have htop : Tendsto (fun x : ℝ ↦
        (16 * |ω| ^ 3 * (1 - ω ^ 2) * p / ω ^ 4) * (Real.cosh (p * x))⁻¹ ^ 2)
        atTop (nhds 0) := by
      have hcosh := Real.tendsto_cosh_atTop.comp (Filter.tendsto_id.const_mul_atTop hp)
      simpa using ((tendsto_inv_atTop_zero.comp hcosh).pow 2).const_mul _
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        hflux_bound hbot),
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        hflux_bound htop)⟩

private theorem deriv_neg_of_even {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · have hcomp : HasDerivAt (fun y ↦ f (-y)) (-deriv f x) (-x) := by
      have h1 : DifferentiableAt ℝ f (-(-x)) := by simpa using hf
      have h2 := h1.hasDerivAt.comp (-x) (hasDerivAt_neg (-x))
      simpa [Function.comp_def] using h2
    have hfn : (fun y ↦ f (-y)) = f := funext heven
    rw [hfn] at hcomp
    exact hcomp.deriv
  · have hnot : ¬ DifferentiableAt ℝ f (-x) := by
      intro hneg
      have hcomp : DifferentiableAt ℝ (fun y ↦ f (-y)) x :=
        hneg.comp x (hasDerivAt_neg x).differentiableAt
      have hfn : (fun y ↦ f (-y)) = f := funext heven
      rw [hfn] at hcomp
      exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, neg_zero]

/-- **Total momentum of the static breather**: `P(t) = 0` at every time `t`, since spatial
evenness `u(-x, t) = u(x, t)` makes `u_t` even and `u_x` odd in `x`. -/
theorem totalMomentum_sgBreather (ω t : ℝ) :
    totalMomentum (sgBreather ω) t = 0 := by
  have hodd : ∀ x : ℝ, momentumDensity (sgBreather ω) (-x) t =
      -momentumDensity (sgBreather ω) x t := fun x ↦ by
    have hut : deriv (fun s ↦ sgBreather ω (-x) s) t = deriv (fun s ↦ sgBreather ω x s) t := by
      simp only [sgBreather_space_even]
    have hux : deriv (fun y ↦ sgBreather ω y t) (-x) = -deriv (fun y ↦ sgBreather ω y t) x :=
      deriv_neg_of_even (fun y ↦ sgBreather_space_even ω y t) x
    rw [momentumDensity_apply, momentumDensity_apply, hut, hux]
    ring
  rw [totalMomentum_def]
  have hint_neg : (∫ x : ℝ, momentumDensity (sgBreather ω) (-x) t) =
      ∫ x : ℝ, momentumDensity (sgBreather ω) x t :=
    MeasureTheory.integral_neg_eq_self (fun x ↦ momentumDensity (sgBreather ω) x t) volume
  simp_rw [hodd, MeasureTheory.integral_neg] at hint_neg
  linarith

end StaticBreatherEnergyMomentum

end Papers.arxiv_2103_12916

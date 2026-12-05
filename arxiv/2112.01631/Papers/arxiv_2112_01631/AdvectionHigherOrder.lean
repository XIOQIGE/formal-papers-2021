module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.AdvectionForward
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Higher-Order One-Sided Semidiscretization of the First-Order Advection Equation

Formalization of `main.tex` §4.2 (`arXiv:2112.01631v1`,
second-order forward semidiscretization of `q_t = c q_x` on `(0, L)`, `c > 0`) in
`Papers.arxiv_2112_01631` under standard Lean axioms.

## Main declarations

* `integral_exp_uhp_timeTransform_eq_zero`: general UHP forward-boundary elimination.
* `advec2Dispersion`, `advec2Dispersion_re_nonneg`, `advec2SymmZ`, `advec2Symm`,
  `advec2Dispersion_advec2Symm`, `advec2Symm_im_nonpos_iff`, `advec2_symm_solve_g1`:
  second-order dispersion relation, UHP boundedness, and nontrivial symmetry `ν₁(k)`.
* `advec2_centered_stencils_elim`, `IsAdvec1Forward2Sol`, `localRelation_advec1Forward2`,
  `globalRelation_advec1Forward2`, `sdInvFourier_eq_soln1_advec1Forward2`,
  `sdInvFourier_eq_soln2_advec1Forward2`, `advec1Forward2SDUTM`, `soln_advec_forward2_eq_sol`,
  `eq_of_isAdvec1Forward2Sol`, `isAdvec1Forward2Sol_quadWave`: IBVP, local/global relations,
  ghost-node closure, SD-UTM solution representation, uniqueness, and non-degenerate inhabitant.
* `tendsto_advec2Dispersion_nhdsNE`, `advec1Forward2_modifiedPDE_isBigO`,
  `advec2_centered_first_stencil_isBigO`, `advec2_centered_second_stencil_isBigO`:
  continuum limit, `O(h^3)` dispersive modified PDE error, and `O(h^2)` boundary stencil accuracy.
* `integral_exp_neg_mul_exp_neg_advec2Dispersion`, `advec2SeriesIC`, `advec2BoundaryB`,
  `advec2SeriesSol`, `advec1Forward2SDUTM_eq_series`, `erratum_IC_soln_advec_forward2`,
  `erratum_BC_soln_advec_forward2`: repaired series/convolution representation and compiled-source
  errata counterexamples.

## Source correspondence

* `main.tex` (§4.2, lines 455–579):
  - General forward UHP elimination (line 456): `integral_exp_uhp_timeTransform_eq_zero`.
  - `\eqref{advec1_forward2}` (lines 459–462): `IsAdvec1Forward2Sol`.
  - `\eqref{LR_advec1_forward2}` (lines 464–467): `localRelation_advec1Forward2`.
  - `\eqref{W_advec1_forward2}` (lines 469–472): `advec2Dispersion`.
  - `\eqref{GR_advec1_forward2}` (lines 474–483): `advec2BoundaryF`, `advec2BoundaryG`,
    `globalRelation_advec1Forward2`.
  - `\eqref{soln1_advec_forward2}`–`\eqref{soln2_advec_forward2}` (lines 485–493):
    `sdInvFourier_eq_soln1_advec1Forward2`, `sdInvFourier_eq_soln2_advec1Forward2`.
  - Symmetry `ν₁(k)` and `g₁` elimination (lines 519–524): `advec2Symm`,
    `advec2Dispersion_advec2Symm`, `advec2Symm_im_nonpos_iff`, `advec2_symm_solve_g1`.
  - `\eqref{advec1_neumann_bc_g1}`–`\eqref{advec1_neumann_bc_g2}` and `\eqref{soln_advec_forward2}`
    (lines 538–553): `advec2_centered_stencils_elim`, `advec1Forward2SDUTM`,
    `soln_advec_forward2_eq_sol`, `advec1Forward2_modifiedPDE_isBigO`.
  - `\eqref{IC_soln_advec_forward2}` and `\eqref{BC_soln_advec_forward2}` (lines 560–578):
    repaired series `advec2SeriesIC`, `advec2BoundaryB`, `advec2SeriesSol`, and errata
    counterexamples `erratum_IC_soln_advec_forward2`, `erratum_BC_soln_advec_forward2`.
## Formalization notes
* `main.tex` line 562 (`\eqref{IC_soln_advec_forward2}`): the printed exponent of `c T / (2 h)` is
  `m - 2 k`, whereas the exact Cauchy/Fourier expansion gives `m - k`; disproved by
  `erratum_IC_soln_advec_forward2`.
* `main.tex` line 573 (`\eqref{BC_soln_advec_forward2}`): the printed prefactor has a stray
  unquantified factor `a` and exponent `N - j - n - 2 k`, whereas the exact integral has prefactor
  `c / (2 h)`, exponent `(N - j - n) - k`, and vanishes for `N < n + j`; disproved by
  `erratum_BC_soln_advec_forward2`.
-/
public section
namespace Papers.arxiv_2112_01631
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped Interval Nat Real

/-! ### 1. General Upper-Half-Plane Forward-Boundary Elimination -/
private lemma norm_exp_neg_mul_timeTransform_le_integral_norm {q : ℝ → ℂ} {W : ℂ} {T : ℝ} (hT : 0
    ≤ T) (hW : 0 ≤ W.re) (hq : IntervalIntegrable q volume 0 T) : ‖exp (-W * (T : ℂ)) *
    timeTransform q W 0 T‖ ≤ ∫ t in (0 : ℝ)..T, ‖q t‖ := by
  have hrew : exp (-W * (T : ℂ)) * timeTransform q W 0 T =
      ∫ t in (0 : ℝ)..T, exp (-W * ((T - t : ℝ) : ℂ)) * q t := by
    rw [timeTransform_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← mul_assoc, ← exp_add]; congr 2; push_cast; ring
  rw [hrew]; refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
  have hc : Continuous fun t : ℝ ↦ exp (-W * ((T - t : ℝ) : ℂ)) := by fun_prop
  refine intervalIntegral.integral_mono_on hT ((hq.continuousOn_mul hc.continuousOn).norm) hq.norm
    fun t ht ↦ ?_
  rw [norm_mul, norm_exp, re_mul_ofReal, neg_re]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW) (sub_nonneg.mpr ht.2))) (norm_nonneg _)
/-- General upper-half-plane elimination of any forward-stencil left-boundary transform term
`C * exp (I * γ * k * h) * timeTransform q_j (W k) 0 T` with `1 ≤ γ` and `0 ≤ n`. -/
theorem integral_exp_uhp_timeTransform_eq_zero {h T : ℝ} (hh : 0 < h) (hT : 0 ≤ T) {W : ℂ → ℂ}
    (hW_hol : Differentiable ℂ W) (hW_per : Function.Periodic W (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hW_re : ∀ k : ℂ, 0 ≤ k.im → 0 ≤ (W k).re) {n : ℤ} (hn : 0 ≤ n) {γ : ℕ} (hγ : 1 ≤ γ) (C : ℂ)
    {q_j : ℝ → ℂ} (hq : IntervalIntegrable q_j volume 0 T) : ∫ x : ℝ in (-(Real.pi / h))..(Real.pi
    / h), exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (x : ℂ) * (T : ℂ)) * (C * exp (I * (γ :
    ℂ) * (x : ℂ) * (h : ℂ)) * timeTransform q_j (W (x : ℂ)) 0 T) = 0 := by
  let M : ℝ := ‖C‖ * ∫ t in (0 : ℝ)..T, ‖q_j t‖; let α : ℝ := ((n + (γ : ℤ) : ℤ) : ℝ) * h
  let F (k : ℂ) : ℂ := C * exp (I * k * ((n + (γ : ℤ) : ℤ) : ℂ) * (h : ℂ)) * (exp (-W k * (T : ℂ))
    * timeTransform q_j (W k) 0 T)
  have hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)) := fun k ↦ by
    have hp := periodic_exp_I_mul_int h (n + (γ : ℤ)) k; dsimp only [F] at hp ⊢; rw [hp, hW_per k]
  have hhol : Differentiable ℂ F := by
    have ht : Differentiable ℂ (fun k ↦ timeTransform q_j (W k) 0 T) :=
      differentiable_timeTransform_comp hW_hol
    dsimp only [F]; fun_prop
  have hbd : ∀ᶠ R : ℝ in atTop, ∀ x ∈ Icc (-(Real.pi / h)) (Real.pi / h), ‖F ((x : ℂ) + (R : ℂ) *
    I)‖ ≤ M * Real.exp (-α * R) :=
    (eventually_ge_atTop 0).mono fun R hR x _ ↦ by
      have him : 0 ≤ ((x : ℂ) + (R : ℂ) * I).im := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, add_zero,
          zero_add]
        exact hR
      have hnt := norm_exp_neg_mul_timeTransform_le_integral_norm hT (hW_re _ him) hq
      dsimp only [F]; rw [norm_mul, norm_mul, norm_exp_I_mul_add_mul_I,
        show Real.exp (-R * ((n + (γ : ℤ) : ℤ) : ℝ) * h) = Real.exp (-α * R) by
          congr 1; dsimp [α]; ring]
      exact (mul_le_mul_of_nonneg_left hnt (mul_nonneg (norm_nonneg C)
        (Real.exp_pos _).le)).trans_eq (by dsimp [M]; ring)
  have hα : 0 < α := mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < n + (γ : ℤ))) hh
  have hlim : Tendsto (fun R : ℝ ↦ M * Real.exp (-α * R)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul M
  rw [← intervalIntegral_eq_zero_of_periodic_differentiable_tendsto_atTop hh hper hhol hbd hlim 0]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [F, ofReal_zero, zero_mul, add_zero]
  rw [show exp (I * (x : ℂ) * ((n + (γ : ℤ) : ℤ) : ℂ) * (h : ℂ)) = exp (I * (x : ℂ) * (n : ℂ) *
    (h : ℂ)) * exp (I * (γ : ℂ) * (x : ℂ) * (h : ℂ)) by rw [← exp_add]; congr 1; push_cast; ring]
  ring

/-! ### 2. Second-Order Dispersion Relation, UHP Bound, and Nontrivial Symmetry -/
/-- Second-order forward-advection dispersion relation
`W(k) = c (3 - 4 exp (I * k * h) + exp (2 * I * k * h)) / (2 * h)`. -/
def advec2Dispersion (c h : ℝ) (k : ℂ) : ℂ := (c : ℂ) * (3 - 4 * exp (I * k * (h : ℂ)) + exp (2 *
    I * k * (h : ℂ))) / (2 * (h : ℂ))
/-- Definitional formula for `advec2Dispersion`. -/
theorem advec2Dispersion_def (c h : ℝ) : advec2Dispersion c h = fun k : ℂ ↦ (c : ℂ) * (3 - 4 * exp
    (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ))) / (2 * (h : ℂ)) := by rfl
/-- Evaluation of `advec2Dispersion` at spectral parameter `k`. -/
@[simp, grind =] theorem advec2Dispersion_apply (c h : ℝ) (k : ℂ) : advec2Dispersion c h k = (c :
    ℂ) * (3 - 4 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ))) / (2 * (h : ℂ)) := by rfl
/-- `advec2Dispersion` is `2π / h`-periodic in `k`. -/
theorem periodic_advec2Dispersion (c h : ℝ) :
    Function.Periodic (advec2Dispersion c h) (2 * (Real.pi : ℂ) / (h : ℂ)) := fun k ↦ by
  have hp1 : exp (I * (k + 2 * (Real.pi : ℂ) / (h : ℂ)) * (h : ℂ)) = exp (I * k * (h : ℂ)) := by
    simpa only [Int.cast_one, mul_one] using periodic_exp_I_mul_int h 1 k
  have hp2 : exp (I * (k + 2 * (Real.pi : ℂ) / (h : ℂ)) * ((2 : ℤ) : ℂ) * (h : ℂ)) = exp (I * k *
    ((2 : ℤ) : ℂ) * (h : ℂ)) := periodic_exp_I_mul_int h 2 k
  rw [advec2Dispersion_apply, advec2Dispersion_apply, hp1, show 2 * I * (k + 2 * (Real.pi : ℂ) /
    (h : ℂ)) * (h : ℂ) =
      I * (k + 2 * (Real.pi : ℂ) / (h : ℂ)) * ((2 : ℤ) : ℂ) * (h : ℂ) by push_cast; ring,
    show 2 * I * k * (h : ℂ) = I * k * ((2 : ℤ) : ℂ) * (h : ℂ) by push_cast; ring, hp2]
/-- `advec2Dispersion` is entire in `k`. -/
@[fun_prop] theorem differentiable_advec2Dispersion (c h : ℝ) :
    Differentiable ℂ (advec2Dispersion c h) := by rw [advec2Dispersion_def]; fun_prop
/-- `advec2Dispersion` is continuous in `k`. -/
@[fun_prop] theorem continuous_advec2Dispersion (c h : ℝ) : Continuous (advec2Dispersion c h) :=
    (differentiable_advec2Dispersion c h).continuous
/-- Trigonometric real-part formula for `advec2Dispersion c h (x + y * I)`. -/
theorem advec2Dispersion_re_eq (c h x y : ℝ) : (advec2Dispersion c h ((x : ℂ) + (y : ℂ) * I)).re =
    (c / (2 * h)) * (3 - 4 * Real.exp (-y * h) * Real.cos (x * h) + Real.exp (-2 * y * h) *
    Real.cos (2 * x * h)) := by
  rw [advec2Dispersion_apply, mul_div_right_comm,
    show I * ((x : ℂ) + (y : ℂ) * I) * (h : ℂ) = ((-y * h : ℝ) : ℂ) + ((x * h : ℝ) : ℂ) * I by
      push_cast; linear_combination (y : ℂ) * (h : ℂ) * I_sq,
    show 2 * I * ((x : ℂ) + (y : ℂ) * I) * (h : ℂ) =
      ((-2 * y * h : ℝ) : ℂ) + ((2 * x * h : ℝ) : ℂ) * I by
      push_cast; linear_combination 2 * (y : ℂ) * (h : ℂ) * I_sq,
    show (c : ℂ) / (2 * (h : ℂ)) = ((c / (2 * h) : ℝ) : ℂ) by push_cast; rfl,
    re_ofReal_mul]
  simp only [add_re, sub_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero, exp_re, add_im,
    ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one, add_zero, zero_add]
  ring_nf
/-- Sum-of-squares real-part factorization of `advec2Dispersion c h (x + y * I)`. -/
theorem advec2Dispersion_re_eq_sq (c h x y : ℝ) : (advec2Dispersion c h ((x : ℂ) + (y : ℂ) *
    I)).re = (c / (2 * h)) * (2 * (1 - Real.exp (-y * h) * Real.cos (x * h)) ^ 2 + (1 - Real.exp
    (-y * h) ^ 2)) := by
  rw [advec2Dispersion_re_eq, show 2 * x * h = 2 * (x * h) by ring, Real.cos_two_mul,
    show Real.exp (-2 * y * h) = Real.exp (-y * h) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
  ring
/-- Upper half-plane bound: `0 ≤ (advec2Dispersion c h k).re` when `0 ≤ c`, `0 < h`, `0 ≤ k.im`. -/
theorem advec2Dispersion_re_nonneg {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) {k : ℂ} (hk : 0 ≤ k.im) : 0
    ≤ (advec2Dispersion c h k).re := by
  rw [← re_add_im k, advec2Dispersion_re_eq_sq]
  have hr : Real.exp (-k.im * h) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hk) hh.le)
  have hr2 : Real.exp (-k.im * h) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-k.im * h)]
  exact mul_nonneg (div_nonneg hc (by positivity))
    (by nlinarith [sq_nonneg (1 - Real.exp (-k.im * h) * Real.cos (k.re * h))])
/-- Upper half-plane exponential bound `‖exp (-advec2Dispersion c h k * τ)‖ ≤ 1`. -/
theorem norm_exp_neg_advec2Dispersion_mul_le {c h τ : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hτ : 0 ≤ τ) {k
    : ℂ} (hk : 0 ≤ k.im) : ‖exp (-advec2Dispersion c h k * (τ : ℂ))‖ ≤ 1 := by
  rw [norm_exp, re_mul_ofReal, neg_re]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (advec2Dispersion_re_nonneg hc hh hk)) hτ)
/-- Polynomial symmetry `z ↦ 4 - z` in the spectral variable `z = exp (I * k * h)`. -/
def advec2SymmZ (z : ℂ) : ℂ := 4 - z
/-- Definitional formula for `advec2SymmZ`. -/
theorem advec2SymmZ_def : advec2SymmZ = fun z : ℂ ↦ 4 - z := by rfl
/-- Evaluation of `advec2SymmZ`. -/
@[simp, grind =] theorem advec2SymmZ_apply (z : ℂ) : advec2SymmZ z = 4 - z := by rfl
/-- Polynomial invariance of `3 - 4 z + z^2` under `advec2SymmZ`. -/
theorem advec2SymmZ_poly (z : ℂ) : 3 - 4 * advec2SymmZ z + (advec2SymmZ z) ^ 2 = 3 - 4 * z + z ^ 2
    := by
  rw [advec2SymmZ_apply]; ring
/-- Nontrivial spectral symmetry `ν₁(k) = log (4 - exp (I * k * h)) / (I * h)`. -/
def advec2Symm (h : ℝ) (k : ℂ) : ℂ := Complex.log (4 - exp (I * k * (h : ℂ))) / (I * (h : ℂ))
/-- Definitional formula for `advec2Symm`. -/
theorem advec2Symm_def (h : ℝ) : advec2Symm h = fun k : ℂ ↦ Complex.log (4 - exp (I * k * (h :
    ℂ))) / (I * (h : ℂ)) := by rfl
/-- Evaluation of `advec2Symm`. -/
@[simp, grind =] theorem advec2Symm_apply (h : ℝ) (k : ℂ) : advec2Symm h k = Complex.log (4 - exp
    (I * k * (h : ℂ))) / (I * (h : ℂ)) := by rfl
/-- Exponential evaluation `exp (I * advec2Symm h k * h) = 4 - exp (I * k * h)`. -/
theorem exp_I_mul_advec2Symm {h : ℝ} (hh : h ≠ 0) {k : ℂ} (hne : 4 - exp (I * k * (h : ℂ)) ≠ 0) :
    exp (I * advec2Symm h k * (h : ℂ)) = 4 - exp (I * k * (h : ℂ)) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hex : I * advec2Symm h k * (h : ℂ) = Complex.log (4 - exp (I * k * (h : ℂ))) := by
    rw [advec2Symm_apply]; field_simp [I_ne_zero, hh']
  rw [hex, Complex.exp_log hne]
/-- Invariance of `advec2Dispersion` under the nontrivial symmetry `advec2Symm`. -/
theorem advec2Dispersion_advec2Symm (c : ℝ) {h : ℝ} (hh : h ≠ 0) {k : ℂ} (hne : 4 - exp (I * k *
    (h : ℂ)) ≠ 0) : advec2Dispersion c h (advec2Symm h k) = advec2Dispersion c h k := by
  have hex := exp_I_mul_advec2Symm hh hne
  have hex2 : exp (2 * I * advec2Symm h k * (h : ℂ)) = exp (I * advec2Symm h k * (h : ℂ)) ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have hex2' : exp (2 * I * k * (h : ℂ)) = exp (I * k * (h : ℂ)) ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have hpoly := advec2SymmZ_poly (exp (I * k * (h : ℂ)))
  rw [advec2SymmZ_apply] at hpoly
  rw [advec2Dispersion_apply, advec2Dispersion_apply, hex2, hex2', hex, hpoly]
/-- Validity region of the symmetry-transformed global relation:
`(advec2Symm h k).im ≤ 0 ↔ 1 ≤ ‖4 - exp (I * k * h)‖`. -/
theorem advec2Symm_im_nonpos_iff {h : ℝ} (hh : 0 < h) {k : ℂ} (hne : 4 - exp (I * k * (h : ℂ)) ≠
    0) : (advec2Symm h k).im ≤ 0 ↔ 1 ≤ ‖4 - exp (I * k * (h : ℂ))‖ := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have him : (advec2Symm h k).im = -(Real.log ‖4 - exp (I * k * (h : ℂ))‖) / h := by
    rw [advec2Symm_apply, show Complex.log (4 - exp (I * k * (h : ℂ))) / (I * (h : ℂ)) =
      ((-I : ℂ) * Complex.log (4 - exp (I * k * (h : ℂ)))) / (h : ℂ) by
        field_simp [I_ne_zero, hh']; linear_combination Complex.log (4 - exp (I * k * (h : ℂ))) *
          I_sq, div_ofReal_im]
    simp [log_re]
  rw [him, div_le_iff₀ hh, zero_mul, neg_nonpos]
  exact Real.log_nonneg_iff (norm_pos_iff.mpr hne)

/-! ### 3. Semidiscrete IBVP, Local/Global Relations, and Ghost-Node Closure -/
/-- Algebraic elimination of the ghost transforms `g₁` and `g_{-1}` from the centered first- and
second-derivative boundary stencils. -/
theorem advec2_centered_stencils_elim {h c g₀ g₁ g_m1 dV ddV : ℂ} (hh : h ≠ 0) (hc : c ≠ 0) (h1 :
    (g₁ - g_m1) / (2 * h) = dV / c) (h2 : (g₁ - 2 * g₀ + g_m1) / h ^ 2 = ddV / c ^ 2) : g₁ = g₀ +
    (h / c) * dV + (h ^ 2 / (2 * c ^ 2)) * ddV ∧ g_m1 = g₀ - (h / c) * dV + (h ^ 2 / (2 * c ^ 2))
    * ddV := by
  have h1' : g₁ - g_m1 = (2 * h / c) * dV := by
    have := congrArg (· * (2 * h)) h1; field_simp [hh, hc] at this ⊢; linear_combination this
  have h2' : g₁ - 2 * g₀ + g_m1 = (h ^ 2 / c ^ 2) * ddV := by
    have := congrArg (· * h ^ 2) h2; field_simp [hh, hc] at this ⊢; linear_combination this
  exact ⟨by linear_combination (h1' + h2') / 2, by linear_combination (h2' - h1') / 2⟩
/-- Left-boundary transform combination `f(k, T) = (e^{2ikh} - 4 e^{ikh}) f₀ + e^{ikh} f₁`. -/
def advec2BoundaryF (h : ℝ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) (k : ℂ) : ℂ := exp (2 * I * k * (h :
    ℂ)) * leftTimeTransform 0 q W T - 4 * exp (I * k * (h : ℂ)) * leftTimeTransform 0 q W T + exp
    (I * k * (h : ℂ)) * leftTimeTransform 1 q W T
/-- Definitional formula for `advec2BoundaryF`. -/
theorem advec2BoundaryF_def (h : ℝ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) : advec2BoundaryF h q W T =
    fun k ↦ exp (2 * I * k * (h : ℂ)) * leftTimeTransform 0 q W T - 4 * exp (I * k * (h : ℂ)) *
    leftTimeTransform 0 q W T + exp (I * k * (h : ℂ)) * leftTimeTransform 1 q W T := by rfl
/-- Evaluation of `advec2BoundaryF`. -/
@[simp, grind =] theorem advec2BoundaryF_apply (h : ℝ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) (k : ℂ) :
    advec2BoundaryF h q W T k = exp (2 * I * k * (h : ℂ)) * leftTimeTransform 0 q W T - 4 * exp (I
    * k * (h : ℂ)) * leftTimeTransform 0 q W T + exp (I * k * (h : ℂ)) * leftTimeTransform 1 q W T
    := by rfl
/-- Right-boundary transform combination `g(k, T) = (4 e^{ikh} - e^{2ikh}) g₀ - e^{ikh} g₁`. -/
def advec2BoundaryG (h : ℝ) (N : ℕ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) (k : ℂ) : ℂ := 4 * exp (I * k
    * (h : ℂ)) * rightTimeTransform N 0 q W T - exp (2 * I * k * (h : ℂ)) * rightTimeTransform N 0
    q W T - exp (I * k * (h : ℂ)) * rightTimeTransform N 1 q W T
/-- Definitional formula for `advec2BoundaryG`. -/
theorem advec2BoundaryG_def (h : ℝ) (N : ℕ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) : advec2BoundaryG h N
    q W T = fun k ↦ 4 * exp (I * k * (h : ℂ)) * rightTimeTransform N 0 q W T - exp (2 * I * k * (h
    : ℂ)) * rightTimeTransform N 0 q W T - exp (I * k * (h : ℂ)) * rightTimeTransform N 1 q W T
    := by rfl
/-- Evaluation of `advec2BoundaryG`. -/
@[simp, grind =] theorem advec2BoundaryG_apply (h : ℝ) (N : ℕ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) (k
    : ℂ) : advec2BoundaryG h N q W T k = 4 * exp (I * k * (h : ℂ)) * rightTimeTransform N 0 q W T
    - exp (2 * I * k * (h : ℂ)) * rightTimeTransform N 0 q W T - exp (I * k * (h : ℂ)) *
    rightTimeTransform N 1 q W T := by rfl
/-- Second-order forward semidiscretization solution predicate for `q_t = c q_x` on
`[0, N] × [0, T]` with ghost-node closure from the centered derivative stencils. -/
def IsAdvec1Forward2Sol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ →
    ℂ) : Prop := (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((c : ℂ)
    * (-3 * q n t + 4 * q (n + 1) t - q (n + 2) t) / (2 * (h : ℂ))) t) ∧ (∀ n ∈ Finset.Icc (0 : ℤ)
    (N : ℤ), q n 0 = phi n) ∧ (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧ (∀ t ∈ Icc (0 : ℝ)
    T, q ((N : ℤ) + 2) t = v₀ t + ((h : ℂ) / (c : ℂ)) * dv₀ t + ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2))
    * ddv₀ t)
/-- Definitional equivalence for `IsAdvec1Forward2Sol`. -/
theorem isAdvec1Forward2Sol_def (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) (q :
    ℤ → ℝ → ℂ) : IsAdvec1Forward2Sol c h N phi v₀ dv₀ ddv₀ T q ↔ (∀ n ∈ Finset.Icc (0 : ℤ) (N :
    ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((c : ℂ) * (-3 * q n t + 4 * q (n + 1) t - q (n + 2)
    t) / (2 * (h : ℂ))) t) ∧ (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n 0 = phi n) ∧ (∀ t ∈ Icc (0 :
    ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧ (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 2) t = v₀ t + ((h : ℂ) /
    (c : ℂ)) * dv₀ t + ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) * ddv₀ t) := by rfl
/-- Any interior node `q n` (`n ∈ [0, N]`) of an `IsAdvec1Forward2Sol` is continuous on `[0, T]`. -/
theorem IsAdvec1Forward2Sol.continuousOn_node {c h : ℝ} {N : ℕ} {phi : ℤ → ℂ} {v₀ dv₀ ddv₀ : ℝ →
    ℂ} {T : ℝ} {q : ℤ → ℝ → ℂ} (hq : IsAdvec1Forward2Sol c h N phi v₀ dv₀ ddv₀ T q) {n : ℤ} (hn :
    n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) : ContinuousOn (q n) (Icc (0 : ℝ) T) := fun t ht ↦ (hq.1 n hn
    t ht).continuousAt.continuousWithinAt
/-- Local divergence relation for the second-order forward advection stencil. -/
theorem localRelation_advec1Forward2 {c h : ℝ} (hh : h ≠ 0) (k : ℂ) {n : ℤ} {q : ℤ → ℝ → ℂ} {τ :
    ℝ} (hq : HasDerivAt (q n) ((c : ℂ) * (-3 * q n τ + 4 * q (n + 1) τ - q (n + 2) τ) / (2 * (h :
    ℂ))) τ) : HasDerivAt (fun t : ℝ ↦ exp (-I * k * (n : ℂ) * (h : ℂ)) * exp (advec2Dispersion c h
    k * (t : ℂ)) * q n t) (exp (advec2Dispersion c h k * (τ : ℂ)) * shiftOp (fun m ↦ ((c : ℂ) / (2
    * (h : ℂ))) * (4 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q m τ - exp (-I * k * ((m - 1
    : ℤ) : ℂ) * (h : ℂ)) * q (m + 1) τ - exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) * q m τ)) n) τ
    := by
  refine hasDerivAt_exp_mul_shift hq ?_; have hh' := ofReal_ne_zero.mpr hh
  rw [shiftOp_apply, advec2Dispersion_apply,
    show ((n + 1 - 1 : ℤ) : ℂ) = (n : ℂ) by push_cast; ring,
    show ((n + 1 - 2 : ℤ) : ℂ) = ((n - 1 : ℤ) : ℂ) by push_cast; ring,
    show -I * k * ((n - 1 : ℤ) : ℂ) * (h : ℂ) = -I * k * (n : ℂ) * (h : ℂ) + I * k * (h : ℂ) by
      push_cast; ring,
    show -I * k * ((n - 2 : ℤ) : ℂ) * (h : ℂ) =
      -I * k * (n : ℂ) * (h : ℂ) + 2 * I * k * (h : ℂ) by push_cast; ring, exp_add, exp_add]
  field_simp [hh']; ring_nf
/-- Global relation for the second-order forward advection stencil on `[0, L]` with
`h = meshStep L N`. -/
theorem globalRelation_advec1Forward2 {c L : ℝ} (hL : L ≠ 0) {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ →
    ℝ → ℂ} (hode : ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((c :
    ℂ) * (-3 * q n t + 4 * q (n + 1) t - q (n + 2) t) / (2 * (meshStep L N : ℂ))) t) (hqN1 :
    IntervalIntegrable (q ((N : ℤ) + 1)) volume 0 T) (hqN2 : IntervalIntegrable (q ((N : ℤ) + 2))
    volume 0 T) (k : ℂ) : exp (advec2Dispersion c (meshStep L N) k * (T : ℂ)) * sdFourier
    (meshStep L N) 0 (N : ℤ) (fun n ↦ q n T) k - sdFourier (meshStep L N) 0 (N : ℤ) (fun n ↦ q n
    0) k - ((c : ℂ) / 2) * (advec2BoundaryF (meshStep L N) q (advec2Dispersion c (meshStep L N) k)
    T k + exp (-I * k * (L : ℂ)) * advec2BoundaryG (meshStep L N) N q (advec2Dispersion c
    (meshStep L N) k) T k) = 0 := by
  let h := meshStep L N; let W := advec2Dispersion c h k
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (meshStep_ne_zero hL N)
  have hq_int : ∀ m ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 2), IntervalIntegrable (q m) volume 0 T := by
    intro m hm; have hm' := Finset.mem_Icc.mp hm
    by_cases hmN : m ≤ (N : ℤ)
    · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hT]
      exact fun t ht ↦ (hode m (Finset.mem_Icc.mpr ⟨hm'.1, hmN⟩) t
        ht).continuousAt.continuousWithinAt
    · by_cases hm1 : m = (N : ℤ) + 1
      · exact hm1 ▸ hqN1
      · exact (show m = (N : ℤ) + 2 by omega) ▸ hqN2
  let B (τ : ℝ) (m : ℤ) : ℂ := ((c : ℂ) / (2 * (h : ℂ))) * (4 * exp (-I * k * ((m - 1 : ℤ) : ℂ) *
    (h : ℂ)) * q m τ - exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q (m + 1) τ - exp (-I * k *
    ((m - 2 : ℤ) : ℂ) * (h : ℂ)) * q m τ)
  have hgr := globalRelation_of_localRelation (h := h) (T := T) (k := k) (W := W) (a := 0)
    (b := (N : ℤ)) (by omega)
    (fun n hn τ hτ ↦ localRelation_advec1Forward2 (meshStep_ne_zero hL N) k (hode n hn τ
      (uIcc_of_le hT ▸ hτ)))
    (fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp hm
      have h1 := hq_int m (Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩)
      have h2 := hq_int (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact (((h1.const_mul _).sub (h2.const_mul _)).sub (h1.const_mul _)).const_mul _)
  have hcW : Continuous fun τ : ℝ ↦ exp (W * (τ : ℂ)) := by fun_prop
  have h0_eq : (h : ℂ) * timeTransform (fun τ ↦ B τ 0) W 0 T =
      -((c : ℂ) / 2) * advec2BoundaryF h q W T k := by
    have hf0 := (hq_int 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).continuousOn_mul hcW.continuousOn
    have hf1 := (hq_int 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).continuousOn_mul
      hcW.continuousOn
    have hpt (τ : ℝ) : (h : ℂ) * (exp (W * (τ : ℂ)) * B τ 0) = -((c : ℂ) / 2) * (exp (2 * I * k *
      (h : ℂ)) * (exp (W * (τ : ℂ)) * q 0 τ) - 4 * exp (I * k * (h : ℂ)) * (exp (W * (τ : ℂ)) * q
      0 τ) +
          exp (I * k * (h : ℂ)) * (exp (W * (τ : ℂ)) * q 1 τ)) := by
      dsimp only [B]; rw [show -I * k * ((0 - 1 : ℤ) : ℂ) * (h : ℂ) = I * k * (h : ℂ) by
        push_cast; ring, show -I * k * ((0 - 2 : ℤ) : ℂ) * (h : ℂ) = 2 * I * k * (h : ℂ) by
        push_cast; ring, zero_add]; field_simp [hh']; ring
    rw [timeTransform_apply, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun τ _ ↦ hpt τ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hf0.const_mul _).sub (hf0.const_mul _)) (hf1.const_mul _),
      intervalIntegral.integral_sub (hf0.const_mul _) (hf0.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [advec2BoundaryF_apply, leftTimeTransform_apply]
  have hN_eq : (h : ℂ) * timeTransform (fun τ ↦ B τ ((N : ℤ) + 1)) W 0 T =
      ((c : ℂ) / 2) * (exp (-I * k * (L : ℂ)) * advec2BoundaryG h N q W T k) := by
    have hg0 := hqN1.continuousOn_mul hcW.continuousOn
    have hg1 := hqN2.continuousOn_mul hcW.continuousOn
    have hL_id := intCast_add_one_mul_ofReal_meshStep L N
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hL_id
    have he1 : exp (-I * k * (((N : ℤ) + 1 - 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (I * k * (h : ℂ)) := by
      rw [← exp_add]; congr 1; dsimp only [h]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linear_combination -I * k * hL_id
    have he2 : exp (-I * k * (((N : ℤ) + 1 - 2 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (2 * I * k * (h : ℂ)) := by
      rw [← exp_add]; congr 1; dsimp only [h]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
      linear_combination -I * k * hL_id
    have hpt (τ : ℝ) : (h : ℂ) * (exp (W * (τ : ℂ)) * B τ ((N : ℤ) + 1)) = ((c : ℂ) / 2) * exp (-I
      * k * (L : ℂ)) * (4 * exp (I * k * (h : ℂ)) * (exp (W * (τ : ℂ)) * q ((N : ℤ) + 1) τ) - exp
      (2 * I * k * (h : ℂ)) * (exp (W * (τ : ℂ)) * q ((N : ℤ) + 1) τ) -
            exp (I * k * (h : ℂ)) * (exp (W * (τ : ℂ)) * q ((N : ℤ) + 2) τ)) := by
      dsimp only [B]; rw [he1, he2, show ((N : ℤ) + 1 + 1 : ℤ) = (N : ℤ) + 2 by omega]
      field_simp [hh']; ring
    rw [timeTransform_apply, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun τ _ ↦ hpt τ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hg0.const_mul _).sub (hg0.const_mul _)) (hg1.const_mul _),
      intervalIntegral.integral_sub (hg0.const_mul _) (hg0.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [advec2BoundaryG_apply, rightTimeTransform_apply, add_zero,
      show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by omega]; ring
  rw [mul_sub, hN_eq, h0_eq] at hgr; dsimp only [h, W] at hgr; linear_combination hgr
/-- Algebraic solution for the unknown ghost transform `g₁` obtained by evaluating the global
relation at the nontrivial symmetry `ν₁ = advec2Symm (meshStep L N) k`. -/
theorem advec2_symm_solve_g1 {c L : ℝ} (hc : c ≠ 0) (hL : L ≠ 0) {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {q :
    ℤ → ℝ → ℂ} (hode : ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q n) ((c
    : ℂ) * (-3 * q n t + 4 * q (n + 1) t - q (n + 2) t) / (2 * (meshStep L N : ℂ))) t) (hqN1 :
    IntervalIntegrable (q ((N : ℤ) + 1)) volume 0 T) (hqN2 : IntervalIntegrable (q ((N : ℤ) + 2))
    volume 0 T) {k : ℂ} (hne : 4 - exp (I * k * (meshStep L N : ℂ)) ≠ 0) :
    let h := meshStep L N; let W := advec2Dispersion c h k; let ν₁ := advec2Symm h k
    let z := exp (I * k * (h : ℂ))
    rightTimeTransform N 1 q W T = z * rightTimeTransform N 0 q W T - z * (4 - z) ^ (N + 1) *
      leftTimeTransform 0 q W T + (4 - z) ^ (N + 1) * leftTimeTransform 1 q W T + (2 * (4 - z) ^ N
      / (c : ℂ)) * (sdFourier h 0 (N : ℤ) (fun n ↦ q n 0) ν₁ -
        exp (W * (T : ℂ)) * sdFourier h 0 (N : ℤ) (fun n ↦ q n T) ν₁) := by
  intro h W ν₁ z; have hh : h ≠ 0 := meshStep_ne_zero hL N; have hc' := ofReal_ne_zero.mpr hc
  have hW_eq : advec2Dispersion c h ν₁ = W := advec2Dispersion_advec2Symm c hh hne
  have hw : exp (I * ν₁ * (h : ℂ)) = 4 - z := exp_I_mul_advec2Symm hh hne
  have hw2 : exp (2 * I * ν₁ * (h : ℂ)) = (4 - z) ^ 2 := by
    rw [show 2 * I * ν₁ * (h : ℂ) = I * ν₁ * (h : ℂ) + I * ν₁ * (h : ℂ) by ring, exp_add, hw, sq]
  have hwL : exp (I * ν₁ * (L : ℂ)) = (4 - z) ^ (N + 1) := by
    have hL_id := intCast_add_one_mul_ofReal_meshStep L N
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hL_id
    have hexL : I * ν₁ * (L : ℂ) = ((N + 1 : ℕ) : ℂ) * (I * ν₁ * (h : ℂ)) := by
      dsimp only [h]; simp only [Nat.cast_add, Nat.cast_one]; linear_combination -I * ν₁ * hL_id
    rw [hexL, exp_nat_mul, hw]
  have hstep : exp (-I * ν₁ * (L : ℂ)) * (4 - z) ^ N * (4 - z) = 1 := by
    rw [mul_assoc, ← pow_succ, ← hwL, ← exp_add]; simp
  have hgr := globalRelation_advec1Forward2 hL hT hode hqN1 hqN2 ν₁
  change exp (advec2Dispersion c h ν₁ * (T : ℂ)) * sdFourier h 0 (N : ℤ) (fun n ↦ q n T) ν₁ -
    sdFourier h 0 (N : ℤ) (fun n ↦ q n 0) ν₁ - ((c : ℂ) / 2) * (advec2BoundaryF h q
    (advec2Dispersion c h ν₁) T ν₁ + exp (-I * ν₁ * (L : ℂ)) * advec2BoundaryG h N q
    (advec2Dispersion c h ν₁) T ν₁) = 0 at hgr
  rw [hW_eq, advec2BoundaryF_apply, advec2BoundaryG_apply, hw, hw2] at hgr
  have hmul := congrArg (· * (2 * (4 - z) ^ N / (c : ℂ))) hgr; simp only [zero_mul] at hmul
  have hrew : (exp (W * (T : ℂ)) * sdFourier h 0 (N : ℤ) (fun n ↦ q n T) ν₁ - sdFourier h 0 (N :
    ℤ) (fun n ↦ q n 0) ν₁ - ((c : ℂ) / 2) * ((4 - z) ^ 2 * leftTimeTransform 0 q W T - 4 * (4 - z)
    * leftTimeTransform 0 q W T + (4 - z) * leftTimeTransform 1 q W T + exp (-I * ν₁ * (L : ℂ)) *
    (4 * (4 - z) * rightTimeTransform N 0 q W T - (4 - z) ^ 2 * rightTimeTransform N 0 q W T - (4
    - z) * rightTimeTransform N 1 q W T))) * (2 * (4 - z) ^ N / (c : ℂ)) = (2 * (4 - z) ^ N / (c :
    ℂ)) * (exp (W * (T : ℂ)) * sdFourier h 0 (N : ℤ) (fun n ↦ q n T) ν₁ - sdFourier h 0 (N : ℤ)
    (fun n ↦ q n 0) ν₁) + z * (4 - z) ^ (N + 1) * leftTimeTransform 0 q W T - (4 - z) ^ (N + 1) *
    leftTimeTransform 1 q W T - (exp (-I * ν₁ * (L : ℂ)) * (4 - z) ^ N * (4 - z)) *
        (z * rightTimeTransform N 0 q W T - rightTimeTransform N 1 q W T) := by
    rw [pow_succ]; field_simp [hc']; ring
  rw [hrew, hstep, one_mul] at hmul; linear_combination hmul

/-! ### 4. Elimination of Left Boundary Terms, SD-UTM Solution, Uniqueness, and Inhabitant -/
private lemma integral_exp_mul_timeTransform_swap_advec2 (c h : ℝ) (m : ℤ) (T : ℝ) {v : ℝ → ℂ} (hv
    : IntervalIntegrable v volume 0 T) : ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
    ℂ) * (m : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) * timeTransform v
    (advec2Dispersion c h (k : ℂ)) 0 T = ∫ t in (0 : ℝ)..T, (∫ k : ℝ in (-(Real.pi / h))..(Real.pi
    / h), exp (I * (k : ℂ) * (m : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ) * ((T - t :
    ℝ) : ℂ))) * v t := by
  let a := -(Real.pi / h); let b := Real.pi / h; let W := advec2Dispersion c h
  let g (k t : ℝ) := exp (I * (k : ℂ) * (m : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * ((T - t : ℝ) : ℂ))
  have hg : Continuous (Function.uncurry g) := by dsimp [Function.uncurry, g, W]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod isCompact_uIcc).bddAbove_image hg.norm.continuousOn
  let μ₁ := volume.restrict (uIoc a b); have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have hint : IntegrableOn (Function.uncurry fun k t ↦ g k t * v t) (uIoc a b ×ˢ uIoc 0 T) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.bdd_mul (c := M) (hv.def'.comp_snd μ₁) hg.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)).mono fun p hp ↦ hM ⟨p,
      prod_mono uIoc_subset_uIcc uIoc_subset_uIcc hp, rfl⟩
  trans ∫ k : ℝ in a..b, ∫ t in (0 : ℝ)..T, g k t * v t
  · refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [timeTransform_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [g, W]
    linear_combination exp (I * (k : ℂ) * (m : ℂ) * (h : ℂ)) * v t *
      (by rw [← exp_add]; congr 1; push_cast; ring : exp (-W (k : ℂ) * (T : ℂ)) *
        exp (W (k : ℂ) * (t : ℂ)) = exp (-W (k : ℂ) * ((T - t : ℝ) : ℂ)))
  rw [intervalIntegral_intervalIntegral_swap hint]
  exact intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_mul_const (v t) _
/-- Pre-elimination integral representation of `q_n(T)` for the second-order forward stencil. -/
theorem sdInvFourier_eq_soln1_advec1Forward2 {c L : ℝ} (hL : 0 < L) {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {q : ℤ → ℝ → ℂ} (hode : ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (q
    n) ((c : ℂ) * (-3 * q n t + 4 * q (n + 1) t - q (n + 2) t) / (2 * (meshStep L N : ℂ))) t)
    (hqN1 : IntervalIntegrable (q ((N : ℤ) + 1)) volume 0 T) (hqN2 : IntervalIntegrable (q ((N :
    ℤ) + 2)) volume 0 T) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ (N : ℤ)) :
    let h := meshStep L N; let W := advec2Dispersion c h
    q n T = (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ)
      * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) (fun m ↦ q m 0) (k
      : ℂ)) + ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp
      (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * ((advec2BoundaryF h q (W (k
      : ℂ)) T (k : ℂ) +
            exp (-I * (k : ℂ) * (L : ℂ)) * advec2BoundaryG h N q (W (k : ℂ)) T (k : ℂ)) / 2)) := by
  intro h W
  rw [(sdInvFourier_sdFourier (meshStep_pos hL N) (fun m ↦ q m T) hn0 hnN).symm, sdInvFourier_apply]
  have hW := differentiable_advec2Dispersion c h
  have hsf := (continuous_sdFourier h 0 (N : ℤ) (fun m ↦ q m 0)).comp continuous_ofReal
  have hf0 := (differentiable_leftTimeTransform_comp 0 q T hW).continuous.comp continuous_ofReal
  have hf1 := (differentiable_leftTimeTransform_comp 1 q T hW).continuous.comp continuous_ofReal
  have hg0 := (differentiable_rightTimeTransform_comp N 0 q T hW).continuous.comp continuous_ofReal
  have hg1 := (differentiable_rightTimeTransform_comp N 1 q T hW).continuous.comp continuous_ofReal
  let ph (k : ℝ) := exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ))
  let E (k : ℝ) := exp (-W (k : ℂ) * (T : ℂ))
  let f1 (k : ℝ) := ph k * E k * sdFourier h 0 (N : ℤ) (fun m ↦ q m 0) (k : ℂ)
  let f2 (k : ℝ) := (c : ℂ) * (ph k * E k * ((advec2BoundaryF h q (W (k : ℂ)) T (k : ℂ) + exp (-I
    * (k : ℂ) * (L : ℂ)) * advec2BoundaryG h N q (W (k : ℂ)) T (k : ℂ)) / 2))
  have hint (k : ℝ) : ph k * sdFourier h 0 (N : ℤ) (fun m ↦ q m T) (k : ℂ) = f1 k + f2 k := by
    have h1 : E k * exp (W (k : ℂ) * (T : ℂ)) = 1 := by dsimp [E]; rw [← exp_add]; simp
    have hgr := globalRelation_advec1Forward2 hL.ne' hT hode hqN1 hqN2 (k : ℂ)
    dsimp only [f1, f2, ph, E, W, h] at h1 ⊢
    linear_combination -(exp (I * (k : ℂ) * (n : ℂ) * (meshStep L N : ℂ)) * sdFourier (meshStep L
      N) 0 (N : ℤ) (fun m ↦ q m T) (k : ℂ)) * h1 + (exp (I * (k : ℂ) * (n : ℂ) * (meshStep L N :
      ℂ)) * exp (-advec2Dispersion c (meshStep L N) (k : ℂ) * (T : ℂ))) * hgr
  have hf1_c : Continuous f1 := by dsimp only [f1, ph, E]; fun_prop
  have hf2_c : Continuous f2 := by
    simp only [f2, ph, E, advec2BoundaryF_apply, advec2BoundaryG_apply]; fun_prop
  rw [intervalIntegral.integral_congr fun k _ ↦ hint k, intervalIntegral.integral_add
    (hf1_c.intervalIntegrable _ _) (hf2_c.intervalIntegrable _ _)]
  simp only [f2, intervalIntegral.integral_const_mul]; dsimp only [f1, ph, E, W]; ring
/-- Vanishing of the left-boundary integral containing `advec2BoundaryF` by UHP deformation. -/
theorem integral_exp_advec2BoundaryF_eq_zero {c h T : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hT : 0 ≤ T) {n
    : ℤ} (hn : 0 ≤ n) {q : ℤ → ℝ → ℂ} (hq0 : IntervalIntegrable (q 0) volume 0 T) (hq1 :
    IntervalIntegrable (q 1) volume 0 T) : ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k
    : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) * advec2BoundaryF h
    q (advec2Dispersion c h (k : ℂ)) T (k : ℂ) = 0 := by
  let W := advec2Dispersion c h
  have hW_hol := differentiable_advec2Dispersion c h
  have hW_per := periodic_advec2Dispersion c h
  have hW_re : ∀ k : ℂ, 0 ≤ k.im → 0 ≤ (W k).re := fun _ hk ↦ advec2Dispersion_re_nonneg hc hh hk
  have hz1 := integral_exp_uhp_timeTransform_eq_zero hh hT hW_hol hW_per hW_re hn (γ := 2)
    (by omega) 1 hq0
  have hz2 := integral_exp_uhp_timeTransform_eq_zero hh hT hW_hol hW_per hW_re hn (γ := 1)
    (by omega) (-4) hq0
  have hz3 := integral_exp_uhp_timeTransform_eq_zero hh hT hW_hol hW_per hW_re hn (γ := 1)
    (by omega) 1 hq1
  let t1 (k : ℝ) := exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * (1 * exp
    (I * ((2 : ℕ) : ℂ) * (k : ℂ) * (h : ℂ)) * timeTransform (q 0) (W (k : ℂ)) 0 T)
  let t2 (k : ℝ) := exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * ((-4) *
    exp (I * ((1 : ℕ) : ℂ) * (k : ℂ) * (h : ℂ)) * timeTransform (q 0) (W (k : ℂ)) 0 T)
  let t3 (k : ℝ) := exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * (1 * exp
    (I * ((1 : ℕ) : ℂ) * (k : ℂ) * (h : ℂ)) * timeTransform (q 1) (W (k : ℂ)) 0 T)
  have ht0 := (differentiable_timeTransform_comp (v := q 0) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  have ht1 := (differentiable_timeTransform_comp (v := q 1) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  have hc1 : Continuous t1 := by dsimp only [t1]; fun_prop
  have hc2 : Continuous t2 := by dsimp only [t2]; fun_prop
  have hc3 : Continuous t3 := by dsimp only [t3]; fun_prop
  have hpt (k : ℝ) : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) *
      advec2BoundaryF h q (W (k : ℂ)) T (k : ℂ) = (t1 k + t2 k) + t3 k := by
    simp only [t1, t2, t3, advec2BoundaryF_apply, leftTimeTransform_eq_timeTransform,
      Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]
    rw [show I * 2 * (k : ℂ) * (h : ℂ) = 2 * I * (k : ℂ) * (h : ℂ) by ring]; ring
  rw [intervalIntegral.integral_congr fun k _ ↦ hpt k, intervalIntegral.integral_add (f := fun k ↦
    t1 k + t2 k) ((hc1.add hc2).intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  dsimp only [t1, t2, t3] at hz1 hz2 hz3 ⊢
  rw [hz1, hz2, hz3, add_zero, add_zero]
/-- Post-elimination integral representation expressing `q_n(T)` in terms of initial data, `g₀`,
and the ghost transform `g₁`. -/
theorem sdInvFourier_eq_soln2_advec1Forward2 {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) {N : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hode : ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivAt (q n) ((c : ℂ) * (-3 * q n t + 4 * q (n + 1) t - q (n + 2) t) / (2 * (meshStep L N
    : ℂ))) t) (hqN1 : IntervalIntegrable (q ((N : ℤ) + 1)) volume 0 T) (hqN2 : IntervalIntegrable
    (q ((N : ℤ) + 2)) volume 0 T) {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ (N : ℤ)) :
    let h := meshStep L N; let W := advec2Dispersion c h
    q n T = (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ)
      * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) (fun m ↦ q m 0) (k
      : ℂ)) + ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp
      (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((4
      - exp (I * (k : ℂ) * (h : ℂ))) * rightTimeTransform N 0 q (W (k : ℂ)) T -
            rightTimeTransform N 1 q (W (k : ℂ)) T) / 2)) := by
  intro h W
  have hq0 : IntervalIntegrable (q 0) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hT]
    exact fun t ht ↦ (hode 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg N⟩) t
      ht).continuousAt.continuousWithinAt
  have hq1 : IntervalIntegrable (q 1) volume 0 T := by
    by_cases hN0 : N = 0
    · simpa [hN0] using hqN1
    · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hT]
      exact fun t ht ↦ (hode 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) t
        ht).continuousAt.continuousWithinAt
  rw [sdInvFourier_eq_soln1_advec1Forward2 hL hT hode hqN1 hqN2 hn0 hnN]; congr 1; congr 1
  have hW := differentiable_advec2Dispersion c h
  have hf0 := (differentiable_leftTimeTransform_comp 0 q T hW).continuous.comp continuous_ofReal
  have hf1 := (differentiable_leftTimeTransform_comp 1 q T hW).continuous.comp continuous_ofReal
  have hg0 := (differentiable_rightTimeTransform_comp N 0 q T hW).continuous.comp continuous_ofReal
  have hg1 := (differentiable_rightTimeTransform_comp N 1 q T hW).continuous.comp continuous_ofReal
  let fF (k : ℝ) := (2 : ℂ)⁻¹ * (exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T :
    ℂ)) * advec2BoundaryF h q (W (k : ℂ)) T (k : ℂ))
  let fG (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((4 - exp (I * (k : ℂ) * (h : ℂ))) * rightTimeTransform N 0 q (W (k : ℂ)) T -
    rightTimeTransform N 1 q (W (k : ℂ)) T) / 2)
  have hpt (k : ℝ) : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) *
    ((advec2BoundaryF h q (W (k : ℂ)) T (k : ℂ) + exp (-I * (k : ℂ) * (L : ℂ)) *
        advec2BoundaryG h N q (W (k : ℂ)) T (k : ℂ)) / 2) = fF k + fG k := by
    dsimp only [fF, fG]; rw [advec2BoundaryG_apply]
    have he1 : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-I * (k : ℂ) * (L : ℂ)) * exp (I * (k
      : ℂ) * (h : ℂ)) =
        exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have he2 : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-I * (k : ℂ) * (L : ℂ)) * exp (2 * I *
      (k : ℂ) * (h : ℂ)) = exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) *
          exp (I * (k : ℂ) * (h : ℂ)) := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    linear_combination (2 : ℂ)⁻¹ * exp (-W (k : ℂ) * (T : ℂ)) * (4 * rightTimeTransform N 0 q (W
      (k : ℂ)) T - rightTimeTransform N 1 q (W (k : ℂ)) T) * he1 - (2 : ℂ)⁻¹ * exp (-W (k : ℂ) *
      (T : ℂ)) * rightTimeTransform N 0 q (W (k : ℂ)) T * he2
  have hcF : Continuous fF := by simp only [fF, advec2BoundaryF_apply]; fun_prop
  have hcG : Continuous fG := by dsimp only [fG]; fun_prop
  rw [intervalIntegral.integral_congr fun k _ ↦ hpt k, intervalIntegral.integral_add
    (hcF.intervalIntegrable _ _) (hcG.intervalIntegrable _ _)]
  have hF0 : ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), fF k = 0 := by
    dsimp only [fF]; rw [intervalIntegral.integral_const_mul, integral_exp_advec2BoundaryF_eq_zero
      hc (meshStep_pos hL N) hT hn0 hq0 hq1, mul_zero]
  rw [hF0, zero_add]
/-- Final SD-UTM integral solution for the second-order forward semidiscretization with
centered ghost-node closure on `[0, L]`. -/
def advec1Forward2SDUTM (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ
    :=
  let h : ℝ := meshStep L N; let W := advec2Dispersion c h
  (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n : ℂ)
    * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
  ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ)
    * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((3 - exp (I * (k :
    ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T)) -
  ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ)
    * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((h : ℂ) / (2 * (c
    : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T + ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * timeTransform
    ddv₀ (W (k : ℂ)) 0 T))
/-- Definitional formula for `advec1Forward2SDUTM`. -/
theorem advec1Forward2SDUTM_def (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ → ℂ) :
    advec1Forward2SDUTM c L N phi v₀ dv₀ ddv₀ = fun (n : ℤ) (T : ℝ) ↦
      let h : ℝ := meshStep L N; let W := advec2Dispersion c h
      (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n :
        ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
        ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((3 - exp (I
        * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T)) -
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
        ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((h : ℂ) /
        (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T +
            ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W (k : ℂ)) 0 T)) := by rfl
/-- Evaluation of `advec1Forward2SDUTM`. -/
@[simp, grind =] theorem advec1Forward2SDUTM_apply (c L : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ :
    ℝ → ℂ) (n : ℤ) (T : ℝ) : advec1Forward2SDUTM c L N phi v₀ dv₀ ddv₀ n T =
      let h : ℝ := meshStep L N; let W := advec2Dispersion c h
      (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n :
        ℂ) * (h : ℂ)) * exp (-W (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
        ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((3 - exp (I
        * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T)) -
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
        ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((h : ℂ) /
        (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T +
            ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W (k : ℂ)) 0 T)) := by rfl
/-- Any `IsAdvec1Forward2Sol` equals the SD-UTM integral representation `advec1Forward2SDUTM`. -/
theorem soln_advec_forward2_eq_sol {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) {N : ℕ} {phi : ℤ → ℂ} {v₀
    dv₀ ddv₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq : IsAdvec1Forward2Sol c (meshStep L
    N) N phi v₀ dv₀ ddv₀ T q) (hv₀ : IntervalIntegrable v₀ volume 0 T) (hdv₀ : IntervalIntegrable
    dv₀ volume 0 T) (hddv₀ : IntervalIntegrable ddv₀ volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 :
    ℤ) (N : ℤ)) : q n T = advec1Forward2SDUTM c L N phi v₀ dv₀ ddv₀ n T := by
  let h := meshStep L N; let W := advec2Dispersion c h; have hn' := Finset.mem_Icc.mp hn
  rw [isAdvec1Forward2Sol_def] at hq
  have hqN1 : IntervalIntegrable (q ((N : ℤ) + 1)) volume 0 T := hv₀.congr fun t ht ↦ (hq.2.2.1 t
    (uIcc_of_le hT ▸ uIoc_subset_uIcc ht)).symm
  have hqN2 : IntervalIntegrable (q ((N : ℤ) + 2)) volume 0 T := ((hv₀.add (hdv₀.const_mul _)).add
    (hddv₀.const_mul _)).congr fun t ht ↦ (hq.2.2.2 t (uIcc_of_le hT ▸ uIoc_subset_uIcc ht)).symm
  have hg0_eq (k : ℂ) : rightTimeTransform N 0 q (W k) T = timeTransform v₀ (W k) 0 T := by
    simp only [rightTimeTransform_apply, timeTransform_apply, add_zero]
    exact intervalIntegral.integral_congr fun t ht ↦ by rw [hq.2.2.1 t (uIcc_of_le hT ▸ ht)]
  have hg1_eq (k : ℂ) : rightTimeTransform N 1 q (W k) T = timeTransform v₀ (W k) 0 T + ((h : ℂ) /
    (c : ℂ)) * timeTransform dv₀ (W k) 0 T +
      ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W k) 0 T := by
    have hcW : Continuous fun t : ℝ ↦ exp (W k * (t : ℂ)) := by fun_prop
    have hi0 := hv₀.continuousOn_mul hcW.continuousOn
    have hi1 := hdv₀.continuousOn_mul hcW.continuousOn
    have hi2 := hddv₀.continuousOn_mul hcW.continuousOn
    simp only [rightTimeTransform_apply, timeTransform_apply,
      show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by omega]
    have hpt : ∀ t ∈ uIcc (0 : ℝ) T, exp (W k * (t : ℂ)) * q ((N : ℤ) + 2) t = exp (W k * (t : ℂ))
      * v₀ t + ((h : ℂ) / (c : ℂ)) * (exp (W k * (t : ℂ)) * dv₀ t) +
          ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) * (exp (W k * (t : ℂ)) * ddv₀ t) := fun t ht ↦ by
      rw [hq.2.2.2 t (uIcc_of_le hT ▸ ht)]; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add (hi0.add (hi1.const_mul
      _)) (hi2.const_mul _), intervalIntegral.integral_add hi0 (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [sdInvFourier_eq_soln2_advec1Forward2 hc hL hT hq.1 hqN1 hqN2 hn'.1 hn'.2,
    advec1Forward2SDUTM_apply]
  have hsd_eq (k : ℂ) : sdFourier h 0 (N : ℤ) (fun m ↦ q m 0) k = sdFourier h 0 (N : ℤ) phi k :=
    sdFourier_congr (fun m hm ↦ hq.2.1 m hm) k
  dsimp only [h, W] at hg0_eq hg1_eq hsd_eq
  simp_rw [hsd_eq, hg0_eq, hg1_eq]
  have hW_hol := differentiable_advec2Dispersion c h
  have ht0 := (differentiable_timeTransform_comp (v := v₀) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  have ht1 := (differentiable_timeTransform_comp (v := dv₀) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  have ht2 := (differentiable_timeTransform_comp (v := ddv₀) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  let p1 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((3 - exp (I * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T)
  let p2 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ)) * (((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T + ((h : ℂ) ^ 2 /
    (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W (k : ℂ)) 0 T)
  have hsplit : ∀ k ∈ uIcc (-(Real.pi / h)) (Real.pi / h), exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) -
    (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ)) * (((4 - exp (I * (k : ℂ) * (h : ℂ))) *
    timeTransform v₀ (W (k : ℂ)) 0 T - (timeTransform v₀ (W (k : ℂ)) 0 T + ((h : ℂ) / (c : ℂ)) *
    timeTransform dv₀ (W (k : ℂ)) 0 T + ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W
    (k : ℂ)) 0 T)) / 2) = p1 k - p2 k :=
    fun k _ ↦ by dsimp only [p1, p2]; ring
  have hc1 : Continuous p1 := by dsimp only [p1]; fun_prop
  have hc2 : Continuous p2 := by dsimp only [p2]; fun_prop
  dsimp only [h, W] at hsplit
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_sub
    (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  dsimp only [p1, p2, W, h]; ring
/-- Uniqueness of `IsAdvec1Forward2Sol` on `[0, N] × [0, T]` via `eq_of_hasDerivAt_linear_ode`. -/
theorem eq_of_isAdvec1Forward2Sol {c h : ℝ} {N : ℕ} {phi : ℤ → ℂ} {v₀ dv₀ ddv₀ : ℝ → ℂ} {T : ℝ}
    {q₁ q₂ : ℤ → ℝ → ℂ} (hq₁ : IsAdvec1Forward2Sol c h N phi v₀ dv₀ ddv₀ T q₁) (hq₂ :
    IsAdvec1Forward2Sol c h N phi v₀ dv₀ ddv₀ T q₂) : ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc
    (0 : ℝ) T, q₁ n t = q₂ n t := by
  let α : ℂ := (c : ℂ) / (2 * (h : ℂ))
  let g1 (t : ℝ) : ℂ := v₀ t + ((h : ℂ) / (c : ℂ)) * dv₀ t + ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) *
    ddv₀ t
  let A (i j : Fin (N + 1)) : ℂ := (if j = i then -3 * α else 0) + (if (j : ℕ) = (i : ℕ) + 1 then
    4 * α else 0) + (if (j : ℕ) = (i : ℕ) + 2 then -α else 0)
  let b (i : Fin (N + 1)) (t : ℝ) : ℂ := (if (i : ℕ) = N then 4 * α * v₀ t - α * g1 t else 0) +
    (if (i : ℕ) + 1 = N then -α * v₀ t else 0)
  have hmem (i : Fin (N + 1)) : (i : ℤ) ∈ Finset.Icc (0 : ℤ) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp i.isLt⟩
  have heq (q : ℤ → ℝ → ℂ) (hq : IsAdvec1Forward2Sol c h N phi v₀ dv₀ ddv₀ T q) (i : Fin (N + 1))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivAt (fun τ ↦ q (i : ℤ) τ) ((∑ j : Fin (N + 1), A i j * q (j : ℤ) t) + b i t) t := by
    rw [isAdvec1Forward2Sol_def] at hq
    convert hq.1 (i : ℤ) (hmem i) t ht using 1
    simp only [A, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsum1 : ∑ j : Fin (N + 1), (if (j : ℕ) = (i : ℕ) + 1 then 4 * α * q (j : ℤ) t else 0) =
        if (i : ℕ) + 1 ≤ N then 4 * α * q ((i : ℤ) + 1) t else 0 := by
      split_ifs with h1
      · rw [Finset.sum_eq_single_of_mem ⟨(i : ℕ) + 1, by omega⟩ (Finset.mem_univ _) fun j _ hj ↦
          ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext hv) hj]; simp
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)
    have hsum2 : ∑ j : Fin (N + 1), (if (j : ℕ) = (i : ℕ) + 2 then -α * q (j : ℤ) t else 0) =
        if (i : ℕ) + 2 ≤ N then -α * q ((i : ℤ) + 2) t else 0 := by
      split_ifs with h2
      · rw [Finset.sum_eq_single_of_mem ⟨(i : ℕ) + 2, by omega⟩ (Finset.mem_univ _) fun j _ hj ↦
          ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext hv) hj]; simp
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)
    rw [hsum1, hsum2]; dsimp only [b]
    have hv : q ((N : ℤ) + 1) t = v₀ t := hq.2.2.1 t ht
    have hg : q ((N : ℤ) + 2) t = g1 t := hq.2.2.2 t ht
    by_cases hiN : (i : ℕ) = N
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega),
        ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega),
        ite_eq_left_iff.mpr fun h' ↦ absurd hiN h',
        ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega),
        show (i : ℤ) + 1 = (N : ℤ) + 1 by omega, show (i : ℤ) + 2 = (N : ℤ) + 2 by omega, hv, hg]
      dsimp only [α]; ring
    · by_cases hiN1 : (i : ℕ) + 1 = N
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : (i : ℕ) + 1 ≤ N) h',
          ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega),
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hiN, ite_eq_left_iff.mpr fun h' ↦ absurd hiN1 h',
          show (i : ℤ) + 2 = (N : ℤ) + 1 by omega, hv]
        dsimp only [α]; ring
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : (i : ℕ) + 1 ≤ N) h',
          ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : (i : ℕ) + 2 ≤ N) h',
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hiN,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hiN1]
        dsimp only [α]; ring
  rw [isAdvec1Forward2Sol_def] at hq₁ hq₂
  have huniq := eq_of_hasDerivAt_linear_ode
    (fun i ↦ by rw [hq₁.2.1 _ (hmem i), hq₂.2.1 _ (hmem i)])
    (heq q₁ (by rwa [isAdvec1Forward2Sol_def])) (heq q₂ (by rwa [isAdvec1Forward2Sol_def]))
  intro n hn t ht; have hn' := Finset.mem_Icc.mp hn
  simpa only [Int.toNat_of_nonneg hn'.1] using huniq t ht ⟨n.toNat, by omega⟩
/-- Non-degenerate quadratic traveling-wave inhabitant of `IsAdvec1Forward2Sol`:
`q_n(t) = (n * h + c * t)^2` solves the second-order forward stencil and centered ghost-node
closure identically for all `c ≠ 0` and `h ≠ 0`. -/
theorem isAdvec1Forward2Sol_quadWave {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (N : ℕ) (T : ℝ) :
    let q : ℤ → ℝ → ℂ := fun n t ↦ ((n : ℂ) * (h : ℂ) + (c : ℂ) * (t : ℂ)) ^ 2
    let xL : ℂ := ((N : ℤ) + 1 : ℂ) * (h : ℂ)
    IsAdvec1Forward2Sol c h N (fun n ↦ ((n : ℂ) * (h : ℂ)) ^ 2) (fun t ↦ (xL + (c : ℂ) * (t : ℂ))
      ^ 2) (fun t ↦ 2 * (c : ℂ) * (xL + (c : ℂ) * (t : ℂ)))
      (fun _ ↦ 2 * (c : ℂ) ^ 2) T q := by
  intro q xL; rw [isAdvec1Forward2Sol_def]
  have hc' := ofReal_ne_zero.mpr hc; have hh' := ofReal_ne_zero.mpr hh
  refine ⟨fun n _ t _ ↦ ?_, fun n _ ↦ by simp [q], fun t _ ↦ by simp [q, xL], fun t _ ↦ ?_⟩
  · have hlin : HasDerivAt (fun τ : ℝ ↦ (n : ℂ) * (h : ℂ) + (c : ℂ) * (τ : ℂ)) (c : ℂ) t := by
      simpa using (((hasDerivAt_id (t : ℂ)).const_mul (c : ℂ)).const_add ((n : ℂ) * (h :
        ℂ))).comp_ofReal
    refine (hlin.pow 2).congr_deriv ?_; dsimp only [q]; push_cast; field_simp [hh']; ring
  · dsimp only [q, xL]; push_cast; field_simp [hc']; ring

/-! ### 5. Continuum Limit, Dispersive Modified PDE, and Stencil Accuracy -/
/-- Pointwise continuum limit `advec2Dispersion c h k → -I * c * k` as `h → 0` (`𝓝[≠] 0`). -/
theorem tendsto_advec2Dispersion_nhdsNE (c : ℝ) (k : ℂ) : Tendsto (fun h : ℝ ↦ advec2Dispersion c
    h k) (𝓝[≠] (0 : ℝ)) (𝓝 (advec1ContDispersion c k)) := by
  have hex1 : HasDerivAt (fun h : ℝ ↦ exp (I * k * (h : ℂ))) (I * k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (I * k)).cexp).comp_ofReal
  have hex2 : HasDerivAt (fun h : ℝ ↦ exp (2 * I * k * (h : ℂ))) (2 * I * k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (2 * I * k)).cexp).comp_ofReal
  have hcomb : HasDerivAt (fun h : ℝ ↦ 3 - 4 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)))
    (-2 * I * k) 0 :=
    (((hasDerivAt_const 0 (3 : ℂ)).sub (hex1.const_mul 4)).add hex2).congr_deriv (by ring)
  rw [show advec1ContDispersion c k = ((c : ℂ) / 2) * (-2 * I * k) by
    rw [advec1ContDispersion_apply]; ring]
  refine (hcomb.tendsto_slope_zero.const_mul ((c : ℂ) / 2)).congr' (Eventually.mono
    self_mem_nhdsWithin fun h hh ↦ ?_)
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  simp only [advec2Dispersion_apply, real_smul, ofReal_inv, ofReal_zero, mul_zero, exp_zero,
    mul_one]
  field_simp [hh']; ring_nf
/-- Vanishing of the derivative boundary correction `(h / (2 c)) dV + (h^2 / (4 c^2)) ddV` as
`h → 0`. -/
theorem tendsto_advec2_ghost_correction_nhds (c : ℝ) (dV ddV : ℂ) : Tendsto (fun h : ℝ ↦ ((h : ℂ)
    / (2 * (c : ℂ))) * dV + ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * ddV) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ ↦ ((h : ℂ) / (2 * (c : ℂ))) * dV +
    ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * ddV) := by fun_prop
  simpa using hc.tendsto 0
/-- Symmetric Taylor remainder bound for `p : ℝ → ℂ` of class `C^{n+1}` at `x` for any `t : ℝ`. -/
theorem norm_sub_taylor_sum_le {n : ℕ} {p : ℝ → ℂ} (hp : ContDiff ℝ (n + 1) p) (x : ℝ) {r M : ℝ}
    (hM : ∀ y ∈ Icc (x - r) (x + r), ‖iteratedDeriv (n + 1) p y‖ ≤ M) {t : ℝ} (ht : |t| ≤ r) : ‖p
    (x + t) - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * t ^ k : ℝ) : ℂ) * iteratedDeriv k p x‖ ≤
    M * |t| ^ (n + 1) / (n ! : ℝ) := by
  have ht_le : -r ≤ t ∧ t ≤ r := abs_le.mp ht
  rcases le_or_gt 0 t with ht0 | ht0
  · rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp [Finset.sum_range_succ']
    · have hu := uniqueDiffOn_Icc (show x < x + t by linarith)
      have hrem := taylor_mean_remainder_bound (n := n) (a := x) (b := x + t) (x := x + t)
        hp.contDiffOn (right_mem_Icc.mpr (by linarith)) fun y hy ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv hu (hp.contDiffAt.of_le le_rfl) hy]
          exact hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hx_eq (k : ℕ) (hk : k ≤ n) : iteratedDerivWithin k p (Icc x (x + t)) x = iteratedDeriv
        k p x := iteratedDerivWithin_eq_iteratedDeriv hu
          (hp.contDiffAt.of_le (by exact_mod_cast (show k ≤ n + 1 by omega)))
          (left_mem_Icc.mpr (by linarith))
      have htay : taylorWithinEval p n (Icc x (x + t)) x (x + t) = ∑ k ∈ Finset.range (n + 1),
          (((k ! : ℝ)⁻¹ * t ^ k : ℝ) : ℂ) * iteratedDeriv k p x := by
        rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hx_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), add_sub_cancel_left, real_smul]
      rw [htay, add_sub_cancel_left] at hrem; simpa only [abs_of_pos htpos] using hrem
  · let s : ℝ := -t; have hs : 0 < s := neg_pos.mpr ht0
    let g : ℝ → ℂ := fun u ↦ p (x - u)
    have hg : ContDiff ℝ (n + 1) g := hp.comp (contDiff_const.sub contDiff_id)
    have hu := uniqueDiffOn_Icc hs
    have hg_deriv (k : ℕ) (u : ℝ) :
        iteratedDeriv k g u = (-1 : ℂ) ^ k * iteratedDeriv k p (x - u) := by
      have h1 := congrFun (iteratedDeriv_comp_const_sub (n := k) (f := p) (s := x)) u
      simpa only [g, real_smul, ofReal_pow, ofReal_neg, ofReal_one] using h1
    have hrem := taylor_mean_remainder_bound (n := n) (a := (0 : ℝ)) (b := s) (x := s)
      hg.contDiffOn (right_mem_Icc.mpr hs.le) fun u hu' ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le le_rfl) hu', hg_deriv (n
          + 1) u, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hM (x - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
    have h0_eq (k : ℕ) (hk : k ≤ n) : iteratedDerivWithin k g (Icc 0 s) 0 = iteratedDeriv k g 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hu
        (hg.contDiffAt.of_le (by exact_mod_cast (show k ≤ n + 1 by omega)))
        (left_mem_Icc.mpr hs.le)
    have htay : taylorWithinEval g n (Icc 0 s) 0 s = ∑ k ∈ Finset.range (n + 1),
        (((k ! : ℝ)⁻¹ * t ^ k : ℝ) : ℂ) * iteratedDeriv k p x := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h0_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), sub_zero, hg_deriv, sub_zero,
        real_smul]
      have hpowC : ((-1 : ℂ) ^ k) * (s : ℂ) ^ k = (t : ℂ) ^ k := by
        rw [← mul_pow]; congr 1; dsimp [s]; push_cast; ring
      push_cast; linear_combination ((k ! : ℂ)⁻¹ * iteratedDeriv k p x) * hpowC
    have hgs : g s = p (x + t) := by dsimp [g, s]; rw [sub_neg_eq_add]
    rw [htay, hgs, sub_zero] at hrem; simpa only [s, abs_of_neg ht0] using hrem
/-- Third-order `O(h^3)` dispersive modified PDE truncation error for the second-order forward
stencil relative to `c p_x - (c h^2 / 3) p_{xxx}`. -/
theorem advec1Forward2_modifiedPDE_isBigO (c x : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 4 p) : (fun h : ℝ
    ↦ (c : ℂ) * (-3 * p x + 4 * p (x + h) - p (x + 2 * h)) / (2 * (h : ℂ)) - ((c : ℂ) * deriv p x
    - ((c * h ^ 2 / 3 : ℝ) : ℂ) * iteratedDeriv 3 p x)) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 3) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - 2) (b := x + 2)).bddAbove_image
    ((hp.continuous_iteratedDeriv 4 le_rfl).norm.continuousOn)
  have hM' : ∀ y ∈ Icc (x - 2) (x + 2), ‖iteratedDeriv 4 p y‖ ≤ M := fun y hy ↦ hM ⟨y, hy, rfl⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨|c| * (5 / 3) * M, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (a := -1) (b := 1) (by norm_num) (by norm_num)),
    self_mem_nhdsWithin] with h hh1 hh0
  have habs : |h| ≤ 1 := (abs_lt.mpr hh1).le; have hh' := ofReal_ne_zero.mpr hh0
  have hb1 := norm_sub_taylor_sum_le (n := 3) hp x (r := 2) hM' (t := h) (by linarith)
  have hb2 := norm_sub_taylor_sum_le (n := 3) hp x (r := 2) hM' (t := 2 * h)
    (by rw [abs_mul, abs_of_pos two_pos]; linarith)
  let R1 := p (x + h) - ∑ k ∈ Finset.range 4, (((k ! : ℝ)⁻¹ * h ^ k : ℝ) : ℂ) * iteratedDeriv k p x
  let R2 := p (x + 2 * h) - ∑ k ∈ Finset.range 4, (((k ! : ℝ)⁻¹ * (2 * h) ^ k : ℝ) : ℂ) *
    iteratedDeriv k p x
  have hlin : (c : ℂ) * (-3 * p x + 4 * p (x + h) - p (x + 2 * h)) / (2 * (h : ℂ)) - ((c : ℂ) *
    deriv p x - ((c * h ^ 2 / 3 : ℝ) : ℂ) * iteratedDeriv 3 p x) =
      ((c : ℂ) / (2 * (h : ℂ))) * (4 * R1 - R2) := by
    dsimp only [R1, R2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ)! = 6 by decide, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]
    push_cast; field_simp [hh']; ring
  rw [hlin, norm_mul, norm_div, norm_mul, norm_ofNat, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have htri : ‖4 * R1 - R2‖ ≤ 4 * ‖R1‖ + ‖R2‖ := by
    calc ‖4 * R1 - R2‖ ≤ ‖4 * R1‖ + ‖R2‖ := norm_sub_le _ _
      _ = 4 * ‖R1‖ + ‖R2‖ := by rw [norm_mul, norm_ofNat]
  have hR1 : ‖R1‖ ≤ M * |h| ^ 4 / 6 := by simpa [R1, show (3 : ℕ)! = 6 by decide] using hb1
  have hR2 : ‖R2‖ ≤ 16 * M * |h| ^ 4 / 6 := by
    calc ‖R2‖ ≤ M * |2 * h| ^ 4 / (3 ! : ℝ) := hb2
      _ = 16 * M * |h| ^ 4 / 6 := by
          rw [abs_mul, abs_of_pos two_pos, show (3 : ℕ)! = 6 by decide]; push_cast; ring
  have habs_pos : 0 < |h| := abs_pos.mpr hh0
  calc |c| / (2 * |h|) * ‖4 * R1 - R2‖
      ≤ |c| / (2 * |h|) * (4 * (M * |h| ^ 4 / 6) + 16 * M * |h| ^ 4 / 6) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left hR1 (by norm_num)) hR2)) (by positivity)
    _ = |c| * (5 / 3) * M * |h| ^ 3 := by field_simp [habs_pos.ne']; ring
/-- Second-order `O(h^2)` accuracy of the centered first-derivative boundary stencil. -/
theorem advec2_centered_first_stencil_isBigO (x : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 3 p) : (fun h :
    ℝ ↦ (p (x + h) - p (x - h)) / (2 * (h : ℂ)) - deriv p x) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)
    := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - 1) (b := x + 1)).bddAbove_image
    ((hp.continuous_iteratedDeriv 3 le_rfl).norm.continuousOn)
  have hM' : ∀ y ∈ Icc (x - 1) (x + 1), ‖iteratedDeriv 3 p y‖ ≤ M := fun y hy ↦ hM ⟨y, hy, rfl⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨M / 2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (a := -1) (b := 1) (by norm_num) (by norm_num)),
    self_mem_nhdsWithin] with h hh1 hh0
  have habs : |h| ≤ 1 := (abs_lt.mpr hh1).le; have hh' := ofReal_ne_zero.mpr hh0
  have hb1 := norm_sub_taylor_sum_le (n := 2) hp x (r := 1) hM' (t := h) habs
  have hb2 := norm_sub_taylor_sum_le (n := 2) hp x (r := 1) hM' (t := -h) (by rwa [abs_neg])
  let R1 := p (x + h) - ∑ k ∈ Finset.range 3, (((k ! : ℝ)⁻¹ * h ^ k : ℝ) : ℂ) * iteratedDeriv k p x
  let R2 := p (x + -h) - ∑ k ∈ Finset.range 3, (((k ! : ℝ)⁻¹ * (-h) ^ k : ℝ) : ℂ) * iteratedDeriv
    k p x
  have hlin : (p (x + h) - p (x - h)) / (2 * (h : ℂ)) - deriv p x =
      (2 * (h : ℂ))⁻¹ * (R1 - R2) := by
    dsimp only [R1, R2]; rw [show x + -h = x - h by ring]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero,
      pow_one, Nat.cast_one, Nat.cast_ofNat]; push_cast; field_simp [hh']; ring
  rw [hlin, norm_mul, norm_inv, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow]
  have habs_pos : 0 < |h| := abs_pos.mpr hh0
  have hR1 : ‖R1‖ ≤ M * |h| ^ 3 / 2 := by simpa [R1] using hb1
  have hR2 : ‖R2‖ ≤ M * |h| ^ 3 / 2 := by simpa [R2, abs_neg] using hb2
  calc (2 * |h|)⁻¹ * ‖R1 - R2‖
      ≤ (2 * |h|)⁻¹ * (M * |h| ^ 3 / 2 + M * |h| ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le R1 R2).trans (add_le_add hR1 hR2)) (by positivity)
    _ = M / 2 * |h| ^ 2 := by field_simp [habs_pos.ne']; ring
/-- Second-order `O(h^2)` accuracy of the centered second-derivative boundary stencil. -/
theorem advec2_centered_second_stencil_isBigO (x : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ 4 p) : (fun h :
    ℝ ↦ (p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x) =O[𝓝[≠] (0 : ℝ)]
    (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - 1) (b := x + 1)).bddAbove_image
    ((hp.continuous_iteratedDeriv 4 le_rfl).norm.continuousOn)
  have hM' : ∀ y ∈ Icc (x - 1) (x + 1), ‖iteratedDeriv 4 p y‖ ≤ M := fun y hy ↦ hM ⟨y, hy, rfl⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨M / 3, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (a := -1) (b := 1) (by norm_num) (by norm_num)),
    self_mem_nhdsWithin] with h hh1 hh0
  have habs : |h| ≤ 1 := (abs_lt.mpr hh1).le; have hh' := ofReal_ne_zero.mpr hh0
  have hb1 := norm_sub_taylor_sum_le (n := 3) hp x (r := 1) hM' (t := h) habs
  have hb2 := norm_sub_taylor_sum_le (n := 3) hp x (r := 1) hM' (t := -h) (by rwa [abs_neg])
  let R1 := p (x + h) - ∑ k ∈ Finset.range 4, (((k ! : ℝ)⁻¹ * h ^ k : ℝ) : ℂ) * iteratedDeriv k p x
  let R2 := p (x + -h) - ∑ k ∈ Finset.range 4, (((k ! : ℝ)⁻¹ * (-h) ^ k : ℝ) : ℂ) * iteratedDeriv
    k p x
  have hlin : (p (x + h) - 2 * p x + p (x - h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x =
      ((h : ℂ) ^ 2)⁻¹ * (R1 + R2) := by
    dsimp only [R1, R2]; rw [show x + -h = x - h by ring]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ)! = 6 by decide, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]
    push_cast; field_simp [hh']; ring
  rw [hlin, norm_mul, norm_inv, norm_pow, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have habs_pos : 0 < |h| := abs_pos.mpr hh0
  have hR1 : ‖R1‖ ≤ M * |h| ^ 4 / 6 := by simpa [R1, show (3 : ℕ)! = 6 by decide] using hb1
  have hR2 : ‖R2‖ ≤ M * |h| ^ 4 / 6 := by
    simpa [R2, abs_neg, show (3 : ℕ)! = 6 by decide] using hb2
  calc (|h| ^ 2)⁻¹ * ‖R1 + R2‖
      ≤ (|h| ^ 2)⁻¹ * (M * |h| ^ 4 / 6 + M * |h| ^ 4 / 6) :=
        mul_le_mul_of_nonneg_left ((norm_add_le R1 R2).trans (add_le_add hR1 hR2)) (by positivity)
    _ = M / 3 * |h| ^ 2 := by field_simp [habs_pos.ne']; ring

/-! ### 6. Repaired Series Representation and Source Discrepancies -/
/-- Exact Fourier-exponential kernel evaluation for the second-order forward dispersion:
for `0 < h`, `(h / (2π)) ∫_{-π/h}^{π/h} e^{-imkh} e^{-W(k)τ} dk` vanishes for `m < 0` and equals
`e^{-3cτ/(2h)} ∑_{k=0}^{⌊m/2⌋} (4^{m-2k}(-1)^k / ((m-2k)! k!)) (cτ/(2h))^{m-k}` for `m ≥ 0`. -/
theorem integral_exp_neg_mul_exp_neg_advec2Dispersion {c h : ℝ} (hh : 0 < h) (m : ℤ) (τ : ℝ) : ((h
    : ℂ) / (2 * (Real.pi : ℂ))) * (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (x : ℂ) *
    ((-m : ℤ) : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (x : ℂ) * (τ : ℂ))) = if 0 ≤ m then exp
    (-3 * (c : ℂ) * (τ : ℂ) / (2 * (h : ℂ))) * ∑ k ∈ Finset.range (m.toNat / 2 + 1), (4 ^ (m.toNat
    - 2 * k) * (-1 : ℂ) ^ k / (((m.toNat - 2 * k)! : ℂ) * (k ! : ℂ))) * ((c : ℂ) * (τ : ℂ) / (2 *
    (h : ℂ))) ^ (m.toNat - k) else 0 := by
  set C : ℂ := (c : ℂ) * (τ : ℂ) / (2 * (h : ℂ)) with hC_def
  have hh' := ofReal_ne_zero.mpr hh.ne'; have hpi := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hex (x : ℝ) : exp (-advec2Dispersion c h (x : ℂ) * (τ : ℂ)) = exp (-3 * C) * (exp (4 * C *
    exp (I * (x : ℂ) * (h : ℂ))) *
        exp (-C * exp (2 * I * (x : ℂ) * (h : ℂ)))) := by
    rw [advec2Dispersion_apply, hC_def, ← exp_add, ← exp_add]; congr 1; field_simp [hh']; ring
  let F (k : ℕ) (x : ℝ) : ℂ := ((-C) ^ k / (k ! : ℂ)) * (exp (I * (x : ℂ) * (((-m + 2 * (k : ℤ) :
    ℤ) : ℂ)) * (h : ℂ)) * exp (4 * C * exp (I * (x : ℂ) * (h : ℂ))))
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) (μ := volume) (a
    := -(Real.pi / h)) (b := Real.pi / h) (f := fun x : ℝ ↦ (exp (I * (x : ℂ) * ((-m : ℤ) : ℂ) *
    (h : ℂ)) * exp (4 * C * exp (I * (x : ℂ) * (h : ℂ)))) * exp (-C * exp (2 * I * (x : ℂ) * (h :
    ℂ)))) (fun k _ ↦ (‖-C‖ ^ k / (k ! : ℝ)) * Real.exp (‖4 * C‖))
    (fun k ↦ (by dsimp only [F]; fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun x _ ↦ by
      have h1 := norm_exp_I_mul_add_mul_I x 0 h (-m + 2 * (k : ℤ))
      have h2 := norm_exp_I_mul_add_mul_I x 0 h 1
      simp only [ofReal_zero, zero_mul, add_zero, neg_zero, Real.exp_zero, Int.cast_one, mul_one]
        at h1 h2
      dsimp only [F]; rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, h1,
        one_mul, norm_exp]
      have hre : (4 * C * exp (I * (x : ℂ) * (h : ℂ))).re ≤ ‖4 * C‖ :=
        (re_le_norm _).trans_eq (by rw [norm_mul, h2, mul_one])
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity))
    (ae_of_all _ fun _ _ ↦ (Real.summable_pow_div_factorial ‖-C‖).mul_right _)
    intervalIntegrable_const
    (ae_of_all _ fun x _ ↦ by
      have hs := NormedSpace.expSeries_div_hasSum_exp (-C * exp (2 * I * (x : ℂ) * (h : ℂ)))
      rw [← exp_eq_exp_ℂ] at hs
      refine (hs.mul_left (exp (I * (x : ℂ) * ((-m : ℤ) : ℂ) * (h : ℂ)) * exp (4 * C * exp (I * (x
        : ℂ) * (h : ℂ))))).congr_fun fun k ↦ ?_
      have hadd : exp (I * (x : ℂ) * ((-m : ℤ) : ℂ) * (h : ℂ)) * exp ((k : ℂ) * (2 * I * (x : ℂ) *
        (h : ℂ))) =
          exp (I * (x : ℂ) * (((-m + 2 * (k : ℤ) : ℤ) : ℂ)) * (h : ℂ)) := by
        rw [← exp_add]; congr 1; push_cast; ring
      change ((-C) ^ k / (k ! : ℂ)) * (exp (I * (x : ℂ) * (((-m + 2 * (k : ℤ) : ℤ) : ℂ)) * (h :
        ℂ)) * exp (4 * C * exp (I * (x : ℂ) * (h : ℂ)))) = _
      rw [mul_pow, ← exp_nat_mul]
      linear_combination -((-C) ^ k / (k ! : ℂ)) * exp (4 * C * exp (I * (x : ℂ) * (h : ℂ))) *
        hadd)
  have hev (k : ℕ) : ((h : ℂ) / (2 * (Real.pi : ℂ))) * (∫ x : ℝ in (-(Real.pi / h))..(Real.pi /
    h), F k x) = if 2 * (k : ℤ) ≤ m then (4 ^ (m.toNat - 2 * k) * (-1 : ℂ) ^ k /
        (((m.toNat - 2 * k)! : ℂ) * (k ! : ℂ))) * C ^ (m.toNat - k) else 0 := by
    simp only [F, intervalIntegral.integral_const_mul, integral_exp_int_mul_mul_exp_exp hh (-m + 2
      * (k : ℤ)) (4 * C)]
    split_ifs with h1 h2 h2
    · have hnat : (-(-m + 2 * (k : ℤ))).toNat = m.toNat - 2 * k := by omega
      have hpow : C ^ (m.toNat - 2 * k) * C ^ k = C ^ (m.toNat - k) := by
        rw [← pow_add]; congr 1; omega
      have hf1 : ((m.toNat - 2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      clear_value C
      rw [hnat, mul_pow, show (-C) ^ k = (-1 : ℂ) ^ k * C ^ k by rw [← mul_pow]; ring_nf]
      field_simp [hh', hpi, hf1, hf2]
      rw [mul_comm (C ^ k), hpow]
    · omega
    · omega
    · simp
  have hsum_scaled := hsum.mul_left ((h : ℂ) / (2 * (Real.pi : ℂ)))
  have hlhs : ((h : ℂ) / (2 * (Real.pi : ℂ))) * (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), exp
    (I * (x : ℂ) * ((-m : ℤ) : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (x : ℂ) * (τ : ℂ))) =
    exp (-3 * C) * (((h : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
    (exp (I * (x : ℂ) * ((-m : ℤ) : ℂ) * (h : ℂ)) * exp (4 * C * exp (I * (x : ℂ) * (h : ℂ)))) *
            exp (-C * exp (2 * I * (x : ℂ) * (h : ℂ)))) := by
    have hpt (x : ℝ) : exp (I * (x : ℂ) * ((-m : ℤ) : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h
      (x : ℂ) * (τ : ℂ)) = exp (-3 * C) * ((exp (I * (x : ℂ) * ((-m : ℤ) : ℂ) * (h : ℂ)) * exp (4
      * C * exp (I * (x : ℂ) * (h : ℂ)))) *
            exp (-C * exp (2 * I * (x : ℂ) * (h : ℂ)))) := by rw [hex]; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ hpt x, intervalIntegral.integral_const_mul]; ring
  rw [hlhs, show -3 * C = -3 * (c : ℂ) * (τ : ℂ) / (2 * (h : ℂ)) by rw [hC_def]; ring]
  split_ifs with hm
  · congr 1
    have hfin : HasSum (fun k ↦ ((h : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x : ℝ in (-(Real.pi /
      h))..(Real.pi / h), F k x) (∑ k ∈ Finset.range (m.toNat / 2 + 1), (4 ^ (m.toNat - 2 * k) *
      (-1 : ℂ) ^ k /
          (((m.toNat - 2 * k)! : ℂ) * (k ! : ℂ))) * C ^ (m.toNat - k)) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · refine tendsto_atTop_of_eventually_const (i₀ := m.toNat / 2 + 1) fun s hs ↦ ?_
        rw [← Finset.sum_subset (Finset.range_mono hs)]
        · exact Finset.sum_congr rfl fun k hk ↦ (hev k).trans
            (ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega))
        · intro k _ hkn; rw [hev k, ite_eq_right_iff.mpr (by
            have : m.toNat / 2 + 1 ≤ k := by simpa [Finset.mem_range] using hkn
            omega)]
      · exact (summable_of_ne_finset_zero (s := Finset.range (m.toNat / 2 + 1)) fun k hk ↦ by
          rw [hev k, ite_eq_right_iff.mpr (by
            have : m.toNat / 2 + 1 ≤ k := by simpa [Finset.mem_range] using hk
            omega)]).norm
    exact hsum_scaled.unique hfin
  · have hzero : HasSum (fun k ↦ ((h : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x : ℝ in (-(Real.pi /
      h))..(Real.pi / h), F k x) 0 :=
      hasSum_zero.congr_fun fun k ↦ (hev k).trans (ite_eq_right_iff.mpr (by omega))
    rw [hsum_scaled.unique hzero, mul_zero]
/-- Repaired initial-condition finite series for the second-order forward semidiscretization
(correcting the printed exponent `m - 2 k` to `m - k`). -/
def advec2SeriesIC (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (n : ℤ) (T : ℝ) : ℂ := exp (-3 * (c : ℂ) * (T :
    ℂ) / (2 * (h : ℂ))) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1), (∑ k ∈ Finset.range (m / 2
    + 1), (4 ^ (m - 2 * k) * (-1 : ℂ) ^ k / (((m - 2 * k)! : ℂ) * (k ! : ℂ))) * ((c : ℂ) * (T : ℂ)
    / (2 * (h : ℂ))) ^ (m - k)) * phi (n + (m : ℤ))
/-- Definitional formula for `advec2SeriesIC`. -/
theorem advec2SeriesIC_def (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) : advec2SeriesIC c h N phi = fun (n :
    ℤ) (T : ℝ) ↦ exp (-3 * (c : ℂ) * (T : ℂ) / (2 * (h : ℂ))) * ∑ m ∈ Finset.range (((N : ℤ) -
    n).toNat + 1), (∑ k ∈ Finset.range (m / 2 + 1), (4 ^ (m - 2 * k) * (-1 : ℂ) ^ k / (((m - 2 *
    k)! : ℂ) * (k ! : ℂ))) * ((c : ℂ) * (T : ℂ) / (2 * (h : ℂ))) ^ (m - k)) * phi (n + (m : ℤ))
    := by rfl
/-- Evaluation of `advec2SeriesIC`. -/
@[simp, grind =] theorem advec2SeriesIC_apply (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (n : ℤ) (T : ℝ) :
    advec2SeriesIC c h N phi n T = exp (-3 * (c : ℂ) * (T : ℂ) / (2 * (h : ℂ))) * ∑ m ∈
    Finset.range (((N : ℤ) - n).toNat + 1), (∑ k ∈ Finset.range (m / 2 + 1), (4 ^ (m - 2 * k) *
    (-1 : ℂ) ^ k / (((m - 2 * k)! : ℂ) * (k ! : ℂ))) * ((c : ℂ) * (T : ℂ) / (2 * (h : ℂ))) ^ (m -
    k)) * phi (n + (m : ℤ)) := by rfl
/-- Repaired boundary-convolution functional `B_j(n, T, v)` (prefactor `c / (2 h)` without stray
factor `a`, exponent `(N - j - n) - k`, and vanishing for `N < n + j`). -/
def advec2BoundaryB (c h : ℝ) (N : ℕ) (j : ℤ) (n : ℤ) (T : ℝ) (v : ℝ → ℂ) : ℂ := if n + j ≤ (N :
    ℤ) then ((c : ℂ) / (2 * (h : ℂ))) * ∑ k ∈ Finset.range (((N : ℤ) - j - n).toNat / 2 + 1), (4 ^
    (((N : ℤ) - j - n).toNat - 2 * k) * (-1 : ℂ) ^ k / (((((N : ℤ) - j - n).toNat - 2 * k)! : ℂ) *
    (k ! : ℂ))) * ∫ t in (0 : ℝ)..T, exp (-3 * (c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) * ((c
    : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) ^ (((N : ℤ) - j - n).toNat - k) * v t else 0
/-- Definitional formula for `advec2BoundaryB`. -/
theorem advec2BoundaryB_def (c h : ℝ) (N : ℕ) (j : ℤ) : advec2BoundaryB c h N j = fun (n : ℤ) (T :
    ℝ) (v : ℝ → ℂ) ↦ if n + j ≤ (N : ℤ) then ((c : ℂ) / (2 * (h : ℂ))) * ∑ k ∈ Finset.range (((N :
    ℤ) - j - n).toNat / 2 + 1), (4 ^ (((N : ℤ) - j - n).toNat - 2 * k) * (-1 : ℂ) ^ k / (((((N :
    ℤ) - j - n).toNat - 2 * k)! : ℂ) * (k ! : ℂ))) * ∫ t in (0 : ℝ)..T, exp (-3 * (c : ℂ) * ((T -
    t : ℝ) : ℂ) / (2 * (h : ℂ))) * ((c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) ^ (((N : ℤ) - j -
    n).toNat - k) * v t else 0 := by rfl
/-- Evaluation of `advec2BoundaryB`. -/
@[simp, grind =] theorem advec2BoundaryB_apply (c h : ℝ) (N : ℕ) (j : ℤ) (n : ℤ) (T : ℝ) (v : ℝ →
    ℂ) : advec2BoundaryB c h N j n T v = if n + j ≤ (N : ℤ) then ((c : ℂ) / (2 * (h : ℂ))) * ∑ k ∈
    Finset.range (((N : ℤ) - j - n).toNat / 2 + 1), (4 ^ (((N : ℤ) - j - n).toNat - 2 * k) * (-1 :
    ℂ) ^ k / (((((N : ℤ) - j - n).toNat - 2 * k)! : ℂ) * (k ! : ℂ))) * ∫ t in (0 : ℝ)..T, exp (-3
    * (c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) * ((c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ)))
    ^ (((N : ℤ) - j - n).toNat - k) * v t else 0 := by rfl
/-- At the right-most interior node `n = N`, `B_1(N, T, v) = 0`. -/
theorem advec2BoundaryB_one_at_N (c h : ℝ) (N : ℕ) (T : ℝ) (v : ℝ → ℂ) : advec2BoundaryB c h N 1
    (N : ℤ) T v = 0 := by
  rw [advec2BoundaryB_apply, ite_eq_right_iff.mpr (by omega)]
/-- Repaired combined series-and-convolution solution for the second-order forward stencil. -/
def advec2SeriesSol (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) : ℂ :=
    advec2SeriesIC c h N phi n T + 3 * advec2BoundaryB c h N 0 n T v₀ - advec2BoundaryB c h N 1 n
    T v₀ - ((h : ℂ) / (c : ℂ)) * advec2BoundaryB c h N 0 n T dv₀ - ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^
    2)) * advec2BoundaryB c h N 0 n T ddv₀
/-- Definitional formula for `advec2SeriesSol`. -/
theorem advec2SeriesSol_def (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ → ℂ) :
    advec2SeriesSol c h N phi v₀ dv₀ ddv₀ = fun (n : ℤ) (T : ℝ) ↦ advec2SeriesIC c h N phi n T + 3
    * advec2BoundaryB c h N 0 n T v₀ - advec2BoundaryB c h N 1 n T v₀ - ((h : ℂ) / (c : ℂ)) *
    advec2BoundaryB c h N 0 n T dv₀ - ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) * advec2BoundaryB c h N 0
    n T ddv₀ := by rfl
/-- Evaluation of `advec2SeriesSol`. -/
@[simp, grind =] theorem advec2SeriesSol_apply (c h : ℝ) (N : ℕ) (phi : ℤ → ℂ) (v₀ dv₀ ddv₀ : ℝ →
    ℂ) (n : ℤ) (T : ℝ) : advec2SeriesSol c h N phi v₀ dv₀ ddv₀ n T = advec2SeriesIC c h N phi n T
    + 3 * advec2BoundaryB c h N 0 n T v₀ - advec2BoundaryB c h N 1 n T v₀ - ((h : ℂ) / (c : ℂ)) *
    advec2BoundaryB c h N 0 n T dv₀ - ((h : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) * advec2BoundaryB c h N 0
    n T ddv₀ := by rfl
/-- Exact evaluation of the initial-condition SD-UTM integral as `advec2SeriesIC`. -/
theorem advec1Forward2SDUTM_ic_eq_series {c h : ℝ} (hh : 0 < h) {N : ℕ} (phi : ℤ → ℂ) {n : ℤ} (hn0
    : 0 ≤ n) (hnN : n ≤ (N : ℤ)) (T : ℝ) : (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi /
    h))..(Real.pi / h), exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ)
    * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ)) = advec2SeriesIC c h N phi n T := by
  let G (m : ℤ) (k : ℝ) := exp (I * (k : ℂ) * ((-(m - n) : ℤ) : ℂ) * (h : ℂ)) * exp
    (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) * phi m
  have hint_eq (k : ℝ) : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k :
    ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k : ℂ) =
      (h : ℂ) * ∑ m ∈ Finset.Icc (0 : ℤ) (N : ℤ), G m k := by
    rw [sdFourier_apply]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [G]
    linear_combination (h : ℂ) * exp (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) * phi m *
      (by rw [← exp_add]; congr 1; push_cast; ring : exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) *
        exp (-I * (k : ℂ) * (m : ℂ) * (h : ℂ)) = exp (I * (k : ℂ) * ((-(m - n) : ℤ) : ℂ) * (h :
          ℂ)))
  rw [intervalIntegral.integral_congr fun k _ ↦ hint_eq k, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ ↦ Continuous.intervalIntegrable
      (by dsimp [G]; fun_prop) _ _), ← mul_assoc, ← div_eq_inv_mul, Finset.mul_sum]
  simp_rw [G, intervalIntegral.integral_mul_const, ← mul_assoc,
    integral_exp_neg_mul_exp_neg_advec2Dispersion (c := c) hh (_ - n) T, ite_mul, zero_mul, ←
    Finset.sum_filter]
  rw [advec2SeriesIC_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ (m - n).toNat) ?_ ?_ (fun j hj ↦ ⟨n + (j : ℤ), ?_, ?_⟩) (fun m
    hm ↦ ?_) <;> simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · omega
  · rw [show n + ((m - n).toNat : ℤ) = m by omega]; ring
/-- Exact evaluation of the boundary spectral integral as `advec2BoundaryB`. -/
theorem advec2BoundaryB_eq_integral {c L : ℝ} (hL : 0 < L) {N : ℕ} (j n : ℤ) {T : ℝ} {v : ℝ → ℂ}
    (hv : IntervalIntegrable v volume 0 T) : ((c : ℂ) / (4 * (Real.pi : ℂ))) * (∫ k : ℝ in
    (-(Real.pi / meshStep L N))..(Real.pi / meshStep L N), exp (I * (k : ℂ) * ((n : ℂ) * (meshStep
    L N : ℂ) - (L : ℂ) + (meshStep L N : ℂ) + (j : ℂ) * (meshStep L N : ℂ))) * exp
    (-advec2Dispersion c (meshStep L N) (k : ℂ) * (T : ℂ)) * timeTransform v (advec2Dispersion c
    (meshStep L N) (k : ℂ)) 0 T) = advec2BoundaryB c (meshStep L N) N j n T v := by
  let h := meshStep L N; have hh : 0 < h := meshStep_pos hL N
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have h1 := intCast_add_one_mul_ofReal_meshStep L N; push_cast at h1
  let d : ℤ := (N : ℤ) - j - n
  have hex (k : ℝ) : I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ) + (j : ℂ) * (h : ℂ)) =
      I * (k : ℂ) * ((-d : ℤ) : ℂ) * (h : ℂ) := by
    dsimp only [d, h]; push_cast; linear_combination I * (k : ℂ) * h1
  change ((c : ℂ) / (4 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I *
    (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ) + (j : ℂ) * (h : ℂ))) * exp
    (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) * timeTransform v (advec2Dispersion c h (k : ℂ)) 0
    T) = advec2BoundaryB c h N j n T v
  simp_rw [hex]
  rw [integral_exp_mul_timeTransform_swap_advec2 c h (-d) T hv, ←
    intervalIntegral.integral_const_mul]
  have hfac : (c : ℂ) / (4 * (Real.pi : ℂ)) =
      ((c : ℂ) / (2 * (h : ℂ))) * ((h : ℂ) / (2 * (Real.pi : ℂ))) := by field_simp [hh']; ring
  have hker (t : ℝ) : ((c : ℂ) / (4 * (Real.pi : ℂ))) * ((∫ k : ℝ in (-(Real.pi / h))..(Real.pi /
    h), exp (I * (k : ℂ) * ((-d : ℤ) : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ) * ((T -
    t : ℝ) : ℂ))) * v t) = ((c : ℂ) / (2 * (h : ℂ))) * ((if 0 ≤ d then exp (-3 * (c : ℂ) * ((T - t
    : ℝ) : ℂ) / (2 * (h : ℂ))) * ∑ k ∈ Finset.range (d.toNat / 2 + 1), (4 ^ (d.toNat - 2 * k) *
    (-1 : ℂ) ^ k / (((d.toNat - 2 * k)! : ℂ) * (k ! : ℂ))) *
            ((c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) ^ (d.toNat - k) else 0) * v t) := by
    rw [hfac, mul_assoc, ← mul_assoc ((h : ℂ) / (2 * (Real.pi : ℂ))),
      integral_exp_neg_mul_exp_neg_advec2Dispersion (c := c) hh d (T - t)]
  rw [intervalIntegral.integral_congr fun t _ ↦ hker t, advec2BoundaryB_apply]
  by_cases hle : n + j ≤ (N : ℤ)
  · have hd : 0 ≤ d := by dsimp [d]; omega
    simp only [hd, hle, ↓reduceIte, d]; rw [intervalIntegral.integral_const_mul]; congr 1
    have hpt (t : ℝ) : exp (-3 * (c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) * (∑ k ∈
      Finset.range (((N : ℤ) - j - n).toNat / 2 + 1), (4 ^ (((N : ℤ) - j - n).toNat - 2 * k) * (-1
      : ℂ) ^ k / (((((N : ℤ) - j - n).toNat - 2 * k)! : ℂ) * (k ! : ℂ))) * ((c : ℂ) * ((T - t : ℝ)
      : ℂ) / (2 * (h : ℂ))) ^ (((N : ℤ) - j - n).toNat - k)) * v t = ∑ k ∈ Finset.range (((N : ℤ)
      - j - n).toNat / 2 + 1), (4 ^ (((N : ℤ) - j - n).toNat - 2 * k) * (-1 : ℂ) ^ k / (((((N : ℤ)
      - j - n).toNat - 2 * k)! : ℂ) * (k ! : ℂ))) * (exp (-3 * (c : ℂ) * ((T - t : ℝ) : ℂ) / (2 *
      (h : ℂ))) * ((c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) ^
              (((N : ℤ) - j - n).toNat - k) * v t) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    · intro k _
      have hc_ker : Continuous fun t : ℝ ↦ exp (-3 * (c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) *
        ((c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) ^ (((N : ℤ) - j - n).toNat - k) := by fun_prop
      exact (hv.continuousOn_mul hc_ker.continuousOn).const_mul _
  · have hd : ¬ (0 ≤ d) := by dsimp [d]; omega
    simp [hd, hle]
/-- Equivalence between `advec1Forward2SDUTM` and the repaired series `advec2SeriesSol`. -/
theorem advec1Forward2SDUTM_eq_series {c L : ℝ} (hL : 0 < L) {N : ℕ} (phi : ℤ → ℂ) {v₀ dv₀ ddv₀ :
    ℝ → ℂ} {T : ℝ} (hv₀ : IntervalIntegrable v₀ volume 0 T) (hdv₀ : IntervalIntegrable dv₀ volume
    0 T) (hddv₀ : IntervalIntegrable ddv₀ volume 0 T) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N :
    ℤ)) : advec1Forward2SDUTM c L N phi v₀ dv₀ ddv₀ n T = advec2SeriesSol c (meshStep L N) N phi
    v₀ dv₀ ddv₀ n T := by
  let h := meshStep L N; let W := advec2Dispersion c h; have hn' := Finset.mem_Icc.mp hn
  rw [advec1Forward2SDUTM_apply, advec2SeriesSol_apply]; dsimp only
  rw [advec1Forward2SDUTM_ic_eq_series (c := c) (meshStep_pos hL N) phi hn'.1 hn'.2 T]
  have hW_hol := differentiable_advec2Dispersion c h
  have ht0 := (differentiable_timeTransform_comp (v := v₀) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  have ht1 := (differentiable_timeTransform_comp (v := dv₀) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  have ht2 := (differentiable_timeTransform_comp (v := ddv₀) (t₀ := 0) (T := T)
    hW_hol).continuous.comp continuous_ofReal
  let ph0 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (-W (k : ℂ)
    * (T : ℂ))
  let ph1 (k : ℝ) := exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ) + ((1 : ℤ) : ℂ) *
    (h : ℂ))) * exp (-W (k : ℂ) * (T : ℂ))
  have hB0_v := advec2BoundaryB_eq_integral (c := c) hL (N := N) 0 n hv₀
  have hB1_v := advec2BoundaryB_eq_integral (c := c) hL (N := N) 1 n hv₀
  have hB0_dv := advec2BoundaryB_eq_integral (c := c) hL (N := N) 0 n hdv₀
  have hB0_ddv := advec2BoundaryB_eq_integral (c := c) hL (N := N) 0 n hddv₀
  simp only [Int.cast_zero, zero_mul, add_zero] at hB0_v hB0_dv hB0_ddv
  have h1_split : ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), ph0 k * (((3 - exp (I * (k : ℂ) * (h
    : ℂ))) / 2) * timeTransform v₀ (W (k : ℂ)) 0 T) = (3 / 2 : ℂ) * (∫ k : ℝ in (-(Real.pi /
    h))..(Real.pi / h), ph0 k * timeTransform v₀ (W (k : ℂ)) 0 T) - (2 : ℂ)⁻¹ * (∫ k : ℝ in
    (-(Real.pi / h))..(Real.pi / h),
        ph1 k * timeTransform v₀ (W (k : ℂ)) 0 T) := by
    have ha : Continuous fun k : ℝ ↦ (3 / 2 : ℂ) * (ph0 k * timeTransform v₀ (W (k : ℂ)) 0 T) := by
      dsimp only [ph0]; fun_prop
    have hb : Continuous fun k : ℝ ↦ (2 : ℂ)⁻¹ * (ph1 k * timeTransform v₀ (W (k : ℂ)) 0 T) := by
      dsimp only [ph1]; fun_prop
    have hpt (k : ℝ) : ph0 k * (((3 - exp (I * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k :
      ℂ)) 0 T) = (3 / 2 : ℂ) * (ph0 k * timeTransform v₀ (W (k : ℂ)) 0 T) -
        (2 : ℂ)⁻¹ * (ph1 k * timeTransform v₀ (W (k : ℂ)) 0 T) := by
      dsimp only [ph0, ph1]
      have hex : exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) * exp (I * (k : ℂ) *
        (h : ℂ)) = exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ) +
            ((1 : ℤ) : ℂ) * (h : ℂ))) := by rw [← exp_add]; congr 1; push_cast; ring
      linear_combination -(2 : ℂ)⁻¹ * exp (-W (k : ℂ) * (T : ℂ)) * timeTransform v₀ (W (k : ℂ)) 0
        T * hex
    rw [intervalIntegral.integral_congr fun k _ ↦ hpt k, intervalIntegral.integral_sub
      (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h2_split : ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), ph0 k * (((h : ℂ) / (2 * (c : ℂ))) *
    timeTransform dv₀ (W (k : ℂ)) 0 T + ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W
    (k : ℂ)) 0 T) = ((h : ℂ) / (2 * (c : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), ph0 k
    * timeTransform dv₀ (W (k : ℂ)) 0 T) + ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * (∫ k : ℝ in
    (-(Real.pi / h))..(Real.pi / h),
        ph0 k * timeTransform ddv₀ (W (k : ℂ)) 0 T) := by
    have ha : Continuous fun k : ℝ ↦
        ((h : ℂ) / (2 * (c : ℂ))) * (ph0 k * timeTransform dv₀ (W (k : ℂ)) 0 T) := by
      dsimp only [ph0]; fun_prop
    have hb : Continuous fun k : ℝ ↦
        ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * (ph0 k * timeTransform ddv₀ (W (k : ℂ)) 0 T) := by
      dsimp only [ph0]; fun_prop
    have hpt (k : ℝ) : ph0 k * (((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T +
      ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * timeTransform ddv₀ (W (k : ℂ)) 0 T) = ((h : ℂ) / (2 * (c
      : ℂ))) * (ph0 k * timeTransform dv₀ (W (k : ℂ)) 0 T) +
        ((h : ℂ) ^ 2 / (4 * (c : ℂ) ^ 2)) * (ph0 k * timeTransform ddv₀ (W (k : ℂ)) 0 T) := by ring
    rw [intervalIntegral.integral_congr fun k _ ↦ hpt k, intervalIntegral.integral_add
      (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change advec2SeriesIC c h N phi n T + ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi /
    h))..(Real.pi / h), ph0 k * (((3 - exp (I * (k : ℂ) * (h : ℂ))) / 2) * timeTransform v₀ (W (k
    : ℂ)) 0 T)) - ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
    ph0 k * (((h : ℂ) / (2 * (c : ℂ))) * timeTransform dv₀ (W (k : ℂ)) 0 T + ((h : ℂ) ^ 2 / (4 *
    (c : ℂ) ^ 2)) * timeTransform ddv₀ (W (k : ℂ)) 0 T)) = _
  rw [h1_split, h2_split]
  dsimp only [ph0, ph1, W, h] at hB0_v hB1_v hB0_dv hB0_ddv ⊢
  linear_combination 3 * hB0_v - hB1_v - ((meshStep L N : ℂ) / (c : ℂ)) * hB0_dv - ((meshStep L N
    : ℂ) ^ 2 / (2 * (c : ℂ) ^ 2)) * hB0_ddv
/-- Counterexample refuting the printed exponent `m - 2 k` in the initial-condition series
formula: at `c = 2`, `h = 1`, `N = 2`, `T = 2`, `n = 0`, `phi = fun m ↦ if m = 2 then 1 else 0`,
the exact integral equals `30 * exp (-6)` while the printed formula gives `31 * exp (-6)`. -/
theorem erratum_IC_soln_advec_forward2 :
    let c : ℝ := 2; let h : ℝ := 1; let N : ℕ := 2; let T : ℝ := 2; let n : ℤ := 0
    let phi : ℤ → ℂ := fun m ↦ if m = 2 then 1 else 0
    let printedIC : ℂ := exp (-3 * (c : ℂ) * (T : ℂ) / (2 * (h : ℂ))) * ∑ m ∈ Finset.range (((N :
      ℤ) - n).toNat + 1), (∑ k ∈ Finset.range (m / 2 + 1), (4 ^ (m - 2 * k) * (-1 : ℂ) ^ k / (((m
      - 2 * k)! : ℂ) * (k ! : ℂ))) * ((c : ℂ) * (T : ℂ) / (2 * (h : ℂ))) ^ (m - 2 * k)) * phi (n +
      (m : ℤ))
    (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n :
      ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) * sdFourier h 0 (N : ℤ) phi (k
      : ℂ)) = 30 * exp (-6) ∧
    printedIC = 31 * exp (-6) ∧
    (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k : ℂ) * (n :
      ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) *
        sdFourier h 0 (N : ℤ) phi (k : ℂ)) ≠ printedIC := by
  intro c h N T n phi printedIC
  have h2nat : (((2 : ℕ) : ℤ) - (0 : ℤ)).toNat + 1 = 3 := by decide
  have hexact : (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
    ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec2Dispersion c h (k : ℂ) * (T : ℂ)) *
        sdFourier h 0 (N : ℤ) phi (k : ℂ)) = 30 * exp (-6) := by
    rw [advec1Forward2SDUTM_ic_eq_series (c := c) (h := h) one_pos phi le_rfl (by omega) T,
      advec2SeriesIC_apply]
    dsimp only [c, h, N, T, n, phi]; rw [h2nat]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.factorial]; ring
  have hprint : printedIC = 31 * exp (-6) := by
    dsimp only [printedIC, c, h, N, T, n, phi]; rw [h2nat]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.factorial]; ring
  refine ⟨hexact, hprint, ?_⟩
  rw [hexact, hprint]; intro heq
  exact Complex.exp_ne_zero (-6 : ℂ) (by linear_combination -heq)
/-- Counterexample refuting the printed boundary-convolution formula (with `a = 1` and exponent
`N - j - n - 2 k`): at `c = 2`, `L = 3`, `N = 2` (`h = 1`), `T = 2`, `n = 0`, `j = 0`, `v = 1`,
the printed formula strictly disagrees with the exact integral `B_0(0, 2, 1)`. -/
theorem erratum_BC_soln_advec_forward2 :
    let c : ℝ := 2; let L : ℝ := 3; let N : ℕ := 2; let h : ℝ := meshStep L N
    let T : ℝ := 2; let n : ℤ := 0; let j : ℤ := 0; let v : ℝ → ℂ := fun _ ↦ 1
    let printedBC : ℂ := ((c : ℂ) / (2 * (h : ℂ))) * ∑ k ∈ Finset.range (((N : ℤ) - j - n).toNat /
      2 + 1), (4 ^ (((N : ℤ) - j - n).toNat - 2 * k) * (-1 : ℂ) ^ k / (((((N : ℤ) - j - n).toNat -
      2 * k)! : ℂ) * (k ! : ℂ))) * ∫ t in (0 : ℝ)..T, exp (-3 * (c : ℂ) * ((T - t : ℝ) : ℂ) / (2 *
      (h : ℂ))) * ((c : ℂ) * ((T - t : ℝ) : ℂ) / (2 * (h : ℂ))) ^ (((N : ℤ) - j - n).toNat - 2 *
      k) * v t
    ((c : ℂ) / (4 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h), exp (I * (k :
      ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ) + (j : ℂ) * (h : ℂ))) * exp (-advec2Dispersion c
      h (k : ℂ) * (T : ℂ)) *
        timeTransform v (advec2Dispersion c h (k : ℂ)) 0 T) ≠ printedBC := by
  intro c L N h T n j v printedBC
  have hh1 : meshStep L N = 1 := by simp [meshStep_apply, L, N]; norm_num
  have h2nat : (((2 : ℕ) : ℤ) - (0 : ℤ) - (0 : ℤ)).toNat / 2 + 1 = 2 := by decide
  have h2val : (((2 : ℕ) : ℤ) - (0 : ℤ) - (0 : ℤ)).toNat = 2 := by decide
  rw [advec2BoundaryB_eq_integral (c := c) (L := L) (by norm_num : (0 : ℝ) < L) (N := N) j n
    (intervalIntegrable_const (c := (1 : ℂ))), advec2BoundaryB_apply]
  rw [ite_eq_left_iff.mpr fun h' ↦ absurd (by norm_num [n, j, N] : n + j ≤ (N : ℤ)) h']
  intro heq; dsimp only [printedBC, h] at heq
  rw [hh1] at heq; dsimp only [c, N, T, n, j, v] at heq; rw [h2nat, h2val] at heq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at heq
  norm_num [Nat.factorial] at heq
  have hnorm1 : ∀ t : ℝ, exp (-(6 * (2 - (t : ℂ))) / 2) * (2 - (t : ℂ)) =
      exp (-3 * ((2 - t : ℝ) : ℂ)) * ((2 - t : ℝ) : ℂ) := fun t ↦ by
    push_cast; congr 2; ring
  have hnorm2 : ∀ t : ℝ, exp (-(6 * (2 - (t : ℂ))) / 2) = exp (-3 * ((2 - t : ℝ) : ℂ)) :=
    fun t ↦ by push_cast; congr 1; ring
  simp_rw [hnorm1, hnorm2] at heq
  have hdiff : ∫ t in (0 : ℝ)..2,
      exp (-3 * ((2 - t : ℝ) : ℂ)) * (((2 - t : ℝ) : ℂ) - 1) = 0 := by
    have hc1 : Continuous fun t : ℝ ↦ exp (-3 * ((2 - t : ℝ) : ℂ)) * ((2 - t : ℝ) : ℂ) := by
      fun_prop
    have hc2 : Continuous fun t : ℝ ↦ exp (-3 * ((2 - t : ℝ) : ℂ)) := by fun_prop
    have hpt (t : ℝ) : exp (-3 * ((2 - t : ℝ) : ℂ)) * (((2 - t : ℝ) : ℂ) - 1) =
        exp (-3 * ((2 - t : ℝ) : ℂ)) * ((2 - t : ℝ) : ℂ) - exp (-3 * ((2 - t : ℝ) : ℂ)) := by ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_sub
      (hc1.intervalIntegrable 0 2) (hc2.intervalIntegrable 0 2)]
    linear_combination heq
  have hF : ∀ t ∈ uIcc (0 : ℝ) 2, HasDerivAt (fun s : ℝ ↦ exp (-3 * ((2 - s : ℝ) : ℂ)) * ((((2 - s
    : ℝ) : ℂ) / 3) - (2 / 9 : ℂ)))
      (exp (-3 * ((2 - t : ℝ) : ℂ)) * (((2 - t : ℝ) : ℂ) - 1)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -3 * ((2 - s : ℝ) : ℂ)) 3 t := by
      simpa using (((hasDerivAt_const (t : ℂ) (2 : ℂ)).sub (hasDerivAt_id (t : ℂ))).const_mul (-3
        : ℂ)).comp_ofReal
    have hpoly : HasDerivAt (fun s : ℝ ↦ (((2 - s : ℝ) : ℂ) / 3) - (2 / 9 : ℂ)) (-1 / 3) t := by
      simpa using ((((hasDerivAt_const (t : ℂ) (2 : ℂ)).sub (hasDerivAt_id (t : ℂ))).div_const (3
        : ℂ)).sub_const (2 / 9 : ℂ)).comp_ofReal
    exact ((hlin.cexp).fun_mul hpoly).congr_deriv (by ring)
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 2)
  rw [hdiff] at hval
  have hre := congrArg Complex.re hval
  rw [show (-3 : ℂ) * ((2 - 0 : ℝ) : ℂ) = ((-6 : ℝ) : ℂ) by push_cast; norm_num, ← ofReal_exp]
    at hre
  simp only [sub_self, sub_zero, ofReal_zero, mul_zero, exp_zero, one_mul, zero_div, zero_sub,
    zero_re, sub_re, mul_re, ofReal_re, ofReal_im, div_ofNat_re, re_ofNat, neg_re] at hre
  linarith [Real.exp_pos (-6)]

end
end Papers.arxiv_2112_01631
end

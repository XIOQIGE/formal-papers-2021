module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# High-Order Stokes Stresslet Smoothing Kernels and Moment Conditions

This module formalizes the radial smoothing factors, smooth radial quotient profiles, asymptotic
decay bounds, error-kernel derivative estimates, exact improper moment integrals, and 1-parameter
and 2-parameter uniqueness characterizations for 3D Stokes stresslet boundary integral
regularization from Sections 2 and 3 of J. Thomas Beale, Christina Jones, Jillian Reale, and
Svetlana Tlupova, *"A Novel Regularization for Higher Accuracy in the Solution of 3D Stokes Flow"*
(`Higher_regularization_revised.tex`).

## Main declarations

- `Papers.«arxiv-2108.13330».stokesBaseSmoothing`,
  `Papers.«arxiv-2108.13330».hasDerivAt_stokesBaseSmoothing`,
  `Papers.«arxiv-2108.13330».deriv_stokesBaseSmoothing`,
  `Papers.«arxiv-2108.13330».mul_deriv_stokesBaseSmoothing`,
  `Papers.«arxiv-2108.13330».deriv_deriv_stokesBaseSmoothing`,
  `Papers.«arxiv-2108.13330».contDiff_stokesBaseSmoothing`: base fifth-order Stokes smoothing
  factor $s_3(r)$ and its first and second derivatives.
- `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingOrig`,
  `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingOrig_eq_ansatz`,
  `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceSmoothingOrig`: original seventh-degree surface
  stresslet smoothing factor
  $s_3^\#(r) = s_3(r) + \frac{5}{3} r s_3'(r) + \frac{1}{3} r^2 s_3''(r)$.
- `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingNew`,
  `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingNew_eq_ansatz`,
  `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceSmoothingNew`: new fifth-degree surface
  stresslet smoothing factor $s_3^\#(r) = s_3(r) + \frac{1}{3} r s_3'(r)$.
- `Papers.«arxiv-2108.13330».stokesBaseProfile`,
  `Papers.«arxiv-2108.13330».stokesSurfaceProfileNew`,
  `Papers.«arxiv-2108.13330».stokesSurfaceProfileOrig`,
  `Papers.«arxiv-2108.13330».contDiff_stokesBaseProfile`,
  `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceProfileNew`,
  `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceProfileOrig`,
  `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceProfileNew_kernel`: smooth radial quotient
  profiles $G(r^2)$ satisfying $s(r) = r^5 G(r^2)$ for all $r \in \mathbb{R}$ and $C^\infty$
  smoothness of the 3D regularized kernels $(y, x) \mapsto \delta^{-5} G(\|y - x\|^2 / \delta^2)$.
- `Papers.«arxiv-2108.13330».exists_abs_stokesSurfaceSmoothingNew_le_pow_five`,
  `Papers.«arxiv-2108.13330».tendsto_stokesSurfaceSmoothingNew_atTop`,
  `Papers.«arxiv-2108.13330».exists_stokesSurfaceSmoothingNew_sub_one_bound`,
  `Papers.«arxiv-2108.13330».exists_deriv_stokesSurfaceSmoothingNew_error_quotient_bounds`,
  `Papers.«arxiv-2108.13330».exists_deriv_stokesSurfaceSmoothingOrig_error_quotient_bounds`: global
  $O(|r|^5)$ bounds, limits at $+\infty$, Komatsu-derived Gaussian tail bounds, and global
  derivative bounds for the singular error quotients $u \mapsto (s(u) - 1) / u^5$ on $(0, \infty)$.
- `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_stokesSurfaceSmoothingNew_sub_one`,
  `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_stokesBaseSmoothing_ansatz_eq_zero_iff`,
  `Papers.«arxiv-2108.13330».integral_Ioi_stokesSurfaceSmoothingNew_sub_one`,
  `Papers.«arxiv-2108.13330».integral_Ioi_stokesSurfaceSmoothingNew_sub_one_ne_zero`,
  `Papers.«arxiv-2108.13330».integral_Ioi_stokesBaseSmoothing_two_param_ansatz_eq_zero_iff`: exact
  improper half-line moment evaluations and 1-parameter / 2-parameter uniqueness theorems.

## Source correspondence

* `Higher_regularization_revised.tex`:
  - Section 2 (`\label{sec:numerical_method}`, `\label{StressletHH}`):
    `Papers.«arxiv-2108.13330».stokesBaseProfile`,
    `Papers.«arxiv-2108.13330».stokesSurfaceProfileNew`,
    `Papers.«arxiv-2108.13330».stokesSurfaceProfileOrig`,
    `Papers.«arxiv-2108.13330».stokesBaseSmoothing_eq_pow_five_mul_profile`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingNew_eq_pow_five_mul_profile`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingOrig_eq_pow_five_mul_profile`,
    `Papers.«arxiv-2108.13330».contDiff_stokesBaseProfile_kernel`,
    `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceProfileNew_kernel`,
    `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceProfileOrig_kernel`,
    `Papers.«arxiv-2108.13330».stokesBaseSmoothing_div_norm_pow_five`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingNew_div_norm_pow_five`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingOrig_div_norm_pow_five`,
    `Papers.«arxiv-2108.13330».exists_abs_stokesBaseSmoothing_le_pow_five`,
    `Papers.«arxiv-2108.13330».exists_abs_stokesSurfaceSmoothingNew_le_pow_five`,
    `Papers.«arxiv-2108.13330».exists_abs_stokesSurfaceSmoothingOrig_le_pow_five`,
    `Papers.«arxiv-2108.13330».tendsto_stokesBaseSmoothing_atTop`,
    `Papers.«arxiv-2108.13330».tendsto_stokesSurfaceSmoothingNew_atTop`,
    `Papers.«arxiv-2108.13330».tendsto_stokesSurfaceSmoothingOrig_atTop`.
  - Section 2 (`\label{s3_high}`):
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingOrig`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingOrig_def`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingOrig_eq_ansatz`,
    `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceSmoothingOrig`.
  - Section 3 (`\label{sec:new_regularization}`, Eqs. (9)–(10)):
    `Papers.«arxiv-2108.13330».stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».stokesBaseSmoothing_def`,
    `Papers.«arxiv-2108.13330».hasDerivAt_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».deriv_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».mul_deriv_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».deriv_deriv_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».contDiff_stokesBaseSmoothing`.
  - Section 3 (`\label{Integral_condition}`, `\label{s3_high_new}`, Eqs. (11)–(15)):
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingNew`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingNew_def`,
    `Papers.«arxiv-2108.13330».stokesSurfaceSmoothingNew_eq_ansatz`,
    `Papers.«arxiv-2108.13330».contDiff_stokesSurfaceSmoothingNew`,
    `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_stokesBaseSmoothing_sub_one`,
    `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_mul_deriv_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_sq_mul_deriv_deriv_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».integral_Ioi_stokesBaseSmoothing_sub_one`,
    `Papers.«arxiv-2108.13330».integral_Ioi_mul_deriv_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_deriv_deriv_stokesBaseSmoothing`,
    `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_stokesSurfaceSmoothingNew_sub_one`,
    `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_stokesBaseSmoothing_ansatz_eq_zero_iff`,
    `Papers.«arxiv-2108.13330».integral_Ioi_stokesSurfaceSmoothingNew_sub_one`,
    `Papers.«arxiv-2108.13330».integral_Ioi_stokesSurfaceSmoothingNew_sub_one_ne_zero`,
    `Papers.«arxiv-2108.13330».integral_Ioi_sq_mul_stokesSurfaceSmoothingOrig_sub_one`,
    `Papers.«arxiv-2108.13330».integral_Ioi_stokesSurfaceSmoothingOrig_sub_one`,
    `Papers.«arxiv-2108.13330».integral_Ioi_stokesBaseSmoothing_two_param_ansatz_eq_zero_iff`.

-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2108_13330

/-! ### Private analytic helpers -/

private lemma contDiff_erf : ContDiff ℝ ∞ TauCeti.Real.erf := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨TauCeti.Real.differentiable_erf, by rw [TauCeti.Real.deriv_erf]; fun_prop⟩

private lemma hasDerivAt_mul_exp_neg_sq {P : ℝ → ℝ} {P' r : ℝ} (hP : HasDerivAt P P' r) :
    HasDerivAt (fun x ↦ P x * Real.exp (-x ^ 2)) ((P' - 2 * r * P r) * Real.exp (-r ^ 2)) r := by
  have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).fun_neg
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r :=
    hsq.exp.congr_deriv (by ring)
  exact (hP.mul hexp).congr_deriv (by ring)

private lemma pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {k m : ℕ} (hkm : k ≤ m) :
    r ^ k ≤ 1 + r ^ m := by
  rcases eq_or_ne k 0 with rfl | _
  · simp [pow_nonneg hr m]
  · rcases le_total r 1 with hr1 | hr1
    · linarith [pow_le_one₀ (n := k) hr hr1, pow_nonneg hr m]
    · linarith [pow_le_pow_right₀ hr1 hkm]

private lemma erfc_le_exp_neg_sq {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.Real.erfc r ≤ Real.exp (-r ^ 2) := by
  have hkom := TauCeti.Real.erfc_le_komatsu hr
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h4 : 2 / Real.sqrt Real.pi ≤ Real.sqrt (r ^ 2 + 4 / Real.pi) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt Real.pi)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num; exact sq_nonneg r
  have hden : 2 ≤ Real.sqrt Real.pi * (r + Real.sqrt (r ^ 2 + 4 / Real.pi)) := by
    have h4' : 2 / Real.sqrt Real.pi ≤ r + Real.sqrt (r ^ 2 + 4 / Real.pi) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h4' hpi_pos.le
    rwa [mul_div_cancel₀ 2 hpi_pos.ne'] at hmul
  have hcoef : 2 / (Real.sqrt Real.pi * (r + Real.sqrt (r ^ 2 + 4 / Real.pi))) ≤ 1 :=
    (div_le_one (by linarith)).mpr hden
  exact hkom.trans (mul_le_of_le_one_left (Real.exp_pos _).le hcoef)

private lemma pow_mul_exp_neg_sq_le_one_add_factorial {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    r ^ k * Real.exp (-r ^ 2) ≤ 1 + (k ! : ℝ) := by
  have h1 : r ^ k ≤ 1 + r ^ (2 * k) := pow_le_one_add_pow hr (by omega)
  have h2 : r ^ (2 * k) * Real.exp (-r ^ 2) ≤ (k ! : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (r ^ 2) (sq_nonneg r) k
    have hfac : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    rw [div_le_iff₀ hfac, ← pow_mul] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-r ^ 2)).le
    rwa [mul_comm (Real.exp (r ^ 2)), mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one] at hmul
  have hexp_le : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hstep := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-r ^ 2)).le
  linarith

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) one_pos (k : ℝ)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  refine (ho.tendsto_zero_of_tendsto hexp).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r _
  simp [Real.rpow_natCast]

private lemma integrableOn_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact h.congr_fun (fun _ _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi

/-! ### Section 1: Base and High-Order Smoothing Factors -/

/-- The fifth-order base radial smoothing factor for 3D Stokes kernels,
`s₃(r) = erf r - 2 * r * (2 / 3 * r ^ 2 + 1) * exp (-r ^ 2) / √π`. -/
def stokesBaseSmoothing (r : ℝ) : ℝ :=
  TauCeti.Real.erf r - 2 * r * (2 / 3 * r ^ 2 + 1) * Real.exp (-r ^ 2) / Real.sqrt Real.pi

/-- Defining formula for `stokesBaseSmoothing`. -/
theorem stokesBaseSmoothing_def (r : ℝ) :
    stokesBaseSmoothing r =
      TauCeti.Real.erf r - 2 * r * (2 / 3 * r ^ 2 + 1) * Real.exp (-r ^ 2) / Real.sqrt Real.pi :=
  (rfl)

@[simp, grind =]
theorem stokesBaseSmoothing_zero : stokesBaseSmoothing 0 = 0 := by simp [stokesBaseSmoothing_def]

@[simp, grind =]
theorem stokesBaseSmoothing_neg (r : ℝ) :
    stokesBaseSmoothing (-r) = -stokesBaseSmoothing r := by
  rw [stokesBaseSmoothing_def, stokesBaseSmoothing_def, TauCeti.Real.erf_neg, neg_sq]; ring

/-- Derivative of `stokesBaseSmoothing`: `s₃'(r) = 8 / (3 * √π) * r ^ 4 * exp (-r ^ 2)`. -/
theorem hasDerivAt_stokesBaseSmoothing (r : ℝ) :
    HasDerivAt stokesBaseSmoothing
      (8 / (3 * Real.sqrt Real.pi) * r ^ 4 * Real.exp (-r ^ 2)) r := by
  rw [funext stokesBaseSmoothing_def]
  have hP : HasDerivAt (fun x : ℝ ↦ (2 / Real.sqrt Real.pi) * (2 / 3 * x ^ 3 + x))
      ((2 / Real.sqrt Real.pi) * (2 * r ^ 2 + 1)) r :=
    ((((hasDerivAt_pow 3 r).const_mul (2 / 3 : ℝ)).add (hasDerivAt_id r)).congr_deriv
      (by ring)).const_mul _
  have hterm := (hasDerivAt_mul_exp_neg_sq hP).congr_of_eventuallyEq
    (Eventually.of_forall fun x : ℝ ↦
      show 2 * x * (2 / 3 * x ^ 2 + 1) * Real.exp (-x ^ 2) / Real.sqrt Real.pi = _ by ring)
  exact ((TauCeti.Real.hasDerivAt_erf r).sub hterm).congr_deriv (by ring)

/-- Pointwise `deriv` formula for `stokesBaseSmoothing`. -/
theorem deriv_stokesBaseSmoothing (r : ℝ) :
    deriv stokesBaseSmoothing r = 8 / (3 * Real.sqrt Real.pi) * r ^ 4 * Real.exp (-r ^ 2) :=
  (hasDerivAt_stokesBaseSmoothing r).deriv

/-- Radial Euler derivative identity `r * s₃'(r) = 8 / (3 * √π) * r ^ 5 * exp (-r ^ 2)`. -/
theorem mul_deriv_stokesBaseSmoothing (r : ℝ) :
    r * deriv stokesBaseSmoothing r = 8 / (3 * Real.sqrt Real.pi) * r ^ 5 * Real.exp (-r ^ 2) := by
  rw [deriv_stokesBaseSmoothing]; ring

/-- Derivative of `deriv stokesBaseSmoothing`:
`s₃''(r) = 16 / (3 * √π) * (2 * r ^ 3 - r ^ 5) * exp (-r ^ 2)`. -/
theorem hasDerivAt_deriv_stokesBaseSmoothing (r : ℝ) :
    HasDerivAt (deriv stokesBaseSmoothing)
      (16 / (3 * Real.sqrt Real.pi) * (2 * r ^ 3 - r ^ 5) * Real.exp (-r ^ 2)) r := by
  rw [funext deriv_stokesBaseSmoothing]
  have hP : HasDerivAt (fun x : ℝ ↦ 8 / (3 * Real.sqrt Real.pi) * x ^ 4)
      (8 / (3 * Real.sqrt Real.pi) * (4 * r ^ 3)) r :=
    ((hasDerivAt_pow 4 r).const_mul _).congr_deriv (by ring)
  exact (hasDerivAt_mul_exp_neg_sq hP).congr_deriv (by ring)

/-- Second derivative formula for `stokesBaseSmoothing`. -/
theorem deriv_deriv_stokesBaseSmoothing (r : ℝ) :
    deriv (deriv stokesBaseSmoothing) r =
      16 / (3 * Real.sqrt Real.pi) * (2 * r ^ 3 - r ^ 5) * Real.exp (-r ^ 2) :=
  (hasDerivAt_deriv_stokesBaseSmoothing r).deriv

/-- `stokesBaseSmoothing` is differentiable on `ℝ`. -/
theorem differentiable_stokesBaseSmoothing : Differentiable ℝ stokesBaseSmoothing :=
  fun r ↦ (hasDerivAt_stokesBaseSmoothing r).differentiableAt

@[fun_prop] theorem continuous_stokesBaseSmoothing : Continuous stokesBaseSmoothing :=
  differentiable_stokesBaseSmoothing.continuous

/-- `stokesBaseSmoothing` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_stokesBaseSmoothing : ContDiff ℝ ∞ stokesBaseSmoothing := by
  rw [funext stokesBaseSmoothing_def]; exact contDiff_erf.sub (by fun_prop)

/-- The original seventh-degree surface stresslet smoothing factor of Tlupova and Beale,
`s₃^#(r) = erf r - 2 / 9 * r * (9 + 6 * r ^ 2 - 36 * r ^ 4 + 8 * r ^ 6) * exp (-r ^ 2) / √π`. -/
def stokesSurfaceSmoothingOrig (r : ℝ) : ℝ :=
  TauCeti.Real.erf r -
    2 / 9 * r * (9 + 6 * r ^ 2 - 36 * r ^ 4 + 8 * r ^ 6) * Real.exp (-r ^ 2) / Real.sqrt Real.pi

/-- Defining formula for `stokesSurfaceSmoothingOrig`. -/
theorem stokesSurfaceSmoothingOrig_def (r : ℝ) :
    stokesSurfaceSmoothingOrig r =
      TauCeti.Real.erf r -
        2 / 9 * r * (9 + 6 * r ^ 2 - 36 * r ^ 4 + 8 * r ^ 6) * Real.exp (-r ^ 2) /
          Real.sqrt Real.pi := (rfl)

@[simp, grind =]
theorem stokesSurfaceSmoothingOrig_zero : stokesSurfaceSmoothingOrig 0 = 0 := by
  simp [stokesSurfaceSmoothingOrig_def]

@[simp, grind =]
theorem stokesSurfaceSmoothingOrig_neg (r : ℝ) :
    stokesSurfaceSmoothingOrig (-r) = -stokesSurfaceSmoothingOrig r := by
  rw [stokesSurfaceSmoothingOrig_def, stokesSurfaceSmoothingOrig_def, TauCeti.Real.erf_neg, neg_sq,
    Even.neg_pow (by decide : Even 4), Even.neg_pow (by decide : Even 6)]; ring

/-- Exact two-parameter ansatz decomposition of `stokesSurfaceSmoothingOrig`:
`s₃^#(r) = s₃(r) + 5 / 3 * r * s₃'(r) + 1 / 3 * r ^ 2 * s₃''(r)`. -/
theorem stokesSurfaceSmoothingOrig_eq_ansatz (r : ℝ) :
    stokesSurfaceSmoothingOrig r =
      stokesBaseSmoothing r + 5 / 3 * r * deriv stokesBaseSmoothing r +
        1 / 3 * r ^ 2 * deriv (deriv stokesBaseSmoothing) r := by
  rw [stokesSurfaceSmoothingOrig_def, stokesBaseSmoothing_def,
    deriv_stokesBaseSmoothing, deriv_deriv_stokesBaseSmoothing]; ring

private lemma stokesSurfaceSmoothingOrig_eq_add_base (r : ℝ) :
    stokesSurfaceSmoothingOrig r = stokesBaseSmoothing r +
      8 / (9 * Real.sqrt Real.pi) * r ^ 5 * (9 - 2 * r ^ 2) * Real.exp (-r ^ 2) := by
  rw [stokesSurfaceSmoothingOrig_eq_ansatz, deriv_stokesBaseSmoothing,
    deriv_deriv_stokesBaseSmoothing]; ring

/-- Derivative of `stokesSurfaceSmoothingOrig`:
`(s₃^#)'(r) = 32 / (9 * √π) * r ^ 4 * (12 - 8 * r ^ 2 + r ^ 4) * exp (-r ^ 2)`. -/
theorem hasDerivAt_stokesSurfaceSmoothingOrig (r : ℝ) :
    HasDerivAt stokesSurfaceSmoothingOrig
      (32 / (9 * Real.sqrt Real.pi) * r ^ 4 * (12 - 8 * r ^ 2 + r ^ 4) * Real.exp (-r ^ 2)) r := by
  rw [funext stokesSurfaceSmoothingOrig_eq_add_base]
  have hP : HasDerivAt (fun x : ℝ ↦ 8 / (9 * Real.sqrt Real.pi) * (9 * x ^ 5 - 2 * x ^ 7))
      (8 / (9 * Real.sqrt Real.pi) * (45 * r ^ 4 - 14 * r ^ 6)) r :=
    ((((hasDerivAt_pow 5 r).const_mul 9).sub ((hasDerivAt_pow 7 r).const_mul 2)).congr_deriv
      (by ring)).const_mul _
  have hrem := (hasDerivAt_mul_exp_neg_sq hP).congr_of_eventuallyEq
    (Eventually.of_forall fun x : ℝ ↦
      show 8 / (9 * Real.sqrt Real.pi) * x ^ 5 * (9 - 2 * x ^ 2) * Real.exp (-x ^ 2) = _ by ring)
  exact ((hasDerivAt_stokesBaseSmoothing r).add hrem).congr_deriv (by ring)

/-- Pointwise `deriv` formula for `stokesSurfaceSmoothingOrig`. -/
theorem deriv_stokesSurfaceSmoothingOrig (r : ℝ) :
    deriv stokesSurfaceSmoothingOrig r =
      32 / (9 * Real.sqrt Real.pi) * r ^ 4 * (12 - 8 * r ^ 2 + r ^ 4) * Real.exp (-r ^ 2) :=
  (hasDerivAt_stokesSurfaceSmoothingOrig r).deriv

/-- `stokesSurfaceSmoothingOrig` is differentiable on `ℝ`. -/
theorem differentiable_stokesSurfaceSmoothingOrig : Differentiable ℝ stokesSurfaceSmoothingOrig :=
  fun r ↦ (hasDerivAt_stokesSurfaceSmoothingOrig r).differentiableAt

@[fun_prop] theorem continuous_stokesSurfaceSmoothingOrig :
    Continuous stokesSurfaceSmoothingOrig := differentiable_stokesSurfaceSmoothingOrig.continuous

/-- `stokesSurfaceSmoothingOrig` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_stokesSurfaceSmoothingOrig : ContDiff ℝ ∞ stokesSurfaceSmoothingOrig := by
  rw [funext stokesSurfaceSmoothingOrig_def]; exact contDiff_erf.sub (by fun_prop)

/-- The new fifth-degree surface stresslet smoothing factor,
`s₃^#(r) = erf r - 2 / 9 * r * (9 + 6 * r ^ 2 - 4 * r ^ 4) * exp (-r ^ 2) / √π`. -/
def stokesSurfaceSmoothingNew (r : ℝ) : ℝ :=
  TauCeti.Real.erf r -
    2 / 9 * r * (9 + 6 * r ^ 2 - 4 * r ^ 4) * Real.exp (-r ^ 2) / Real.sqrt Real.pi

/-- Defining formula for `stokesSurfaceSmoothingNew`. -/
theorem stokesSurfaceSmoothingNew_def (r : ℝ) :
    stokesSurfaceSmoothingNew r =
      TauCeti.Real.erf r -
        2 / 9 * r * (9 + 6 * r ^ 2 - 4 * r ^ 4) * Real.exp (-r ^ 2) / Real.sqrt Real.pi := (rfl)

@[simp, grind =]
theorem stokesSurfaceSmoothingNew_zero : stokesSurfaceSmoothingNew 0 = 0 := by
  simp [stokesSurfaceSmoothingNew_def]

@[simp, grind =]
theorem stokesSurfaceSmoothingNew_neg (r : ℝ) :
    stokesSurfaceSmoothingNew (-r) = -stokesSurfaceSmoothingNew r := by
  rw [stokesSurfaceSmoothingNew_def, stokesSurfaceSmoothingNew_def,
    TauCeti.Real.erf_neg, neg_sq, Even.neg_pow (by decide : Even 4)]; ring

/-- Exact one-parameter ansatz decomposition of `stokesSurfaceSmoothingNew`:
`s₃^#(r) = s₃(r) + 1 / 3 * r * s₃'(r)`. -/
theorem stokesSurfaceSmoothingNew_eq_ansatz (r : ℝ) :
    stokesSurfaceSmoothingNew r =
      stokesBaseSmoothing r + 1 / 3 * r * deriv stokesBaseSmoothing r := by
  rw [stokesSurfaceSmoothingNew_def, stokesBaseSmoothing_def, deriv_stokesBaseSmoothing]; ring

private lemma stokesSurfaceSmoothingNew_eq_add_base (r : ℝ) :
    stokesSurfaceSmoothingNew r =
      stokesBaseSmoothing r + 8 / (9 * Real.sqrt Real.pi) * r ^ 5 * Real.exp (-r ^ 2) := by
  rw [stokesSurfaceSmoothingNew_eq_ansatz, deriv_stokesBaseSmoothing]; ring

/-- Derivative of `stokesSurfaceSmoothingNew`:
`(s₃^#)'(r) = 16 / (9 * √π) * r ^ 4 * (4 - r ^ 2) * exp (-r ^ 2)`. -/
theorem hasDerivAt_stokesSurfaceSmoothingNew (r : ℝ) :
    HasDerivAt stokesSurfaceSmoothingNew
      (16 / (9 * Real.sqrt Real.pi) * r ^ 4 * (4 - r ^ 2) * Real.exp (-r ^ 2)) r := by
  rw [funext stokesSurfaceSmoothingNew_eq_add_base]
  have hP : HasDerivAt (fun x : ℝ ↦ 8 / (9 * Real.sqrt Real.pi) * x ^ 5)
      (8 / (9 * Real.sqrt Real.pi) * (5 * r ^ 4)) r :=
    ((hasDerivAt_pow 5 r).const_mul _).congr_deriv (by ring)
  exact ((hasDerivAt_stokesBaseSmoothing r).add (hasDerivAt_mul_exp_neg_sq hP)).congr_deriv
    (by ring)

/-- Pointwise `deriv` formula for `stokesSurfaceSmoothingNew`. -/
theorem deriv_stokesSurfaceSmoothingNew (r : ℝ) :
    deriv stokesSurfaceSmoothingNew r =
      16 / (9 * Real.sqrt Real.pi) * r ^ 4 * (4 - r ^ 2) * Real.exp (-r ^ 2) :=
  (hasDerivAt_stokesSurfaceSmoothingNew r).deriv

/-- `stokesSurfaceSmoothingNew` is differentiable on `ℝ`. -/
theorem differentiable_stokesSurfaceSmoothingNew : Differentiable ℝ stokesSurfaceSmoothingNew :=
  fun r ↦ (hasDerivAt_stokesSurfaceSmoothingNew r).differentiableAt

@[fun_prop] theorem continuous_stokesSurfaceSmoothingNew :
    Continuous stokesSurfaceSmoothingNew := differentiable_stokesSurfaceSmoothingNew.continuous

/-- `stokesSurfaceSmoothingNew` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_stokesSurfaceSmoothingNew : ContDiff ℝ ∞ stokesSurfaceSmoothingNew := by
  rw [funext stokesSurfaceSmoothingNew_def]; exact contDiff_erf.sub (by fun_prop)

/-! ### Section 2: Smooth Radial Profiles and 3D Quotient Kernels -/

/-- Smooth radial quotient profile for `stokesBaseSmoothing`, defined for all `w : ℝ` by
`G₀(w) = 8 / (3 * √π) * ∫ u in 0..1, u ^ 4 * exp (-w * u ^ 2)` so that
`stokesBaseSmoothing r = r ^ 5 * stokesBaseProfile (r ^ 2)`. -/
def stokesBaseProfile (w : ℝ) : ℝ :=
  8 / (3 * Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..1, u ^ 4 * Real.exp (-w * u ^ 2)

/-- Defining formula for `stokesBaseProfile`. -/
theorem stokesBaseProfile_def (w : ℝ) :
    stokesBaseProfile w =
      8 / (3 * Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..1, u ^ 4 * Real.exp (-w * u ^ 2) := (rfl)

@[simp, grind =]
theorem stokesBaseProfile_zero : stokesBaseProfile 0 = 8 / (15 * Real.sqrt Real.pi) := by
  rw [stokesBaseProfile_def]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, integral_pow]
  ring

/-- Smooth radial quotient profile for `stokesSurfaceSmoothingNew`, satisfying
`stokesSurfaceSmoothingNew r = r ^ 5 * stokesSurfaceProfileNew (r ^ 2)` for all `r : ℝ`. -/
def stokesSurfaceProfileNew (w : ℝ) : ℝ :=
  stokesBaseProfile w + 8 / (9 * Real.sqrt Real.pi) * Real.exp (-w)

/-- Defining formula for `stokesSurfaceProfileNew`. -/
theorem stokesSurfaceProfileNew_def (w : ℝ) :
    stokesSurfaceProfileNew w =
      stokesBaseProfile w + 8 / (9 * Real.sqrt Real.pi) * Real.exp (-w) := (rfl)

@[simp, grind =]
theorem stokesSurfaceProfileNew_zero :
    stokesSurfaceProfileNew 0 = 64 / (45 * Real.sqrt Real.pi) := by
  rw [stokesSurfaceProfileNew_def, stokesBaseProfile_zero, neg_zero, Real.exp_zero]; ring

/-- Smooth radial quotient profile for `stokesSurfaceSmoothingOrig`, satisfying
`stokesSurfaceSmoothingOrig r = r ^ 5 * stokesSurfaceProfileOrig (r ^ 2)` for all `r : ℝ`. -/
def stokesSurfaceProfileOrig (w : ℝ) : ℝ :=
  stokesBaseProfile w + 8 / (9 * Real.sqrt Real.pi) * (9 - 2 * w) * Real.exp (-w)

/-- Defining formula for `stokesSurfaceProfileOrig`. -/
theorem stokesSurfaceProfileOrig_def (w : ℝ) :
    stokesSurfaceProfileOrig w =
      stokesBaseProfile w + 8 / (9 * Real.sqrt Real.pi) * (9 - 2 * w) * Real.exp (-w) := (rfl)

@[simp, grind =]
theorem stokesSurfaceProfileOrig_zero :
    stokesSurfaceProfileOrig 0 = 128 / (15 * Real.sqrt Real.pi) := by
  rw [stokesSurfaceProfileOrig_def, stokesBaseProfile_zero, mul_zero, sub_zero,
    neg_zero, Real.exp_zero]; ring

/-- Exact factorization `stokesBaseSmoothing r = r ^ 5 * stokesBaseProfile (r ^ 2)` on `ℝ`. -/
theorem stokesBaseSmoothing_eq_pow_five_mul_profile (r : ℝ) :
    stokesBaseSmoothing r = r ^ 5 * stokesBaseProfile (r ^ 2) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun t ↦ stokesBaseSmoothing (r * t))
      (r ^ 5 * (8 / (3 * Real.sqrt Real.pi) * (u ^ 4 * Real.exp (-r ^ 2 * u ^ 2)))) u := fun u ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ r * t) r u := by simpa using (hasDerivAt_id u).const_mul r
    refine ((hasDerivAt_stokesBaseSmoothing (r * u)).comp u hlin).congr_deriv ?_
    rw [show -(r * u) ^ 2 = -r ^ 2 * u ^ 2 by ring]; ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ r ^ 5 * (8 / (3 * Real.sqrt Real.pi) * (u ^ 4 * Real.exp (-r ^ 2 * u ^ 2))))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint
  rw [mul_one, mul_zero, stokesBaseSmoothing_zero, sub_zero] at hftc
  rw [← hftc, stokesBaseProfile_def, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Exact factorization `stokesSurfaceSmoothingNew r = r ^ 5 * stokesSurfaceProfileNew (r ^ 2)`
on `ℝ`. -/
theorem stokesSurfaceSmoothingNew_eq_pow_five_mul_profile (r : ℝ) :
    stokesSurfaceSmoothingNew r = r ^ 5 * stokesSurfaceProfileNew (r ^ 2) := by
  rw [stokesSurfaceSmoothingNew_eq_add_base, stokesBaseSmoothing_eq_pow_five_mul_profile,
    stokesSurfaceProfileNew_def]; ring

/-- Exact factorization `stokesSurfaceSmoothingOrig r = r ^ 5 * stokesSurfaceProfileOrig (r ^ 2)`
on `ℝ`. -/
theorem stokesSurfaceSmoothingOrig_eq_pow_five_mul_profile (r : ℝ) :
    stokesSurfaceSmoothingOrig r = r ^ 5 * stokesSurfaceProfileOrig (r ^ 2) := by
  rw [stokesSurfaceSmoothingOrig_eq_add_base, stokesBaseSmoothing_eq_pow_five_mul_profile,
    stokesSurfaceProfileOrig_def]; ring

/-- Quotient identity `stokesBaseSmoothing r / r ^ 5 = stokesBaseProfile (r ^ 2)` for `r ≠ 0`. -/
theorem stokesBaseSmoothing_div_pow_five {r : ℝ} (hr : r ≠ 0) :
    stokesBaseSmoothing r / r ^ 5 = stokesBaseProfile (r ^ 2) := by
  rw [stokesBaseSmoothing_eq_pow_five_mul_profile, mul_div_cancel_left₀ _ (pow_ne_zero 5 hr)]

/-- Quotient identity `stokesSurfaceSmoothingNew r / r ^ 5 = stokesSurfaceProfileNew (r ^ 2)` for
`r ≠ 0`. -/
theorem stokesSurfaceSmoothingNew_div_pow_five {r : ℝ} (hr : r ≠ 0) :
    stokesSurfaceSmoothingNew r / r ^ 5 = stokesSurfaceProfileNew (r ^ 2) := by
  rw [stokesSurfaceSmoothingNew_eq_pow_five_mul_profile, mul_div_cancel_left₀ _ (pow_ne_zero 5 hr)]

/-- Quotient identity `stokesSurfaceSmoothingOrig r / r ^ 5 = stokesSurfaceProfileOrig (r ^ 2)`
for `r ≠ 0`. -/
theorem stokesSurfaceSmoothingOrig_div_pow_five {r : ℝ} (hr : r ≠ 0) :
    stokesSurfaceSmoothingOrig r / r ^ 5 = stokesSurfaceProfileOrig (r ^ 2) := by
  rw [stokesSurfaceSmoothingOrig_eq_pow_five_mul_profile, mul_div_cancel_left₀ _ (pow_ne_zero 5 hr)]

/-- `stokesBaseProfile` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_stokesBaseProfile : ContDiff ℝ ∞ stokesBaseProfile := by
  rw [funext stokesBaseProfile_def]
  have hint : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ 4 * Real.exp (-w * u ^ 2)) :=
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ p.2 ^ 4 * Real.exp (-p.1 * p.2 ^ 2))).parametric_intervalIntegral
  exact contDiff_const.mul (contDiff_infty.mpr fun n ↦ hint.of_le (WithTop.coe_le_coe.mpr le_top))

/-- `stokesSurfaceProfileNew` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_stokesSurfaceProfileNew : ContDiff ℝ ∞ stokesSurfaceProfileNew := by
  rw [funext stokesSurfaceProfileNew_def]; exact contDiff_stokesBaseProfile.add (by fun_prop)

/-- `stokesSurfaceProfileOrig` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_stokesSurfaceProfileOrig : ContDiff ℝ ∞ stokesSurfaceProfileOrig := by
  rw [funext stokesSurfaceProfileOrig_def]; exact contDiff_stokesBaseProfile.add (by fun_prop)

private lemma contDiff_scaled_profile_kernel {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      δ⁻¹ ^ 5 * G (‖p.1 - p.2‖ ^ 2 / δ ^ 2)) :=
  contDiff_const.mul (hG.comp (((contDiff_fst.sub contDiff_snd).norm_sq ℝ).div_const (δ ^ 2)))

/-- For any parameter `δ : ℝ`, the regularized base quotient kernel
`(y, x) ↦ δ⁻¹ ^ 5 * stokesBaseProfile (‖y - x‖ ^ 2 / δ ^ 2)` is `C^∞` on `ℝ³ × ℝ³`. -/
theorem contDiff_stokesBaseProfile_kernel (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      δ⁻¹ ^ 5 * stokesBaseProfile (‖p.1 - p.2‖ ^ 2 / δ ^ 2)) :=
  contDiff_scaled_profile_kernel contDiff_stokesBaseProfile δ

/-- For any parameter `δ : ℝ`, the new regularized surface stresslet quotient kernel
`(y, x) ↦ δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖y - x‖ ^ 2 / δ ^ 2)` is `C^∞` on `ℝ³ × ℝ³`. -/
theorem contDiff_stokesSurfaceProfileNew_kernel (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖p.1 - p.2‖ ^ 2 / δ ^ 2)) :=
  contDiff_scaled_profile_kernel contDiff_stokesSurfaceProfileNew δ

/-- For any parameter `δ : ℝ`, the original regularized surface stresslet quotient kernel
`(y, x) ↦ δ⁻¹ ^ 5 * stokesSurfaceProfileOrig (‖y - x‖ ^ 2 / δ ^ 2)` is `C^∞` on `ℝ³ × ℝ³`. -/
theorem contDiff_stokesSurfaceProfileOrig_kernel (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      δ⁻¹ ^ 5 * stokesSurfaceProfileOrig (‖p.1 - p.2‖ ^ 2 / δ ^ 2)) :=
  contDiff_scaled_profile_kernel contDiff_stokesSurfaceProfileOrig δ

private lemma div_norm_pow_five_of_factor {s G : ℝ → ℝ}
    (h : ∀ r : ℝ, s r = r ^ 5 * G (r ^ 2)) (δ : ℝ)
    {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    s (‖y - x‖ / δ) / ‖y - x‖ ^ 5 = δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2) := by
  have hn : ‖y - x‖ ^ 5 ≠ 0 := pow_ne_zero 5 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))
  rw [h, div_pow, div_pow, inv_pow]
  generalize ‖y - x‖ ^ 5 = A at hn ⊢
  field_simp [hn]

/-- Off the diagonal `y ≠ x` in `ℝ³`, `stokesBaseSmoothing (‖y - x‖ / δ) / ‖y - x‖ ^ 5` coincides
with the globally smooth kernel `δ⁻¹ ^ 5 * stokesBaseProfile (‖y - x‖ ^ 2 / δ ^ 2)`. -/
theorem stokesBaseSmoothing_div_norm_pow_five (δ : ℝ) {y x : EuclideanSpace ℝ (Fin 3)}
    (hyx : y ≠ x) :
    stokesBaseSmoothing (‖y - x‖ / δ) / ‖y - x‖ ^ 5 =
      δ⁻¹ ^ 5 * stokesBaseProfile (‖y - x‖ ^ 2 / δ ^ 2) :=
  div_norm_pow_five_of_factor stokesBaseSmoothing_eq_pow_five_mul_profile δ hyx

/-- Off the diagonal `y ≠ x` in `ℝ³`, `stokesSurfaceSmoothingNew (‖y - x‖ / δ) / ‖y - x‖ ^ 5`
coincides with the globally smooth kernel
`δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖y - x‖ ^ 2 / δ ^ 2)`. -/
theorem stokesSurfaceSmoothingNew_div_norm_pow_five (δ : ℝ) {y x : EuclideanSpace ℝ (Fin 3)}
    (hyx : y ≠ x) :
    stokesSurfaceSmoothingNew (‖y - x‖ / δ) / ‖y - x‖ ^ 5 =
      δ⁻¹ ^ 5 * stokesSurfaceProfileNew (‖y - x‖ ^ 2 / δ ^ 2) :=
  div_norm_pow_five_of_factor stokesSurfaceSmoothingNew_eq_pow_five_mul_profile δ hyx

/-- Off the diagonal `y ≠ x` in `ℝ³`, `stokesSurfaceSmoothingOrig (‖y - x‖ / δ) / ‖y - x‖ ^ 5`
coincides with the globally smooth kernel
`δ⁻¹ ^ 5 * stokesSurfaceProfileOrig (‖y - x‖ ^ 2 / δ ^ 2)`. -/
theorem stokesSurfaceSmoothingOrig_div_norm_pow_five (δ : ℝ) {y x : EuclideanSpace ℝ (Fin 3)}
    (hyx : y ≠ x) :
    stokesSurfaceSmoothingOrig (‖y - x‖ / δ) / ‖y - x‖ ^ 5 =
      δ⁻¹ ^ 5 * stokesSurfaceProfileOrig (‖y - x‖ ^ 2 / δ ^ 2) :=
  div_norm_pow_five_of_factor stokesSurfaceSmoothingOrig_eq_pow_five_mul_profile δ hyx

/-! ### Section 3: Global `O(|r|^5)` Bounds, Limits at `+∞`, and Gaussian Tail Bounds -/

private lemma stokesBaseProfile_nonneg (w : ℝ) : 0 ≤ stokesBaseProfile w := by
  rw [stokesBaseProfile_def]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    by positivity)

private lemma stokesBaseProfile_le_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    stokesBaseProfile w ≤ 8 / (15 * Real.sqrt Real.pi) := by
  rw [stokesBaseProfile_def, ← stokesBaseProfile_zero, stokesBaseProfile_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun u _ ↦ ?_
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))

/-- Global fifth-order small-`r` bound `|stokesBaseSmoothing r| ≤ C * |r| ^ 5` on `ℝ`. -/
theorem exists_abs_stokesBaseSmoothing_le_pow_five :
    ∃ C > 0, ∀ r : ℝ, |stokesBaseSmoothing r| ≤ C * |r| ^ 5 := by
  refine ⟨8 / (15 * Real.sqrt Real.pi), by positivity, fun r ↦ ?_⟩
  rw [stokesBaseSmoothing_eq_pow_five_mul_profile, abs_mul, abs_pow, mul_comm,
    abs_of_nonneg (stokesBaseProfile_nonneg (r ^ 2))]
  exact mul_le_mul_of_nonneg_right (stokesBaseProfile_le_of_nonneg (sq_nonneg r)) (by positivity)

/-- Global fifth-order small-`r` bound `|stokesSurfaceSmoothingNew r| ≤ C * |r| ^ 5` on `ℝ`. -/
theorem exists_abs_stokesSurfaceSmoothingNew_le_pow_five :
    ∃ C > 0, ∀ r : ℝ, |stokesSurfaceSmoothingNew r| ≤ C * |r| ^ 5 := by
  refine ⟨64 / (45 * Real.sqrt Real.pi), by positivity, fun r ↦ ?_⟩
  rw [stokesSurfaceSmoothingNew_eq_pow_five_mul_profile, abs_mul, abs_pow, mul_comm]
  have hnn : 0 ≤ stokesSurfaceProfileNew (r ^ 2) := by
    rw [stokesSurfaceProfileNew_def]
    exact add_nonneg (stokesBaseProfile_nonneg (r ^ 2)) (by positivity)
  have hle : stokesSurfaceProfileNew (r ^ 2) ≤ 64 / (45 * Real.sqrt Real.pi) := by
    rw [stokesSurfaceProfileNew_def]
    have h1 := stokesBaseProfile_le_of_nonneg (sq_nonneg r)
    have h2 : 8 / (9 * Real.sqrt Real.pi) * Real.exp (-r ^ 2) ≤ 8 / (9 * Real.sqrt Real.pi) :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
    exact (add_le_add h1 h2).trans_eq (by ring)
  rw [abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Global fifth-order small-`r` bound `|stokesSurfaceSmoothingOrig r| ≤ C * |r| ^ 5` on `ℝ`. -/
theorem exists_abs_stokesSurfaceSmoothingOrig_le_pow_five :
    ∃ C > 0, ∀ r : ℝ, |stokesSurfaceSmoothingOrig r| ≤ C * |r| ^ 5 := by
  refine ⟨464 / (45 * Real.sqrt Real.pi), by positivity, fun r ↦ ?_⟩
  rw [stokesSurfaceSmoothingOrig_eq_pow_five_mul_profile, abs_mul, abs_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [stokesSurfaceProfileOrig_def]
  have h1 : |stokesBaseProfile (r ^ 2)| ≤ 8 / (15 * Real.sqrt Real.pi) := by
    rw [abs_of_nonneg (stokesBaseProfile_nonneg (r ^ 2))]
    exact stokesBaseProfile_le_of_nonneg (sq_nonneg r)
  have hwexp : r ^ 2 * Real.exp (-r ^ 2) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r ^ 2))
      (Real.exp_pos (-r ^ 2)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith [Real.exp_pos (-r ^ 2)]
  have hexp : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have h92 : |(9 - 2 * r ^ 2) * Real.exp (-r ^ 2)| ≤ 11 := by
    rw [sub_mul]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith
  have h2 : |8 / (9 * Real.sqrt Real.pi) * (9 - 2 * r ^ 2) * Real.exp (-r ^ 2)| ≤
      88 / (9 * Real.sqrt Real.pi) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 / (9 * Real.sqrt Real.pi))]
    exact (mul_le_mul_of_nonneg_left h92 (by positivity)).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma one_lt_sqrt_pi : 1 < Real.sqrt Real.pi := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])

private lemma abs_stokesBaseSmoothing_sub_one_le {r : ℝ} (hr : 0 ≤ r) :
    |stokesBaseSmoothing r - 1| ≤ 5 * (1 + r ^ 3) * Real.exp (-r ^ 2) := by
  have herfc := erfc_le_exp_neg_sq hr
  have hr1 : r ≤ 1 + r ^ 3 := by simpa using pow_le_one_add_pow hr (by decide : 1 ≤ 3)
  have hr3 : r ^ 3 ≤ 1 + r ^ 3 := pow_le_one_add_pow hr le_rfl
  have hrew : stokesBaseSmoothing r - 1 =
      -(TauCeti.Real.erfc r +
        (2 * r + 4 / 3 * r ^ 3) / Real.sqrt Real.pi * Real.exp (-r ^ 2)) := by
    rw [stokesBaseSmoothing_def, TauCeti.Real.erfc_def]; ring
  rw [hrew, abs_neg, abs_of_nonneg (add_nonneg (TauCeti.Real.erfc_pos r).le (by positivity))]
  have hdiv : (2 * r + 4 / 3 * r ^ 3) / Real.sqrt Real.pi ≤ 4 * (1 + r ^ 3) :=
    (div_le_self (by positivity) one_lt_sqrt_pi.le).trans (by linarith)
  have h1 : TauCeti.Real.erfc r ≤ (1 + r ^ 3) * Real.exp (-r ^ 2) :=
    herfc.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [pow_nonneg hr 3]))
  have h2 := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-r ^ 2)).le
  linarith

/-- Rapid Gaussian tail bound for `stokesBaseSmoothing` on `[0, ∞)`:
`|stokesBaseSmoothing r - 1| ≤ C * (1 + r ^ 3) * exp (-r ^ 2)`. -/
theorem exists_stokesBaseSmoothing_sub_one_bound :
    ∃ C > 0, ∀ r ≥ 0, |stokesBaseSmoothing r - 1| ≤ C * (1 + r ^ 3) * Real.exp (-r ^ 2) :=
  ⟨5, by norm_num, fun _ hr ↦ abs_stokesBaseSmoothing_sub_one_le hr⟩

private lemma abs_stokesSurfaceSmoothingNew_sub_one_le {r : ℝ} (hr : 0 ≤ r) :
    |stokesSurfaceSmoothingNew r - 1| ≤ 6 * (1 + r ^ 5) * Real.exp (-r ^ 2) := by
  have herfc := erfc_le_exp_neg_sq hr
  have hr1 : r ≤ 1 + r ^ 5 := by simpa using pow_le_one_add_pow hr (by decide : 1 ≤ 5)
  have hr3 : r ^ 3 ≤ 1 + r ^ 5 := pow_le_one_add_pow hr (by decide : 3 ≤ 5)
  have hr5 : r ^ 5 ≤ 1 + r ^ 5 := pow_le_one_add_pow hr le_rfl
  have hbase : |stokesBaseSmoothing r - 1| ≤ 5 * (1 + r ^ 5) * Real.exp (-r ^ 2) := by
    have hrew : stokesBaseSmoothing r - 1 =
        -(TauCeti.Real.erfc r +
          (2 * r + 4 / 3 * r ^ 3) / Real.sqrt Real.pi * Real.exp (-r ^ 2)) := by
      rw [stokesBaseSmoothing_def, TauCeti.Real.erfc_def]; ring
    rw [hrew, abs_neg, abs_of_nonneg (add_nonneg (TauCeti.Real.erfc_pos r).le (by positivity))]
    have hdiv : (2 * r + 4 / 3 * r ^ 3) / Real.sqrt Real.pi ≤ 4 * (1 + r ^ 5) :=
      (div_le_self (by positivity) one_lt_sqrt_pi.le).trans (by linarith)
    have h1 : TauCeti.Real.erfc r ≤ (1 + r ^ 5) * Real.exp (-r ^ 2) :=
      herfc.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [pow_nonneg hr 5]))
    have h2 := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-r ^ 2)).le
    linarith
  rw [stokesSurfaceSmoothingNew_eq_add_base,
    show stokesBaseSmoothing r + 8 / (9 * Real.sqrt Real.pi) * r ^ 5 * Real.exp (-r ^ 2) - 1 =
      (stokesBaseSmoothing r - 1) +
        (8 / 9 * r ^ 5 / Real.sqrt Real.pi) * Real.exp (-r ^ 2) by ring]
  have hrem : |(8 / 9 * r ^ 5 / Real.sqrt Real.pi) * Real.exp (-r ^ 2)| ≤
      (1 + r ^ 5) * Real.exp (-r ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (div_le_self (by positivity) one_lt_sqrt_pi.le).trans (by linarith [pow_nonneg hr 5])
  exact (abs_add_le _ _).trans (by linarith)

/-- Rapid Gaussian tail bound for `stokesSurfaceSmoothingNew` on `[0, ∞)`:
`|stokesSurfaceSmoothingNew r - 1| ≤ C * (1 + r ^ 5) * exp (-r ^ 2)`. -/
theorem exists_stokesSurfaceSmoothingNew_sub_one_bound :
    ∃ C > 0, ∀ r ≥ 0, |stokesSurfaceSmoothingNew r - 1| ≤ C * (1 + r ^ 5) * Real.exp (-r ^ 2) :=
  ⟨6, by norm_num, fun _ hr ↦ abs_stokesSurfaceSmoothingNew_sub_one_le hr⟩

private lemma abs_stokesSurfaceSmoothingOrig_sub_one_le {r : ℝ} (hr : 0 ≤ r) :
    |stokesSurfaceSmoothingOrig r - 1| ≤ 15 * (1 + r ^ 7) * Real.exp (-r ^ 2) := by
  have herfc := erfc_le_exp_neg_sq hr
  have hr1 : r ≤ 1 + r ^ 7 := by simpa using pow_le_one_add_pow hr (by decide : 1 ≤ 7)
  have hr3 : r ^ 3 ≤ 1 + r ^ 7 := pow_le_one_add_pow hr (by decide : 3 ≤ 7)
  have hr5 : r ^ 5 ≤ 1 + r ^ 7 := pow_le_one_add_pow hr (by decide : 5 ≤ 7)
  have hr7 : r ^ 7 ≤ 1 + r ^ 7 := pow_le_one_add_pow hr le_rfl
  have hrew : stokesSurfaceSmoothingOrig r - 1 =
      -TauCeti.Real.erfc r +
        ((-2 * r - 4 / 3 * r ^ 3 + 8 * r ^ 5 - 16 / 9 * r ^ 7) / Real.sqrt Real.pi) *
          Real.exp (-r ^ 2) := by
    rw [stokesSurfaceSmoothingOrig_def, TauCeti.Real.erfc_def]; ring
  rw [hrew]
  have h1 : |-TauCeti.Real.erfc r| ≤ (1 + r ^ 7) * Real.exp (-r ^ 2) := by
    rw [abs_neg, abs_of_nonneg (TauCeti.Real.erfc_pos r).le]
    exact herfc.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [pow_nonneg hr 7]))
  have hnum : |-2 * r - 4 / 3 * r ^ 3 + 8 * r ^ 5 - 16 / 9 * r ^ 7| ≤ 14 * (1 + r ^ 7) := by
    rw [abs_le]
    constructor <;> linarith [pow_nonneg hr 3, pow_nonneg hr 5, pow_nonneg hr 7]
  have h2 : |((-2 * r - 4 / 3 * r ^ 3 + 8 * r ^ 5 - 16 / 9 * r ^ 7) / Real.sqrt Real.pi) *
      Real.exp (-r ^ 2)| ≤ 14 * (1 + r ^ 7) * Real.exp (-r ^ 2) := by
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Real.pi),
      abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) one_lt_sqrt_pi.le).trans hnum)
      (Real.exp_pos _).le
  exact (abs_add_le _ _).trans (by linarith)

/-- Rapid Gaussian tail bound for `stokesSurfaceSmoothingOrig` on `[0, ∞)`:
`|stokesSurfaceSmoothingOrig r - 1| ≤ C * (1 + r ^ 7) * exp (-r ^ 2)`. -/
theorem exists_stokesSurfaceSmoothingOrig_sub_one_bound :
    ∃ C > 0, ∀ r ≥ 0, |stokesSurfaceSmoothingOrig r - 1| ≤ C * (1 + r ^ 7) * Real.exp (-r ^ 2) :=
  ⟨15, by norm_num, fun _ hr ↦ abs_stokesSurfaceSmoothingOrig_sub_one_le hr⟩

private lemma tendsto_one_of_sub_one_gaussian_bound {s : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hb : ∀ r ≥ 0, |s r - 1| ≤ C * (1 + r ^ k) * Real.exp (-r ^ 2)) :
    Tendsto s atTop (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h0 : Tendsto (fun r : ℝ ↦ C * (r ^ 0 * Real.exp (-r ^ 2) + r ^ k * Real.exp (-r ^ 2)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_mul_exp_neg_sq_atTop 0).add
      (tendsto_pow_mul_exp_neg_sq_atTop k)).const_mul C
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with r hr
  rw [Real.norm_eq_abs]; exact (hb r hr).trans_eq (by ring)

/-- `stokesBaseSmoothing r` tends to `1` as `r → +∞`. -/
theorem tendsto_stokesBaseSmoothing_atTop : Tendsto stokesBaseSmoothing atTop (𝓝 1) :=
  tendsto_one_of_sub_one_gaussian_bound fun _ hr ↦ abs_stokesBaseSmoothing_sub_one_le hr

/-- `stokesSurfaceSmoothingNew r` tends to `1` as `r → +∞`. -/
theorem tendsto_stokesSurfaceSmoothingNew_atTop : Tendsto stokesSurfaceSmoothingNew atTop (𝓝 1) :=
  tendsto_one_of_sub_one_gaussian_bound fun _ hr ↦ abs_stokesSurfaceSmoothingNew_sub_one_le hr

/-- `stokesSurfaceSmoothingOrig r` tends to `1` as `r → +∞`. -/
theorem tendsto_stokesSurfaceSmoothingOrig_atTop :
    Tendsto stokesSurfaceSmoothingOrig atTop (𝓝 1) :=
  tendsto_one_of_sub_one_gaussian_bound fun _ hr ↦ abs_stokesSurfaceSmoothingOrig_sub_one_le hr

/-! ### Section 4: Error-Quotient Smoothness and Derivative Bounds on `(0, ∞)` -/

private lemma hasDerivAt_error_quotient_first {s s' : ℝ → ℝ}
    (hs : ∀ u > 0, HasDerivAt s (s' u) u) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ (s t - 1) / t ^ 5) ((u * s' u - 5 * (s u - 1)) / u ^ 6) u := by
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * u ^ 4) u := by simpa using hasDerivAt_pow 5 u
  refine (((hs u hu).sub_const 1).div hden (pow_ne_zero 5 hu.ne')).congr_deriv ?_
  field_simp [hu.ne']

private lemma hasDerivAt_error_quotient_second {s s' s'' : ℝ → ℝ}
    (hs : ∀ u > 0, HasDerivAt s (s' u) u) (hs' : ∀ u > 0, HasDerivAt s' (s'' u) u)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv fun t ↦ (s t - 1) / t ^ 5)
      ((u ^ 2 * s'' u - 10 * u * s' u + 30 * (s u - 1)) / u ^ 7) u := by
  have heq : (deriv fun t ↦ (s t - 1) / t ^ 5) =ᶠ[𝓝 u]
      fun t ↦ (t * s' t - 5 * (s t - 1)) / t ^ 6 := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact (hasDerivAt_error_quotient_first hs ht).deriv
  have hnum : HasDerivAt (fun t ↦ t * s' t - 5 * (s t - 1)) (u * s'' u - 4 * s' u) u :=
    (((hasDerivAt_id' u).mul (hs' u hu)).sub (((hs u hu).sub_const 1).const_mul 5)).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 6) (6 * u ^ 5) u := by simpa using hasDerivAt_pow 6 u
  refine ((hnum.div hden (pow_ne_zero 6 hu.ne')).congr_deriv ?_).congr_of_eventuallyEq heq
  field_simp [hu.ne']; ring

private lemma error_quotient_gaussian_bounds {s s' s'' : ℝ → ℝ} {N : ℕ}
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hs : ∀ u > 0, HasDerivAt s (s' u) u) (hs' : ∀ u > 0, HasDerivAt s' (s'' u) u)
    (hb0 : ∀ u > 0, |s u - 1| ≤ C₀ * (1 + u ^ N) * Real.exp (-u ^ 2))
    (hb1 : ∀ u > 0, |u * s' u| ≤ C₁ * (1 + u ^ N) * Real.exp (-u ^ 2))
    (hb2 : ∀ u > 0, |u ^ 2 * s'' u| ≤ C₂ * (1 + u ^ (N + 2)) * Real.exp (-u ^ 2)) :
    ∃ C > 0, ∀ u > 0,
      |(s u - 1) / u ^ 5| ≤ C * (1 + u ^ N) / u ^ 5 * Real.exp (-u ^ 2) ∧
        |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C * (1 + u ^ N) / u ^ 6 * Real.exp (-u ^ 2) ∧
        |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤
          C * (1 + u ^ (N + 2)) / u ^ 7 * Real.exp (-u ^ 2) := by
  refine ⟨C₂ + 20 * C₁ + 60 * C₀, by positivity, fun u hu ↦ ?_⟩
  have h1N : 1 + u ^ N ≤ 2 * (1 + u ^ (N + 2)) := by
    linarith [pow_le_one_add_pow hu.le (Nat.le_add_right N 2), pow_nonneg hu.le (N + 2)]
  have h1N_nn : 0 ≤ 1 + u ^ N := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (pow_pos hu 5)]
    have h0 : |s u - 1| ≤ (C₂ + 20 * C₁ + 60 * C₀) * (1 + u ^ N) * Real.exp (-u ^ 2) :=
      (hb0 u hu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) h1N_nn) (Real.exp_pos _).le)
    exact (div_le_div_of_nonneg_right h0 (by positivity)).trans_eq (by ring)
  · rw [(hasDerivAt_error_quotient_first hs hu).deriv, abs_div, abs_of_pos (pow_pos hu 6)]
    have hnum : |u * s' u - 5 * (s u - 1)| ≤
        (C₂ + 20 * C₁ + 60 * C₀) * (1 + u ^ N) * Real.exp (-u ^ 2) := by
      have hsub := abs_sub (u * s' u) (5 * (s u - 1))
      rw [abs_mul 5, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at hsub
      have ha := hb1 u hu
      have hb := hb0 u hu
      have hle : C₁ + 5 * C₀ ≤ C₂ + 20 * C₁ + 60 * C₀ := by linarith
      have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle h1N_nn)
        (Real.exp_pos (-u ^ 2)).le
      linarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
  · rw [(hasDerivAt_error_quotient_second hs hs' hu).deriv, abs_div, abs_of_pos (pow_pos hu 7)]
    have hnum : |u ^ 2 * s'' u - 10 * u * s' u + 30 * (s u - 1)| ≤
        (C₂ + 20 * C₁ + 60 * C₀) * (1 + u ^ (N + 2)) * Real.exp (-u ^ 2) := by
      have hsub := abs_sub (u ^ 2 * s'' u) (10 * (u * s' u))
      have hadd := abs_add_le (u ^ 2 * s'' u - 10 * u * s' u) (30 * (s u - 1))
      rw [abs_mul 10, abs_of_pos (by norm_num : (0 : ℝ) < 10), ← mul_assoc] at hsub
      rw [abs_mul 30, abs_of_pos (by norm_num : (0 : ℝ) < 30)] at hadd
      have ha := hb2 u hu
      have hb := (hb1 u hu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1N hC₁.le) (Real.exp_pos _).le)
      have hc := (hb0 u hu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1N hC₀.le) (Real.exp_pos _).le)
      linarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)

private lemma error_quotient_power_bounds_of_gaussian {s : ℝ → ℝ} {N : ℕ}
    (hg : ∃ C > 0, ∀ u > 0,
      |(s u - 1) / u ^ 5| ≤ C * (1 + u ^ N) / u ^ 5 * Real.exp (-u ^ 2) ∧
        |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C * (1 + u ^ N) / u ^ 6 * Real.exp (-u ^ 2) ∧
        |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤
          C * (1 + u ^ (N + 2)) / u ^ 7 * Real.exp (-u ^ 2)) :
    ∃ C > 0, ∀ u > 0,
      |(s u - 1) / u ^ 5| ≤ C / u ^ 5 ∧
        |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C / u ^ 6 ∧
        |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤ C / u ^ 7 := by
  obtain ⟨Cg, hCg, hgauss⟩ := hg
  set M : ℝ := 2 + ((N + 2)! : ℝ)
  refine ⟨Cg * M, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨hg0, hg1, hg2⟩ := hgauss u hu
  have hexp1 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hMN : (1 + u ^ N) * Real.exp (-u ^ 2) ≤ M := by
    rw [add_mul, one_mul]
    have hp := pow_mul_exp_neg_sq_le_one_add_factorial hu.le N
    have hfac : (N ! : ℝ) ≤ ((N + 2)! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right N 2))
    linarith
  have hMN2 : (1 + u ^ (N + 2)) * Real.exp (-u ^ 2) ≤ M := by
    rw [add_mul, one_mul]
    linarith [pow_mul_exp_neg_sq_le_one_add_factorial hu.le (N + 2)]
  refine ⟨hg0.trans ?_, hg1.trans ?_, hg2.trans ?_⟩
  · rw [show Cg * (1 + u ^ N) / u ^ 5 * Real.exp (-u ^ 2) =
      Cg * ((1 + u ^ N) * Real.exp (-u ^ 2)) / u ^ 5 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMN hCg.le) (pow_pos hu 5).le
  · rw [show Cg * (1 + u ^ N) / u ^ 6 * Real.exp (-u ^ 2) =
      Cg * ((1 + u ^ N) * Real.exp (-u ^ 2)) / u ^ 6 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMN hCg.le) (pow_pos hu 6).le
  · rw [show Cg * (1 + u ^ (N + 2)) / u ^ 7 * Real.exp (-u ^ 2) =
      Cg * ((1 + u ^ (N + 2)) * Real.exp (-u ^ 2)) / u ^ 7 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMN2 hCg.le) (pow_pos hu 7).le

/-- The error quotient `u ↦ (stokesSurfaceSmoothingNew u - 1) / u ^ 5` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_stokesSurfaceSmoothingNew_error_quotient :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ (stokesSurfaceSmoothingNew u - 1) / u ^ 5) (Ioi 0) :=
  (contDiff_stokesSurfaceSmoothingNew.sub contDiff_const).contDiffOn.div
    (contDiff_id.pow 5).contDiffOn fun _ hu ↦ pow_ne_zero 5 hu.out.ne'

/-- The error quotient `u ↦ (stokesSurfaceSmoothingOrig u - 1) / u ^ 5` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_stokesSurfaceSmoothingOrig_error_quotient :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ (stokesSurfaceSmoothingOrig u - 1) / u ^ 5) (Ioi 0) :=
  (contDiff_stokesSurfaceSmoothingOrig.sub contDiff_const).contDiffOn.div
    (contDiff_id.pow 5).contDiffOn fun _ hu ↦ pow_ne_zero 5 hu.out.ne'

/-- Gaussian-weighted global bounds on `(0, ∞)` for the new surface smoothing error quotient
`E(u) = (stokesSurfaceSmoothingNew u - 1) / u ^ 5` and its first two derivatives. -/
theorem exists_deriv_stokesSurfaceSmoothingNew_error_quotient_gaussian_bounds :
    ∃ C > 0, ∀ u > 0,
      |(stokesSurfaceSmoothingNew u - 1) / u ^ 5| ≤
          C * (1 + u ^ 7) / u ^ 5 * Real.exp (-u ^ 2) ∧
        |deriv (fun t ↦ (stokesSurfaceSmoothingNew t - 1) / t ^ 5) u| ≤
          C * (1 + u ^ 7) / u ^ 6 * Real.exp (-u ^ 2) ∧
        |deriv (deriv (fun t ↦ (stokesSurfaceSmoothingNew t - 1) / t ^ 5)) u| ≤
          C * (1 + u ^ 9) / u ^ 7 * Real.exp (-u ^ 2) := by
  let s' : ℝ → ℝ := fun u ↦
    16 / (9 * Real.sqrt Real.pi) * u ^ 4 * (4 - u ^ 2) * Real.exp (-u ^ 2)
  let s'' : ℝ → ℝ := fun u ↦
    32 / (9 * Real.sqrt Real.pi) * (8 * u ^ 3 - 7 * u ^ 5 + u ^ 7) * Real.exp (-u ^ 2)
  have hs' : ∀ u > 0, HasDerivAt s' (s'' u) u := fun u _ ↦ by
    have hP : HasDerivAt (fun x : ℝ ↦ 16 / (9 * Real.sqrt Real.pi) * (4 * x ^ 4 - x ^ 6))
        (16 / (9 * Real.sqrt Real.pi) * (16 * u ^ 3 - 6 * u ^ 5)) u :=
      ((((hasDerivAt_pow 4 u).const_mul 4).sub (hasDerivAt_pow 6 u)).congr_deriv
        (by ring)).const_mul _
    exact ((hasDerivAt_mul_exp_neg_sq hP).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [s']; ring)).congr_deriv
      (by dsimp only [s'']; ring)
  refine error_quotient_gaussian_bounds (s' := s') (s'' := s'')
    (N := 7) (C₀ := 12) (C₁ := 10) (C₂ := 60)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u _ ↦ hasDerivAt_stokesSurfaceSmoothingNew u) hs' ?_ ?_ ?_
  · intro u hu
    have h57 : 1 + u ^ 5 ≤ 2 * (1 + u ^ 7) := by
      linarith [pow_le_one_add_pow hu.le (by decide : 5 ≤ 7), pow_nonneg hu.le 7]
    exact (abs_stokesSurfaceSmoothingNew_sub_one_le hu.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · intro u hu
    have hu5 : u ^ 5 ≤ 1 + u ^ 7 := pow_le_one_add_pow hu.le (by decide : 5 ≤ 7)
    have hu7 : u ^ 7 ≤ 1 + u ^ 7 := pow_le_one_add_pow hu.le le_rfl
    rw [show u * s' u =
        ((64 / 9 * u ^ 5 - 16 / 9 * u ^ 7) / Real.sqrt Real.pi) * Real.exp (-u ^ 2) by
      dsimp only [s']; ring,
      abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Real.pi),
      abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) one_lt_sqrt_pi.le).trans ?_)
      (Real.exp_pos _).le
    rw [abs_le]; constructor <;> linarith [pow_nonneg hu.le 5, pow_nonneg hu.le 7]
  · intro u hu
    have hu5 : u ^ 5 ≤ 1 + u ^ 9 := pow_le_one_add_pow hu.le (by decide : 5 ≤ 9)
    have hu7 : u ^ 7 ≤ 1 + u ^ 9 := pow_le_one_add_pow hu.le (by decide : 7 ≤ 9)
    have hu9 : u ^ 9 ≤ 1 + u ^ 9 := pow_le_one_add_pow hu.le le_rfl
    rw [show u ^ 2 * s'' u =
        ((256 / 9 * u ^ 5 - 224 / 9 * u ^ 7 + 32 / 9 * u ^ 9) / Real.sqrt Real.pi) *
          Real.exp (-u ^ 2) by dsimp only [s'']; ring,
      abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Real.pi),
      abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) one_lt_sqrt_pi.le).trans ?_)
      (Real.exp_pos _).le
    rw [abs_le]
    constructor <;> linarith [pow_nonneg hu.le 5, pow_nonneg hu.le 7, pow_nonneg hu.le 9]

/-- Global inverse-power bounds on `(0, ∞)` for the new surface smoothing error quotient
`E(u) = (stokesSurfaceSmoothingNew u - 1) / u ^ 5` and its first two derivatives. -/
theorem exists_deriv_stokesSurfaceSmoothingNew_error_quotient_bounds :
    ∃ C > 0, ∀ u > 0,
      |(stokesSurfaceSmoothingNew u - 1) / u ^ 5| ≤ C / u ^ 5 ∧
        |deriv (fun t ↦ (stokesSurfaceSmoothingNew t - 1) / t ^ 5) u| ≤ C / u ^ 6 ∧
        |deriv (deriv (fun t ↦ (stokesSurfaceSmoothingNew t - 1) / t ^ 5)) u| ≤ C / u ^ 7 :=
  error_quotient_power_bounds_of_gaussian
    exists_deriv_stokesSurfaceSmoothingNew_error_quotient_gaussian_bounds

/-- Gaussian-weighted global bounds on `(0, ∞)` for the original surface smoothing error quotient
`E(u) = (stokesSurfaceSmoothingOrig u - 1) / u ^ 5` and its first two derivatives. -/
theorem exists_deriv_stokesSurfaceSmoothingOrig_error_quotient_gaussian_bounds :
    ∃ C > 0, ∀ u > 0,
      |(stokesSurfaceSmoothingOrig u - 1) / u ^ 5| ≤
          C * (1 + u ^ 9) / u ^ 5 * Real.exp (-u ^ 2) ∧
        |deriv (fun t ↦ (stokesSurfaceSmoothingOrig t - 1) / t ^ 5) u| ≤
          C * (1 + u ^ 9) / u ^ 6 * Real.exp (-u ^ 2) ∧
        |deriv (deriv (fun t ↦ (stokesSurfaceSmoothingOrig t - 1) / t ^ 5)) u| ≤
          C * (1 + u ^ 11) / u ^ 7 * Real.exp (-u ^ 2) := by
  let s' : ℝ → ℝ := fun u ↦
    32 / (9 * Real.sqrt Real.pi) * u ^ 4 * (12 - 8 * u ^ 2 + u ^ 4) * Real.exp (-u ^ 2)
  let s'' : ℝ → ℝ := fun u ↦
    64 / (9 * Real.sqrt Real.pi) * (24 * u ^ 3 - 36 * u ^ 5 + 12 * u ^ 7 - u ^ 9) *
      Real.exp (-u ^ 2)
  have hs' : ∀ u > 0, HasDerivAt s' (s'' u) u := fun u _ ↦ by
    have hP : HasDerivAt
        (fun x : ℝ ↦ 32 / (9 * Real.sqrt Real.pi) * (12 * x ^ 4 - 8 * x ^ 6 + x ^ 8))
        (32 / (9 * Real.sqrt Real.pi) * (48 * u ^ 3 - 48 * u ^ 5 + 8 * u ^ 7)) u :=
      (((((hasDerivAt_pow 4 u).const_mul 12).sub ((hasDerivAt_pow 6 u).const_mul 8)).add
        (hasDerivAt_pow 8 u)).congr_deriv (by ring)).const_mul _
    exact ((hasDerivAt_mul_exp_neg_sq hP).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [s']; ring)).congr_deriv
      (by dsimp only [s'']; ring)
  refine error_quotient_gaussian_bounds (s' := s') (s'' := s'')
    (N := 9) (C₀ := 30) (C₁ := 75) (C₂ := 520)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u _ ↦ hasDerivAt_stokesSurfaceSmoothingOrig u) hs' ?_ ?_ ?_
  · intro u hu
    have h79 : 1 + u ^ 7 ≤ 2 * (1 + u ^ 9) := by
      linarith [pow_le_one_add_pow hu.le (by decide : 7 ≤ 9), pow_nonneg hu.le 9]
    exact (abs_stokesSurfaceSmoothingOrig_sub_one_le hu.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · intro u hu
    have hu5 : u ^ 5 ≤ 1 + u ^ 9 := pow_le_one_add_pow hu.le (by decide : 5 ≤ 9)
    have hu7 : u ^ 7 ≤ 1 + u ^ 9 := pow_le_one_add_pow hu.le (by decide : 7 ≤ 9)
    have hu9 : u ^ 9 ≤ 1 + u ^ 9 := pow_le_one_add_pow hu.le le_rfl
    rw [show u * s' u =
        ((384 / 9 * u ^ 5 - 256 / 9 * u ^ 7 + 32 / 9 * u ^ 9) / Real.sqrt Real.pi) *
          Real.exp (-u ^ 2) by dsimp only [s']; ring,
      abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Real.pi),
      abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) one_lt_sqrt_pi.le).trans ?_)
      (Real.exp_pos _).le
    rw [abs_le]
    constructor <;> linarith [pow_nonneg hu.le 5, pow_nonneg hu.le 7, pow_nonneg hu.le 9]
  · intro u hu
    have hu5 : u ^ 5 ≤ 1 + u ^ 11 := pow_le_one_add_pow hu.le (by decide : 5 ≤ 11)
    have hu7 : u ^ 7 ≤ 1 + u ^ 11 := pow_le_one_add_pow hu.le (by decide : 7 ≤ 11)
    have hu9 : u ^ 9 ≤ 1 + u ^ 11 := pow_le_one_add_pow hu.le (by decide : 9 ≤ 11)
    have hu11 : u ^ 11 ≤ 1 + u ^ 11 := pow_le_one_add_pow hu.le le_rfl
    rw [show u ^ 2 * s'' u =
        ((1536 / 9 * u ^ 5 - 2304 / 9 * u ^ 7 + 768 / 9 * u ^ 9 - 64 / 9 * u ^ 11) /
          Real.sqrt Real.pi) * Real.exp (-u ^ 2) by dsimp only [s'']; ring,
      abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Real.pi),
      abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) one_lt_sqrt_pi.le).trans ?_)
      (Real.exp_pos _).le
    rw [abs_le]
    constructor <;>
      linarith [pow_nonneg hu.le 5, pow_nonneg hu.le 7, pow_nonneg hu.le 9, pow_nonneg hu.le 11]

/-- Global inverse-power bounds on `(0, ∞)` for the original surface smoothing error quotient
`E(u) = (stokesSurfaceSmoothingOrig u - 1) / u ^ 5` and its first two derivatives. -/
theorem exists_deriv_stokesSurfaceSmoothingOrig_error_quotient_bounds :
    ∃ C > 0, ∀ u > 0,
      |(stokesSurfaceSmoothingOrig u - 1) / u ^ 5| ≤ C / u ^ 5 ∧
        |deriv (fun t ↦ (stokesSurfaceSmoothingOrig t - 1) / t ^ 5) u| ≤ C / u ^ 6 ∧
        |deriv (deriv (fun t ↦ (stokesSurfaceSmoothingOrig t - 1) / t ^ 5)) u| ≤ C / u ^ 7 :=
  error_quotient_power_bounds_of_gaussian
    exists_deriv_stokesSurfaceSmoothingOrig_error_quotient_gaussian_bounds

/-! ### Section 5: Exact Improper Moment Integrals and Uniqueness Characterizations -/

private lemma integrableOn_pow_mul_of_sub_one_bound {s : ℝ → ℝ} (hs : Continuous s)
    {C : ℝ} {N : ℕ} (hb : ∀ r ≥ 0, |s r - 1| ≤ C * (1 + r ^ N) * Real.exp (-r ^ 2)) (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (s r - 1)) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun r : ℝ ↦ C * (r ^ k * Real.exp (-r ^ 2) + r ^ (k + N) * Real.exp (-r ^ 2))) (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_sq k).add (integrableOn_pow_mul_exp_neg_sq (k + N))).const_mul C
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.out.le k)]
  exact (mul_le_mul_of_nonneg_left (hb r hr.out.le) (pow_nonneg hr.out.le k)).trans_eq
    (by rw [pow_add]; ring)

/-- Every polynomial moment `r ↦ r ^ k * (stokesBaseSmoothing r - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_stokesBaseSmoothing_sub_one (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (stokesBaseSmoothing r - 1)) (Ioi 0) :=
  integrableOn_pow_mul_of_sub_one_bound continuous_stokesBaseSmoothing
    (fun _ hr ↦ abs_stokesBaseSmoothing_sub_one_le hr) k

/-- Every polynomial moment `r ↦ r ^ k * (stokesSurfaceSmoothingNew r - 1)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_pow_mul_stokesSurfaceSmoothingNew_sub_one (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (stokesSurfaceSmoothingNew r - 1)) (Ioi 0) :=
  integrableOn_pow_mul_of_sub_one_bound continuous_stokesSurfaceSmoothingNew
    (fun _ hr ↦ abs_stokesSurfaceSmoothingNew_sub_one_le hr) k

/-- Every polynomial moment `r ↦ r ^ k * (stokesSurfaceSmoothingOrig r - 1)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_pow_mul_stokesSurfaceSmoothingOrig_sub_one (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (stokesSurfaceSmoothingOrig r - 1)) (Ioi 0) :=
  integrableOn_pow_mul_of_sub_one_bound continuous_stokesSurfaceSmoothingOrig
    (fun _ hr ↦ abs_stokesSurfaceSmoothingOrig_sub_one_le hr) k

/-- `r ↦ r ^ 2 * (stokesBaseSmoothing r - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_stokesBaseSmoothing_sub_one :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * (stokesBaseSmoothing r - 1)) (Ioi 0) :=
  integrableOn_pow_mul_stokesBaseSmoothing_sub_one 2

/-- `r ↦ stokesBaseSmoothing r - 1` is integrable on `(0, ∞)`. -/
theorem integrableOn_stokesBaseSmoothing_sub_one :
    IntegrableOn (fun r : ℝ ↦ stokesBaseSmoothing r - 1) (Ioi 0) := by
  simpa using integrableOn_pow_mul_stokesBaseSmoothing_sub_one 0

/-- `r ↦ r ^ 2 * (r * deriv stokesBaseSmoothing r)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_mul_deriv_stokesBaseSmoothing :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * (r * deriv stokesBaseSmoothing r)) (Ioi 0) := by
  rw [show (fun r : ℝ ↦ r ^ 2 * (r * deriv stokesBaseSmoothing r)) =
      fun r : ℝ ↦ 8 / (3 * Real.sqrt Real.pi) * (r ^ 7 * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_stokesBaseSmoothing]; ring]
  exact (integrableOn_pow_mul_exp_neg_sq 7).const_mul _

/-- `r ↦ r * deriv stokesBaseSmoothing r` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_deriv_stokesBaseSmoothing :
    IntegrableOn (fun r : ℝ ↦ r * deriv stokesBaseSmoothing r) (Ioi 0) := by
  rw [show (fun r : ℝ ↦ r * deriv stokesBaseSmoothing r) =
      fun r : ℝ ↦ 8 / (3 * Real.sqrt Real.pi) * (r ^ 5 * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_stokesBaseSmoothing]; ring]
  exact (integrableOn_pow_mul_exp_neg_sq 5).const_mul _

/-- `r ↦ r ^ 2 * (r ^ 2 * deriv (deriv stokesBaseSmoothing) r)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_sq_mul_deriv_deriv_stokesBaseSmoothing :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * (r ^ 2 * deriv (deriv stokesBaseSmoothing) r)) (Ioi 0) := by
  rw [show (fun r : ℝ ↦ r ^ 2 * (r ^ 2 * deriv (deriv stokesBaseSmoothing) r)) =
      fun r : ℝ ↦ 16 / (3 * Real.sqrt Real.pi) *
        (2 * (r ^ 7 * Real.exp (-r ^ 2)) - r ^ 9 * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_deriv_stokesBaseSmoothing]; ring]
  exact (((integrableOn_pow_mul_exp_neg_sq 7).const_mul 2).sub
    (integrableOn_pow_mul_exp_neg_sq 9)).const_mul _

/-- `r ↦ r ^ 2 * deriv (deriv stokesBaseSmoothing) r` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_deriv_deriv_stokesBaseSmoothing :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * deriv (deriv stokesBaseSmoothing) r) (Ioi 0) := by
  rw [show (fun r : ℝ ↦ r ^ 2 * deriv (deriv stokesBaseSmoothing) r) =
      fun r : ℝ ↦ 16 / (3 * Real.sqrt Real.pi) *
        (2 * (r ^ 5 * Real.exp (-r ^ 2)) - r ^ 7 * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_deriv_stokesBaseSmoothing]; ring]
  exact (((integrableOn_pow_mul_exp_neg_sq 5).const_mul 2).sub
    (integrableOn_pow_mul_exp_neg_sq 7)).const_mul _

/-- `r ↦ r ^ 2 * (stokesSurfaceSmoothingNew r - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_stokesSurfaceSmoothingNew_sub_one :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * (stokesSurfaceSmoothingNew r - 1)) (Ioi 0) :=
  integrableOn_pow_mul_stokesSurfaceSmoothingNew_sub_one 2

/-- `r ↦ stokesSurfaceSmoothingNew r - 1` is integrable on `(0, ∞)`. -/
theorem integrableOn_stokesSurfaceSmoothingNew_sub_one :
    IntegrableOn (fun r : ℝ ↦ stokesSurfaceSmoothingNew r - 1) (Ioi 0) := by
  simpa using integrableOn_pow_mul_stokesSurfaceSmoothingNew_sub_one 0

/-- `r ↦ r ^ 2 * (stokesSurfaceSmoothingOrig r - 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_stokesSurfaceSmoothingOrig_sub_one :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * (stokesSurfaceSmoothingOrig r - 1)) (Ioi 0) :=
  integrableOn_pow_mul_stokesSurfaceSmoothingOrig_sub_one 2

/-- `r ↦ stokesSurfaceSmoothingOrig r - 1` is integrable on `(0, ∞)`. -/
theorem integrableOn_stokesSurfaceSmoothingOrig_sub_one :
    IntegrableOn (fun r : ℝ ↦ stokesSurfaceSmoothingOrig r - 1) (Ioi 0) := by
  simpa using integrableOn_pow_mul_stokesSurfaceSmoothingOrig_sub_one 0

private lemma integral_Ioi_pow_odd_mul_exp_neg_sq (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * k + 1) * Real.exp (-r ^ 2) = (k ! : ℝ) / 2 := by
  induction k with
  | zero =>
    have hF : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -(1 / 2) * Real.exp (-x ^ 2))
        (r ^ 1 * Real.exp (-r ^ 2)) r := fun r _ ↦ by
      have hP : HasDerivAt (fun _ : ℝ ↦ -(1 / 2 : ℝ)) 0 r := hasDerivAt_const r _
      exact (hasDerivAt_mul_exp_neg_sq hP).congr_deriv (by ring)
    have htop : Tendsto (fun x : ℝ ↦ -(1 / 2) * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq_atTop 0).const_mul (-(1 / 2 : ℝ))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF (integrableOn_pow_mul_exp_neg_sq 1) htop]
    norm_num
  | succ k ih =>
    let F : ℝ → ℝ := fun x ↦ -(1 / 2) * x ^ (2 * k + 2) * Real.exp (-x ^ 2)
    have hF : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F
        (r ^ (2 * (k + 1) + 1) * Real.exp (-r ^ 2) -
          (k + 1 : ℝ) * (r ^ (2 * k + 1) * Real.exp (-r ^ 2))) r := fun r _ ↦ by
      have hP : HasDerivAt (fun x : ℝ ↦ -(1 / 2) * x ^ (2 * k + 2))
          (-(k + 1 : ℝ) * r ^ (2 * k + 1)) r := by
        refine ((hasDerivAt_pow (2 * k + 2) r).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
        push_cast; ring
      refine ((hasDerivAt_mul_exp_neg_sq hP).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only [F])).congr_deriv ?_
      have hpow : r * r ^ (2 * k + 2) = r ^ (2 * (k + 1) + 1) := (pow_succ' r (2 * k + 2)).symm
      linear_combination Real.exp (-r ^ 2) * hpow
    have htop : Tendsto F atTop (𝓝 0) := by
      have hrew : F = fun x : ℝ ↦ -(1 / 2) * (x ^ (2 * k + 2) * Real.exp (-x ^ 2)) := by
        funext x; dsimp only [F]; ring
      rw [hrew]; simpa using (tendsto_pow_mul_exp_neg_sq_atTop (2 * k + 2)).const_mul (-(1 / 2 : ℝ))
    have hi1 := integrableOn_pow_mul_exp_neg_sq (2 * (k + 1) + 1)
    have hi2 := (integrableOn_pow_mul_exp_neg_sq (2 * k + 1)).const_mul (k + 1 : ℝ)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF (hi1.sub hi2) htop
    have hF0 : F 0 = 0 := by dsimp only [F]; simp
    rw [hF0, sub_zero, integral_sub hi1 hi2, integral_const_mul, ih, sub_eq_zero] at hftc
    rw [hftc, Nat.factorial_succ]; push_cast; ring

/-- Exact improper second moment of `r * s₃'(r)` on `(0, ∞)`:
`∫_(0, ∞) r ^ 2 * (r * s₃'(r)) = 8 / √π`. -/
theorem integral_Ioi_sq_mul_mul_deriv_stokesBaseSmoothing :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (r * deriv stokesBaseSmoothing r) = 8 / Real.sqrt Real.pi := by
  rw [show (fun r : ℝ ↦ r ^ 2 * (r * deriv stokesBaseSmoothing r)) =
      fun r : ℝ ↦ 8 / (3 * Real.sqrt Real.pi) * (r ^ (2 * 3 + 1) * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_stokesBaseSmoothing]; ring,
    integral_const_mul, integral_Ioi_pow_odd_mul_exp_neg_sq 3]
  norm_num; ring

/-- Exact improper zeroth moment of `r * s₃'(r)` on `(0, ∞)`:
`∫_(0, ∞) r * s₃'(r) = 8 / (3 * √π)`. -/
theorem integral_Ioi_mul_deriv_stokesBaseSmoothing :
    ∫ r in Ioi (0 : ℝ), r * deriv stokesBaseSmoothing r = 8 / (3 * Real.sqrt Real.pi) := by
  rw [show (fun r : ℝ ↦ r * deriv stokesBaseSmoothing r) =
      fun r : ℝ ↦ 8 / (3 * Real.sqrt Real.pi) * (r ^ (2 * 2 + 1) * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_stokesBaseSmoothing]; ring,
    integral_const_mul, integral_Ioi_pow_odd_mul_exp_neg_sq 2]
  norm_num

/-- Exact improper second moment of `r ^ 2 * s₃''(r)` on `(0, ∞)`:
`∫_(0, ∞) r ^ 2 * (r ^ 2 * s₃''(r)) = -32 / √π`. -/
theorem integral_Ioi_sq_mul_sq_mul_deriv_deriv_stokesBaseSmoothing :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ 2 * deriv (deriv stokesBaseSmoothing) r) =
      -32 / Real.sqrt Real.pi := by
  rw [show (fun r : ℝ ↦ r ^ 2 * (r ^ 2 * deriv (deriv stokesBaseSmoothing) r)) =
      fun r : ℝ ↦ 32 / (3 * Real.sqrt Real.pi) * (r ^ (2 * 3 + 1) * Real.exp (-r ^ 2)) -
        16 / (3 * Real.sqrt Real.pi) * (r ^ (2 * 4 + 1) * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_deriv_stokesBaseSmoothing]; ring,
    integral_sub ((integrableOn_pow_mul_exp_neg_sq 7).const_mul _)
      ((integrableOn_pow_mul_exp_neg_sq 9).const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioi_pow_odd_mul_exp_neg_sq 3,
    integral_Ioi_pow_odd_mul_exp_neg_sq 4]
  norm_num; ring

/-- Exact improper zeroth moment of `r ^ 2 * s₃''(r)` on `(0, ∞)`:
`∫_(0, ∞) r ^ 2 * s₃''(r) = -16 / (3 * √π)`. -/
theorem integral_Ioi_sq_mul_deriv_deriv_stokesBaseSmoothing :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * deriv (deriv stokesBaseSmoothing) r =
      -16 / (3 * Real.sqrt Real.pi) := by
  rw [show (fun r : ℝ ↦ r ^ 2 * deriv (deriv stokesBaseSmoothing) r) =
      fun r : ℝ ↦ 32 / (3 * Real.sqrt Real.pi) * (r ^ (2 * 2 + 1) * Real.exp (-r ^ 2)) -
        16 / (3 * Real.sqrt Real.pi) * (r ^ (2 * 3 + 1) * Real.exp (-r ^ 2)) from
    funext fun r ↦ by rw [deriv_deriv_stokesBaseSmoothing]; ring,
    integral_sub ((integrableOn_pow_mul_exp_neg_sq 5).const_mul _)
      ((integrableOn_pow_mul_exp_neg_sq 7).const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioi_pow_odd_mul_exp_neg_sq 2,
    integral_Ioi_pow_odd_mul_exp_neg_sq 3]
  norm_num; ring

private lemma integral_Ioi_pow_mul_stokesBaseSmoothing_sub_one_eq (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ k * (stokesBaseSmoothing r - 1) =
      -(1 / (k + 1 : ℝ)) * ∫ r in Ioi (0 : ℝ), r ^ k * (r * deriv stokesBaseSmoothing r) := by
  let F : ℝ → ℝ := fun r ↦ 1 / (k + 1 : ℝ) * r ^ (k + 1) * (stokesBaseSmoothing r - 1)
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hF : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F
      (r ^ k * (stokesBaseSmoothing r - 1) +
        1 / (k + 1 : ℝ) * (r ^ k * (r * deriv stokesBaseSmoothing r))) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 / (k + 1 : ℝ) * x ^ (k + 1)) (r ^ k) r := by
      refine ((hasDerivAt_pow (k + 1) r).const_mul (1 / (k + 1 : ℝ))).congr_deriv ?_
      push_cast; field_simp [hk]
    have h2 : HasDerivAt (fun x ↦ stokesBaseSmoothing x - 1) (deriv stokesBaseSmoothing r) r :=
      ((hasDerivAt_stokesBaseSmoothing r).sub_const 1).congr_deriv
        (deriv_stokesBaseSmoothing r).symm
    refine (h1.mul h2).congr_deriv ?_
    rw [pow_succ]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun r : ℝ ↦ 5 / (k + 1 : ℝ) *
          (r ^ (k + 1) * Real.exp (-r ^ 2) + r ^ (k + 4) * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_exp_neg_sq_atTop (k + 1)).add
        (tendsto_pow_mul_exp_neg_sq_atTop (k + 4))).const_mul (5 / (k + 1 : ℝ))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with r hr
    have hr0 : 0 ≤ r := hr
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (pow_nonneg hr0 (k + 1))]
    refine (mul_le_mul_of_nonneg_left (abs_stokesBaseSmoothing_sub_one_le hr0)
      (by positivity)).trans_eq ?_
    rw [show k + 4 = (k + 1) + 3 by omega, pow_add]; ring
  have hi1 := integrableOn_pow_mul_stokesBaseSmoothing_sub_one k
  have hi2 : IntegrableOn
      (fun r : ℝ ↦ 1 / (k + 1 : ℝ) * (r ^ k * (r * deriv stokesBaseSmoothing r))) (Ioi 0) := by
    refine Integrable.const_mul ?_ (1 / (k + 1 : ℝ))
    rw [show (fun r : ℝ ↦ r ^ k * (r * deriv stokesBaseSmoothing r)) =
        fun r : ℝ ↦ 8 / (3 * Real.sqrt Real.pi) * (r ^ (k + 5) * Real.exp (-r ^ 2)) from
      funext fun r ↦ by rw [deriv_stokesBaseSmoothing, pow_add]; ring]
    exact (integrableOn_pow_mul_exp_neg_sq (k + 5)).const_mul _
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF (hi1.add hi2) htop
  have hF0 : F 0 = 0 := by dsimp only [F]; simp
  rw [hF0, sub_zero, integral_add hi1 hi2, integral_const_mul] at hftc
  linarith

/-- Exact improper second moment of `stokesBaseSmoothing r - 1` on `(0, ∞)`:
`∫_(0, ∞) r ^ 2 * (s₃(r) - 1) = -8 / (3 * √π)`. -/
theorem integral_Ioi_sq_mul_stokesBaseSmoothing_sub_one :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (stokesBaseSmoothing r - 1) = -8 / (3 * Real.sqrt Real.pi) := by
  rw [integral_Ioi_pow_mul_stokesBaseSmoothing_sub_one_eq 2,
    integral_Ioi_sq_mul_mul_deriv_stokesBaseSmoothing]
  norm_num; ring

/-- Exact improper zeroth moment of `stokesBaseSmoothing r - 1` on `(0, ∞)`:
`∫_(0, ∞) (s₃(r) - 1) = -8 / (3 * √π)`. -/
theorem integral_Ioi_stokesBaseSmoothing_sub_one :
    ∫ r in Ioi (0 : ℝ), (stokesBaseSmoothing r - 1) = -8 / (3 * Real.sqrt Real.pi) := by
  simpa [integral_Ioi_mul_deriv_stokesBaseSmoothing, neg_div] using
    integral_Ioi_pow_mul_stokesBaseSmoothing_sub_one_eq 0

private lemma integral_Ioi_sq_mul_two_param_ansatz (a b : ℝ) :
    ∫ r in Ioi (0 : ℝ),
        r ^ 2 * (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r +
          b * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) =
      8 / (3 * Real.sqrt Real.pi) * (-1 + 3 * a - 12 * b) := by
  have hi1 := integrableOn_sq_mul_stokesBaseSmoothing_sub_one
  have hi2 := integrableOn_sq_mul_mul_deriv_stokesBaseSmoothing.const_mul a
  have hi3 := integrableOn_sq_mul_sq_mul_deriv_deriv_stokesBaseSmoothing.const_mul b
  have hadd1 := integral_add (hi1.add hi2) hi3
  have hadd2 := integral_add hi1 hi2
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [show (fun r : ℝ ↦ r ^ 2 * (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r +
        b * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1)) =
      fun r : ℝ ↦ (r ^ 2 * (stokesBaseSmoothing r - 1) +
        a * (r ^ 2 * (r * deriv stokesBaseSmoothing r))) +
        b * (r ^ 2 * (r ^ 2 * deriv (deriv stokesBaseSmoothing) r)) from funext fun r ↦ by ring,
    hadd1, hadd2, integral_const_mul, integral_const_mul,
    integral_Ioi_sq_mul_stokesBaseSmoothing_sub_one,
    integral_Ioi_sq_mul_mul_deriv_stokesBaseSmoothing,
    integral_Ioi_sq_mul_sq_mul_deriv_deriv_stokesBaseSmoothing]
  ring

private lemma integral_Ioi_zeroth_two_param_ansatz (a b : ℝ) :
    ∫ r in Ioi (0 : ℝ),
        (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r +
          b * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) =
      8 / (3 * Real.sqrt Real.pi) * (-1 + a - 2 * b) := by
  have hi1 := integrableOn_stokesBaseSmoothing_sub_one
  have hi2 := integrableOn_mul_deriv_stokesBaseSmoothing.const_mul a
  have hi3 := integrableOn_sq_mul_deriv_deriv_stokesBaseSmoothing.const_mul b
  have hadd1 := integral_add (hi1.add hi2) hi3
  have hadd2 := integral_add hi1 hi2
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [show (fun r : ℝ ↦ stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r +
        b * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) =
      fun r : ℝ ↦ ((stokesBaseSmoothing r - 1) + a * (r * deriv stokesBaseSmoothing r)) +
        b * (r ^ 2 * deriv (deriv stokesBaseSmoothing) r) from funext fun r ↦ by ring,
    hadd1, hadd2, integral_const_mul, integral_const_mul,
    integral_Ioi_stokesBaseSmoothing_sub_one,
    integral_Ioi_mul_deriv_stokesBaseSmoothing,
    integral_Ioi_sq_mul_deriv_deriv_stokesBaseSmoothing]
  ring

/-- **Main Moment Theorem (`\label{Integral_condition}`)** for `stokesSurfaceSmoothingNew`:
`∫_(0, ∞) r ^ 2 * (stokesSurfaceSmoothingNew r - 1) = 0`. -/
theorem integral_Ioi_sq_mul_stokesSurfaceSmoothingNew_sub_one :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (stokesSurfaceSmoothingNew r - 1) = 0 := by
  rw [show (fun r : ℝ ↦ r ^ 2 * (stokesSurfaceSmoothingNew r - 1)) =
      fun r : ℝ ↦ r ^ 2 * (stokesBaseSmoothing r + (1 / 3 : ℝ) * r * deriv stokesBaseSmoothing r +
        (0 : ℝ) * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) from
    funext fun r ↦ by rw [stokesSurfaceSmoothingNew_eq_ansatz]; ring,
    integral_Ioi_sq_mul_two_param_ansatz]
  ring

/-- **One-Parameter Moment Uniqueness**: among the family `s(r) = s₃(r) + a * r * s₃'(r)`, the
moment condition `∫_(0, ∞) r ^ 2 * (s(r) - 1) = 0` holds if and only if `a = 1 / 3`. -/
theorem integral_Ioi_sq_mul_stokesBaseSmoothing_ansatz_eq_zero_iff (a : ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r - 1) =
      0 ↔ a = 1 / 3 := by
  have hcoef : (8 / (3 * Real.sqrt Real.pi) : ℝ) ≠ 0 := by positivity
  rw [show (fun r : ℝ ↦
        r ^ 2 * (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r - 1)) =
      fun r : ℝ ↦ r ^ 2 * (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r +
        (0 : ℝ) * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) from funext fun r ↦ by ring,
    integral_Ioi_sq_mul_two_param_ansatz, mul_eq_zero, or_iff_right hcoef]
  constructor <;> intro ha <;> linarith

/-- Exact zeroth moment of `stokesSurfaceSmoothingNew r - 1` on `(0, ∞)`:
`∫_(0, ∞) (stokesSurfaceSmoothingNew r - 1) = -16 / (9 * √π)`. -/
theorem integral_Ioi_stokesSurfaceSmoothingNew_sub_one :
    ∫ r in Ioi (0 : ℝ), (stokesSurfaceSmoothingNew r - 1) = -16 / (9 * Real.sqrt Real.pi) := by
  rw [show (fun r : ℝ ↦ stokesSurfaceSmoothingNew r - 1) =
      fun r : ℝ ↦ stokesBaseSmoothing r + (1 / 3 : ℝ) * r * deriv stokesBaseSmoothing r +
        (0 : ℝ) * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1 from
    funext fun r ↦ by rw [stokesSurfaceSmoothingNew_eq_ansatz]; ring,
    integral_Ioi_zeroth_two_param_ansatz]
  ring

/-- The zeroth moment of `stokesSurfaceSmoothingNew r - 1` on `(0, ∞)` is strictly non-zero. -/
theorem integral_Ioi_stokesSurfaceSmoothingNew_sub_one_ne_zero :
    ∫ r in Ioi (0 : ℝ), (stokesSurfaceSmoothingNew r - 1) ≠ 0 := by
  rw [integral_Ioi_stokesSurfaceSmoothingNew_sub_one]
  exact div_ne_zero (by norm_num) (by positivity)

/-- Second moment vanishing for the original smoothing factor `stokesSurfaceSmoothingOrig`:
`∫_(0, ∞) r ^ 2 * (stokesSurfaceSmoothingOrig r - 1) = 0`. -/
theorem integral_Ioi_sq_mul_stokesSurfaceSmoothingOrig_sub_one :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (stokesSurfaceSmoothingOrig r - 1) = 0 := by
  rw [show (fun r : ℝ ↦ r ^ 2 * (stokesSurfaceSmoothingOrig r - 1)) =
      fun r : ℝ ↦ r ^ 2 * (stokesBaseSmoothing r + (5 / 3 : ℝ) * r * deriv stokesBaseSmoothing r +
        (1 / 3 : ℝ) * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) from
    funext fun r ↦ by rw [stokesSurfaceSmoothingOrig_eq_ansatz],
    integral_Ioi_sq_mul_two_param_ansatz]
  ring

/-- Zeroth moment vanishing for the original smoothing factor `stokesSurfaceSmoothingOrig`:
`∫_(0, ∞) (stokesSurfaceSmoothingOrig r - 1) = 0`. -/
theorem integral_Ioi_stokesSurfaceSmoothingOrig_sub_one :
    ∫ r in Ioi (0 : ℝ), (stokesSurfaceSmoothingOrig r - 1) = 0 := by
  rw [show (fun r : ℝ ↦ stokesSurfaceSmoothingOrig r - 1) =
      fun r : ℝ ↦ stokesBaseSmoothing r + (5 / 3 : ℝ) * r * deriv stokesBaseSmoothing r +
        (1 / 3 : ℝ) * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1 from
    funext fun r ↦ by rw [stokesSurfaceSmoothingOrig_eq_ansatz],
    integral_Ioi_zeroth_two_param_ansatz]
  ring

/-- **Two-Parameter Moment Uniqueness**: among the family
`s(r) = s₃(r) + a * r * s₃'(r) + b * r ^ 2 * s₃''(r)`, both moment conditions
`∫_(0, ∞) r ^ 2 * (s(r) - 1) = 0` and `∫_(0, ∞) (s(r) - 1) = 0` hold simultaneously if and only
if `a = 5 / 3` and `b = 1 / 3` (yielding `stokesSurfaceSmoothingOrig`). -/
theorem integral_Ioi_stokesBaseSmoothing_two_param_ansatz_eq_zero_iff (a b : ℝ) :
    (∫ r in Ioi (0 : ℝ),
        r ^ 2 * (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r +
          b * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) = 0 ∧
      ∫ r in Ioi (0 : ℝ),
        (stokesBaseSmoothing r + a * r * deriv stokesBaseSmoothing r +
          b * r ^ 2 * deriv (deriv stokesBaseSmoothing) r - 1) = 0) ↔
      a = 5 / 3 ∧ b = 1 / 3 := by
  have hcoef : (8 / (3 * Real.sqrt Real.pi) : ℝ) ≠ 0 := by positivity
  rw [integral_Ioi_sq_mul_two_param_ansatz, integral_Ioi_zeroth_two_param_ansatz,
    mul_eq_zero, mul_eq_zero, or_iff_right hcoef, or_iff_right hcoef]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

end Papers.arxiv_2108_13330

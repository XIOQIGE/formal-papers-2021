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

public import Papers.arxiv_2112_01631.HeatHigherOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Continuum Limits, Truncation Accuracy, and Boundary Remarks for Fourth-Order Heat SD-UTM

Formalization of the remainder of §5.3 (`main.tex` lines 1400, 1446–1453, 1472–1494) of
Cisneros–Deconinck (`arXiv:2112.01631v1`):
1. Continuum limits as `h → 0` of the fourth-order boundary kernels, dispersion relation, and
   combined boundary integrand `heat4BoundaryContrib`, establishing vanishing of the second- and
   fourth-derivative boundary terms and convergence to the continuous finite-interval integrand.
2. Fourth-order `O(h^4)` spatial truncation error bounds and linear independence of the paired
   even-derivative Dirichlet boundary discretizations.
3. Remark 1: second-order centered `O(h^2)` boundary discretizations `IsHeat4DirichletOrder2Sol`,
   intended-domain benchmark solution, truncation accuracy, exact SD-UTM representation matching
   the fourth-order formula with `ddu₀ = 0` and `ddv₀ = 0`, and ODE uniqueness.
4. Remark 2: fourth-order Neumann global relation on `0 ≤ n ≤ N + 1` in the eight boundary time
   transforms `f_{-2..1}` and `g_{-1..2}`, `O(h^4)` and `O(h^3)` Neumann boundary truncation
   estimates, genuine-parameter counterexample for the unreflected right-boundary stencil, and
   closure of the reflected Neumann boundary system.

Formalized under standard Lean axioms.

## Main declarations

* `tendsto_heat4Kernel`, `heat4DerivKernel_div_asymptotic`, `tendsto_heat4Dispersion`,
  `tendsto_heat4DerivBoundaryTerm`, `tendsto_heat4BoundaryContrib`: continuum limits as `h → 0`.
* `heat4_centered_stencil_error`, `heat4_qxx2_stencil_error`,
  `heat4_boundary_stencils_linearIndependent`: `O(h^4)` accuracy and linear independence of the
  fourth-order Dirichlet boundary stencils.
* `IsHeat4DirichletOrder2Sol`, `heat4DirichletOrder2_benchmark_quadratic`,
  `heat4_order2_boundary_stencil_error`, `soln_heat_centered4_order2_eq_sol`,
  `eq_of_isHeat4DirichletOrder2Sol`: Remark 1 second-order boundary closure, SD-UTM integral
  representation, and ODE uniqueness.
* `heat4NeumannBoundaryF`, `heat4NeumannBoundaryG`, `globalRelation_heat4Neumann`,
  `heat4_neumann_centered_stencil_error`, `heat4_neumann_left_stencil_asymptotic`,
  `heat4_neumann_left_stencil_error`, `heat4_neumann_right_stencil_asymptotic`,
  `heat4_neumann_right_stencil_error`, `IsHeat4NeumannPrintedHomogSys`,
  `erratum_heat4_neumann_right_stencil_unclosed`, `heat4_neumann_stencils_linearIndependent`,
  `heat4_neumann_reflected_stencils_solve`, `IsHeat4NeumannReflectedHomogSys`,
  `heat4_neumann_reflected_homog_eq_zero`: Remark 2 Neumann global relation, truncation bounds,
  right-stencil erratum counterexample, and reflected repair closing the `8 × 8` system.

## Source correspondence

* `main.tex` (§5.3):
  - Lines 1472–1476 (continuum limit of `\eqref{soln_heat_centered4}` to
    `\eqref{soln_heat_cont_FI}`): `tendsto_heat4Kernel`, `heat4DerivKernel_div_asymptotic`,
    `tendsto_heat4Dispersion`, `tendsto_heat4DerivBoundaryTerm`, `tendsto_heat4BoundaryContrib`.
  - `\eqref{heat_centered4}`, `\eqref{qxx_left1}`–`\eqref{qxx_right2}` (lines 1400, 1446–1453):
    `heat4_centered_stencil_error`, `heat4_qxx2_stencil_error`,
    `heat4_boundary_stencils_linearIndependent`.
  - Remark 1 (lines 1478–1484): `IsHeat4DirichletOrder2Sol`,
    `heat4DirichletOrder2_benchmark_quadratic`, `heat4_order2_boundary_stencil_error`,
    `heat4_remark1_system_solve`, `soln_heat_centered4_order2_eq_sol`,
    `eq_of_isHeat4DirichletOrder2Sol`.
  - Remark 2 (lines 1486–1494): `heat4NeumannBoundaryF`, `heat4NeumannBoundaryG`,
    `globalRelation_heat4Neumann`, `heat4_neumann_centered_stencil_error`,
    `heat4_neumann_left_stencil_asymptotic`, `heat4_neumann_left_stencil_error`,
    `heat4_neumann_right_stencil_asymptotic`, `heat4_neumann_right_stencil_error`,
    `erratum_heat4_neumann_right_stencil_unclosed`, `heat4_neumann_reflected_stencils_solve`,
    `heat4_neumann_reflected_homog_eq_zero`.

## Formalization notes

* `main.tex` §5.3 Remark 5.2 (line 1490): the displayed right-boundary discretization
  `(g_{-2} - 6 g_{-1} + 3 g_0 + 2 g_1) / (6 h) = V^{(1)}` repeats the left-boundary index offsets
  `(-2, -1, 0, 1)` instead of reflecting them to `(-1, 0, 1, 2)`. Because the Neumann global
  relation on `0 ≤ n ≤ N + 1` involves `{f_{-2..1}, g_{-1..2}}`, the printed formula introduces
  the interior nodal transform `g_{-2}` outside those eight unknowns and leaves the `8 × 9`
  system underdetermined (`erratum_heat4_neumann_right_stencil_unclosed`). Spatial reflection at
  `x = L` gives the `O(h^3)` stencil `(-2 g_{-1} - 3 g_0 + 6 g_1 - g_2) / (6 h) = V^{(1)}`, which
  stays within `{g_{-1}, g_0, g_1, g_2}` and closes the `8 × 8` system
  (`heat4_neumann_reflected_stencils_solve`, `heat4_neumann_reflected_homog_eq_zero`).
-/

public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Interval Real

/-! ### Private Taylor and Asymptotic Helpers -/

private lemma hasDerivAt_ofReal_mul_const (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
  simpa using (hasDerivAt_const t c).fun_mul (ofRealCLM.hasDerivAt (x := t))

private lemma taylor_shift_isLittleO {k : ℕ} {p : ℝ → ℂ} (hp : ContDiff ℝ k p) (x s : ℝ) :
    (fun h : ℝ ↦ p (x + s * h) - taylorWithinEval p k univ x (x + s * h)) =o[𝓝 0]
      fun h : ℝ ↦ h ^ k :=
  ((taylor_isLittleO_univ (x₀ := x) (n := k) hp).comp_tendsto (by simpa only [mul_zero, add_zero]
    using (Continuous.tendsto (by fun_prop : Continuous fun h : ℝ ↦ x + s * h) 0))).trans_isBigO
    (isBigO_iff.mpr ⟨|s| ^ k, Filter.Eventually.of_forall fun h ↦ by
      simp only [Function.comp_apply, add_sub_cancel_left, norm_pow, Real.norm_eq_abs, abs_mul,
        abs_pow, mul_pow]; rfl⟩)

private lemma taylor_shift_pred_isBigO {m : ℕ} {p : ℝ → ℂ} (hp : ContDiff ℝ (m + 1) p)
    (x s : ℝ) :
    (fun h : ℝ ↦ p (x + s * h) - taylorWithinEval p m univ x (x + s * h)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (m + 1) := by
  have hterm : (fun h : ℝ ↦
      ((Nat.factorial (m + 1) : ℝ)⁻¹ * (s * h) ^ (m + 1)) • iteratedDeriv (m + 1) p x) =O[𝓝 0]
        fun h : ℝ ↦ h ^ (m + 1) :=
    isBigO_iff.mpr ⟨|(Nat.factorial (m + 1) : ℝ)⁻¹| * |s| ^ (m + 1) *
      ‖iteratedDeriv (m + 1) p x‖, Filter.Eventually.of_forall fun h ↦ by
        simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_mul, abs_pow]
        exact le_of_eq (by ring)⟩
  refine ((taylor_shift_isLittleO hp x s).isBigO.add hterm).congr_left fun h ↦ ?_
  simp only [taylor_within_apply, Finset.sum_range_succ, iteratedDerivWithin_univ,
    add_sub_cancel_left]
  abel

private lemma div_const_mul_pow_isBigO {F : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) (d k : ℕ)
    (hF : F =O[𝓝 0] fun h : ℝ ↦ h ^ (k + d)) :
    (fun h : ℝ ↦ F h / (c * (h : ℂ) ^ d)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ k := by
  obtain ⟨M, hM⟩ := hF.bound
  refine isBigO_iff.mpr ⟨M / ‖c‖, ?_⟩
  filter_upwards [hM.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hle hh
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hd_pos : 0 < |h| ^ d := pow_pos (abs_pos.mpr hh) d
  simp only [norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs] at hle ⊢
  rw [div_le_iff₀ (mul_pos hc_pos hd_pos)]
  calc ‖F h‖ ≤ M * |h| ^ (k + d) := hle
    _ = M / ‖c‖ * |h| ^ k * (‖c‖ * |h| ^ d) := by
        rw [pow_add]; field_simp [hc_pos.ne']

private lemma taylor2_shift (p : ℝ → ℂ) (x s h : ℝ) :
    taylorWithinEval p 2 univ x (x + s * h) =
      p x + ((s : ℂ) * (h : ℂ)) * deriv p x +
        (((s : ℂ) * (h : ℂ)) ^ 2 / 2) * iteratedDeriv 2 p x := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDerivWithin_univ, add_sub_cancel_left, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, inv_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one, real_smul]
  push_cast; ring

private lemma taylor4_shift (p : ℝ → ℂ) (x s h : ℝ) :
    taylorWithinEval p 4 univ x (x + s * h) =
      p x + ((s : ℂ) * (h : ℂ)) * deriv p x +
        (((s : ℂ) * (h : ℂ)) ^ 2 / 2) * iteratedDeriv 2 p x +
        (((s : ℂ) * (h : ℂ)) ^ 3 / 6) * iteratedDeriv 3 p x +
        (((s : ℂ) * (h : ℂ)) ^ 4 / 24) * iteratedDeriv 4 p x := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDerivWithin_univ, add_sub_cancel_left, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, inv_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one, real_smul]
  push_cast; ring

private lemma taylor5_shift (p : ℝ → ℂ) (x s h : ℝ) :
    taylorWithinEval p 5 univ x (x + s * h) =
      p x + ((s : ℂ) * (h : ℂ)) * deriv p x +
        (((s : ℂ) * (h : ℂ)) ^ 2 / 2) * iteratedDeriv 2 p x +
        (((s : ℂ) * (h : ℂ)) ^ 3 / 6) * iteratedDeriv 3 p x +
        (((s : ℂ) * (h : ℂ)) ^ 4 / 24) * iteratedDeriv 4 p x +
        (((s : ℂ) * (h : ℂ)) ^ 5 / 120) * iteratedDeriv 5 p x := by
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDerivWithin_univ, add_sub_cancel_left, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, inv_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one, real_smul]
  push_cast; ring

/-! ### 1. Continuum Limits as `h → 0` -/

section ContinuumLimits

/-- Sine representation `heat4Kernel h k = 28 * I * sin(kh) - 2 * I * sin(2kh)`. -/
theorem heat4Kernel_eq_sin (h : ℝ) (k : ℂ) :
    heat4Kernel h k = 28 * I * sin (k * (h : ℂ)) - 2 * I * sin (2 * k * (h : ℂ)) := by
  rw [heat4Kernel_apply, Complex.sin, Complex.sin,
    show k * (h : ℂ) * I = I * k * (h : ℂ) by ring,
    show -(k * (h : ℂ)) * I = -I * k * (h : ℂ) by ring,
    show 2 * k * (h : ℂ) * I = 2 * I * k * (h : ℂ) by ring,
    show -(2 * k * (h : ℂ)) * I = -2 * I * k * (h : ℂ) by ring]
  linear_combination (14 * (exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ))) -
    (exp (2 * I * k * (h : ℂ)) - exp (-2 * I * k * (h : ℂ)))) * I_sq

/-- Continuum limit `(e^{-2ikh} - 14 e^{-ikh} + 14 e^{ikh} - e^{2ikh}) / (12 h) → 2 i k` as
`h → 0`. -/
theorem tendsto_heat4Kernel (k : ℂ) :
    Tendsto (fun h : ℝ ↦ heat4Kernel h k / (12 * (h : ℂ))) (𝓝[≠] 0) (𝓝 (2 * I * k)) := by
  have hd1 : HasDerivAt (fun h : ℝ ↦ sin (k * (h : ℂ))) k 0 := by
    simpa only [Function.comp_def, ofReal_zero, mul_zero, cos_zero, one_mul] using
      (hasDerivAt_sin _).comp (0 : ℝ) (hasDerivAt_ofReal_mul_const k 0)
  have hd2 : HasDerivAt (fun h : ℝ ↦ sin (2 * k * (h : ℂ))) (2 * k) 0 := by
    simpa only [Function.comp_def, ofReal_zero, mul_zero, cos_zero, one_mul] using
      (hasDerivAt_sin _).comp (0 : ℝ) (hasDerivAt_ofReal_mul_const (2 * k) 0)
  have hdK : HasDerivAt (fun h : ℝ ↦ heat4Kernel h k) (24 * I * k) 0 := by
    have hsub := (hd1.const_mul (28 * I)).sub (hd2.const_mul (2 * I))
    refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ ?_)).congr_deriv
      (by ring)
    exact heat4Kernel_eq_sin h k
  have hslope := hdK.tendsto_slope_zero
  have hK0 : heat4Kernel 0 k = 0 := by simp
  simp only [zero_add, sub_zero, hK0, real_smul, ofReal_inv] at hslope
  have hdiv := hslope.div_const (12 : ℂ)
  rw [show 24 * I * k / (12 : ℂ) = 2 * I * k by ring] at hdiv
  exact hdiv.congr fun h ↦ by simp only [div_eq_mul_inv, mul_inv]; ring

/-- Small-`h` expansion `e^{-ikh} (e^{2ikh} - 1) / (12 (e^{2ikL} - 1)) =
(i k / (6 (e^{2ikL} - 1))) h + O(h^3)` away from zeros of `e^{2ikL} - 1`. -/
theorem heat4DerivKernel_div_asymptotic {L : ℝ} {k : ℂ}
    (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0) :
    (fun h : ℝ ↦ heat4DerivKernel h k / (12 * (exp (2 * I * k * (L : ℂ)) - 1)) -
      (I * k / (6 * (exp (2 * I * k * (L : ℂ)) - 1))) * (h : ℂ)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 3 := by
  let p : ℝ → ℂ := fun t ↦ sin (k * (t : ℂ))
  have hp : ContDiff ℝ 3 p := by
    have he1 : ContDiff ℝ 3 (fun t : ℝ ↦ exp (k * (t : ℂ) * I)) :=
      ((((contDiff_const (c := k)).mul ofRealCLM.contDiff).mul
        (contDiff_const (c := I))).cexp).of_le (by norm_cast)
    have he2 : ContDiff ℝ 3 (fun t : ℝ ↦ exp (-(k * (t : ℂ)) * I)) :=
      ((((((contDiff_const (c := k)).mul ofRealCLM.contDiff).neg).mul
        (contDiff_const (c := I)))).cexp).of_le (by norm_cast)
    have hpeq : p = fun t : ℝ ↦ (exp (-(k * (t : ℂ)) * I) - exp (k * (t : ℂ) * I)) * I / 2 :=
      funext fun t ↦ by simp only [p, Complex.sin]
    rw [hpeq]
    exact (((he2.sub he1).mul (contDiff_const (c := I))).div_const 2)
  have hd1 (t : ℝ) : HasDerivAt p (k * cos (k * (t : ℂ))) t := by
    simpa only [Function.comp_def, mul_comm (cos _)] using
      (hasDerivAt_sin _).comp t (hasDerivAt_ofReal_mul_const k t)
  have hd2 : HasDerivAt (fun t : ℝ ↦ k * cos (k * (t : ℂ))) 0 0 := by
    have hc := ((hasDerivAt_cos _).comp (0 : ℝ) (hasDerivAt_ofReal_mul_const k 0)).const_mul k
    simpa only [Function.comp_def, ofReal_zero, mul_zero, sin_zero, neg_zero, zero_mul] using hc
  have hp0 : p 0 = 0 := by simp [p]
  have hdp0 : deriv p 0 = k := by simpa using (hd1 0).deriv
  have hd2p0 : iteratedDeriv 2 p 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv p = fun t : ℝ ↦ k * cos (k * (t : ℂ)) from funext fun t ↦ (hd1 t).deriv,
      hd2.deriv]
  have hsin_O : (fun h : ℝ ↦ sin (k * (h : ℂ)) - k * (h : ℂ)) =O[𝓝 0] fun h : ℝ ↦ h ^ 3 := by
    refine (taylor_shift_pred_isBigO hp 0 1).congr_left fun h ↦ ?_
    have ht := taylor2_shift p 0 1 h
    simp only [one_mul, zero_add, hp0, hdp0, hd2p0, mul_zero, add_zero, ofReal_one] at ht
    dsimp only [p] at ht ⊢
    simp only [zero_add, one_mul, ht]
    ring
  let c : ℂ := 2 * I / (12 * (exp (2 * I * k * (L : ℂ)) - 1))
  refine (hsin_O.const_mul_left c).congr_left fun h ↦ ?_
  dsimp only [c]
  rw [heat4DerivKernel_eq_two_I_mul_sin]
  generalize exp (2 * I * k * (L : ℂ)) - 1 = D at hden ⊢
  field_simp [hden]; ring

/-- Continuum dispersion limit `W_4(h, k) → k^2` as `h → 0`. -/
theorem tendsto_heat4Dispersion (k : ℂ) :
    Tendsto (fun h : ℝ ↦ heat4Dispersion h k) (𝓝[≠] 0) (𝓝 (k ^ 2)) := by
  have hcos : Tendsto (fun h : ℝ ↦ 7 - cos (k * (h : ℂ))) (𝓝[≠] 0) (𝓝 6) := by
    have hc : Continuous fun h : ℝ ↦ 7 - cos (k * (h : ℂ)) := by fun_prop
    simpa [show (7 : ℂ) - 1 = 6 by norm_num] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hm := ((tendsto_heatDispersion k).mul hcos).div_const (6 : ℂ)
  rw [show k ^ 2 * 6 / (6 : ℂ) = k ^ 2 by ring] at hm
  exact hm.congr fun h ↦ (heat4Dispersion_eq_heatDispersion_mul h k).symm

/-- Continuum limit `timeTransform v (W_4(h, k)) t₀ T → timeTransform v (k^2) t₀ T`. -/
theorem tendsto_timeTransform_heat4Dispersion (v : ℝ → ℂ) (k : ℂ) (t₀ T : ℝ) :
    Tendsto (fun h : ℝ ↦ timeTransform v (heat4Dispersion h k) t₀ T)
      (𝓝[≠] 0) (𝓝 (timeTransform v (k ^ 2) t₀ T)) :=
  ((differentiable_timeTransform v t₀ T).continuous.tendsto (k ^ 2)).comp
    (tendsto_heat4Dispersion k)

/-- Vanishing of the derivative-boundary contributions
`(D_4(h, k) / (12 (e^{2ikL} - 1))) (h dU + (h^3 / 12) ddU) → 0` in the continuum limit `h → 0`. -/
theorem tendsto_heat4DerivBoundaryTerm {L : ℝ} {k : ℂ}
    (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0) (du ddu : ℝ → ℂ) (T : ℝ) :
    Tendsto (fun h : ℝ ↦
      heat4DerivKernel h k / (12 * (exp (2 * I * k * (L : ℂ)) - 1)) *
        ((h : ℂ) * timeTransform du (heat4Dispersion h k) 0 T +
          (h : ℂ) ^ 3 / 12 * timeTransform ddu (heat4Dispersion h k) 0 T))
      (𝓝[≠] 0) (𝓝 0) := by
  have hD : Tendsto (fun h : ℝ ↦ heat4DerivKernel h k / (12 * (exp (2 * I * k * (L : ℂ)) - 1)))
      (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ heat4DerivKernel h k := by
      simp only [heat4DerivKernel_apply]; fun_prop
    have h0 : Tendsto (fun h : ℝ ↦ heat4DerivKernel h k) (𝓝[≠] 0) (𝓝 0) := by
      simpa [heat4DerivKernel_eq_two_I_mul_sin] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hdiv := h0.div (tendsto_const_nhds (x := 12 * (exp (2 * I * k * (L : ℂ)) - 1)))
      (mul_ne_zero (by norm_num) hden)
    rw [zero_div] at hdiv
    exact hdiv
  have hh1 : Tendsto (fun h : ℝ ↦ (h : ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh3 : Tendsto (fun h : ℝ ↦ (h : ℂ) ^ 3 / 12) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ (h : ℂ) ^ 3 / 12 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := (hh1.mul (tendsto_timeTransform_heat4Dispersion du k 0 T)).add
    (hh3.mul (tendsto_timeTransform_heat4Dispersion ddu k 0 T))
  simpa using hD.mul hsum

/-- Continuum limit of `heat4BoundaryContrib`: as `h → 0`, all `du₀, ddu₀, dv₀, ddv₀` terms
vanish and `heat4BoundaryContrib` converges to the continuous Dirichlet boundary integrand
`2 i k (F_0(k^2, T) - e^{ikL} G_0(k^2, T)) / (e^{2ikL} - 1)`. -/
theorem tendsto_heat4BoundaryContrib {L : ℝ} {k : ℂ}
    (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0) (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) :
    Tendsto (fun h : ℝ ↦ heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k) (𝓝[≠] 0)
      (𝓝 (2 * I * k *
        (timeTransform u₀ (k ^ 2) 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀ (k ^ 2) 0 T) /
        (exp (2 * I * k * (L : ℂ)) - 1))) := by
  have hmain := ((tendsto_heat4Kernel k).mul
    ((tendsto_timeTransform_heat4Dispersion u₀ k 0 T).sub
      ((tendsto_timeTransform_heat4Dispersion v₀ k 0 T).const_mul
        (exp (I * k * (L : ℂ)))))).div
    (tendsto_const_nhds (x := exp (2 * I * k * (L : ℂ)) - 1)) hden
  have hmain' : Tendsto (fun h : ℝ ↦
      heat4Kernel h k * (timeTransform u₀ (heat4Dispersion h k) 0 T -
        exp (I * k * (L : ℂ)) * timeTransform v₀ (heat4Dispersion h k) 0 T) /
        (12 * (h : ℂ) * (exp (2 * I * k * (L : ℂ)) - 1))) (𝓝[≠] 0)
      (𝓝 (2 * I * k *
        (timeTransform u₀ (k ^ 2) 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀ (k ^ 2) 0 T) /
        (exp (2 * I * k * (L : ℂ)) - 1))) :=
    hmain.congr fun h ↦ by rw [Pi.div_apply, div_mul_eq_mul_div, div_div]
  have hdU := tendsto_heat4DerivBoundaryTerm hden du₀ ddu₀ T
  have hdV := (tendsto_heat4DerivBoundaryTerm hden dv₀ ddv₀ T).const_mul (exp (I * k * (L : ℂ)))
  have hall := (hmain'.sub hdU).add hdV
  simp only [mul_zero, sub_zero, add_zero] at hall
  exact hall.congr fun h ↦ by simp only [heat4BoundaryContrib_apply]; ring

end ContinuumLimits

/-! ### 2. Fourth-Order Spatial Stencils: `O(h^4)` Accuracy and Linear Independence -/

section StencilAccuracy

/-- Fourth-order `O(h^4)` spatial truncation error of the centered five-point second-derivative
stencil `(-p(x - 2h) + 16 p(x - h) - 30 p(x) + 16 p(x + h) - p(x + 2h)) / (12 h^2)` for `C^6`
profiles `p`. -/
theorem heat4_centered_stencil_error {p : ℝ → ℂ} (hp : ContDiff ℝ 6 p) (x : ℝ) :
    (fun h : ℝ ↦
      (-p (x - 2 * h) + 16 * p (x - h) - 30 * p x + 16 * p (x + h) - p (x + 2 * h)) /
        (12 * (h : ℂ) ^ 2) - iteratedDeriv 2 p x) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 4 := by
  have hm2 := (taylor_shift_pred_isBigO (m := 5) hp x (-2)).const_mul_left (-1 : ℂ)
  have hm1 := (taylor_shift_pred_isBigO (m := 5) hp x (-1)).const_mul_left (16 : ℂ)
  have hp1 := (taylor_shift_pred_isBigO (m := 5) hp x 1).const_mul_left (16 : ℂ)
  have hp2 := (taylor_shift_pred_isBigO (m := 5) hp x 2).const_mul_left (-1 : ℂ)
  have hnum : (fun h : ℝ ↦
      -p (x - 2 * h) + 16 * p (x - h) - 30 * p x + 16 * p (x + h) - p (x + 2 * h) -
        12 * (h : ℂ) ^ 2 * iteratedDeriv 2 p x) =O[𝓝 0] fun h : ℝ ↦ h ^ (4 + 2) := by
    refine (((hm2.add hm1).add hp1).add hp2).congr_left fun h ↦ ?_
    have t_m2 := taylor5_shift p x (-2) h
    have t_m1 := taylor5_shift p x (-1) h
    have t_p1 := taylor5_shift p x 1 h
    have t_p2 := taylor5_shift p x 2 h
    rw [t_m2, t_m1, t_p1, t_p2]
    simp only [show x + -2 * h = x - 2 * h by ring, show x + -1 * h = x - h by ring, one_mul]
    push_cast; ring
  refine (div_const_mul_pow_isBigO (by norm_num : (12 : ℂ) ≠ 0) 2 4 hnum).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_) EventuallyEq.rfl
  dsimp only
  field_simp [ofReal_ne_zero.mpr hh]

/-- Fourth-order `O(h^4)` spatial truncation error of the paired even-derivative boundary stencil
`(p(x - 2h) + 2 p(x - h) - 6 p(x) + 2 p(x + h) + p(x + 2h)) / (6 h^2)` approximating
`p''(x) + (h^2 / 4) p^{(4)}(x)` for `C^6` profiles `p`. -/
theorem heat4_qxx2_stencil_error {p : ℝ → ℂ} (hp : ContDiff ℝ 6 p) (x : ℝ) :
    (fun h : ℝ ↦
      (p (x - 2 * h) + 2 * p (x - h) - 6 * p x + 2 * p (x + h) + p (x + 2 * h)) /
        (6 * (h : ℂ) ^ 2) -
      (iteratedDeriv 2 p x + ((h : ℂ) ^ 2 / 4) * iteratedDeriv 4 p x)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 4 := by
  have hm2 := taylor_shift_pred_isBigO (m := 5) hp x (-2)
  have hm1 := (taylor_shift_pred_isBigO (m := 5) hp x (-1)).const_mul_left (2 : ℂ)
  have hp1 := (taylor_shift_pred_isBigO (m := 5) hp x 1).const_mul_left (2 : ℂ)
  have hp2 := taylor_shift_pred_isBigO (m := 5) hp x 2
  have hnum : (fun h : ℝ ↦
      p (x - 2 * h) + 2 * p (x - h) - 6 * p x + 2 * p (x + h) + p (x + 2 * h) -
        6 * (h : ℂ) ^ 2 * (iteratedDeriv 2 p x + ((h : ℂ) ^ 2 / 4) * iteratedDeriv 4 p x)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (4 + 2) := by
    refine (((hm2.add hm1).add hp1).add hp2).congr_left fun h ↦ ?_
    have t_m2 := taylor5_shift p x (-2) h
    have t_m1 := taylor5_shift p x (-1) h
    have t_p1 := taylor5_shift p x 1 h
    have t_p2 := taylor5_shift p x 2 h
    rw [t_m2, t_m1, t_p1, t_p2]
    simp only [show x + -2 * h = x - 2 * h by ring, show x + -1 * h = x - h by ring, one_mul]
    push_cast; ring
  refine (div_const_mul_pow_isBigO (by norm_num : (6 : ℂ) ≠ 0) 2 4 hnum).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hh2 : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hh)
  rw [sub_div, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hh2)]

/-- Linear independence over `ℂ` of the off-boundary stencil coefficient vectors
`(-1, 16, 16, -1)` and `(1, 2, 2, 1)` on `(f_{-2}, f_{-1}, f_1, f_2)`, witnessed by their
nonvanishing `2 × 2` minor `-18 ≠ 0`. -/
theorem heat4_boundary_stencils_linearIndependent :
    LinearIndependent ℂ ![![(-1 : ℂ), 16, 16, -1], ![(1 : ℂ), 2, 2, 1] ] ∧
      ((-1 : ℂ) * 2 - 16 * 1 = -18 ∧ (-18 : ℂ) ≠ 0) := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_, by norm_num, by norm_num⟩
  rw [Fin.sum_univ_two] at hc
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h0 h1
  exact Fin.forall_fin_two.mpr ⟨by linear_combination (-2 * h0 + h1) / 18,
    by linear_combination (16 * h0 + h1) / 18⟩

end StencilAccuracy

/-! ### 3. Remark 1: Second-Order `O(h^2)` Boundary Stencils -/

section Remark1Order2

/-- Fourth-order interior semidiscrete Dirichlet heat problem paired with second-order centered
`O(h^2)` second-derivative boundary discretizations `(q_{-1} - 2 q_0 + q_1) / h^2 = du₀` and
`(q_N - 2 q_{N+1} + q_{N+2}) / h^2 = dv₀`. -/
def IsHeat4DirichletOrder2Sol (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ du₀ v₀ dv₀ : ℝ → ℂ)
    (T : ℝ) (q : ℤ → ℝ → ℂ) : Prop :=
  (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t + 16 * q (n + 1) t -
      q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t) ∧
  (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), q n 0 = φ n) ∧
  (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T, (q (-1) t - 2 * q 0 t + q 1 t) / (h : ℂ) ^ 2 = du₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    (q (N : ℤ) t - 2 * q ((N : ℤ) + 1) t + q ((N : ℤ) + 2) t) / (h : ℂ) ^ 2 = dv₀ t)

/-- Definitional formula for `IsHeat4DirichletOrder2Sol`. -/
theorem isHeat4DirichletOrder2Sol_def (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ du₀ v₀ dv₀ : ℝ → ℂ)
    (T : ℝ) :
    IsHeat4DirichletOrder2Sol h N φ u₀ du₀ v₀ dv₀ T = fun q ↦
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t + 16 * q (n + 1) t -
          q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t) ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), q n 0 = φ n) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (q (-1) t - 2 * q 0 t + q 1 t) / (h : ℂ) ^ 2 = du₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (q (N : ℤ) t - 2 * q ((N : ℤ) + 1) t + q ((N : ℤ) + 2) t) / (h : ℂ) ^ 2 = dv₀ t) := by
  rfl

/-- Definitional equivalence for `IsHeat4DirichletOrder2Sol`. -/
@[simp, grind =]
theorem isHeat4DirichletOrder2Sol_iff (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ du₀ v₀ dv₀ : ℝ → ℂ)
    (T : ℝ) (q : ℤ → ℝ → ℂ) :
    IsHeat4DirichletOrder2Sol h N φ u₀ du₀ v₀ dv₀ T q ↔
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t + 16 * q (n + 1) t -
          q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t) ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), q n 0 = φ n) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (q (-1) t - 2 * q 0 t + q 1 t) / (h : ℂ) ^ 2 = du₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (q (N : ℤ) t - 2 * q ((N : ℤ) + 1) t + q ((N : ℤ) + 2) t) / (h : ℂ) ^ 2 = dv₀ t) := by
  rfl

/-- Intended-domain non-vacuity check: the quadratic heat solution `q_n(t) = (n h)^2 + 2 t`
satisfies `IsHeat4DirichletOrder2Sol` with nonzero boundary time derivatives `du₀ = dv₀ = 2`. -/
theorem heat4DirichletOrder2_benchmark_quadratic {h L : ℝ} (hh : h ≠ 0) (N : ℕ)
    (hL_eq : ((N : ℝ) + 1) * h = L) (T : ℝ) :
    let q : ℤ → ℝ → ℂ := fun n t ↦ ((n : ℂ) * (h : ℂ)) ^ 2 + 2 * (t : ℂ)
    IsHeat4DirichletOrder2Sol h N (fun n ↦ ((n : ℂ) * (h : ℂ)) ^ 2)
      (fun t ↦ 2 * (t : ℂ)) (fun _ ↦ 2)
      (fun t ↦ (L : ℂ) ^ 2 + 2 * (t : ℂ)) (fun _ ↦ 2) T q := by
  intro q
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hL' : (((N : ℤ) + 1 : ℤ) : ℂ) * (h : ℂ) = (L : ℂ) :=
    mod_cast (by push_cast; exact hL_eq : (((N : ℤ) + 1 : ℤ) : ℝ) * h = L)
  refine ⟨fun n _ t _ ↦ ?_, fun n _ ↦ by simp [q], fun t _ ↦ by simp [q], fun t _ ↦ by
    dsimp only [q]; rw [hL'], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hder := (hasDerivAt_const t (((n : ℂ) * (h : ℂ)) ^ 2)).add
      (hasDerivAt_ofReal_mul_const 2 t)
    refine hder.congr_deriv ?_
    dsimp only [q]; push_cast; field_simp [hh']; ring
  · dsimp only [q]; push_cast; field_simp [hh']; ring
  · dsimp only [q]; push_cast; field_simp [hh']; ring

/-- Second-order `O(h^2)` accuracy of the centered three-point boundary stencil
`(p(x - h) - 2 p(x) + p(x + h)) / h^2` relative to `p''(x)` for `C^4` profiles `p`. -/
theorem heat4_order2_boundary_stencil_error {p : ℝ → ℂ} (hp : ContDiff ℝ 4 p) (x : ℝ) :
    (fun h : ℝ ↦ (p (x - h) - 2 * p x + p (x + h)) / (h : ℂ) ^ 2 - iteratedDeriv 2 p x)
      =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 2 := by
  have hmod := (heat_centered_modified_eqn_C4 hp x).isBigO
  have hlead : (fun h : ℝ ↦ ((h : ℂ) ^ 2 / 12) * iteratedDeriv 4 p x) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 2 := by
    refine isBigO_iff.mpr ⟨‖iteratedDeriv 4 p x‖ / 12, Filter.Eventually.of_forall fun h ↦ ?_⟩
    simp only [norm_mul, norm_div, norm_pow, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
    exact le_of_eq (by ring)
  exact (hmod.add hlead).congr_left fun h ↦ by ring

/-- Algebraic `2 × 2` elimination for Remark 1: using the second-order boundary stencils
`(f_{-1} - 2 f_0 + f_1) / h^2 = dU` and `(g_{-1} - 2 g_0 + g_1) / h^2 = dV` together with the
global relation at `±k` yields the fourth-order boundary integrand with `ddU = 0` and `ddV = 0`. -/
theorem heat4_remark1_system_solve {h L : ℝ}
    {k W f_m1 f_0 f_1 f_2 g_m2 g_m1 g_0 g_1 dU dV qT qTn q0 q0n : ℂ}
    (hh : (h : ℂ) ≠ 0) (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0)
    (hf_ord2 : (f_m1 - 2 * f_0 + f_1) / (h : ℂ) ^ 2 = dU)
    (hg_ord2 : (g_m1 - 2 * g_0 + g_1) / (h : ℂ) ^ 2 = dV)
    (heq₁ : exp W * qT - q0 -
      (heat4BoundaryF h f_m1 f_0 f_1 f_2 k +
        exp (-I * k * (L : ℂ)) * heat4BoundaryG h g_m2 g_m1 g_0 g_1 k) / (12 * (h : ℂ)) = 0)
    (heq₂ : exp W * qTn - q0n -
      (heat4BoundaryF h f_m1 f_0 f_1 f_2 (-k) +
        exp (I * k * (L : ℂ)) * heat4BoundaryG h g_m2 g_m1 g_0 g_1 (-k)) / (12 * (h : ℂ)) = 0) :
    let E := exp (2 * I * k * (L : ℂ))
    let B := heat4Kernel h k * (f_0 - exp (I * k * (L : ℂ)) * g_0) / (12 * (h : ℂ) * (E - 1)) -
      heat4DerivKernel h k / (12 * (E - 1)) * ((h : ℂ) * dU) +
      exp (I * k * (L : ℂ)) * heat4DerivKernel h k / (12 * (E - 1)) * ((h : ℂ) * dV)
    heat4BoundaryF h f_m1 f_0 f_1 f_2 k / (12 * (h : ℂ)) =
      (q0n - E * q0 + E * exp W * qT - exp W * qTn) / (E - 1) + B ∧
    -exp (-I * k * (L : ℂ)) * heat4BoundaryG h g_m2 g_m1 g_0 g_1 k / (12 * (h : ℂ)) =
      (q0n - q0 + exp W * qT - exp W * qTn) / (E - 1) + B := by
  have hh2 : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hf_sum : f_m1 + f_1 = 2 * f_0 + (h : ℂ) ^ 2 * dU + ((h : ℂ) ^ 4 / 12) * 0 := by
    linear_combination (div_eq_iff hh2).mp hf_ord2
  have hg_sum : g_m1 + g_1 = 2 * g_0 + (h : ℂ) ^ 2 * dV + ((h : ℂ) ^ 4 / 12) * 0 := by
    linear_combination (div_eq_iff hh2).mp hg_ord2
  simpa only [mul_zero, add_zero] using heat4_system_solve hh hden hf_sum hg_sum heq₁ heq₂

private lemma exists_isHeat4DirichletSol_zero_of_order2 {h : ℝ} {N : ℕ} (hh : h ≠ 0) (hN : 1 ≤ N)
    {φ : ℤ → ℂ} {u₀ du₀ v₀ dv₀ : ℝ → ℂ} {T : ℝ} {q : ℤ → ℝ → ℂ}
    (hq : IsHeat4DirichletOrder2Sol h N φ u₀ du₀ v₀ dv₀ T q) :
    ∃ q' : ℤ → ℝ → ℂ, (∀ m : ℤ, -1 ≤ m → m ≤ (N : ℤ) + 2 → q' m = q m) ∧
      IsHeat4DirichletSol h N φ u₀ du₀ 0 v₀ dv₀ 0 T q' := by
  have hh2 : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hh)
  let q' : ℤ → ℝ → ℂ := fun m t ↦
    if m = -2 then 2 * q 0 t + 4 * (h : ℂ) ^ 2 * du₀ t - q 2 t
    else if m = (N : ℤ) + 3 then 2 * q ((N : ℤ) + 1) t + 4 * (h : ℂ) ^ 2 * dv₀ t -
      q ((N : ℤ) - 1) t
    else q m t
  have hagree (m : ℤ) (hm1 : -1 ≤ m) (hm2 : m ≤ (N : ℤ) + 2) : q' m = q m := by
    funext t
    dsimp only [q']
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hm2 (t : ℝ) : q' (-2) t = 2 * q 0 t + 4 * (h : ℂ) ^ 2 * du₀ t - q 2 t := by
    dsimp only [q']; simp
  have hN3 (t : ℝ) : q' ((N : ℤ) + 3) t =
      2 * q ((N : ℤ) + 1) t + 4 * (h : ℂ) ^ 2 * dv₀ t - q ((N : ℤ) - 1) t := by
    dsimp only [q']
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp
  refine ⟨q', hagree, isHeat4DirichletSol_iff _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n hn t ht
    have hn' := Finset.mem_Icc.mp hn
    rw [hagree n (by omega) (by omega), hagree (n - 2) (by omega) (by omega),
      hagree (n - 1) (by omega) (by omega), hagree (n + 1) (by omega) (by omega),
      hagree (n + 2) (by omega) (by omega)]
    exact hq.1 n hn t ht
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    rw [hagree n (by omega) (by omega)]
    exact hq.2.1 n hn
  · intro t ht; rw [hagree 0 (by omega) (by omega)]; exact hq.2.2.1 t ht
  · intro t ht; rw [hagree ((N : ℤ) + 1) (by omega) (by omega)]; exact hq.2.2.2.1 t ht
  · intro t ht
    have hl := (div_eq_iff hh2).mp (hq.2.2.2.2.1 t ht)
    rw [hm2 t, hagree (-1) (by omega) (by omega), hagree 0 (by omega) (by omega),
      hagree 1 (by omega) (by omega), hagree 2 (by omega) (by omega)]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hh2)).mpr
    linear_combination 16 * hl
  · intro t ht
    have hl := (div_eq_iff hh2).mp (hq.2.2.2.2.1 t ht)
    rw [hm2 t, hagree (-1) (by omega) (by omega), hagree 0 (by omega) (by omega),
      hagree 1 (by omega) (by omega), hagree 2 (by omega) (by omega), Pi.zero_apply]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hh2)).mpr
    linear_combination 2 * hl
  · intro t ht
    have hr := (div_eq_iff hh2).mp (hq.2.2.2.2.2 t ht)
    rw [hN3 t, hagree ((N : ℤ) - 1) (by omega) (by omega), hagree (N : ℤ) (by omega) (by omega),
      hagree ((N : ℤ) + 1) (by omega) (by omega), hagree ((N : ℤ) + 2) (by omega) (by omega)]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hh2)).mpr
    linear_combination 16 * hr
  · intro t ht
    have hr := (div_eq_iff hh2).mp (hq.2.2.2.2.2 t ht)
    rw [hN3 t, hagree ((N : ℤ) - 1) (by omega) (by omega), hagree (N : ℤ) (by omega) (by omega),
      hagree ((N : ℤ) + 1) (by omega) (by omega), hagree ((N : ℤ) + 2) (by omega) (by omega),
      Pi.zero_apply]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hh2)).mpr
    linear_combination 2 * hr

/-- Exact SD-UTM contour integral representation for Remark 1 (`IsHeat4DirichletOrder2Sol`):
identical to the fourth-order representation with `ddu₀ = 0` and `ddv₀ = 0` (removing the
`h^3 \ddot{U} / 12` and `h^3 \ddot{V} / 12` terms). -/
theorem soln_heat_centered4_order2_eq_sol {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₀ du₀ v₀ dv₀ : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ}
    (hq : IsHeat4DirichletOrder2Sol h N φ u₀ du₀ v₀ dv₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hdu₀ : IntervalIntegrable du₀ volume 0 T)
    (hv₀ : IntervalIntegrable v₀ volume 0 T) (hdv₀ : IntervalIntegrable dv₀ volume 0 T)
    {n : ℤ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (N : ℤ)) :
    q n T =
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h (x : ℂ) * (T : ℂ)) *
          sdFourier h 1 (N : ℤ) φ (x : ℂ)) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        heat4UpperIntegrand h L N φ u₀ du₀ 0 v₀ dv₀ 0 n T ((x : ℂ) + (δ : ℂ) * I)) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        heat4LowerIntegrand h L N φ u₀ du₀ 0 v₀ dv₀ 0 n T ((x : ℂ) - (δ : ℂ) * I)) := by
  have hN : 1 ≤ N := by omega
  obtain ⟨q', hagree, hq'⟩ := exists_isHeat4DirichletSol_zero_of_order2 hh.ne' hN hq
  have h0 : IntervalIntegrable (0 : ℝ → ℂ) volume 0 T := intervalIntegrable_const
  rw [← congr_fun (hagree n (by omega) (by omega)) T]
  exact soln_heat_centered4_eq_sol hh hL hδ hL_eq hT hq' hu₀ hdu₀ h0 hv₀ hdv₀ h0 hn₁ hn₂

/-- ODE uniqueness for `IsHeat4DirichletOrder2Sol` on `[1, N] × [0, T]`. -/
theorem eq_of_isHeat4DirichletOrder2Sol {h : ℝ} (hh : h ≠ 0) (N : ℕ) (φ : ℤ → ℂ)
    {u₀ du₀ v₀ dv₀ : ℝ → ℂ} {T : ℝ} {q₁ q₂ : ℤ → ℝ → ℂ}
    (hq₁ : IsHeat4DirichletOrder2Sol h N φ u₀ du₀ v₀ dv₀ T q₁)
    (hq₂ : IsHeat4DirichletOrder2Sol h N φ u₀ du₀ v₀ dv₀ T q₂) :
    ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, q₁ n t = q₂ n t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro n hn; simp at hn
  obtain ⟨q₁', hag₁, hs₁⟩ := exists_isHeat4DirichletSol_zero_of_order2 hh hN hq₁
  obtain ⟨q₂', hag₂, hs₂⟩ := exists_isHeat4DirichletSol_zero_of_order2 hh hN hq₂
  intro n hn t ht
  have hn' := Finset.mem_Icc.mp hn
  rw [← congr_fun (hag₁ n (by omega) (by omega)) t, ← congr_fun (hag₂ n (by omega) (by omega)) t]
  exact eq_of_isHeat4DirichletSol hh N φ hs₁ hs₂ n hn t ht

end Remark1Order2

/-! ### 4. Remark 2: Fourth-Order Neumann Stencils, Source Erratum, and Reflected Repair -/

section Remark2NeumannErratum

/-- Left-boundary polynomial in the fourth-order Neumann global relation on `0 ≤ n ≤ N + 1`,
depending on the four nodal time transforms `(f_{-2}, f_{-1}, f_0, f_1)`. -/
def heat4NeumannBoundaryF (h : ℝ) (f_m2 f_m1 f_0 f_1 k : ℂ) : ℂ :=
  -f_m2 + (16 - exp (-I * k * (h : ℂ))) * f_m1 +
    (exp (2 * I * k * (h : ℂ)) - 16 * exp (I * k * (h : ℂ))) * f_0 +
    exp (I * k * (h : ℂ)) * f_1

/-- Definitional formula for `heat4NeumannBoundaryF`. -/
theorem heat4NeumannBoundaryF_def (h : ℝ) (f_m2 f_m1 f_0 f_1 : ℂ) :
    heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 = fun k ↦
      -f_m2 + (16 - exp (-I * k * (h : ℂ))) * f_m1 +
        (exp (2 * I * k * (h : ℂ)) - 16 * exp (I * k * (h : ℂ))) * f_0 +
        exp (I * k * (h : ℂ)) * f_1 := by rfl

/-- Evaluation of `heat4NeumannBoundaryF`. -/
@[simp, grind =]
theorem heat4NeumannBoundaryF_apply (h : ℝ) (f_m2 f_m1 f_0 f_1 k : ℂ) :
    heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 k =
      -f_m2 + (16 - exp (-I * k * (h : ℂ))) * f_m1 +
        (exp (2 * I * k * (h : ℂ)) - 16 * exp (I * k * (h : ℂ))) * f_0 +
        exp (I * k * (h : ℂ)) * f_1 := by rfl

/-- Right-boundary polynomial in the fourth-order Neumann global relation on `0 ≤ n ≤ N + 1`,
depending on the four nodal time transforms `(g_{-1}, g_0, g_1, g_2)`. -/
def heat4NeumannBoundaryG (h : ℝ) (g_m1 g_0 g_1 g_2 k : ℂ) : ℂ :=
  exp (-I * k * (h : ℂ)) * g_m1 +
    (exp (-2 * I * k * (h : ℂ)) - 16 * exp (-I * k * (h : ℂ))) * g_0 +
    (16 - exp (I * k * (h : ℂ))) * g_1 - g_2

/-- Definitional formula for `heat4NeumannBoundaryG`. -/
theorem heat4NeumannBoundaryG_def (h : ℝ) (g_m1 g_0 g_1 g_2 : ℂ) :
    heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 = fun k ↦
      exp (-I * k * (h : ℂ)) * g_m1 +
        (exp (-2 * I * k * (h : ℂ)) - 16 * exp (-I * k * (h : ℂ))) * g_0 +
        (16 - exp (I * k * (h : ℂ))) * g_1 - g_2 := by rfl

/-- Evaluation of `heat4NeumannBoundaryG`. -/
@[simp, grind =]
theorem heat4NeumannBoundaryG_apply (h : ℝ) (g_m1 g_0 g_1 g_2 k : ℂ) :
    heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 k =
      exp (-I * k * (h : ℂ)) * g_m1 +
        (exp (-2 * I * k * (h : ℂ)) - 16 * exp (-I * k * (h : ℂ))) * g_0 +
        (16 - exp (I * k * (h : ℂ))) * g_1 - g_2 := by rfl

/-- Global relation for the fourth-order centered heat evolution on `0 ≤ n ≤ N + 1`, exhibiting
the exact eight boundary nodal time transforms `f_{-2}, f_{-1}, f_0, f_1` and
`g_{-1}, g_0, g_1, g_2`. -/
theorem globalRelation_heat4Neumann {h L : ℝ} {N : ℕ} (hh : h ≠ 0)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ}
    (hq_ode : ∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t + 16 * q (n + 1) t -
        q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t)
    (hq_ic : ∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), q n 0 = φ n)
    (hq_m2 : IntervalIntegrable (q (-2)) volume 0 T)
    (hq_m1 : IntervalIntegrable (q (-1)) volume 0 T)
    (hq_N2 : IntervalIntegrable (q ((N : ℤ) + 2)) volume 0 T)
    (hq_N3 : IntervalIntegrable (q ((N : ℤ) + 3)) volume 0 T)
    (k : ℂ) :
    exp (heat4Dispersion h k * (T : ℂ)) * sdFourier h 0 ((N : ℤ) + 1) (fun n ↦ q n T) k -
        sdFourier h 0 ((N : ℤ) + 1) φ k -
      (heat4NeumannBoundaryF h
          (leftTimeTransform (-2) q (heat4Dispersion h k) T)
          (leftTimeTransform (-1) q (heat4Dispersion h k) T)
          (leftTimeTransform 0 q (heat4Dispersion h k) T)
          (leftTimeTransform 1 q (heat4Dispersion h k) T) k +
        exp (-I * k * (L : ℂ)) * heat4NeumannBoundaryG h
          (rightTimeTransform N (-1) q (heat4Dispersion h k) T)
          (rightTimeTransform N 0 q (heat4Dispersion h k) T)
          (rightTimeTransform N 1 q (heat4Dispersion h k) T)
          (rightTimeTransform N 2 q (heat4Dispersion h k) T) k) / (12 * (h : ℂ)) = 0 := by
  let W := heat4Dispersion h k
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hq_int (m : ℤ) (hm1 : -2 ≤ m) (hm2 : m ≤ (N : ℤ) + 3) :
      IntervalIntegrable (q m) volume 0 T := by
    by_cases h1 : m = -2
    · exact h1 ▸ hq_m2
    · by_cases h2 : m = -1
      · exact h2 ▸ hq_m1
      · by_cases h3 : m = (N : ℤ) + 2
        · exact h3 ▸ hq_N2
        · by_cases h4 : m = (N : ℤ) + 3
          · exact h4 ▸ hq_N3
          · exact ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦
              (hq_ode m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) τ
                hτ).continuousAt.continuousWithinAt
  let B (τ : ℝ) (m : ℤ) : ℂ :=
    (exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 2) τ -
      16 * exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 1) τ +
      exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ)) * q (m - 1) τ -
      exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) * q m τ +
      16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q m τ -
      exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q (m + 1) τ) / (12 * (h : ℂ) ^ 2)
  have hB_eq (m : ℤ) : (fun τ ↦ B τ m) =
      fun τ ↦ ((exp (-I * k * (m : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2)) * q (m - 2) τ +
        ((-16 * exp (-I * k * (m : ℂ) * (h : ℂ)) + exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ))) /
          (12 * (h : ℂ) ^ 2)) * q (m - 1) τ +
        ((-exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) +
          16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ))) / (12 * (h : ℂ) ^ 2)) * q m τ +
        (-exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2)) * q (m + 1) τ) :=
    funext fun τ ↦ by dsimp only [B]; ring
  have hB_int (m : ℤ) (hm : m ∈ Finset.Icc (0 : ℤ) (((N : ℤ) + 1) + 1)) :
      IntervalIntegrable (fun τ ↦ B τ m) volume 0 T := by
    simp only [Finset.mem_Icc] at hm
    rw [hB_eq m]
    exact ((((hq_int (m - 2) (by omega) (by omega)).const_mul _).add
      ((hq_int (m - 1) (by omega) (by omega)).const_mul _)).add
      ((hq_int m (by omega) (by omega)).const_mul _)).add
      ((hq_int (m + 1) (by omega) (by omega)).const_mul _)
  have hglob := globalRelation_of_localRelation (h := h) (T := T) (k := k) (W := W) (a := 0)
    (b := (N : ℤ) + 1) (q := q) (B := B) (by omega) (fun n hn τ hτ ↦
      localRelation_heat4_node k (hq_ode n hn τ (uIcc_of_le hT ▸ hτ))) hB_int
  have hB_tt {m : ℤ} (h0 : 0 ≤ m) (hN2 : m ≤ (N : ℤ) + 2) :
      timeTransform (fun τ ↦ B τ m) W 0 T =
        (exp (-I * k * (m : ℂ) * (h : ℂ)) * timeTransform (q (m - 2)) W 0 T +
          (-16 * exp (-I * k * (m : ℂ) * (h : ℂ)) + exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ))) *
            timeTransform (q (m - 1)) W 0 T +
          (-exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) +
            16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ))) * timeTransform (q m) W 0 T -
          exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * timeTransform (q (m + 1)) W 0 T) /
          (12 * (h : ℂ) ^ 2) := by
    have i1 := (hq_int (m - 2) (by omega) (by omega)).const_mul
      (exp (-I * k * (m : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2))
    have i2 := (hq_int (m - 1) (by omega) (by omega)).const_mul
      ((-16 * exp (-I * k * (m : ℂ) * (h : ℂ)) + exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ))) /
        (12 * (h : ℂ) ^ 2))
    have i3 := (hq_int m (by omega) (by omega)).const_mul
      ((-exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) +
        16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ))) / (12 * (h : ℂ) ^ 2))
    have i4 := (hq_int (m + 1) (by omega) (by omega)).const_mul
      (-exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2))
    have h12 := timeTransform_add i1 i2 (W := W)
    have h123 := timeTransform_add (i1.add i2) i3 (W := W)
    have h1234 := timeTransform_add ((i1.add i2).add i3) i4 (W := W)
    simp only [Pi.add_def, timeTransform_const_mul] at h12 h123 h1234
    rw [hB_eq m, h1234, h123, h12]; ring
  have hB0 : -(h : ℂ) * timeTransform (fun τ ↦ B τ 0) W 0 T =
      heat4NeumannBoundaryF h (leftTimeTransform (-2) q W T) (leftTimeTransform (-1) q W T)
        (leftTimeTransform 0 q W T) (leftTimeTransform 1 q W T) k / (12 * (h : ℂ)) := by
    rw [hB_tt le_rfl (by omega)]
    simp only [leftTimeTransform_eq_timeTransform, zero_sub, zero_add, Int.cast_zero, Int.cast_one,
      Int.cast_neg, Int.cast_ofNat, mul_zero, zero_mul, exp_zero, mul_one,
      show -I * k * -2 * (h : ℂ) = 2 * I * k * (h : ℂ) by ring,
      show -I * k * -1 * (h : ℂ) = I * k * (h : ℂ) by ring, heat4NeumannBoundaryF_apply]
    field_simp [hh']; ring
  have hL_c : (((N : ℤ) + 1 : ℤ) : ℂ) * (h : ℂ) = (L : ℂ) :=
    mod_cast (by push_cast; exact hL_eq : (((N : ℤ) + 1 : ℤ) : ℝ) * h = L)
  have he (s : ℤ) : exp (-I * k * (((N : ℤ) + 1 + s : ℤ) : ℂ) * (h : ℂ)) =
      exp (-I * k * (L : ℂ)) * exp (-I * k * (s : ℂ) * (h : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; rw [← hL_c]; push_cast; ring
  have hBN2 : (h : ℂ) * timeTransform (fun τ ↦ B τ (((N : ℤ) + 1) + 1)) W 0 T =
      exp (-I * k * (L : ℂ)) * heat4NeumannBoundaryG h (rightTimeTransform N (-1) q W T)
        (rightTimeTransform N 0 q W T) (rightTimeTransform N 1 q W T)
        (rightTimeTransform N 2 q W T) k / (12 * (h : ℂ)) := by
    rw [hB_tt (by omega) (by omega)]
    simp only [rightTimeTransform_eq_timeTransform]
    have he1 : exp (-I * k * ((((N : ℤ) + 1) + 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (-I * k * (h : ℂ)) := by simpa using he 1
    have he2 : exp (-I * k * (((((N : ℤ) + 1) + 1) + 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (-2 * I * k * (h : ℂ)) := by
      have hh2 : -I * k * ((2 : ℤ) : ℂ) * (h : ℂ) = -2 * I * k * (h : ℂ) := by push_cast; ring
      rw [show ((N : ℤ) + 1 + 1) + 1 = (N : ℤ) + 1 + 2 by ring, he 2, hh2]
    have hem1 : exp (-I * k * (((((N : ℤ) + 1) + 1) - 2 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (I * k * (h : ℂ)) := by
      rw [show ((N : ℤ) + 1 + 1) - 2 = (N : ℤ) + 1 + (-1) by ring, he (-1)]
      congr 2; push_cast; ring
    have he0 : exp (-I * k * (((((N : ℤ) + 1) + 1) - 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) := by
      rw [show ((N : ℤ) + 1 + 1) - 1 = (N : ℤ) + 1 + 0 by ring, he 0]; simp
    rw [he1, he2, hem1, he0,
      show ((N : ℤ) + 1 + 1) - 2 = (N : ℤ) + 1 + (-1) by ring,
      show ((N : ℤ) + 1 + 1) - 1 = (N : ℤ) + 1 + 0 by ring,
      show ((N : ℤ) + 1 + 1) + 1 = (N : ℤ) + 1 + 2 by ring, heat4NeumannBoundaryG_apply]
    field_simp [hh']; ring
  rw [sdFourier_congr hq_ic k] at hglob
  rw [show (h : ℂ) * (timeTransform (fun τ ↦ B τ (((N : ℤ) + 1) + 1)) W 0 T -
      timeTransform (fun τ ↦ B τ 0) W 0 T) =
    (h : ℂ) * timeTransform (fun τ ↦ B τ (((N : ℤ) + 1) + 1)) W 0 T +
      (-(h : ℂ) * timeTransform (fun τ ↦ B τ 0) W 0 T) by ring, hBN2, hB0] at hglob
  linear_combination hglob

/-- Fourth-order `O(h^4)` truncation accuracy of the centered Neumann boundary discretization
`(p(x + h) - p(x - h)) / (2 h)` approximating `p'(x) + (h^2 / 6) p'''(x)` for `C^5` profiles `p`. -/
theorem heat4_neumann_centered_stencil_error {p : ℝ → ℂ} (hp : ContDiff ℝ 5 p) (x : ℝ) :
    (fun h : ℝ ↦ (p (x + h) - p (x - h)) / (2 * (h : ℂ)) -
      (deriv p x + ((h : ℂ) ^ 2 / 6) * iteratedDeriv 3 p x)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 4 := by
  have hp1 := taylor_shift_pred_isBigO (m := 4) hp x 1
  have hm1 := (taylor_shift_pred_isBigO (m := 4) hp x (-1)).const_mul_left (-1 : ℂ)
  have hnum : (fun h : ℝ ↦ p (x + h) - p (x - h) -
      2 * (h : ℂ) * (deriv p x + ((h : ℂ) ^ 2 / 6) * iteratedDeriv 3 p x)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (4 + 1) := by
    refine (hp1.add hm1).congr_left fun h ↦ ?_
    rw [taylor4_shift p x 1 h, taylor4_shift p x (-1) h]
    simp only [show x + -1 * h = x - h by ring, one_mul]
    push_cast; ring
  refine (div_const_mul_pow_isBigO (by norm_num : (2 : ℂ) ≠ 0) 1 4 hnum).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  simp only [pow_one]
  rw [sub_div, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hh')]

/-- Leading `O(h^3)` truncation term `(h^3 / 12) p^{(4)}(x)` (with `O(h^4)` remainder) of the
left-boundary Neumann stencil `(p(x - 2h) - 6 p(x - h) + 3 p(x) + 2 p(x + h)) / (6 h)` for `C^5`
profiles `p`. -/
theorem heat4_neumann_left_stencil_asymptotic {p : ℝ → ℂ} (hp : ContDiff ℝ 5 p) (x : ℝ) :
    (fun h : ℝ ↦
      (p (x - 2 * h) - 6 * p (x - h) + 3 * p x + 2 * p (x + h)) / (6 * (h : ℂ)) -
      (deriv p x + ((h : ℂ) ^ 3 / 12) * iteratedDeriv 4 p x)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 4 := by
  have hm2 := taylor_shift_pred_isBigO (m := 4) hp x (-2)
  have hm1 := (taylor_shift_pred_isBigO (m := 4) hp x (-1)).const_mul_left (-6 : ℂ)
  have hp1 := (taylor_shift_pred_isBigO (m := 4) hp x 1).const_mul_left (2 : ℂ)
  have hnum : (fun h : ℝ ↦
      p (x - 2 * h) - 6 * p (x - h) + 3 * p x + 2 * p (x + h) -
      6 * (h : ℂ) * (deriv p x + ((h : ℂ) ^ 3 / 12) * iteratedDeriv 4 p x)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (4 + 1) := by
    refine ((hm2.add hm1).add hp1).congr_left fun h ↦ ?_
    rw [taylor4_shift p x (-2) h, taylor4_shift p x (-1) h, taylor4_shift p x 1 h]
    simp only [show x + -2 * h = x - 2 * h by ring, show x + -1 * h = x - h by ring, one_mul]
    push_cast; ring
  refine (div_const_mul_pow_isBigO (by norm_num : (6 : ℂ) ≠ 0) 1 4 hnum).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  simp only [pow_one]
  rw [sub_div, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hh')]

private lemma pow4_isBigO_pow3 : (fun h : ℝ ↦ h ^ 4) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 3 := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  simp only [norm_pow, Real.norm_eq_abs, one_mul, show |h| ^ 4 = |h| ^ 3 * |h| by ring]
  exact mul_le_of_le_one_right (by positivity) hh.le

/-- Third-order `O(h^3)` truncation accuracy of the left-boundary Neumann stencil for `C^5`
profiles `p`. -/
theorem heat4_neumann_left_stencil_error {p : ℝ → ℂ} (hp : ContDiff ℝ 5 p) (x : ℝ) :
    (fun h : ℝ ↦
      (p (x - 2 * h) - 6 * p (x - h) + 3 * p x + 2 * p (x + h)) / (6 * (h : ℂ)) - deriv p x)
      =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 3 := by
  have hrem := (heat4_neumann_left_stencil_asymptotic hp x).trans pow4_isBigO_pow3
  have hlead : (fun h : ℝ ↦ ((h : ℂ) ^ 3 / 12) * iteratedDeriv 4 p x) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 3 := by
    refine isBigO_iff.mpr ⟨‖iteratedDeriv 4 p x‖ / 12, Filter.Eventually.of_forall fun h ↦ ?_⟩
    simp only [norm_mul, norm_div, norm_pow, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
    exact le_of_eq (by ring)
  exact (hrem.add hlead).congr_left fun h ↦ by ring

/-- Leading `O(h^3)` truncation term `-(h^3 / 12) p^{(4)}(x)` (with `O(h^4)` remainder) of the
reflected right-boundary Neumann stencil
`(-2 p(x - h) - 3 p(x) + 6 p(x + h) - p(x + 2h)) / (6 h)` for `C^5` profiles `p`. -/
theorem heat4_neumann_right_stencil_asymptotic {p : ℝ → ℂ} (hp : ContDiff ℝ 5 p) (x : ℝ) :
    (fun h : ℝ ↦
      (-2 * p (x - h) - 3 * p x + 6 * p (x + h) - p (x + 2 * h)) / (6 * (h : ℂ)) -
      (deriv p x - ((h : ℂ) ^ 3 / 12) * iteratedDeriv 4 p x)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 4 := by
  have hm1 := (taylor_shift_pred_isBigO (m := 4) hp x (-1)).const_mul_left (-2 : ℂ)
  have hp1 := (taylor_shift_pred_isBigO (m := 4) hp x 1).const_mul_left (6 : ℂ)
  have hp2 := (taylor_shift_pred_isBigO (m := 4) hp x 2).const_mul_left (-1 : ℂ)
  have hnum : (fun h : ℝ ↦
      -2 * p (x - h) - 3 * p x + 6 * p (x + h) - p (x + 2 * h) -
      6 * (h : ℂ) * (deriv p x - ((h : ℂ) ^ 3 / 12) * iteratedDeriv 4 p x)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (4 + 1) := by
    refine ((hm1.add hp1).add hp2).congr_left fun h ↦ ?_
    rw [taylor4_shift p x (-1) h, taylor4_shift p x 1 h, taylor4_shift p x 2 h]
    simp only [show x + -1 * h = x - h by ring, one_mul]
    push_cast; ring
  refine (div_const_mul_pow_isBigO (by norm_num : (6 : ℂ) ≠ 0) 1 4 hnum).congr'
    (eventually_nhdsWithin_of_forall fun h hh ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  simp only [pow_one]
  rw [sub_div, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hh')]

/-- Third-order `O(h^3)` truncation accuracy of the reflected right-boundary Neumann stencil for
`C^5` profiles `p`. -/
theorem heat4_neumann_right_stencil_error {p : ℝ → ℂ} (hp : ContDiff ℝ 5 p) (x : ℝ) :
    (fun h : ℝ ↦
      (-2 * p (x - h) - 3 * p x + 6 * p (x + h) - p (x + 2 * h)) / (6 * (h : ℂ)) - deriv p x)
      =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 3 := by
  have hrem := (heat4_neumann_right_stencil_asymptotic hp x).trans pow4_isBigO_pow3
  have hlead : (fun h : ℝ ↦ -(((h : ℂ) ^ 3 / 12) * iteratedDeriv 4 p x)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 3 := by
    refine isBigO_iff.mpr ⟨‖iteratedDeriv 4 p x‖ / 12, Filter.Eventually.of_forall fun h ↦ ?_⟩
    simp only [norm_neg, norm_mul, norm_div, norm_pow, norm_real, Real.norm_eq_abs,
      RCLike.norm_ofNat]
    exact le_of_eq (by ring)
  exact (hrem.add hlead).congr_left fun h ↦ by ring

/-- Homogeneous eight-equation boundary-and-symmetry system printed in Remark 2, whose fourth
boundary equation `(g_{-2} - 6 g_{-1} + 3 g_0 + 2 g_1) / (6 h) = 0` references the extra unknown
`g_{-2}` in addition to the eight global-relation unknowns `(f_{-2..1}, g_{-1..2})`. -/
def IsHeat4NeumannPrintedHomogSys (h L : ℝ) (k : ℂ)
    (f_m2 f_m1 f_0 f_1 g_m2 g_m1 g_0 g_1 g_2 : ℂ) : Prop :=
  (f_1 - f_m1) / (2 * (h : ℂ)) = 0 ∧
  (f_m2 - 6 * f_m1 + 3 * f_0 + 2 * f_1) / (6 * (h : ℂ)) = 0 ∧
  (g_1 - g_m1) / (2 * (h : ℂ)) = 0 ∧
  (g_m2 - 6 * g_m1 + 3 * g_0 + 2 * g_1) / (6 * (h : ℂ)) = 0 ∧
  (∀ ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ),
    (heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 ν +
      exp (-I * ν * (L : ℂ)) * heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 ν) / (12 * (h : ℂ)) = 0)

/-- Definitional formula for `IsHeat4NeumannPrintedHomogSys`. -/
theorem isHeat4NeumannPrintedHomogSys_def (h L : ℝ) (k : ℂ) :
    IsHeat4NeumannPrintedHomogSys h L k = fun f_m2 f_m1 f_0 f_1 g_m2 g_m1 g_0 g_1 g_2 ↦
      (f_1 - f_m1) / (2 * (h : ℂ)) = 0 ∧
      (f_m2 - 6 * f_m1 + 3 * f_0 + 2 * f_1) / (6 * (h : ℂ)) = 0 ∧
      (g_1 - g_m1) / (2 * (h : ℂ)) = 0 ∧
      (g_m2 - 6 * g_m1 + 3 * g_0 + 2 * g_1) / (6 * (h : ℂ)) = 0 ∧
      (∀ ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ),
        (heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 ν +
          exp (-I * ν * (L : ℂ)) * heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 ν) /
          (12 * (h : ℂ)) = 0) := by rfl

/-- Definitional equivalence for `IsHeat4NeumannPrintedHomogSys`. -/
@[simp, grind =]
theorem isHeat4NeumannPrintedHomogSys_iff (h L : ℝ) (k : ℂ)
    (f_m2 f_m1 f_0 f_1 g_m2 g_m1 g_0 g_1 g_2 : ℂ) :
    IsHeat4NeumannPrintedHomogSys h L k f_m2 f_m1 f_0 f_1 g_m2 g_m1 g_0 g_1 g_2 ↔
      (f_1 - f_m1) / (2 * (h : ℂ)) = 0 ∧
      (f_m2 - 6 * f_m1 + 3 * f_0 + 2 * f_1) / (6 * (h : ℂ)) = 0 ∧
      (g_1 - g_m1) / (2 * (h : ℂ)) = 0 ∧
      (g_m2 - 6 * g_m1 + 3 * g_0 + 2 * g_1) / (6 * (h : ℂ)) = 0 ∧
      (∀ ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ),
        (heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 ν +
          exp (-I * ν * (L : ℂ)) * heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 ν) /
          (12 * (h : ℂ)) = 0) := by rfl

private def neumannPrintedRow (h L : ℝ) (k : ℂ) (v : Fin 9 → ℂ) (j : Fin 8) : ℂ :=
  let gr (ν : ℂ) := (heat4NeumannBoundaryF h (v 0) (v 1) (v 2) (v 3) ν +
    exp (-I * ν * (L : ℂ)) * heat4NeumannBoundaryG h (v 5) (v 6) (v 7) (v 8) ν) / (12 * (h : ℂ))
  match j with
  | 0 => (v 3 - v 1) / (2 * (h : ℂ))
  | 1 => (v 0 - 6 * v 1 + 3 * v 2 + 2 * v 3) / (6 * (h : ℂ))
  | 2 => (v 7 - v 5) / (2 * (h : ℂ))
  | 3 => (v 4 - 6 * v 5 + 3 * v 6 + 2 * v 7) / (6 * (h : ℂ))
  | 4 => gr k
  | 5 => gr (-k)
  | 6 => gr (heat4SymmPlus h k)
  | 7 => gr (heat4SymmMinus h k)

/-- Genuine-parameter counterexample for the unreflected right-boundary stencil in Remark 2:
on any grid `0 < h`, `0 < L`, `2 ≤ N`, `((N : ℝ) + 1) * h = L`,
(1) `g_{-2}` corresponds to the interior node `x_{N-1} = L - 2 h ∈ (0, L)` outside
    `{f_{-2..1}, g_{-1..2}}` and enters `(g_{-2} - 6 g_{-1} + 3 g_0 + 2 g_1) / (6 h)`
    nontrivially;
(2) for every spectral parameter `k : ℂ` (including deformed-contour points `k.im ≠ 0` where
    `exp(2 i k L) - 1 ≠ 0`), the printed homogeneous system admits a solution whose eight
    global-relation unknowns `(f_{-2..1}, g_{-1..2})` are not all zero; and
(3) at `k = 0`, `(0, 0, 0, 0, 0, 0, 0, 0, 0)` and `(0, 0, 0, 0, 1, 1, 1, 1, 1)` agree on
    `f_{-2..1}` and satisfy the entire homogeneous system while having distinct `g_0` and `g_2`. -/
theorem erratum_heat4_neumann_right_stencil_unclosed {h L : ℝ} {N : ℕ}
    (hh : 0 < h) (hL : 0 < L) (hN : 2 ≤ N) (hL_eq : ((N : ℝ) + 1) * h = L) :
    (0 < (((N : ℤ) - 1 : ℤ) : ℝ) * h ∧ (((N : ℤ) - 1 : ℤ) : ℝ) * h = L - 2 * h ∧
      ∀ g_m1 g_0 g_1 : ℂ,
        ((1 : ℂ) - 6 * g_m1 + 3 * g_0 + 2 * g_1) / (6 * (h : ℂ)) ≠
          ((0 : ℂ) - 6 * g_m1 + 3 * g_0 + 2 * g_1) / (6 * (h : ℂ))) ∧
    (∀ k : ℂ, (k.im ≠ 0 → exp (2 * I * k * (L : ℂ)) - 1 ≠ 0) ∧
      ∃ v : Fin 9 → ℂ,
        IsHeat4NeumannPrintedHomogSys h L k
          (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) ∧
        (v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 5 ≠ 0 ∨ v 6 ≠ 0 ∨ v 7 ≠ 0 ∨ v 8 ≠ 0)) ∧
    (IsHeat4NeumannPrintedHomogSys h L 0 0 0 0 0 0 0 0 0 0 ∧
      IsHeat4NeumannPrintedHomogSys h L 0 0 0 0 0 1 1 1 1 1 ∧ (0 : ℂ) ≠ 1) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  refine ⟨⟨?_, ?_, fun g_m1 g_0 g_1 heq ↦ ?_⟩, fun k ↦ ⟨fun hk ↦
    exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL hk, ?_⟩, ?_, ?_, zero_ne_one⟩
  · have hN1 : (1 : ℝ) ≤ ((N : ℤ) - 1 : ℤ) := by
      exact_mod_cast (show (1 : ℤ) ≤ (N : ℤ) - 1 by omega)
    positivity
  · push_cast; linarith [hL_eq]
  · have h6 : (6 : ℂ) * (h : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hh'
    have hm := (div_eq_div_iff h6 h6).mp heq
    exact h6 (by linear_combination hm)
  · let M : (Fin 9 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) :=
      { toFun := neumannPrintedRow h L k
        map_add' := fun x y ↦ by
          ext j; fin_cases j <;>
            (simp only [neumannPrintedRow, Pi.add_apply, heat4NeumannBoundaryF_apply,
              heat4NeumannBoundaryG_apply]; ring)
        map_smul' := fun c x ↦ by
          ext j; fin_cases j <;>
            (simp only [neumannPrintedRow, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              heat4NeumannBoundaryF_apply, heat4NeumannBoundaryG_apply]; ring) }
    have hker : LinearMap.ker M ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    rw [LinearMap.mem_ker] at hv_mem
    have hj (j : Fin 8) : neumannPrintedRow h L k v j = 0 := congr_fun hv_mem j
    have h0 := hj 0; have h1 := hj 1; have h2 := hj 2; have h3 := hj 3
    have h4 := hj 4; have h5 := hj 5; have h6 := hj 6; have h7 := hj 7
    dsimp only [neumannPrintedRow] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨v, ⟨h0, h1, h2, h3, fun ν hν ↦ ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hν
      rcases hν with rfl | rfl | rfl | rfl
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    · by_contra hall
      push Not at hall
      rcases hall with ⟨hv0, hv1, hv2, hv3, hv5, hv6, hv7, hv8⟩
      have hv4 : v 4 = 0 := by
        rw [hv5, hv6, hv7] at h3
        have h6h : (6 : ℂ) * (h : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hh'
        have hm := (div_eq_zero_iff.mp h3).resolve_right h6h
        linear_combination hm
      exact hv_ne (funext fun i ↦
        match i with
        | 0 => hv0 | 1 => hv1 | 2 => hv2 | 3 => hv3 | 4 => hv4
        | 5 => hv5 | 6 => hv6 | 7 => hv7 | 8 => hv8)
  · simp [IsHeat4NeumannPrintedHomogSys]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ν hν ↦ ?_⟩
    have hF0 : heat4NeumannBoundaryF h 0 0 0 0 ν = 0 := by simp
    have hG_const (hsum : exp (I * ν * (h : ℂ)) + (exp (I * ν * (h : ℂ)))⁻¹ = 14) :
        heat4NeumannBoundaryG h 1 1 1 1 ν = 0 := by
      let z := exp (I * ν * (h : ℂ))
      have hz : z ≠ 0 := exp_ne_zero _
      have hm1 : exp (-I * ν * (h : ℂ)) = z⁻¹ := by
        dsimp only [z]; rw [← exp_neg]; congr 1; ring
      have hm2 : exp (-2 * I * ν * (h : ℂ)) = z⁻¹ ^ 2 := by
        rw [← hm1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [heat4NeumannBoundaryG_apply, hm1, hm2]
      change z⁻¹ * 1 + (z⁻¹ ^ 2 - 16 * z⁻¹) * 1 + (16 - z) * 1 - 1 = 0
      have hcan := mul_inv_cancel₀ hz
      linear_combination (z⁻¹ - 1) * hsum - hcan
    rw [hF0, zero_add]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl | rfl | rfl
    · simp [heat4NeumannBoundaryG_apply]; norm_num
    · simp [heat4NeumannBoundaryG_apply]; norm_num
    · have hp := heat4SymmPlus_sum_inv_eq hh.ne' 0
      simp only [mul_zero, zero_mul, exp_zero, inv_one] at hp
      rw [hG_const (by linear_combination hp)]; simp
    · have hm := heat4SymmMinus_sum_inv_eq hh.ne' 0
      simp only [mul_zero, zero_mul, exp_zero, inv_one] at hm
      rw [hG_const (by linear_combination hm)]; simp

/-- Linear independence of both the left-boundary Neumann stencils on `(f_{-2}, f_{-1}, f_0, f_1)`
and the reflected right-boundary Neumann stencils on `(g_{-1}, g_0, g_1, g_2)`. -/
theorem heat4_neumann_stencils_linearIndependent :
    LinearIndependent ℂ ![![(0 : ℂ), -1, 0, 1], ![(1 : ℂ), -6, 3, 2] ] ∧
    LinearIndependent ℂ ![![(-1 : ℂ), 0, 1, 0], ![(-2 : ℂ), -3, 6, -1] ] := by
  constructor <;> refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  · rw [Fin.sum_univ_two] at hc
    have h0 := congr_fun hc 0
    have h3 := congr_fun hc 3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at h0 h3
    exact Fin.forall_fin_two.mpr ⟨by linear_combination h3 - 2 * h0, by linear_combination h0⟩
  · rw [Fin.sum_univ_two] at hc
    have h2 := congr_fun hc 2
    have h3 := congr_fun hc 3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at h2 h3
    exact Fin.forall_fin_two.mpr ⟨by linear_combination h2 + 6 * h3, by linear_combination -h3⟩

/-- Reflected right-boundary repair for Remark 2: replacing the unreflected right stencil with
`(-2 g_{-1} - 3 g_0 + 6 g_1 - g_2) / (6 h) = V₁` keeps all boundary equations strictly within the
eight global-relation unknowns `{f_{-2..1}, g_{-1..2}}`, eliminates `(f_{-2}, f_1)` on the left
and `(g_{-1}, g_2)` on the right, and reduces `heat4NeumannBoundaryF` and `heat4NeumannBoundaryG`
to the four remaining unknowns `(f_{-1}, f_0, g_1, g_0)` matched by the four dispersion
symmetries `{k, -k, ν₂(k), ν₃(k)}`. -/
theorem heat4_neumann_reflected_stencils_solve {h : ℝ} (hh : (h : ℂ) ≠ 0)
    {f_m2 f_m1 f_0 f_1 g_m1 g_0 g_1 g_2 U₁ dU₁ V₁ dV₁ : ℂ}
    (hf₁ : (f_1 - f_m1) / (2 * (h : ℂ)) = U₁ + ((h : ℂ) ^ 2 / 6) * dU₁)
    (hf₂ : (f_m2 - 6 * f_m1 + 3 * f_0 + 2 * f_1) / (6 * (h : ℂ)) = U₁)
    (hg₁ : (g_1 - g_m1) / (2 * (h : ℂ)) = V₁ + ((h : ℂ) ^ 2 / 6) * dV₁)
    (hg₂ : (-2 * g_m1 - 3 * g_0 + 6 * g_1 - g_2) / (6 * (h : ℂ)) = V₁) :
    (f_1 = f_m1 + 2 * (h : ℂ) * U₁ + ((h : ℂ) ^ 3 / 3) * dU₁ ∧
      f_m2 = 4 * f_m1 - 3 * f_0 + 2 * (h : ℂ) * U₁ - (2 / 3 : ℂ) * (h : ℂ) ^ 3 * dU₁ ∧
      g_m1 = g_1 - 2 * (h : ℂ) * V₁ - ((h : ℂ) ^ 3 / 3) * dV₁ ∧
      g_2 = 4 * g_1 - 3 * g_0 - 2 * (h : ℂ) * V₁ + (2 / 3 : ℂ) * (h : ℂ) ^ 3 * dV₁) ∧
    (∀ ν : ℂ,
      heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 ν =
        (12 + exp (I * ν * (h : ℂ)) - exp (-I * ν * (h : ℂ))) * f_m1 +
          (exp (2 * I * ν * (h : ℂ)) - 16 * exp (I * ν * (h : ℂ)) + 3) * f_0 +
          2 * (h : ℂ) * (exp (I * ν * (h : ℂ)) - 1) * U₁ +
          ((h : ℂ) ^ 3 / 3) * (exp (I * ν * (h : ℂ)) + 2) * dU₁ ∧
      heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 ν =
        (12 + exp (-I * ν * (h : ℂ)) - exp (I * ν * (h : ℂ))) * g_1 +
          (exp (-2 * I * ν * (h : ℂ)) - 16 * exp (-I * ν * (h : ℂ)) + 3) * g_0 +
          2 * (h : ℂ) * (1 - exp (-I * ν * (h : ℂ))) * V₁ -
          ((h : ℂ) ^ 3 / 3) * (exp (-I * ν * (h : ℂ)) + 2) * dV₁) := by
  have he_f1 := (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hh)).mp hf₁
  have he_f2 := (div_eq_iff (mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) hh)).mp hf₂
  have he_g1 := (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hh)).mp hg₁
  have he_g2 := (div_eq_iff (mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) hh)).mp hg₂
  have hsol_f1 : f_1 = f_m1 + 2 * (h : ℂ) * U₁ + ((h : ℂ) ^ 3 / 3) * dU₁ := by
    linear_combination he_f1
  have hsol_fm2 : f_m2 = 4 * f_m1 - 3 * f_0 + 2 * (h : ℂ) * U₁ -
      (2 / 3 : ℂ) * (h : ℂ) ^ 3 * dU₁ := by
    linear_combination he_f2 - 2 * he_f1
  have hsol_gm1 : g_m1 = g_1 - 2 * (h : ℂ) * V₁ - ((h : ℂ) ^ 3 / 3) * dV₁ := by
    linear_combination -he_g1
  have hsol_g2 : g_2 = 4 * g_1 - 3 * g_0 - 2 * (h : ℂ) * V₁ +
      (2 / 3 : ℂ) * (h : ℂ) ^ 3 * dV₁ := by
    linear_combination -he_g2 + 2 * he_g1
  refine ⟨⟨hsol_f1, hsol_fm2, hsol_gm1, hsol_g2⟩, fun ν ↦ ⟨?_, ?_⟩⟩
  · rw [heat4NeumannBoundaryF_apply, hsol_f1, hsol_fm2]; ring
  · rw [heat4NeumannBoundaryG_apply, hsol_gm1, hsol_g2]; ring

/-- Repaired homogeneous eight-equation Neumann boundary-and-symmetry system strictly in the
eight global-relation unknowns `(f_{-2}, f_{-1}, f_0, f_1, g_{-1}, g_0, g_1, g_2)`, obtained by
replacing the unreflected right stencil with `(-2 g_{-1} - 3 g_0 + 6 g_1 - g_2) / (6 h) = 0`. -/
def IsHeat4NeumannReflectedHomogSys (h L : ℝ) (k : ℂ)
    (f_m2 f_m1 f_0 f_1 g_m1 g_0 g_1 g_2 : ℂ) : Prop :=
  (f_1 - f_m1) / (2 * (h : ℂ)) = 0 ∧
  (f_m2 - 6 * f_m1 + 3 * f_0 + 2 * f_1) / (6 * (h : ℂ)) = 0 ∧
  (g_1 - g_m1) / (2 * (h : ℂ)) = 0 ∧
  (-2 * g_m1 - 3 * g_0 + 6 * g_1 - g_2) / (6 * (h : ℂ)) = 0 ∧
  (∀ ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ),
    (heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 ν +
      exp (-I * ν * (L : ℂ)) * heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 ν) / (12 * (h : ℂ)) = 0)

/-- Definitional formula for `IsHeat4NeumannReflectedHomogSys`. -/
theorem isHeat4NeumannReflectedHomogSys_def (h L : ℝ) (k : ℂ) :
    IsHeat4NeumannReflectedHomogSys h L k = fun f_m2 f_m1 f_0 f_1 g_m1 g_0 g_1 g_2 ↦
      (f_1 - f_m1) / (2 * (h : ℂ)) = 0 ∧
      (f_m2 - 6 * f_m1 + 3 * f_0 + 2 * f_1) / (6 * (h : ℂ)) = 0 ∧
      (g_1 - g_m1) / (2 * (h : ℂ)) = 0 ∧
      (-2 * g_m1 - 3 * g_0 + 6 * g_1 - g_2) / (6 * (h : ℂ)) = 0 ∧
      (∀ ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ),
        (heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 ν +
          exp (-I * ν * (L : ℂ)) * heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 ν) /
          (12 * (h : ℂ)) = 0) := by rfl

/-- Definitional equivalence for `IsHeat4NeumannReflectedHomogSys`. -/
@[simp, grind =]
theorem isHeat4NeumannReflectedHomogSys_iff (h L : ℝ) (k : ℂ)
    (f_m2 f_m1 f_0 f_1 g_m1 g_0 g_1 g_2 : ℂ) :
    IsHeat4NeumannReflectedHomogSys h L k f_m2 f_m1 f_0 f_1 g_m1 g_0 g_1 g_2 ↔
      (f_1 - f_m1) / (2 * (h : ℂ)) = 0 ∧
      (f_m2 - 6 * f_m1 + 3 * f_0 + 2 * f_1) / (6 * (h : ℂ)) = 0 ∧
      (g_1 - g_m1) / (2 * (h : ℂ)) = 0 ∧
      (-2 * g_m1 - 3 * g_0 + 6 * g_1 - g_2) / (6 * (h : ℂ)) = 0 ∧
      (∀ ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ),
        (heat4NeumannBoundaryF h f_m2 f_m1 f_0 f_1 ν +
          exp (-I * ν * (L : ℂ)) * heat4NeumannBoundaryG h g_m1 g_0 g_1 g_2 ν) /
          (12 * (h : ℂ)) = 0) := by rfl

private lemma bound_reduced_one {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M) {a b c d z : ℂ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) (hz : 47 ≤ ‖z‖)
    (heq : (12 + z - z⁻¹) * a + (z ^ 2 - 16 * z + 3) * b +
      (z⁻¹) ^ (N + 1) * ((12 + z⁻¹ - z) * c + (z⁻¹ ^ 2 - 16 * z⁻¹ + 3) * d) = 0) :
    ‖(z - 16) * b + a‖ ≤ (2 / 5) * M := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hzi : ‖z⁻¹‖ ≤ 1 / 47 := by rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) hz
  have hzi1 : ‖z⁻¹‖ ≤ 1 := by linarith
  let num : ℂ := -((12 - z⁻¹) * a + 3 * b +
    (z⁻¹) ^ N * ((12 * z⁻¹ + z⁻¹ ^ 2 - 1) * c + (z⁻¹ ^ 3 - 16 * z⁻¹ ^ 2 + 3 * z⁻¹) * d))
  have hrew : (z - 16) * b + a = num / z := by
    apply (eq_div_iff hz_ne).mpr
    dsimp only [num]
    rw [pow_succ] at heq
    linear_combination heq + (z⁻¹) ^ N * c * mul_inv_cancel₀ hz_ne
  have hzi2 : ‖z⁻¹ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hzi1
  have hzi3 : ‖z⁻¹ ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hzi1
  have hziN : ‖(z⁻¹) ^ N‖ ≤ 1 / 47 := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg _) hzi1 hN).trans (by simpa using hzi)
  have hn12 : ‖(12 : ℂ)‖ = 12 := by norm_num
  have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hn16 : ‖(16 : ℂ)‖ = 16 := by norm_num
  have hn1 : ‖(1 : ℂ)‖ = 1 := by norm_num
  have h1 : ‖(12 - z⁻¹) * a + 3 * b‖ ≤ 16 * M := by
    have h1a : ‖(12 - z⁻¹) * a‖ ≤ 13 * M := by
      rw [norm_mul]
      have hs := norm_sub_le (12 : ℂ) z⁻¹
      rw [hn12] at hs
      nlinarith [norm_nonneg a]
    have h1b : ‖(3 : ℂ) * b‖ ≤ 3 * M := by rw [norm_mul, hn3]; linarith
    linarith [norm_add_le ((12 - z⁻¹) * a) (3 * b)]
  have h2 : ‖(12 * z⁻¹ + z⁻¹ ^ 2 - 1) * c + (z⁻¹ ^ 3 - 16 * z⁻¹ ^ 2 + 3 * z⁻¹) * d‖ ≤ 34 * M := by
    have hc1 : ‖12 * z⁻¹ + z⁻¹ ^ 2 - 1‖ ≤ 14 := by
      have hs1 := norm_sub_le (12 * z⁻¹ + z⁻¹ ^ 2) (1 : ℂ)
      have hs2 := norm_add_le (12 * z⁻¹) (z⁻¹ ^ 2)
      rw [norm_mul, hn12] at hs2
      rw [hn1] at hs1
      linarith
    have hd1 : ‖z⁻¹ ^ 3 - 16 * z⁻¹ ^ 2 + 3 * z⁻¹‖ ≤ 20 := by
      have hs1 := norm_add_le (z⁻¹ ^ 3 - 16 * z⁻¹ ^ 2) (3 * z⁻¹)
      have hs2 := norm_sub_le (z⁻¹ ^ 3) (16 * z⁻¹ ^ 2)
      rw [norm_mul, hn16] at hs2
      rw [norm_mul, hn3] at hs1
      linarith
    have hadd := norm_add_le ((12 * z⁻¹ + z⁻¹ ^ 2 - 1) * c)
      ((z⁻¹ ^ 3 - 16 * z⁻¹ ^ 2 + 3 * z⁻¹) * d)
    rw [norm_mul, norm_mul] at hadd
    nlinarith [norm_nonneg c, norm_nonneg d]
  have hnum : ‖num‖ ≤ 17 * M := by
    dsimp only [num]
    rw [norm_neg]
    have hadd := norm_add_le ((12 - z⁻¹) * a + 3 * b)
      ((z⁻¹) ^ N * ((12 * z⁻¹ + z⁻¹ ^ 2 - 1) * c + (z⁻¹ ^ 3 - 16 * z⁻¹ ^ 2 + 3 * z⁻¹) * d))
    rw [norm_mul] at hadd
    nlinarith [norm_nonneg ((z⁻¹) ^ N)]
  rw [hrew, norm_div, div_le_iff₀ hz_pos]
  nlinarith

private lemma bound_reduced_pair {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M) {a b c d w : ℂ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M)
    (hw : 47 ≤ ‖w‖) (hdiff : 111 ≤ ‖(64 : ℂ) - w‖)
    (heq64 : (12 + (64 : ℂ) - (64 : ℂ)⁻¹) * a + ((64 : ℂ) ^ 2 - 16 * (64 : ℂ) + 3) * b +
      ((64 : ℂ)⁻¹) ^ (N + 1) *
        ((12 + (64 : ℂ)⁻¹ - (64 : ℂ)) * c + ((64 : ℂ)⁻¹ ^ 2 - 16 * (64 : ℂ)⁻¹ + 3) * d) = 0)
    (heqw : (12 + w - w⁻¹) * a + (w ^ 2 - 16 * w + 3) * b +
      (w⁻¹) ^ (N + 1) * ((12 + w⁻¹ - w) * c + (w⁻¹ ^ 2 - 16 * w⁻¹ + 3) * d) = 0) :
    ‖a‖ ≤ (9 / 10) * M ∧ ‖b‖ ≤ (9 / 10) * M := by
  have hb64 := bound_reduced_one hN hM ha hb hc hd (by norm_num : (47 : ℝ) ≤ ‖(64 : ℂ)‖) heq64
  have hbw := bound_reduced_one hN hM ha hb hc hd hw heqw
  have hsub : 111 * ‖b‖ ≤ (4 / 5) * M := by
    calc 111 * ‖b‖ ≤ ‖(64 : ℂ) - w‖ * ‖b‖ := by gcongr
      _ = ‖((64 : ℂ) - w) * b‖ := (norm_mul _ _).symm
      _ = ‖(((64 : ℂ) - 16) * b + a) - ((w - 16) * b + a)‖ := by congr 1; ring
      _ ≤ ‖((64 : ℂ) - 16) * b + a‖ + ‖(w - 16) * b + a‖ := norm_sub_le _ _
      _ ≤ (4 / 5) * M := by linarith
  have hb_small : ‖b‖ ≤ (1 / 100) * M := by linarith
  have ha_small : ‖a‖ ≤ (9 / 10) * M := by
    calc ‖a‖ = ‖(((64 : ℂ) - 16) * b + a) - 48 * b‖ := by congr 1; ring
      _ ≤ ‖((64 : ℂ) - 16) * b + a‖ + ‖(48 : ℂ) * b‖ := norm_sub_le _ _
      _ = ‖((64 : ℂ) - 16) * b + a‖ + 48 * ‖b‖ := by rw [norm_mul]; norm_num
      _ ≤ (9 / 10) * M := by linarith
  exact ⟨ha_small, by linarith⟩

/-- Full `8 × 8` closure of the reflected Neumann boundary system: on any grid `0 < h`, `1 ≤ N`,
`((N : ℝ) + 1) * h = L`, at the deformed-contour spectral point `k = -i log(64) / h` (`k.im < 0`),
every solution of `IsHeat4NeumannReflectedHomogSys` vanishes identically (hence the `8 × 8`
inhomogeneous system has a unique solution for every right-hand side). -/
theorem heat4_neumann_reflected_homog_eq_zero {h L : ℝ} {N : ℕ}
    (hh : 0 < h) (hN : 1 ≤ N) (hL_eq : ((N : ℝ) + 1) * h = L)
    {f_m2 f_m1 f_0 f_1 g_m1 g_0 g_1 g_2 : ℂ} :
    let k : ℂ := -I * (Real.log 64 : ℂ) / (h : ℂ)
    k.im < 0 ∧
      (IsHeat4NeumannReflectedHomogSys h L k f_m2 f_m1 f_0 f_1 g_m1 g_0 g_1 g_2 →
        f_m2 = 0 ∧ f_m1 = 0 ∧ f_0 = 0 ∧ f_1 = 0 ∧
          g_m1 = 0 ∧ g_0 = 0 ∧ g_1 = 0 ∧ g_2 = 0) := by
  intro k
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hlog_pos : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hkim : k.im < 0 := by
    have hk_eq : k = (((-Real.log 64 / h : ℝ) : ℂ) * I) := by
      dsimp only [k]; push_cast; ring
    rw [hk_eq, mul_I_im, ofReal_re]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hlog_pos) hh
  refine ⟨hkim, fun hsys ↦ ?_⟩
  rcases hsys with ⟨hf1, hf2, hg1, hg2, hgr⟩
  have h12h : (12 : ℂ) * (h : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hh'
  have hsol := heat4_neumann_reflected_stencils_solve hh'
    (U₁ := 0) (dU₁ := 0) (V₁ := 0) (dV₁ := 0)
    (by simpa using hf1) hf2 (by simpa using hg1) hg2
  have hL_c : (((N + 1 : ℕ) : ℂ)) * (h : ℂ) = (L : ℂ) := by
    push_cast; exact_mod_cast hL_eq
  have hexpL (ν : ℂ) : exp (-I * ν * (L : ℂ)) = ((exp (I * ν * (h : ℂ)))⁻¹) ^ (N + 1) := by
    rw [← exp_neg, ← Complex.exp_nat_mul]
    congr 1; rw [← hL_c]; ring
  have hred (ν : ℂ) (hν : ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ)) :
      let z := exp (I * ν * (h : ℂ))
      (12 + z - z⁻¹) * f_m1 + (z ^ 2 - 16 * z + 3) * f_0 +
        (z⁻¹) ^ (N + 1) * ((12 + z⁻¹ - z) * g_1 + (z⁻¹ ^ 2 - 16 * z⁻¹ + 3) * g_0) = 0 := by
    intro z
    have hg0 := (div_eq_zero_iff.mp (hgr ν hν)).resolve_right h12h
    obtain ⟨hF, hG⟩ := hsol.2 ν
    simp only [mul_zero, add_zero, sub_zero] at hF hG
    have hm1 : exp (-I * ν * (h : ℂ)) = z⁻¹ := by dsimp only [z]; rw [← exp_neg]; congr 1; ring
    have hp2 : exp (2 * I * ν * (h : ℂ)) = z ^ 2 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hm2 : exp (-2 * I * ν * (h : ℂ)) = z⁻¹ ^ 2 := by
      rw [← hm1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hF, hG, hexpL ν, hm1, hp2, hm2] at hg0
    exact hg0
  have hred_inv (ν : ℂ) (hν : ν ∈ ({k, -k, heat4SymmPlus h k, heat4SymmMinus h k} : Finset ℂ)) :
      let u := (exp (I * ν * (h : ℂ)))⁻¹
      (12 + u - u⁻¹) * g_1 + (u ^ 2 - 16 * u + 3) * g_0 +
        (u⁻¹) ^ (N + 1) * ((12 + u⁻¹ - u) * f_m1 + (u⁻¹ ^ 2 - 16 * u⁻¹ + 3) * f_0) = 0 := by
    intro u
    have hr := hred ν hν
    dsimp only at hr
    let z := exp (I * ν * (h : ℂ))
    have hz : z ≠ 0 := exp_ne_zero _
    have hu : u = z⁻¹ := rfl
    have hpow : z ^ (N + 1) * (z⁻¹) ^ (N + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    have hm := congrArg (z ^ (N + 1) * ·) hr
    simp only [mul_zero] at hm
    change (12 + z - z⁻¹) * f_m1 + (z ^ 2 - 16 * z + 3) * f_0 +
      (z⁻¹) ^ (N + 1) * ((12 + z⁻¹ - z) * g_1 + (z⁻¹ ^ 2 - 16 * z⁻¹ + 3) * g_0) = 0 at hr
    change z ^ (N + 1) * ((12 + z - z⁻¹) * f_m1 + (z ^ 2 - 16 * z + 3) * f_0 +
      (z⁻¹) ^ (N + 1) * ((12 + z⁻¹ - z) * g_1 + (z⁻¹ ^ 2 - 16 * z⁻¹ + 3) * g_0)) = 0 at hm
    rw [hu, inv_inv]
    linear_combination hm - ((12 + z⁻¹ - z) * g_1 + (z⁻¹ ^ 2 - 16 * z⁻¹ + 3) * g_0) * hpow
  have hz1 : exp (I * k * (h : ℂ)) = 64 := by
    have harg : I * k * (h : ℂ) = (Real.log 64 : ℂ) := by
      dsimp only [k]; field_simp [hh']
      linear_combination -(Real.log 64 : ℂ) * I_sq
    rw [harg, ← ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 64)]; norm_num
  have hzk_neg : (exp (I * (-k) * (h : ℂ)))⁻¹ = 64 := by
    rw [← exp_neg, show -(I * (-k) * (h : ℂ)) = I * k * (h : ℂ) by ring, hz1]
  let ν₂ := heat4SymmPlus h k
  let ν₃ := heat4SymmMinus h k
  let z₂ := exp (I * ν₂ * (h : ℂ))
  let z₃ := exp (I * ν₃ * (h : ℂ))
  have hz23 : z₂ * z₃ = 1 := by
    have he2 : I * ν₂ * (h : ℂ) = -Complex.log (heat4SymmArgPlus h k) := by
      dsimp only [ν₂]; rw [heat4SymmPlus_apply]; field_simp [hh']
      linear_combination Complex.log (heat4SymmArgPlus h k) * I_sq
    have he3 : I * ν₃ * (h : ℂ) = -Complex.log (heat4SymmArgMinus h k) := by
      dsimp only [ν₃]; rw [heat4SymmMinus_apply]; field_simp [hh']
      linear_combination Complex.log (heat4SymmArgMinus h k) * I_sq
    dsimp only [z₂, z₃]
    rw [he2, he3, exp_neg, exp_neg, Complex.exp_log (heat4SymmArgPlus_ne_zero h k),
      Complex.exp_log (heat4SymmArgMinus_ne_zero h k), ← mul_inv, heat4SymmArgPlus_mul_minus,
      inv_one]
  have hz2_sum : z₂ + z₂⁻¹ = -3073 / 64 := by
    have hp := heat4SymmPlus_sum_inv_eq hh.ne' k
    dsimp only at hp
    change z₂ + z₂⁻¹ = 16 - (exp (I * k * (h : ℂ)) + (exp (I * k * (h : ℂ)))⁻¹) at hp
    rw [hz1] at hp; linear_combination hp
  have hw_ex : ∃ μ_pos μ_neg : ℂ,
      μ_pos ∈ ({k, -k, ν₂, ν₃} : Finset ℂ) ∧ μ_neg ∈ ({k, -k, ν₂, ν₃} : Finset ℂ) ∧
      (exp (I * μ_neg * (h : ℂ)))⁻¹ = exp (I * μ_pos * (h : ℂ)) ∧
      47 ≤ ‖exp (I * μ_pos * (h : ℂ))‖ ∧ 111 ≤ ‖(64 : ℂ) - exp (I * μ_pos * (h : ℂ))‖ := by
    have hbound {w : ℂ} (hw1 : 1 ≤ ‖w‖) (hws : w + w⁻¹ = -3073 / 64) :
        47 ≤ ‖w‖ ∧ 111 ≤ ‖(64 : ℂ) - w‖ := by
      have hwi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1
      have hw47 : 47 ≤ ‖w‖ := by
        have hns : (3073 / 64 : ℝ) = ‖w + w⁻¹‖ := by rw [hws]; norm_num
        have htri := norm_add_le w w⁻¹
        linarith
      have hd111 : 111 ≤ ‖(64 : ℂ) - w‖ := by
        have h64w : ((64 : ℂ) - w) - w⁻¹ = (7169 / 64 : ℂ) := by linear_combination -hws
        have htri := norm_sub_le ((64 : ℂ) - w) (w⁻¹)
        rw [h64w] at htri
        have hn7 : ‖(7169 / 64 : ℂ)‖ = 7169 / 64 := by norm_num
        linarith
      exact ⟨hw47, hd111⟩
    by_cases hz2_ge : 1 ≤ ‖z₂‖
    · obtain ⟨hb1, hb2⟩ := hbound hz2_ge hz2_sum
      refine ⟨ν₂, ν₃, by simp, by simp, ?_, hb1, hb2⟩
      exact inv_eq_of_mul_eq_one_left hz23
    · have hz3_eq : z₃ = z₂⁻¹ := (inv_eq_of_mul_eq_one_right hz23).symm
      have hz3_ge : 1 ≤ ‖z₃‖ := by
        rw [hz3_eq, norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.mpr (exp_ne_zero _))).mpr (le_of_not_ge hz2_ge)
      have hz3_sum : z₃ + z₃⁻¹ = -3073 / 64 := by rw [hz3_eq, inv_inv, add_comm]; exact hz2_sum
      obtain ⟨hb1, hb2⟩ := hbound hz3_ge hz3_sum
      refine ⟨ν₃, ν₂, by simp, by simp, ?_, hb1, hb2⟩
      exact inv_eq_of_mul_eq_one_right hz23
  obtain ⟨μ_pos, μ_neg, hμp, hμn, hμ_inv, hw47, hd111⟩ := hw_ex
  let M : ℝ := max (max ‖f_m1‖ ‖f_0‖) (max ‖g_1‖ ‖g_0‖)
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg f_m1)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hfm1_le : ‖f_m1‖ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hf0_le : ‖f_0‖ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hg1_le : ‖g_1‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hg0_le : ‖g_0‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hfg1 := bound_reduced_pair hN hM_nonneg hfm1_le hf0_le hg1_le hg0_le hw47 hd111
    (by simpa only [hz1] using hred k (by simp)) (hred μ_pos hμp)
  have hfg2 := bound_reduced_pair hN hM_nonneg hg1_le hg0_le hfm1_le hf0_le hw47 hd111
    (by simpa only [hzk_neg] using hred_inv (-k) (by simp))
    (by simpa only [hμ_inv] using hred_inv μ_neg hμn)
  have hM_le : M ≤ (9 / 10) * M :=
    max_le (max_le hfg1.1 hfg1.2) (max_le hfg2.1 hfg2.2)
  have hM0 : M = 0 := le_antisymm (by linarith) hM_nonneg
  have hfm1_0 : f_m1 = 0 := norm_le_zero_iff.mp (hM0 ▸ hfm1_le)
  have hf0_0 : f_0 = 0 := norm_le_zero_iff.mp (hM0 ▸ hf0_le)
  have hg1_0 : g_1 = 0 := norm_le_zero_iff.mp (hM0 ▸ hg1_le)
  have hg0_0 : g_0 = 0 := norm_le_zero_iff.mp (hM0 ▸ hg0_le)
  obtain ⟨hs_f1, hs_fm2, hs_gm1, hs_g2⟩ := hsol.1
  refine ⟨?_, hfm1_0, hf0_0, ?_, ?_, hg0_0, hg1_0, ?_⟩
  · rw [hs_fm2, hfm1_0, hf0_0]; ring
  · rw [hs_f1, hfm1_0]; ring
  · rw [hs_gm1, hg1_0]; ring
  · rw [hs_g2, hg1_0, hg0_0]; ring

end Remark2NeumannErratum

end

end Papers.arxiv_2112_01631

end

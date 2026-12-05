module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Analysis of
   Bell based Euler polynomials and thier application", arXiv:2104.09129,
   https://arxiv.org/abs/2104.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09129.Defs
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import TauCeti.Analysis.Analytic.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergent Analytic Generating Functions for Bell-Based Euler Polynomials

This module establishes the complex and real analytic generating-function theory corresponding to
Sections 2 and 3 of Nabiullah Khan and Saddam Husain, *Analysis of Bell Based Euler polynomial and
their Application* (`arXiv:2104.09129`):

* The complex Bell-based Euler kernel `bellBasedEulerKernel`, slit-plane membership of
  `2 / (Complex.exp t + 1)` on the open disk `‖t‖ < Real.pi`, and holomorphicity and
  analyticity on `‖t‖ < Real.pi` (and entire analyticity at order `α = 0`);
* Identification of the Taylor series at `0` (`TauCeti.taylorSeries`) of `bellBasedEulerKernel`
  with the formal generating series `bellBasedEulerSeries` via first-order analytic ODEs and
  `eq_zero_of_exp_add_one_mul_deriv_eq` / `PowerSeries.eq_of_mul_derivative_eq_linear`;
* Convergent `HasSum`, `tsum`, and absolute `Summable` identities on `‖t‖ < Real.pi` for the
  Bell-based Euler polynomials and numbers, univariate `x = 0` specialization, higher-order Euler
  polynomials and numbers, and classical Euler specialization (`y = 0, α = 1`), as well as entire
  (`∀ t : ℂ`) convergent expansions for bivariate Bell polynomials, Touchard polynomials, Bell
  numbers, and corrected second-kind Stirling polynomials and numbers;
* Real projections on `|t| < Real.pi` (and all `t : ℝ` when `α = 0` or for Stirling polynomials),
  together with active-domain and explicit rational witnesses.

## Main declarations

- `Papers.arxiv_2104_09129.bellBasedEulerKernel`,
  `Papers.arxiv_2104_09129.two_div_exp_add_one_mem_slitPlane`,
  `Papers.arxiv_2104_09129.analyticOnNhd_bellBasedEulerKernel`,
  `Papers.arxiv_2104_09129.differentiableOn_bellBasedEulerKernel`: kernel and regularity
- `Papers.arxiv_2104_09129.taylorSeries_deriv_zero`,
  `Papers.arxiv_2104_09129.taylorSeries_eulerBase_zero`,
  `Papers.arxiv_2104_09129.taylorSeries_bellBasedEulerKernel_zero`,
  `Papers.arxiv_2104_09129.iteratedDeriv_bellBasedEulerKernel_zero`: Taylor-series identification
- `Papers.arxiv_2104_09129.hasSum_bellBasedEuler_complex`,
  `Papers.arxiv_2104_09129.tsum_bellBasedEuler_complex`,
  `Papers.arxiv_2104_09129.summable_norm_bellBasedEuler_complex`,
  `Papers.arxiv_2104_09129.hasSum_bellBasedEulerNumber_complex`,
  `Papers.arxiv_2104_09129.hasSum_bellBasedEulerZero_complex`,
  `Papers.arxiv_2104_09129.hasSum_higherOrderEuler_complex`,
  `Papers.arxiv_2104_09129.hasSum_higherOrderEulerNumber_complex`: disk-convergent complex EGFs
- `Papers.arxiv_2104_09129.hasSum_bivariateBell_complex`,
  `Papers.arxiv_2104_09129.hasSum_touchardBell_complex`,
  `Papers.arxiv_2104_09129.hasSum_bell_complex`,
  `Papers.arxiv_2104_09129.hasSum_stirlingSecondPoly_complex`,
  `Papers.arxiv_2104_09129.hasSum_stirlingSecond_complex`: entire complex EGFs
- `Papers.arxiv_2104_09129.hasSum_bellBasedEuler_real`,
  `Papers.arxiv_2104_09129.tsum_bellBasedEuler_real`,
  `Papers.arxiv_2104_09129.hasSum_bellBasedEulerNumber_real`,
  `Papers.arxiv_2104_09129.hasSum_bellBasedEulerZero_real`,
  `Papers.arxiv_2104_09129.hasSum_higherOrderEuler_real`,
  `Papers.arxiv_2104_09129.hasSum_higherOrderEulerNumber_real`,
  `Papers.arxiv_2104_09129.hasSum_bivariateBell_real`,
  `Papers.arxiv_2104_09129.hasSum_touchardBell_real`,
  `Papers.arxiv_2104_09129.hasSum_bell_real`,
  `Papers.arxiv_2104_09129.hasSum_stirlingSecondPoly_real`,
  `Papers.arxiv_2104_09129.hasSum_stirlingSecond_real`: real projections
- `Papers.arxiv_2104_09129.hasSum_bellBasedEuler_real_one_witness`,
  `Papers.arxiv_2104_09129.bellBasedEuler_rat_one_one`,
  `Papers.arxiv_2104_09129.bellBasedEuler_rat_one_two_zero_one`: active-domain and `ℚ` witnesses

## Source correspondence

- `main.tex` (`\label{2.1}`–`\label{2.7}`,
  `\label{3.1}`–`\label{3.2}`, Section 3.1 Special Cases 1–3)

## Formalization notes

- Eqs. (2.4), (3.1), and (3.2) state `|t| < 2\pi` (and Eq. (2.5) omits a radius condition),
  whereas `e^t + 1 = 0` at `t = \pm \pi i` (`\|t\| = \pi`); the convergent complex and real
  expansions are formalized on the repaired open disk `‖t‖ < Real.pi` (`|t| < Real.pi`).
- Eqs. (2.6)–(2.7) print `((e^t - 1) / k!)^k` instead of `(e^t - 1)^k / k!`;
  `hasSum_stirlingSecondPoly_complex`, `hasSum_stirlingSecond_complex`,
  `hasSum_stirlingSecondPoly_real`, and `hasSum_stirlingSecond_real` formalize the corrected
  generating factor `(e^t - 1)^k / k!`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09129

open Finset Filter Topology
open scoped PowerSeries

/-! ### Complex kernel, slit-plane condition, and regularity -/

section Kernel

/-- The complex exponential generating kernel of the Bell-based Euler polynomials of order
$\alpha$, given by $\left(\frac{2}{e^t + 1}\right)^\alpha e^{xt + y(e^t - 1)}$. -/
noncomputable def bellBasedEulerKernel (α x y t : ℂ) : ℂ :=
  (2 / (Complex.exp t + 1)) ^ α * Complex.exp (x * t + y * (Complex.exp t - 1))

/-- Definitional formula for `bellBasedEulerKernel`. -/
theorem bellBasedEulerKernel_def (α x y t : ℂ) :
    bellBasedEulerKernel α x y t =
      (2 / (Complex.exp t + 1)) ^ α * Complex.exp (x * t + y * (Complex.exp t - 1)) := rfl

/-- At `t = 0`, `bellBasedEulerKernel α x y 0 = 1`. -/
@[simp, grind =]
theorem bellBasedEulerKernel_zero (α x y : ℂ) : bellBasedEulerKernel α x y 0 = 1 := by
  rw [bellBasedEulerKernel_def, Complex.exp_zero, mul_zero, sub_self, mul_zero, add_zero,
    Complex.exp_zero, mul_one, one_add_one_eq_two, div_self two_ne_zero, Complex.one_cpow]

/-- At order `α = 0`, `bellBasedEulerKernel 0 x y t` reduces to the entire bivariate Bell kernel
$\exp(x t + y (e^t - 1))$. -/
@[simp, grind =]
theorem bellBasedEulerKernel_zero_order (x y t : ℂ) :
    bellBasedEulerKernel 0 x y t = Complex.exp (x * t + y * (Complex.exp t - 1)) := by
  rw [bellBasedEulerKernel_def, Complex.cpow_zero, one_mul]

/-- At `y = 0`, `bellBasedEulerKernel α x 0 t` reduces to the higher-order Euler kernel
$\left(\frac{2}{e^t + 1}\right)^\alpha e^{x t}$. -/
@[simp, grind =]
theorem bellBasedEulerKernel_zero_right (α x t : ℂ) :
    bellBasedEulerKernel α x 0 t = (2 / (Complex.exp t + 1)) ^ α * Complex.exp (x * t) := by
  rw [bellBasedEulerKernel_def, zero_mul, add_zero]

/-- At `x = 0`, `bellBasedEulerKernel α 0 y t` reduces to the univariate Bell-based Euler kernel.
-/
@[simp, grind =]
theorem bellBasedEulerKernel_zero_left (α y t : ℂ) :
    bellBasedEulerKernel α 0 y t =
      (2 / (Complex.exp t + 1)) ^ α * Complex.exp (y * (Complex.exp t - 1)) := by
  rw [bellBasedEulerKernel_def, zero_mul, zero_add]

/-- Multiplicative factorization $K^{(\alpha)}(x, y; t) = K^{(\alpha)}(0, y; t)\, e^{x t}$. -/
theorem bellBasedEulerKernel_eq_zero_mul_exp (α x y t : ℂ) :
    bellBasedEulerKernel α x y t = bellBasedEulerKernel α 0 y t * Complex.exp (x * t) := by
  rw [bellBasedEulerKernel_def, bellBasedEulerKernel_zero_left, Complex.exp_add]
  ring

/-- At `α = 1` and `y = 0`, `bellBasedEulerKernel 1 x 0 t` coincides with `eulerGenKernel x t`. -/
theorem bellBasedEulerKernel_one_zero_right (x t : ℂ) :
    bellBasedEulerKernel 1 x 0 t = eulerGenKernel x t := by
  rw [bellBasedEulerKernel_zero_right, Complex.cpow_one, eulerGenKernel_def]
  ring

/-- For every `t : ℂ` in the open disk `‖t‖ < Real.pi`, `2 / (Complex.exp t + 1)` lies in the
complex slit plane `Complex.slitPlane`. -/
theorem two_div_exp_add_one_mem_slitPlane {t : ℂ} (ht : ‖t‖ < Real.pi) :
    2 / (Complex.exp t + 1) ∈ Complex.slitPlane := by
  by_contra hmem
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hmem
  rcases hmem with ⟨hre, him⟩
  have hne_den : Complex.exp t + 1 ≠ 0 := Complex.exp_add_one_ne_zero_of_norm_lt_pi ht
  set z : ℂ := 2 / (Complex.exp t + 1)
  have hz_ne : z ≠ 0 := div_ne_zero two_ne_zero hne_den
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  have hz_re_lt : z.re < 0 := hre.lt_of_ne fun h0 ↦ hz_ne (Complex.ext h0 him)
  have hden : Complex.exp t + 1 = ((2 / z.re : ℝ) : ℂ) := by
    have hmul : (Complex.exp t + 1) * z = 2 := mul_div_cancel₀ 2 hne_den
    have hre_ne : (z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_re_lt.ne
    have hdiv : Complex.exp t + 1 = 2 / (z.re : ℂ) := by
      rw [← hz_eq]
      exact eq_div_of_mul_eq hz_ne hmul
    rw [hdiv]
    push_cast
    rfl
  have hexp_im : (Complex.exp t).im = 0 := by
    have h := congrArg Complex.im hden
    simpa using h
  rw [Complex.exp_im] at hexp_im
  have hsin : Real.sin t.im = 0 :=
    (mul_eq_zero.mp hexp_im).resolve_left (Real.exp_pos t.re).ne'
  have habs : |t.im| < Real.pi := (Complex.abs_im_le_norm t).trans_lt ht
  have hlt_pi := abs_lt.mp habs
  have htim : t.im = 0 := by
    rcases lt_trichotomy t.im 0 with ht_neg | ht_zero | ht_pos
    · exact absurd hsin (Real.sin_neg_of_neg_of_neg_pi_lt ht_neg hlt_pi.1).ne
    · exact ht_zero
    · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi ht_pos hlt_pi.2).ne'
  have hden_re : (Complex.exp t + 1).re = 2 / z.re := by
    have h := congrArg Complex.re hden
    simpa using h
  have hexp_real : Complex.exp t = (Real.exp t.re : ℂ) := by
    have ht_eq : t = (t.re : ℂ) := Complex.ext rfl (by simp [htim])
    conv_lhs => rw [ht_eq, ← Complex.ofReal_exp]
  have hpos : 0 < (Complex.exp t + 1).re := by
    rw [hexp_real, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith [Real.exp_pos t.re]
  have hneg : 2 / z.re < 0 := div_neg_of_pos_of_neg two_pos hz_re_lt
  linarith

private theorem analyticAt_eulerBase (α : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    AnalyticAt ℂ (fun s ↦ (2 / (Complex.exp s + 1)) ^ α) t := by
  have hden : AnalyticAt ℂ (fun s ↦ Complex.exp s + 1) t :=
    analyticAt_cexp.add analyticAt_const
  have hquot : AnalyticAt ℂ (fun s ↦ 2 / (Complex.exp s + 1)) t := by
    have hfn : (fun s ↦ 2 / (Complex.exp s + 1)) =
        (fun _ : ℂ ↦ (2 : ℂ)) * fun s ↦ (Complex.exp s + 1)⁻¹ := by
      ext s
      rw [Pi.mul_apply, div_eq_mul_inv]
    rw [hfn]
    exact analyticAt_const.mul (hden.inv (Complex.exp_add_one_ne_zero_of_norm_lt_pi ht))
  exact hquot.cpow analyticAt_const (two_div_exp_add_one_mem_slitPlane ht)

/-- For every `α, x, y : ℂ`, `bellBasedEulerKernel α x y` is complex analytic at every `t` in the
open disk `‖t‖ < Real.pi`. -/
theorem analyticAt_bellBasedEulerKernel (α x y : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    AnalyticAt ℂ (bellBasedEulerKernel α x y) t := by
  have hexp : AnalyticAt ℂ (fun s ↦ Complex.exp (x * s + y * (Complex.exp s - 1))) t := by
    fun_prop
  have hfn : bellBasedEulerKernel α x y =
      (fun s ↦ (2 / (Complex.exp s + 1)) ^ α) *
        fun s ↦ Complex.exp (x * s + y * (Complex.exp s - 1)) := by
    ext s
    rfl
  rw [hfn]
  exact (analyticAt_eulerBase α ht).mul hexp

/-- For every `α, x, y : ℂ`, `bellBasedEulerKernel α x y` is complex analytic on a neighborhood
of the open disk `{t : ℂ | ‖t‖ < Real.pi}`. -/
theorem analyticOnNhd_bellBasedEulerKernel (α x y : ℂ) :
    AnalyticOnNhd ℂ (bellBasedEulerKernel α x y) {t : ℂ | ‖t‖ < Real.pi} :=
  fun _ ht ↦ analyticAt_bellBasedEulerKernel α x y ht

/-- For every `α, x, y : ℂ`, `bellBasedEulerKernel α x y` is complex differentiable at every `t`
with `‖t‖ < Real.pi`. -/
theorem differentiableAt_bellBasedEulerKernel (α x y : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    DifferentiableAt ℂ (bellBasedEulerKernel α x y) t :=
  (analyticAt_bellBasedEulerKernel α x y ht).differentiableAt

/-- For every `α, x, y : ℂ`, `bellBasedEulerKernel α x y` is complex differentiable on the open
disk `{t : ℂ | ‖t‖ < Real.pi}`. -/
theorem differentiableOn_bellBasedEulerKernel (α x y : ℂ) :
    DifferentiableOn ℂ (bellBasedEulerKernel α x y) {t : ℂ | ‖t‖ < Real.pi} :=
  (analyticOnNhd_bellBasedEulerKernel α x y).differentiableOn

/-- At order `α = 0`, `bellBasedEulerKernel 0 x y` is entire (complex differentiable on all of
`ℂ`). -/
theorem differentiable_bellBasedEulerKernel_zero_order (x y : ℂ) :
    Differentiable ℂ (bellBasedEulerKernel 0 x y) := by
  have heq : bellBasedEulerKernel 0 x y = fun t ↦ Complex.exp (x * t + y * (Complex.exp t - 1)) :=
    funext (bellBasedEulerKernel_zero_order x y)
  rw [heq]
  fun_prop

end Kernel

/-! ### Taylor series identification at the origin via analytic ODEs -/

section TaylorIdentification

/-- Differentiating an analytic function `f : ℂ → ℂ` at `0` shifts its formal Taylor series via
`PowerSeries.derivative`. -/
theorem taylorSeries_deriv_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    TauCeti.taylorSeries (deriv f) 0 = PowerSeries.derivative (TauCeti.taylorSeries f 0) := by
  have hdf : AnalyticAt ℂ (deriv f) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp hf.fderiv
  ext n
  rw [PowerSeries.coeff_derivative, hdf.hasFPowerSeriesAt.coeff_taylorSeries,
    hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := mod_cast Nat.succ_ne_zero n
  field_simp [hnf, hn1]

private lemma taylorSeries_mul_const_left {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    TauCeti.taylorSeries (fun t ↦ c * f t) 0 = PowerSeries.C c * TauCeti.taylorSeries f 0 := by
  change TauCeti.taylorSeries ((fun _ : ℂ ↦ c) * f) 0 = _
  rw [TauCeti.taylorSeries_mul analyticAt_const hf, TauCeti.taylorSeries_const]

private lemma derivative_rescale_exp_complex (x : ℂ) :
    PowerSeries.derivative (R := ℂ) (PowerSeries.rescale x (PowerSeries.exp ℂ)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  have hcast : ((n : ℂ) + 1) = algebraMap ℚ ℂ ((n : ℚ) + 1) := by
    rw [map_add, map_natCast, map_one]
  have hrat : (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [show (n.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero n]
  rw [pow_succ', hcast, mul_assoc (x * x ^ n), ← map_mul, hrat, mul_assoc]

/-- Taylor series of `fun t ↦ Complex.exp (x * t)` at `0` equals
`PowerSeries.rescale x (PowerSeries.exp ℂ)`. -/
theorem taylorSeries_exp_mul_zero (x : ℂ) :
    TauCeti.taylorSeries (fun t ↦ Complex.exp (x * t)) 0 =
      PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  let g : ℂ → ℂ := fun t ↦ Complex.exp (x * t)
  have hg : AnalyticAt ℂ g 0 := by fun_prop
  have hderiv : deriv g = fun t ↦ x * g t := by
    ext t
    have hd : HasDerivAt g (g t * x) t := by
      simpa only [g, mul_one] using ((hasDerivAt_id' t).const_mul x).cexp
    exact hd.deriv.trans (mul_comm _ _)
  have hode1 : (1 : ℂ⟦X⟧) * PowerSeries.derivative (TauCeti.taylorSeries g 0) =
      PowerSeries.C x * TauCeti.taylorSeries g 0 + 0 := by
    rw [one_mul, add_zero, ← taylorSeries_deriv_zero hg, hderiv,
      taylorSeries_mul_const_left hg x]
  have hode2 : (1 : ℂ⟦X⟧) * PowerSeries.derivative (PowerSeries.rescale x (PowerSeries.exp ℂ)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp ℂ) + 0 := by
    rw [one_mul, add_zero, derivative_rescale_exp_complex]
  have hc0 : PowerSeries.constantCoeff (TauCeti.taylorSeries g 0) =
      PowerSeries.constantCoeff (PowerSeries.rescale x (PowerSeries.exp ℂ)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries,
      Function.iterate_zero_apply, PowerSeries.coeff_rescale, pow_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
    simp [g]
  exact PowerSeries.eq_of_mul_derivative_eq_linear (U := 1) (P := PowerSeries.C x) (R := 0)
    (by simp) hc0 hode1 hode2

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  have h := taylorSeries_exp_mul_zero (1 : ℂ)
  simpa only [one_mul, PowerSeries.rescale_one, RingHom.id_apply] using h

/-- Taylor series of `fun t ↦ (2 / (Complex.exp t + 1)) ^ α` at `0` equals `eulerBaseSeries ℂ α`.
-/
theorem taylorSeries_eulerBase_zero (α : ℂ) :
    TauCeti.taylorSeries (fun t ↦ (2 / (Complex.exp t + 1)) ^ α) 0 = eulerBaseSeries ℂ α := by
  let f : ℂ → ℂ := fun t ↦ (2 / (Complex.exp t + 1)) ^ α
  have hf0 : AnalyticAt ℂ f 0 := analyticAt_eulerBase α (by simp [Real.pi_pos])
  have hball : {t : ℂ | ‖t‖ < Real.pi} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [Real.pi_pos])
  have hode_pt : ∀ t : ℂ, ‖t‖ < Real.pi →
      (Complex.exp t + 1) * deriv f t = -α * Complex.exp t * f t := by
    intro t ht
    have hden_ne : Complex.exp t + 1 ≠ 0 := Complex.exp_add_one_ne_zero_of_norm_lt_pi ht
    have hslit : 2 / (Complex.exp t + 1) ∈ Complex.slitPlane :=
      two_div_exp_add_one_mem_slitPlane ht
    have hq_ne : 2 / (Complex.exp t + 1) ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hden_d : HasDerivAt (fun s : ℂ ↦ Complex.exp s + 1) (Complex.exp t) t := by
      simpa using (Complex.hasDerivAt_exp t).add_const (1 : ℂ)
    have hq_d : HasDerivAt (fun s : ℂ ↦ 2 / (Complex.exp s + 1))
        (-(2 * Complex.exp t) / (Complex.exp t + 1) ^ 2) t := by
      have hdiv := (hasDerivAt_const t (2 : ℂ)).div hden_d hden_ne
      exact hdiv.congr_deriv (by ring)
    have hf_d := hq_d.cpow_const (c := α) hslit
    rw [hf_d.deriv, Complex.cpow_sub _ _ hq_ne, Complex.cpow_one]
    change (Complex.exp t + 1) *
        (α * (f t / (2 / (Complex.exp t + 1))) *
          (-(2 * Complex.exp t) / (Complex.exp t + 1) ^ 2)) =
      -α * Complex.exp t * f t
    field_simp [hden_ne]
  have hev : (fun t ↦ (Complex.exp t + 1) * deriv f t) =ᶠ[𝓝 (0 : ℂ)]
      fun t ↦ -α * Complex.exp t * f t :=
    Filter.eventually_of_mem hball hode_pt
  have hcongr := TauCeti.taylorSeries_congr hev
  have hdf : AnalyticAt ℂ (deriv f) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp hf0.fderiv
  have hden0 : AnalyticAt ℂ (fun t ↦ Complex.exp t + 1) 0 :=
    analyticAt_cexp.add analyticAt_const
  have hL : TauCeti.taylorSeries (fun t ↦ (Complex.exp t + 1) * deriv f t) 0 =
      (PowerSeries.exp ℂ + 1) * PowerSeries.derivative (TauCeti.taylorSeries f 0) := by
    change TauCeti.taylorSeries ((fun t ↦ Complex.exp t + 1) * deriv f) 0 = _
    rw [TauCeti.taylorSeries_mul hden0 hdf, taylorSeries_deriv_zero hf0]
    have hadd : TauCeti.taylorSeries (fun t ↦ Complex.exp t + 1) 0 = PowerSeries.exp ℂ + 1 := by
      change TauCeti.taylorSeries (Complex.exp + fun _ ↦ (1 : ℂ)) 0 = _
      rw [TauCeti.taylorSeries_add analyticAt_cexp analyticAt_const,
        taylorSeries_complex_exp_zero, TauCeti.taylorSeries_const, map_one]
    rw [hadd]
  have hR : TauCeti.taylorSeries (fun t ↦ -α * Complex.exp t * f t) 0 =
      -PowerSeries.C α * PowerSeries.exp ℂ * TauCeti.taylorSeries f 0 := by
    have hexp_f : AnalyticAt ℂ (fun t ↦ Complex.exp t * f t) 0 := analyticAt_cexp.mul hf0
    have hmul1 : (fun t ↦ -α * Complex.exp t * f t) = fun t ↦ (-α) * (Complex.exp t * f t) := by
      ext t; ring
    rw [hmul1, taylorSeries_mul_const_left hexp_f (-α), map_neg]
    change PowerSeries.C α |> fun c ↦ -c * TauCeti.taylorSeries (Complex.exp * f) 0 = _
    rw [TauCeti.taylorSeries_mul analyticAt_cexp hf0, taylorSeries_complex_exp_zero, mul_assoc]
  rw [hL, hR] at hcongr
  have hdiff : (PowerSeries.exp ℂ + 1) *
      PowerSeries.derivative (TauCeti.taylorSeries f 0 - eulerBaseSeries ℂ α) =
      -PowerSeries.C α * PowerSeries.exp ℂ *
        (TauCeti.taylorSeries f 0 - eulerBaseSeries ℂ α) := by
    rw [map_sub, mul_sub, hcongr, exp_add_one_mul_derivative_eulerBaseSeries ℂ α]
    ring
  have hc0 : PowerSeries.constantCoeff (TauCeti.taylorSeries f 0 - eulerBaseSeries ℂ α) = 0 := by
    rw [map_sub, constantCoeff_eulerBaseSeries, ← PowerSeries.coeff_zero_eq_constantCoeff,
      TauCeti.coeff_taylorSeries, Function.iterate_zero_apply]
    simp [f]
    norm_num
  exact sub_eq_zero.mp (eq_zero_of_exp_add_one_mul_deriv_eq ℂ α hdiff hc0)

/-- Taylor series of `fun t ↦ Complex.exp (y * (Complex.exp t - 1))` at `0` equals
`(PowerSeries.exp ℂ).subst (PowerSeries.C y * (PowerSeries.exp ℂ - 1))`. -/
theorem taylorSeries_exp_y_exp_sub_one_zero (y : ℂ) :
    TauCeti.taylorSeries (fun t ↦ Complex.exp (y * (Complex.exp t - 1))) 0 =
      (PowerSeries.exp ℂ).subst (PowerSeries.C y * (PowerSeries.exp ℂ - 1)) := by
  let g : ℂ → ℂ := fun t ↦ Complex.exp (y * (Complex.exp t - 1))
  let S : ℂ⟦X⟧ := (PowerSeries.exp ℂ).subst (PowerSeries.C y * (PowerSeries.exp ℂ - 1))
  have hg : AnalyticAt ℂ g 0 := by fun_prop
  have hderiv : deriv g = fun t ↦ (y * Complex.exp t) * g t := by
    ext t
    have h1 : HasDerivAt (fun s : ℂ ↦ y * (Complex.exp s - 1)) (y * Complex.exp t) t := by
      simpa using ((Complex.hasDerivAt_exp t).sub_const (1 : ℂ)).const_mul y
    exact (h1.cexp.deriv).trans (mul_comm _ _)
  have hode1 : (1 : ℂ⟦X⟧) * PowerSeries.derivative (TauCeti.taylorSeries g 0) =
      (PowerSeries.C y * PowerSeries.exp ℂ) * TauCeti.taylorSeries g 0 + 0 := by
    have hyexp : AnalyticAt ℂ (fun t ↦ y * Complex.exp t) 0 := by fun_prop
    have hyc : TauCeti.taylorSeries (fun t ↦ y * Complex.exp t) 0 =
        PowerSeries.C y * PowerSeries.exp ℂ := by
      rw [taylorSeries_mul_const_left analyticAt_cexp y, taylorSeries_complex_exp_zero]
    rw [one_mul, add_zero, ← taylorSeries_deriv_zero hg, hderiv]
    change TauCeti.taylorSeries ((fun t ↦ y * Complex.exp t) * g) 0 = _
    rw [TauCeti.taylorSeries_mul hyexp hg, hyc]
  have hsub : PowerSeries.HasSubst (PowerSeries.C y * (PowerSeries.exp ℂ - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_exp])
  have hode2 : (1 : ℂ⟦X⟧) * PowerSeries.derivative S =
      (PowerSeries.C y * PowerSeries.exp ℂ) * S + 0 := by
    dsimp [S]
    rw [one_mul, add_zero, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero,
      add_zero, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
    ring
  have hc0 : PowerSeries.constantCoeff (TauCeti.taylorSeries g 0) =
      PowerSeries.constantCoeff S := by
    have hconst : PowerSeries.constantCoeff S = 1 := by
      dsimp [S]
      rw [PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by rw [← PowerSeries.constantCoeff_eq, map_mul, map_sub, map_one,
            PowerSeries.constantCoeff_exp, sub_self, mul_zero]),
        Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.constantCoeff_exp]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries,
      Function.iterate_zero_apply, hconst]
    simp [g]
  exact PowerSeries.eq_of_mul_derivative_eq_linear
    (U := 1) (P := PowerSeries.C y * PowerSeries.exp ℂ) (R := 0) (by simp) hc0 hode1 hode2

/-- Taylor series of `bellBasedEulerKernel α x y` at `0` coincides with the formal generating
series `bellBasedEulerSeries α x y`. -/
theorem taylorSeries_bellBasedEulerKernel_zero (α x y : ℂ) :
    TauCeti.taylorSeries (bellBasedEulerKernel α x y) 0 = bellBasedEulerSeries α x y := by
  let f1 : ℂ → ℂ := fun t ↦ (2 / (Complex.exp t + 1)) ^ α
  let f2 : ℂ → ℂ := fun t ↦ Complex.exp (x * t)
  let f3 : ℂ → ℂ := fun t ↦ Complex.exp (y * (Complex.exp t - 1))
  have hf1 : AnalyticAt ℂ f1 0 := analyticAt_eulerBase α (by simp [Real.pi_pos])
  have hf2 : AnalyticAt ℂ f2 0 := by fun_prop
  have hf3 : AnalyticAt ℂ f3 0 := by fun_prop
  have hfun : bellBasedEulerKernel α x y = f1 * f2 * f3 := by
    ext t
    simp only [Pi.mul_apply, f1, f2, f3, bellBasedEulerKernel_def, Complex.exp_add, mul_assoc]
  rw [hfun, TauCeti.taylorSeries_mul (hf1.mul hf2) hf3, TauCeti.taylorSeries_mul hf1 hf2,
    taylorSeries_eulerBase_zero, taylorSeries_exp_mul_zero, taylorSeries_exp_y_exp_sub_one_zero,
    ← bellBasedEulerSeries_def]

/-- The `n`-th complex iterated derivative of `bellBasedEulerKernel α x y` at `t = 0` equals
`bellBasedEuler α n x y`. -/
theorem iteratedDeriv_bellBasedEulerKernel_zero (α x y : ℂ) (n : ℕ) :
    iteratedDeriv n (bellBasedEulerKernel α x y) 0 = bellBasedEuler α n x y := by
  have ha := analyticAt_bellBasedEulerKernel α x y (by simp [Real.pi_pos] : ‖(0 : ℂ)‖ < Real.pi)
  have hcoeff := ha.hasFPowerSeriesAt.coeff_taylorSeries n
  rw [FormalMultilinearSeries.coeff_ofScalars, taylorSeries_bellBasedEulerKernel_zero,
    coeff_bellBasedEulerSeries, eq_ratCast] at hcoeff
  push_cast at hcoeff
  have hmul := congrArg (fun z : ℂ ↦ (n.factorial : ℂ) * z) hcoeff
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_div_cancel₀ _ hnf, ← mul_assoc, mul_one_div_cancel hnf, one_mul] at hmul
  exact hmul.symm

end TaylorIdentification

/-! ### Convergent complex exponential generating series -/

section ComplexSeries

private lemma summable_norm_mul_pow_of_hasSum {a : ℕ → ℂ} {t : ℂ} {R : ℝ} {L : ℂ}
    (hR : ‖t‖ < R) (hsum : HasSum (fun n : ℕ ↦ a n * (R : ℂ) ^ n) L) :
    Summable (fun n : ℕ ↦ ‖a n * t ^ n‖) := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg t) hR
  have htend : Tendsto (fun n : ℕ ↦ ‖a n * (R : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Iic_mem_nhds zero_lt_one))
  have hgeom : Summable (fun n : ℕ ↦ (‖t‖ / R) ^ (n + N)) := by
    have hlt : ‖t‖ / R < 1 := (div_lt_one hR_pos).mpr hR
    exact (summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hR_pos.le)
      hlt).comp_injective (add_left_injective N)
  have hshift : Summable (fun n : ℕ ↦ ‖a (n + N) * t ^ (n + N)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    have hRN : (R : ℂ) ^ (n + N) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    have hnorm : ‖a (n + N) * t ^ (n + N)‖ =
        ‖a (n + N) * (R : ℂ) ^ (n + N)‖ * (‖t‖ / R) ^ (n + N) := by
      have hdiv : a (n + N) * t ^ (n + N) =
          (a (n + N) * (R : ℂ) ^ (n + N)) * (t / (R : ℂ)) ^ (n + N) := by
        rw [div_pow]
        field_simp [hRN]
      rw [hdiv, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR_pos]
    rw [hnorm]
    exact mul_le_of_le_one_left (pow_nonneg (div_nonneg (norm_nonneg t) hR_pos.le) _)
      (hN (n + N) (Nat.le_add_left N n))
  exact (summable_nat_add_iff N).mp hshift

/-- Convergent complex exponential generating series for the Bell-based Euler polynomials on the
open disk `‖t‖ < Real.pi`. -/
theorem hasSum_bellBasedEuler_complex (α x y : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEuler α n x y * t ^ n / (n.factorial : ℂ))
      (bellBasedEulerKernel α x y t) := by
  have hd : DifferentiableOn ℂ (bellBasedEulerKernel α x y) (Metric.ball 0 Real.pi) :=
    (differentiableOn_bellBasedEulerKernel α x y).mono fun w hw ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq] using hw
  have hmem : t ∈ Metric.ball (0 : ℂ) Real.pi := by
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  refine (Complex.hasSum_taylorSeries_on_ball hd hmem).congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, iteratedDeriv_bellBasedEulerKernel_zero]
  ring

/-- `tsum` evaluation of the complex Bell-based Euler exponential generating series on
`‖t‖ < Real.pi`. -/
theorem tsum_bellBasedEuler_complex (α x y : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    (∑' n : ℕ, bellBasedEuler α n x y * t ^ n / (n.factorial : ℂ)) =
      bellBasedEulerKernel α x y t :=
  (hasSum_bellBasedEuler_complex α x y ht).tsum_eq

/-- Absolute summability of the complex Bell-based Euler exponential generating series on the
open disk `‖t‖ < Real.pi`. -/
theorem summable_norm_bellBasedEuler_complex (α x y : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    Summable (fun n : ℕ ↦ ‖bellBasedEuler α n x y * t ^ n / (n.factorial : ℂ)‖) := by
  let R : ℝ := (‖t‖ + Real.pi) / 2
  have hR_lt : R < Real.pi := by dsimp [R]; linarith
  have htR : ‖t‖ < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg t) htR
  have hR_norm : ‖(R : ℂ)‖ < Real.pi := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos] using hR_lt
  have hsum := (hasSum_bellBasedEuler_complex α x y hR_norm).congr_fun fun n ↦ by
    rw [mul_div_right_comm]
  refine (summable_norm_mul_pow_of_hasSum htR hsum).congr fun n ↦ ?_
  rw [mul_div_right_comm]

/-- Convergent complex exponential generating series for the Bell-based Euler numbers on
`‖t‖ < Real.pi`. -/
theorem hasSum_bellBasedEulerNumber_complex (α : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEulerNumber α n * t ^ n / (n.factorial : ℂ))
      ((2 / (Complex.exp t + 1)) ^ α * Complex.exp (Complex.exp t - 1)) := by
  have h := hasSum_bellBasedEuler_complex α 0 1 ht
  simpa only [bellBasedEulerNumber_def, bellBasedEulerKernel_def, zero_mul, one_mul, zero_add]
    using h

/-- Convergent complex exponential generating series for the univariate (`x = 0`) Bell-based
Euler polynomials on `‖t‖ < Real.pi`. -/
theorem hasSum_bellBasedEulerZero_complex (α y : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEulerZero α y n * t ^ n / (n.factorial : ℂ))
      ((2 / (Complex.exp t + 1)) ^ α * Complex.exp (y * (Complex.exp t - 1))) := by
  have h := hasSum_bellBasedEuler_complex α 0 y ht
  simpa only [bellBasedEuler_zero_left, bellBasedEulerKernel_zero_left] using h

/-- Convergent complex exponential generating series for the higher-order Euler polynomials on
`‖t‖ < Real.pi`. -/
theorem hasSum_higherOrderEuler_complex (α x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ higherOrderEuler α n x * t ^ n / (n.factorial : ℂ))
      (Complex.exp (x * t) * (2 / (Complex.exp t + 1)) ^ α) := by
  have h := hasSum_bellBasedEuler_complex α x 0 ht
  simpa only [bellBasedEuler_zero_right, bellBasedEulerKernel_zero_right, mul_comm] using h

/-- Convergent complex exponential generating series for the higher-order Euler numbers on
`‖t‖ < Real.pi`. -/
theorem hasSum_higherOrderEulerNumber_complex (α : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ higherOrderEulerNumber α n * t ^ n / (n.factorial : ℂ))
      ((2 / (Complex.exp t + 1)) ^ α) := by
  have h := hasSum_higherOrderEuler_complex α 0 ht
  simpa only [higherOrderEuler_zero, zero_mul, Complex.exp_zero, one_mul] using h

/-- Convergent complex exponential generating series at `α = 1, y = 0` recovering the classical
Euler polynomial series on `‖t‖ < Real.pi`. -/
theorem hasSum_bellBasedEuler_one_zero_right_complex (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEuler 1 n x 0 * t ^ n / (n.factorial : ℂ))
      (eulerGenKernel x t) := by
  have h := hasSum_bellBasedEuler_complex 1 x 0 ht
  simpa only [bellBasedEulerKernel_one_zero_right] using h

/-- Entire convergent complex exponential generating series for the bivariate Bell polynomials for
every `t : ℂ`. -/
theorem hasSum_bivariateBell_complex (x y t : ℂ) :
    HasSum (fun n : ℕ ↦ bivariateBell n x y * t ^ n / (n.factorial : ℂ))
      (Complex.exp (x * t) * Complex.exp (y * (Complex.exp t - 1))) := by
  have h := Complex.hasSum_taylorSeries_of_entire
    (differentiable_bellBasedEulerKernel_zero_order x y) 0 t
  refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [sub_zero, smul_eq_mul, smul_eq_mul, iteratedDeriv_bellBasedEulerKernel_zero,
      bellBasedEuler_zero_order]
    ring
  · rw [bellBasedEulerKernel_zero_order, Complex.exp_add]

/-- Entire convergent complex exponential generating series for the Touchard/Bell polynomials for
every `t : ℂ`. -/
theorem hasSum_touchardBell_complex (y t : ℂ) :
    HasSum (fun n : ℕ ↦ Combinatorics.touchardBellPoly n y * t ^ n / (n.factorial : ℂ))
      (Complex.exp (y * (Complex.exp t - 1))) := by
  have h := hasSum_bivariateBell_complex 0 y t
  simpa only [bivariateBell_zero_left, zero_mul, Complex.exp_zero, one_mul] using h

/-- Entire convergent complex exponential generating series for the Bell numbers for every
`t : ℂ`. -/
theorem hasSum_bell_complex (t : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℂ) * t ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.exp t - 1)) := by
  have h := hasSum_bivariateBell_complex 0 1 t
  simpa only [bivariateBell_zero_one, zero_mul, Complex.exp_zero, one_mul, one_mul] using h

private lemma hasSum_exp_mul_complex (x t : ℂ) :
    HasSum (fun n : ℕ ↦ x ^ n * t ^ n / (n.factorial : ℂ)) (Complex.exp (x * t)) := by
  have h := hasSum_bivariateBell_complex x 0 t
  refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [← bellBasedEuler_zero_order, bellBasedEuler_zero_right, higherOrderEuler_zero_left]
  · simp

/-- Entire convergent complex exponential generating series for the second-kind Stirling
polynomials (with the corrected factor `(e^t - 1)^k / k!`) for every `t : ℂ`. -/
theorem hasSum_stirlingSecondPoly_complex (k : ℕ) (x t : ℂ) :
    HasSum (fun n : ℕ ↦ stirlingSecondPolyEval n k x * t ^ n / (n.factorial : ℂ))
      ((Complex.exp t - 1) ^ k / (k.factorial : ℂ) * Complex.exp (x * t)) := by
  let f : ℕ → ℂ := fun j ↦ (Nat.stirlingSecond j k : ℂ) * t ^ j / (j.factorial : ℂ)
  let g : ℕ → ℂ := fun m ↦ x ^ m * t ^ m / (m.factorial : ℂ)
  have hf_sum := Complex.hasSum_stirlingSecond_div_factorial k t
  have hg_sum := hasSum_exp_mul_complex x t
  let R : ℝ := ‖t‖ + 1
  have htR : ‖t‖ < R := lt_add_one ‖t‖
  have hf_norm : Summable (fun j : ℕ ↦ ‖f j‖) := by
    have hR := (Complex.hasSum_stirlingSecond_div_factorial k (R : ℂ)).congr_fun fun j ↦ by
      rw [mul_div_right_comm]
    refine (summable_norm_mul_pow_of_hasSum htR hR).congr fun j ↦ ?_
    simp only [f, mul_div_right_comm]
  have hg_norm : Summable (fun m : ℕ ↦ ‖g m‖) := by
    have hR := (hasSum_exp_mul_complex x (R : ℂ)).congr_fun fun m ↦ by
      rw [mul_div_right_comm]
    refine (summable_norm_mul_pow_of_hasSum htR hR).congr fun m ↦ ?_
    simp only [g, mul_div_right_comm]
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [stirlingSecondPolyEval_eq_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hpow : t ^ j * t ^ (n - j) = t ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  dsimp only [f, g]
  rw [div_mul_div_comm, mul_mul_mul_comm, hpow]
  field_simp [hjf, hnjf, hnf]
  rw [← hch]
  ring

/-- Entire convergent complex exponential generating series for the Stirling numbers of the second
kind (with the corrected factor `(e^t - 1)^k / k!`) for every `t : ℂ`. -/
theorem hasSum_stirlingSecond_complex (k : ℕ) (t : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℂ) * t ^ n / (n.factorial : ℂ))
      ((Complex.exp t - 1) ^ k / (k.factorial : ℂ)) :=
  Complex.hasSum_stirlingSecond_div_factorial k t

end ComplexSeries

/-! ### Real projections and active-domain / rational witnesses -/

section RealSeries

private lemma ofReal_bellBasedEulerKernel (α x y t : ℝ) :
    bellBasedEulerKernel (α : ℂ) (x : ℂ) (y : ℂ) (t : ℂ) =
      (((2 / (Real.exp t + 1)) ^ α * Real.exp (x * t + y * (Real.exp t - 1)) : ℝ) : ℂ) := by
  have hbase_nonneg : 0 ≤ 2 / (Real.exp t + 1) := by positivity
  have hbase : ((2 / (Real.exp t + 1) : ℝ) : ℂ) = 2 / (Complex.exp (t : ℂ) + 1) := by
    rw [← Complex.ofReal_exp]
    push_cast
    rfl
  rw [bellBasedEulerKernel_def, ← hbase, ← Complex.ofReal_cpow hbase_nonneg α,
    ← Complex.ofReal_exp]
  push_cast
  rfl

private lemma ofReal_bellBasedEuler (α : ℝ) (n : ℕ) (x y : ℝ) :
    ((bellBasedEuler α n x y : ℝ) : ℂ) = bellBasedEuler (α : ℂ) n (x : ℂ) (y : ℂ) :=
  map_bellBasedEuler Complex.ofRealHom α n x y

private lemma ofReal_bellBasedEulerZero (α y : ℝ) (n : ℕ) :
    ((bellBasedEulerZero α y n : ℝ) : ℂ) = bellBasedEulerZero (α : ℂ) (y : ℂ) n :=
  map_bellBasedEulerZero Complex.ofRealHom α y n

private lemma ofReal_bellBasedEulerNumber (α : ℝ) (n : ℕ) :
    ((bellBasedEulerNumber α n : ℝ) : ℂ) = bellBasedEulerNumber (α : ℂ) n := by
  rw [bellBasedEulerNumber_def, bellBasedEulerNumber_def, ofReal_bellBasedEuler]
  simp

private lemma ofReal_higherOrderEuler (α : ℝ) (n : ℕ) (x : ℝ) :
    ((higherOrderEuler α n x : ℝ) : ℂ) = higherOrderEuler (α : ℂ) n (x : ℂ) :=
  map_higherOrderEuler Complex.ofRealHom α n x

private lemma ofReal_higherOrderEulerNumber (α : ℝ) (n : ℕ) :
    ((higherOrderEulerNumber α n : ℝ) : ℂ) = higherOrderEulerNumber (α : ℂ) n :=
  map_higherOrderEulerNumber Complex.ofRealHom α n

private lemma ofReal_bivariateBell (n : ℕ) (x y : ℝ) :
    ((bivariateBell n x y : ℝ) : ℂ) = bivariateBell n (x : ℂ) (y : ℂ) :=
  map_bivariateBell Complex.ofRealHom n x y

private lemma ofReal_touchardBellPoly (n : ℕ) (y : ℝ) :
    ((Combinatorics.touchardBellPoly n y : ℝ) : ℂ) = Combinatorics.touchardBellPoly n (y : ℂ) :=
  Combinatorics.map_touchardBellPoly Complex.ofRealHom n y

private lemma ofReal_stirlingSecondPolyEval (n k : ℕ) (x : ℝ) :
    ((stirlingSecondPolyEval n k x : ℝ) : ℂ) = stirlingSecondPolyEval n k (x : ℂ) := by
  simp [stirlingSecondPolyEval_eq_sum]

private lemma norm_ofReal_lt_pi {t : ℝ} (ht : |t| < Real.pi) : ‖(t : ℂ)‖ < Real.pi := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using ht

/-- Convergent real exponential generating series for the Bell-based Euler polynomials on
`|t| < Real.pi`. -/
theorem hasSum_bellBasedEuler_real (α x y : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEuler α n x y * t ^ n / (n.factorial : ℝ))
      ((2 / (Real.exp t + 1)) ^ α * Real.exp (x * t + y * (Real.exp t - 1))) := by
  have hC := Complex.reCLM.hasSum (hasSum_bellBasedEuler_complex α x y (norm_ofReal_lt_pi ht))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : bellBasedEuler (α : ℂ) n (x : ℂ) (y : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((bellBasedEuler α n x y * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
      rw [← ofReal_bellBasedEuler]
      push_cast
      rfl
    rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
  · rw [ofReal_bellBasedEulerKernel, Complex.reCLM_apply, Complex.ofReal_re]

/-- `tsum` evaluation of the real Bell-based Euler exponential generating series on
`|t| < Real.pi`. -/
theorem tsum_bellBasedEuler_real (α x y : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    (∑' n : ℕ, bellBasedEuler α n x y * t ^ n / (n.factorial : ℝ)) =
      (2 / (Real.exp t + 1)) ^ α * Real.exp (x * t + y * (Real.exp t - 1)) :=
  (hasSum_bellBasedEuler_real α x y ht).tsum_eq

/-- Convergent real exponential generating series for the Bell-based Euler numbers on
`|t| < Real.pi`. -/
theorem hasSum_bellBasedEulerNumber_real (α : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEulerNumber α n * t ^ n / (n.factorial : ℝ))
      ((2 / (Real.exp t + 1)) ^ α * Real.exp (Real.exp t - 1)) := by
  have hC := Complex.reCLM.hasSum
    (hasSum_bellBasedEulerNumber_complex α (norm_ofReal_lt_pi ht))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : bellBasedEulerNumber (α : ℂ) n * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((bellBasedEulerNumber α n * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
      rw [← ofReal_bellBasedEulerNumber]
      push_cast
      rfl
    rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
  · have hlim := ofReal_bellBasedEulerKernel α 0 1 t
    rw [bellBasedEulerKernel_def] at hlim
    have hlim' :
        (2 / (Complex.exp (t : ℂ) + 1)) ^ (α : ℂ) * Complex.exp (Complex.exp (t : ℂ) - 1) =
          (((2 / (Real.exp t + 1)) ^ α * Real.exp (Real.exp t - 1) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add] using hlim
    rw [hlim', Complex.reCLM_apply, Complex.ofReal_re]

/-- Convergent real exponential generating series for the univariate (`x = 0`) Bell-based Euler
polynomials on `|t| < Real.pi`. -/
theorem hasSum_bellBasedEulerZero_real (α y : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEulerZero α y n * t ^ n / (n.factorial : ℝ))
      ((2 / (Real.exp t + 1)) ^ α * Real.exp (y * (Real.exp t - 1))) := by
  have hC := Complex.reCLM.hasSum
    (hasSum_bellBasedEulerZero_complex α y (norm_ofReal_lt_pi ht))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : bellBasedEulerZero (α : ℂ) (y : ℂ) n * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((bellBasedEulerZero α y n * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
      rw [← ofReal_bellBasedEulerZero]
      push_cast
      rfl
    rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
  · have hlim := ofReal_bellBasedEulerKernel α 0 y t
    rw [Complex.ofReal_zero, bellBasedEulerKernel_zero_left] at hlim
    have hlim' :
        (2 / (Complex.exp (t : ℂ) + 1)) ^ (α : ℂ) *
            Complex.exp ((y : ℂ) * (Complex.exp (t : ℂ) - 1)) =
          (((2 / (Real.exp t + 1)) ^ α * Real.exp (y * (Real.exp t - 1)) : ℝ) : ℂ) := by
      simpa only [zero_mul, zero_add] using hlim
    rw [hlim', Complex.reCLM_apply, Complex.ofReal_re]

/-- Convergent real exponential generating series for the higher-order Euler polynomials on
`|t| < Real.pi`. -/
theorem hasSum_higherOrderEuler_real (α x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ higherOrderEuler α n x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * t) * (2 / (Real.exp t + 1)) ^ α) := by
  have hC := Complex.reCLM.hasSum
    (hasSum_higherOrderEuler_complex α x (norm_ofReal_lt_pi ht))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : higherOrderEuler (α : ℂ) n (x : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((higherOrderEuler α n x * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
      rw [← ofReal_higherOrderEuler]
      push_cast
      rfl
    rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
  · have hlim : Complex.exp ((x : ℂ) * (t : ℂ)) * (2 / (Complex.exp (t : ℂ) + 1)) ^ (α : ℂ) =
        (((Real.exp (x * t) * (2 / (Real.exp t + 1)) ^ α : ℝ)) : ℂ) := by
      have hk := ofReal_bellBasedEulerKernel α x 0 t
      rw [Complex.ofReal_zero, bellBasedEulerKernel_zero_right, zero_mul, add_zero] at hk
      rw [mul_comm, hk]
      congr 1
      ring
    rw [hlim, Complex.reCLM_apply, Complex.ofReal_re]

/-- Convergent real exponential generating series for the higher-order Euler numbers on
`|t| < Real.pi`. -/
theorem hasSum_higherOrderEulerNumber_real (α : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ higherOrderEulerNumber α n * t ^ n / (n.factorial : ℝ))
      ((2 / (Real.exp t + 1)) ^ α) := by
  have h := hasSum_higherOrderEuler_real α 0 ht
  simpa only [higherOrderEuler_zero, zero_mul, Real.exp_zero, one_mul] using h

/-- Convergent real exponential generating series at `α = 1, y = 0` recovering the classical real
Euler polynomial series on `|t| < Real.pi`. -/
theorem hasSum_bellBasedEuler_one_zero_right_real (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun n : ℕ ↦ bellBasedEuler 1 n x 0 * t ^ n / (n.factorial : ℝ))
      (2 / (Real.exp t + 1) * Real.exp (x * t)) := by
  have h := hasSum_bellBasedEuler_real 1 x 0 ht
  simpa only [Real.rpow_one, zero_mul, add_zero] using h

/-- Convergent real exponential generating series for the bivariate Bell polynomials for every
`t : ℝ`. -/
theorem hasSum_bivariateBell_real (x y t : ℝ) :
    HasSum (fun n : ℕ ↦ bivariateBell n x y * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * t) * Real.exp (y * (Real.exp t - 1))) := by
  have hC := Complex.reCLM.hasSum (hasSum_bivariateBell_complex x y t)
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : bivariateBell n (x : ℂ) (y : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((bivariateBell n x y * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
      rw [← ofReal_bivariateBell]
      push_cast
      rfl
    rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
  · have hlim :
        Complex.exp ((x : ℂ) * (t : ℂ)) * Complex.exp ((y : ℂ) * (Complex.exp (t : ℂ) - 1)) =
          (((Real.exp (x * t) * Real.exp (y * (Real.exp t - 1)) : ℝ)) : ℂ) := by
      simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_one]
    rw [hlim, Complex.reCLM_apply, Complex.ofReal_re]

/-- Convergent real exponential generating series for the Touchard/Bell polynomials for every
`t : ℝ`. -/
theorem hasSum_touchardBell_real (y t : ℝ) :
    HasSum (fun n : ℕ ↦ Combinatorics.touchardBellPoly n y * t ^ n / (n.factorial : ℝ))
      (Real.exp (y * (Real.exp t - 1))) := by
  have hC := Complex.reCLM.hasSum (hasSum_touchardBell_complex y t)
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : Combinatorics.touchardBellPoly n (y : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((Combinatorics.touchardBellPoly n y * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
      rw [← ofReal_touchardBellPoly]
      push_cast
      rfl
    rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
  · have hlim : Complex.exp ((y : ℂ) * (Complex.exp (t : ℂ) - 1)) =
        (((Real.exp (y * (Real.exp t - 1)) : ℝ)) : ℂ) := by
      simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_one]
    rw [hlim, Complex.reCLM_apply, Complex.ofReal_re]

/-- Convergent real exponential generating series for the Bell numbers for every `t : ℝ`. -/
theorem hasSum_bell_real (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp t - 1)) := by
  have h := hasSum_bivariateBell_real 0 1 t
  simpa only [bivariateBell_zero_one, zero_mul, Real.exp_zero, one_mul] using h

/-- Convergent real exponential generating series for the second-kind Stirling polynomials (with
the corrected factor `(e^t - 1)^k / k!`) for every `t : ℝ`. -/
theorem hasSum_stirlingSecondPoly_real (k : ℕ) (x t : ℝ) :
    HasSum (fun n : ℕ ↦ stirlingSecondPolyEval n k x * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ) * Real.exp (x * t)) := by
  have hC := Complex.reCLM.hasSum (hasSum_stirlingSecondPoly_complex k x t)
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : stirlingSecondPolyEval n k (x : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((stirlingSecondPolyEval n k x * t ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) := by
      rw [← ofReal_stirlingSecondPolyEval]
      push_cast
      rfl
    rw [hterm, Complex.reCLM_apply, Complex.ofReal_re]
  · have hlim :
        (Complex.exp (t : ℂ) - 1) ^ k / (k.factorial : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ)) =
          ((((Real.exp t - 1) ^ k / (k.factorial : ℝ) * Real.exp (x * t) : ℝ)) : ℂ) := by
      simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        ← Complex.ofReal_natCast]
    rw [hlim, Complex.reCLM_apply, Complex.ofReal_re]

/-- Convergent real exponential generating series for the Stirling numbers of the second kind (with
the corrected factor `(e^t - 1)^k / k!`) for every `t : ℝ`. -/
theorem hasSum_stirlingSecond_real (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  have h := hasSum_stirlingSecondPoly_real k 0 t
  simpa only [stirlingSecondPolyEval_zero, zero_mul, Real.exp_zero, mul_one] using h

/-- Active-domain witness for `hasSum_bellBasedEuler_real` at `α = 1`, `x = 0`, `y = 1`, and
`t = 1` (`|1| < Real.pi`). -/
theorem hasSum_bellBasedEuler_real_one_witness :
    HasSum (fun n : ℕ ↦ bellBasedEuler (1 : ℝ) n 0 1 / (n.factorial : ℝ))
      (2 / (Real.exp 1 + 1) * Real.exp (Real.exp 1 - 1)) := by
  have ht : |(1 : ℝ)| < Real.pi := by
    rw [abs_one]
    linarith [Real.pi_gt_three]
  simpa only [one_pow, mul_one, zero_mul, one_mul, zero_add, Real.rpow_one] using
    hasSum_bellBasedEuler_real 1 0 1 ht

/-- Explicit rational evaluation of the degree-$1$ Bell-based Euler polynomial of order `1`:
${}_{\mathcal{B}}\mathcal{E}_1^{(1)}(x; y) = x + y - 1 / 2$. -/
theorem bellBasedEuler_rat_one_one (x y : ℚ) :
    bellBasedEuler (1 : ℚ) 1 x y = x + y - 1 / 2 := by
  rw [bellBasedEuler_eq_sum_higherOrderEuler_touchard, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
    one_mul, higherOrderEuler_one, Polynomial.euler_zero, Polynomial.euler_one, map_one,
    map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, ← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one, mul_one]
  ring

/-- Explicit rational evaluation of the degree-$2$ Bell-based Euler number of order `1`:
${}_{\mathcal{B}}\mathcal{E}_2^{(1)}(0; 1) = 1$. -/
theorem bellBasedEuler_rat_one_two_zero_one :
    bellBasedEuler (1 : ℚ) 2 0 1 = 1 := by
  have hb0 : Combinatorics.touchardBellPoly 0 (1 : ℚ) = 1 := by
    rw [← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
      Combinatorics.completeBellPoly_zero]
  have hb1 : Combinatorics.touchardBellPoly 1 (1 : ℚ) = 1 := by
    rw [← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
      Combinatorics.completeBellPoly_one]
  have hb2 : Combinatorics.touchardBellPoly 2 (1 : ℚ) = 2 := by
    rw [← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
      Combinatorics.completeBellPoly_two]
    norm_num
  rw [bellBasedEuler_eq_sum_higherOrderEuler_touchard, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, higherOrderEuler_one, Polynomial.euler_zero, Polynomial.euler_one,
    Polynomial.euler_two, map_one, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 from rfl, hb0, hb1, hb2]
  norm_num

end RealSeries

end Papers.arxiv_2104_09129

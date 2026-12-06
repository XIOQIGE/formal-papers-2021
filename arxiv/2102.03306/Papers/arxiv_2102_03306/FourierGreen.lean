module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Lau Raket, "Differential equations,
   splines and Gaussian processes", arXiv:2102.03306, https://arxiv.org/abs/2102.03306. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03306.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-!
# Finding Green's Functions Using Fourier Series and Linear Subspaces

This module formalizes Section 2.3 (finding Green's functions using Fourier series), Section 2.4
(Fourier bases and linear subspaces), and Exercise 6 of Section 5 from Lars Lau Raket,
*Differential equations, splines and Gaussian processes* (`arXiv:2102.03306`).

## Main declarations

* `Papers.arxiv_2102_03306.laplaceOp_fourierCosBasis`,
  `Papers.arxiv_2102_03306.laplaceOp_fourierSinBasis`: action of $-\partial_t^2$ on the Fourier
  basis functions $\cos(2 i \pi t)$ and $\sin(2 i \pi t)$ (Eq. (11), `1note.tex:288`).
* `Papers.arxiv_2102_03306.fourierCosBasis_mul_self`,
  `Papers.arxiv_2102_03306.fourierSinBasis_mul_self`,
  `Papers.arxiv_2102_03306.fourierCosBasis_mul_add_fourierSinBasis_mul`: product-to-sum
  identities (Eq. (14), `1note.tex:354`; Eq. (17), `1note.tex:406`).
* `Papers.arxiv_2102_03306.integral_fourierCosBasis_zero_mul_self`,
  `Papers.arxiv_2102_03306.integral_fourierCosBasis_mul_self_of_ne_zero`,
  `Papers.arxiv_2102_03306.integral_fourierSinBasis_mul_self_of_ne_zero`,
  `Papers.arxiv_2102_03306.integral_fourierCosBasis_mul_of_ne`,
  `Papers.arxiv_2102_03306.integral_fourierSinBasis_mul_of_ne`,
  `Papers.arxiv_2102_03306.integral_fourierCosBasis_mul_fourierSinBasis`: $L^2([0, 1])$
  orthogonality of the cosine and sine Fourier basis.
* `Papers.arxiv_2102_03306.fourierCoeffA_zero_eq_zero_iff`,
  `Papers.arxiv_2102_03306.integral_quad_mul_laplaceOp`,
  `Papers.arxiv_2102_03306.fourierCoeffA_zero_ibp`,
  `Papers.arxiv_2102_03306.half_fourierCoeffA_zero_ibp`,
  `Papers.arxiv_2102_03306.example2_8_unhalved_ibp_counterexample`: Example 2.8 constant-term
  characterization, integration-by-parts identity, and counterexample to the unhalved display.
* `Papers.arxiv_2102_03306.hasSum_fourierCosBasis_div_four_sq_pi_sq`,
  `Papers.arxiv_2102_03306.tsum_fourierCosBasis_div_four_sq_pi_sq`,
  `Papers.arxiv_2102_03306.cosineGreenSeries_eq_closedForm`,
  `Papers.arxiv_2102_03306.cosineGreenClosedForm_piecewise`,
  `Papers.arxiv_2102_03306.cosineGreenPaperFormula_zero_half_ne`: Example 2.9 evaluation of the
  cosine series (Eq. (15), `1note.tex:364`), closed-form evaluation of `cosineGreenSeries`, and
  counterexample at $(s, t) = (0, 1/2)$ to the literal $\min(s, t)$ formula.
* `Papers.arxiv_2102_03306.fourierSeries_eval_zero_and_one`,
  `Papers.arxiv_2102_03306.fourierSeries_eq_of_dirichlet`,
  `Papers.arxiv_2102_03306.exercise6_fourierSeries_dirichlet_iff`,
  `Papers.arxiv_2102_03306.exercise6_dirichlet_fourierCoeffA_iff`,
  `Papers.arxiv_2102_03306.dirichletFourierGreenSeries_eq_dirichletGreen`: Example 2.10 and
  Exercise 6 Dirichlet Fourier series constraint and explicit summation to $\min(s, t) - s t$
  (Example 2.10, `1note.tex:387-425`).
* `Papers.arxiv_2102_03306.fourierCoeffA_laplaceOp`,
  `Papers.arxiv_2102_03306.fourierCoeffB_laplaceOp`,
  `Papers.arxiv_2102_03306.example2_11_zero_cosine_mode`,
  `Papers.arxiv_2102_03306.example2_11_zero_cosine_mode_of_periodic`: Example 2.11 Laplace
  action on Fourier coefficients and vanishing of zero-coefficient cosine modes.
* `Papers.arxiv_2102_03306.diagCompensatingKernel`,
  `Papers.arxiv_2102_03306.laplaceOp_diagCompensatingKernel`,
  `Papers.arxiv_2102_03306.integral_laplaceOp_diagCompensatingKernel_mul`,
  `Papers.arxiv_2102_03306.integral_paperDiagCompensatingOp_mul`,
  `Papers.arxiv_2102_03306.example2_12_diagonal_counterexample`,
  `Papers.arxiv_2102_03306.example2_12_diagonal_vanishes_at_zero`,
  `Papers.arxiv_2102_03306.rankOneCompensatingKernel`,
  `Papers.arxiv_2102_03306.example2_12_rankOneCompensatingKernel_vanishes`: Example 2.12
  infinite-series diagonal compensating kernel, counterexample at $t = 1/2$, and endpoint/rank-one
  repairs.

## Source correspondence

* `1note.tex`, lines 277–460 and 909 (Eq. (10) `1note.tex:280`, Eq. (11) `1note.tex:288`,
  Eq. (12) `1note.tex:318`, Eq. (13) `1note.tex:328`, Eq. (14) `1note.tex:354`, Eq. (15)
  `1note.tex:364`, Example 2.10 `1note.tex:387`, Eq. (17) `1note.tex:406`).

## Formalization Notes

* In Example 2.8 (`1note.tex:333-336`), the twice-integrated-by-parts display uses the monic
  quadratic polynomial $p(s) = s^2 + c_1 s + c_0$ with $p''(s) = 2$, so the unhalved right-hand
  side equals $a_0 = 2 \int_0^1 f(s)\,\mathrm{d}s$ rather than
  $\frac{1}{2} a_0 = \int_0^1 f(s)\,\mathrm{d}s$ (`example2_8_unhalved_ibp_counterexample`).
* In Example 2.9 (`1note.tex:368-375`), the closed form of $c(s, t)$ prints $s \wedge t =
  \min(s, t)$ in place of $s \vee t = \max(s, t)$ (`cosineGreenPaperFormula_zero_half_ne`).
* In Example 2.12 (`1note.tex:448-456`), the diagonal compensating kernel
  $\mathcal{G}_c(s, t) = \sum_{i \ge 1} \frac{c_i}{2 i^2 \pi^2}\cos(2 i \pi s)\cos(2 i \pi t)$
  satisfies $-\partial_t^2 \mathcal{G}_c(s, t) = \sum_{i \ge 1} 2 c_i \cos(2 i \pi s)\cos(2 i \pi
  t)$ (missing a factor of $2$ on `1note.tex:451`), and integrating against $f(s)$ yields
  $\sum_{i \ge 1} c_i a_i \cos(2 i \pi t)$ rather than $\frac{1}{2}\sum_{i \ge 1} c_i a_i$
  (`1note.tex:455`), which does not vanish identically in $t$ under $\sum_{i \ge 1} c_i a_i = 0$
  (`example2_12_diagonal_counterexample`), though it vanishes at $t \in \{0, 1\}$
  (`example2_12_diagonal_vanishes_at_zero`) and a rank-one kernel $\mathcal{G}_c(s, t) =
  (\sum_{i \ge 1} \frac{c_i}{2 i^2 \pi^2}\cos(2 i \pi s)) g(t)$ vanishes for all $t$
  (`example2_12_rankOneCompensatingKernel_vanishes`).
-/

public section

namespace Papers.arxiv_2102_03306

open MeasureTheory Set Real intervalIntegral

/-! ### 1. Section 2.3: Fourier Basis Action under $-\partial_t^2$ and Orthogonality -/

/-- The cosine Fourier basis function $\cos(2 i \pi t)$ has derivative
$-2 i \pi \sin(2 i \pi t)$ at every $t \in \mathbb{R}$ (`1note.tex:280, 288`). -/
theorem hasDerivAt_fourierCosBasis (i : ℕ) (t : ℝ) :
    HasDerivAt (fourierCosBasis i) (-(2 * (i : ℝ) * Real.pi) * fourierSinBasis i t) t := by
  have hdef : fourierCosBasis i = fun u ↦ Real.cos (2 * (i : ℝ) * Real.pi * u) :=
    funext (fourierCosBasis_def i)
  rw [hdef, fourierSinBasis_apply]
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (i : ℝ) * Real.pi * u) (2 * (i : ℝ) * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * (i : ℝ) * Real.pi)
  exact hlin.cos.congr_deriv (by ring)

/-- The first derivative of $\cos(2 i \pi t)$ is $-2 i \pi \sin(2 i \pi t)$. -/
theorem deriv_fourierCosBasis (i : ℕ) :
    deriv (fourierCosBasis i) = fun t ↦ -(2 * (i : ℝ) * Real.pi) * fourierSinBasis i t :=
  funext (fun t ↦ (hasDerivAt_fourierCosBasis i t).deriv)

/-- The sine Fourier basis function $\sin(2 i \pi t)$ has derivative
$2 i \pi \cos(2 i \pi t)$ at every $t \in \mathbb{R}$ (`1note.tex:280, 288`). -/
theorem hasDerivAt_fourierSinBasis (i : ℕ) (t : ℝ) :
    HasDerivAt (fourierSinBasis i) (2 * (i : ℝ) * Real.pi * fourierCosBasis i t) t := by
  have hdef : fourierSinBasis i = fun u ↦ Real.sin (2 * (i : ℝ) * Real.pi * u) :=
    funext (fourierSinBasis_def i)
  rw [hdef, fourierCosBasis_apply]
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (i : ℝ) * Real.pi * u) (2 * (i : ℝ) * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * (i : ℝ) * Real.pi)
  exact hlin.sin.congr_deriv (by ring)

/-- The first derivative of $\sin(2 i \pi t)$ is $2 i \pi \cos(2 i \pi t)$. -/
theorem deriv_fourierSinBasis (i : ℕ) :
    deriv (fourierSinBasis i) = fun t ↦ 2 * (i : ℝ) * Real.pi * fourierCosBasis i t :=
  funext (fun t ↦ (hasDerivAt_fourierSinBasis i t).deriv)

/-- **Eq. (11)** (`1note.tex:288`): the Laplace operator
$-\partial_t^2$ acts on the $i$-th cosine Fourier basis function by multiplication by
$4 \pi^2 i^2$. -/
theorem laplaceOp_fourierCosBasis (i : ℕ) (t : ℝ) :
    laplaceOp (fourierCosBasis i) t = 4 * Real.pi ^ 2 * (i : ℝ) ^ 2 * fourierCosBasis i t := by
  rw [laplaceOp_apply, deriv_fourierCosBasis,
    ((hasDerivAt_fourierSinBasis i t).const_mul (-(2 * (i : ℝ) * Real.pi))).deriv]
  ring

/-- **Eq. (11)** (`1note.tex:288`): the Laplace operator
$-\partial_t^2$ acts on the $i$-th sine Fourier basis function by multiplication by
$4 \pi^2 i^2$. -/
theorem laplaceOp_fourierSinBasis (i : ℕ) (t : ℝ) :
    laplaceOp (fourierSinBasis i) t = 4 * Real.pi ^ 2 * (i : ℝ) ^ 2 * fourierSinBasis i t := by
  rw [laplaceOp_apply, deriv_fourierSinBasis,
    ((hasDerivAt_fourierCosBasis i t).const_mul (2 * (i : ℝ) * Real.pi)).deriv]
  ring

/-- **Eq. (14)** (`1note.tex:354`): product-to-sum identity for the
cosine Fourier basis functions,
$\cos(2 i \pi s)\cos(2 i \pi t) = \frac{1}{2}(\cos(2 i \pi (s - t)) + \cos(2 i \pi (s + t)))$. -/
theorem fourierCosBasis_mul_self (i : ℕ) (s t : ℝ) :
    fourierCosBasis i s * fourierCosBasis i t =
      (1 / 2 : ℝ) * (fourierCosBasis i (s - t) + fourierCosBasis i (s + t)) := by
  simp only [fourierCosBasis_apply]
  have hsub : 2 * (i : ℝ) * Real.pi * (s - t) =
      2 * (i : ℝ) * Real.pi * s - 2 * (i : ℝ) * Real.pi * t := by ring
  have hadd : 2 * (i : ℝ) * Real.pi * (s + t) =
      2 * (i : ℝ) * Real.pi * s + 2 * (i : ℝ) * Real.pi * t := by ring
  rw [hsub, hadd, Real.cos_sub, Real.cos_add]
  ring

/-- **Eq. (17)** (`1note.tex:406`): product-to-sum identity for the
sine Fourier basis functions,
$\sin(2 i \pi s)\sin(2 i \pi t) = \frac{1}{2}(\cos(2 i \pi (s - t)) - \cos(2 i \pi (s + t)))$. -/
theorem fourierSinBasis_mul_self (i : ℕ) (s t : ℝ) :
    fourierSinBasis i s * fourierSinBasis i t =
      (1 / 2 : ℝ) * (fourierCosBasis i (s - t) - fourierCosBasis i (s + t)) := by
  simp only [fourierSinBasis_apply, fourierCosBasis_apply]
  have hsub : 2 * (i : ℝ) * Real.pi * (s - t) =
      2 * (i : ℝ) * Real.pi * s - 2 * (i : ℝ) * Real.pi * t := by ring
  have hadd : 2 * (i : ℝ) * Real.pi * (s + t) =
      2 * (i : ℝ) * Real.pi * s + 2 * (i : ℝ) * Real.pi * t := by ring
  rw [hsub, hadd, Real.cos_sub, Real.cos_add]
  ring

/-- Cosine difference identity for the Fourier basis:
$\cos(2 i \pi s)\cos(2 i \pi t) + \sin(2 i \pi s)\sin(2 i \pi t) = \cos(2 i \pi (s - t))$
(`1note.tex:413, 474`). -/
theorem fourierCosBasis_mul_add_fourierSinBasis_mul (i : ℕ) (s t : ℝ) :
    fourierCosBasis i s * fourierCosBasis i t + fourierSinBasis i s * fourierSinBasis i t =
      fourierCosBasis i (s - t) := by
  rw [fourierCosBasis_mul_self, fourierSinBasis_mul_self]
  ring

private theorem integral_cos_two_int_pi (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : 2 * (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk)) Real.pi_ne_zero
    let F : ℝ → ℝ := fun t ↦ Real.sin (2 * (k : ℝ) * Real.pi * t) / (2 * (k : ℝ) * Real.pi)
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (2 * (k : ℝ) * Real.pi * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (k : ℝ) * Real.pi * u)
          (2 * (k : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (k : ℝ) * Real.pi)
      exact (hlin.sin.div_const (2 * (k : ℝ) * Real.pi)).congr_deriv (mul_div_cancel_right₀ _ hc)
    have hint : IntervalIntegrable
        (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [integral_eq_sub_of_hasDerivAt hF hint]
    have h1 : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
      have heq : 2 * (k : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [heq]
      exact Real.sin_int_mul_pi (2 * k)
    dsimp [F]
    rw [mul_one, mul_zero, h1, Real.sin_zero, zero_div, sub_self]

private theorem integral_sin_two_int_pi (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Real.sin (2 * (k : ℝ) * Real.pi * t)) = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hc : 2 * (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk)) Real.pi_ne_zero
    let F : ℝ → ℝ := fun t ↦ -Real.cos (2 * (k : ℝ) * Real.pi * t) / (2 * (k : ℝ) * Real.pi)
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.sin (2 * (k : ℝ) * Real.pi * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (k : ℝ) * Real.pi * u)
          (2 * (k : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (k : ℝ) * Real.pi)
      refine (hlin.cos.neg.div_const (2 * (k : ℝ) * Real.pi)).congr_deriv ?_
      have hmul : -(-Real.sin (2 * (k : ℝ) * Real.pi * t) * (2 * (k : ℝ) * Real.pi)) =
          Real.sin (2 * (k : ℝ) * Real.pi * t) * (2 * (k : ℝ) * Real.pi) := by ring
      rw [hmul]
      exact mul_div_cancel_right₀ _ hc
    have hint : IntervalIntegrable
        (fun t ↦ Real.sin (2 * (k : ℝ) * Real.pi * t)) volume 0 1 :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [integral_eq_sub_of_hasDerivAt hF hint]
    have h1 : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
      have heq : 2 * (k : ℝ) * Real.pi = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [heq, Real.cos_add_int_mul_two_pi 0 k, Real.cos_zero]
    dsimp [F]
    rw [mul_one, mul_zero, h1, Real.cos_zero, sub_self]

/-- $L^2([0, 1])$ norm of the zeroth cosine Fourier basis function:
$\int_0^1 \cos(0)^2\,\mathrm{d}t = 1$ (`1note.tex:293`). -/
theorem integral_fourierCosBasis_zero_mul_self :
    (∫ t in (0 : ℝ)..1, fourierCosBasis 0 t * fourierCosBasis 0 t) = 1 := by
  simp

/-- $L^2([0, 1])$ squared norm of the $i$-th cosine Fourier basis function for $i \neq 0$:
$\int_0^1 \cos(2 i \pi t)^2\,\mathrm{d}t = 1/2$ (`1note.tex:294`). -/
theorem integral_fourierCosBasis_mul_self_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    (∫ t in (0 : ℝ)..1, fourierCosBasis i t * fourierCosBasis i t) = 1 / 2 := by
  let k : ℤ := (2 * i : ℕ)
  have hfun : (fun t ↦ fourierCosBasis i t * fourierCosBasis i t) =
      fun t ↦ (1 / 2 : ℝ) *
        (Real.cos (2 * ((0 : ℤ) : ℝ) * Real.pi * t) +
          Real.cos (2 * (k : ℝ) * Real.pi * t)) := by
    ext t
    rw [fourierCosBasis_mul_self]
    simp only [fourierCosBasis_apply, sub_self, k]
    congr 2 <;> · push_cast; ring_nf
  have hint1 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * ((0 : ℤ) : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hk : k ≠ 0 := by omega
  rw [hfun, intervalIntegral.integral_const_mul, integral_add hint1 hint2,
    integral_cos_two_int_pi 0, integral_cos_two_int_pi k]
  simp [hk]

/-- $L^2([0, 1])$ squared norm of the $i$-th sine Fourier basis function for $i \neq 0$:
$\int_0^1 \sin(2 i \pi t)^2\,\mathrm{d}t = 1/2$ (`1note.tex:300`). -/
theorem integral_fourierSinBasis_mul_self_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    (∫ t in (0 : ℝ)..1, fourierSinBasis i t * fourierSinBasis i t) = 1 / 2 := by
  let k : ℤ := (2 * i : ℕ)
  have hfun : (fun t ↦ fourierSinBasis i t * fourierSinBasis i t) =
      fun t ↦ (1 / 2 : ℝ) *
        (Real.cos (2 * ((0 : ℤ) : ℝ) * Real.pi * t) -
          Real.cos (2 * (k : ℝ) * Real.pi * t)) := by
    ext t
    rw [fourierSinBasis_mul_self]
    simp only [fourierCosBasis_apply, sub_self, k]
    congr 2 <;> · push_cast; ring_nf
  have hint1 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * ((0 : ℤ) : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hk : k ≠ 0 := by omega
  rw [hfun, intervalIntegral.integral_const_mul, integral_sub hint1 hint2,
    integral_cos_two_int_pi 0, integral_cos_two_int_pi k]
  simp [hk]

/-- $L^2([0, 1])$ orthogonality of distinct cosine Fourier basis functions ($i \neq j$):
$\int_0^1 \cos(2 i \pi t)\cos(2 j \pi t)\,\mathrm{d}t = 0$ (`1note.tex:295`). -/
theorem integral_fourierCosBasis_mul_of_ne {i j : ℕ} (hij : i ≠ j) :
    (∫ t in (0 : ℝ)..1, fourierCosBasis i t * fourierCosBasis j t) = 0 := by
  let k₁ : ℤ := (i : ℤ) - (j : ℤ)
  let k₂ : ℤ := (i : ℤ) + (j : ℤ)
  have hfun : (fun t ↦ fourierCosBasis i t * fourierCosBasis j t) =
      fun t ↦ (1 / 2 : ℝ) *
        (Real.cos (2 * (k₁ : ℝ) * Real.pi * t) + Real.cos (2 * (k₂ : ℝ) * Real.pi * t)) := by
    ext t
    simp only [fourierCosBasis_apply, k₁, k₂]
    have hsub : 2 * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * t =
        2 * (i : ℝ) * Real.pi * t - 2 * (j : ℝ) * Real.pi * t := by push_cast; ring
    have hadd : 2 * (((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi * t =
        2 * (i : ℝ) * Real.pi * t + 2 * (j : ℝ) * Real.pi * t := by push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ Real.cos (2 * (k₁ : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ Real.cos (2 * (k₂ : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hne1 : k₁ ≠ 0 := by omega
  have hne2 : k₂ ≠ 0 := by omega
  rw [hfun, intervalIntegral.integral_const_mul, integral_add hint1 hint2,
    integral_cos_two_int_pi k₁, integral_cos_two_int_pi k₂]
  simp [hne1, hne2]

/-- $L^2([0, 1])$ orthogonality of distinct sine Fourier basis functions ($i \neq j$):
$\int_0^1 \sin(2 i \pi t)\sin(2 j \pi t)\,\mathrm{d}t = 0$ (`1note.tex:301`). -/
theorem integral_fourierSinBasis_mul_of_ne {i j : ℕ} (hij : i ≠ j) :
    (∫ t in (0 : ℝ)..1, fourierSinBasis i t * fourierSinBasis j t) = 0 := by
  let k₁ : ℤ := (i : ℤ) - (j : ℤ)
  let k₂ : ℤ := (i : ℤ) + (j : ℤ)
  have hfun : (fun t ↦ fourierSinBasis i t * fourierSinBasis j t) =
      fun t ↦ (1 / 2 : ℝ) *
        (Real.cos (2 * (k₁ : ℝ) * Real.pi * t) - Real.cos (2 * (k₂ : ℝ) * Real.pi * t)) := by
    ext t
    simp only [fourierSinBasis_apply, k₁, k₂]
    have hsub : 2 * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * t =
        2 * (i : ℝ) * Real.pi * t - 2 * (j : ℝ) * Real.pi * t := by push_cast; ring
    have hadd : 2 * (((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi * t =
        2 * (i : ℝ) * Real.pi * t + 2 * (j : ℝ) * Real.pi * t := by push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ Real.cos (2 * (k₁ : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ Real.cos (2 * (k₂ : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hne1 : k₁ ≠ 0 := by omega
  have hne2 : k₂ ≠ 0 := by omega
  rw [hfun, intervalIntegral.integral_const_mul, integral_sub hint1 hint2,
    integral_cos_two_int_pi k₁, integral_cos_two_int_pi k₂]
  simp [hne1, hne2]

/-- $L^2([0, 1])$ orthogonality between any cosine and any sine Fourier basis function:
$\int_0^1 \cos(2 i \pi t)\sin(2 j \pi t)\,\mathrm{d}t = 0$ (`1note.tex:304`). -/
theorem integral_fourierCosBasis_mul_fourierSinBasis (i j : ℕ) :
    (∫ t in (0 : ℝ)..1, fourierCosBasis i t * fourierSinBasis j t) = 0 := by
  let k₁ : ℤ := (j : ℤ) + (i : ℤ)
  let k₂ : ℤ := (j : ℤ) - (i : ℤ)
  have hfun : (fun t ↦ fourierCosBasis i t * fourierSinBasis j t) =
      fun t ↦ (1 / 2 : ℝ) *
        (Real.sin (2 * (k₁ : ℝ) * Real.pi * t) + Real.sin (2 * (k₂ : ℝ) * Real.pi * t)) := by
    ext t
    simp only [fourierCosBasis_apply, fourierSinBasis_apply, k₁, k₂]
    have hadd : 2 * (((j : ℤ) + (i : ℤ) : ℤ) : ℝ) * Real.pi * t =
        2 * (j : ℝ) * Real.pi * t + 2 * (i : ℝ) * Real.pi * t := by push_cast; ring
    have hsub : 2 * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) * Real.pi * t =
        2 * (j : ℝ) * Real.pi * t - 2 * (i : ℝ) * Real.pi * t := by push_cast; ring
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ Real.sin (2 * (k₁ : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ Real.sin (2 * (k₂ : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_const_mul, integral_add hint1 hint2,
    integral_sin_two_int_pi k₁, integral_sin_two_int_pi k₂]
  ring

/-- Solving the projected Poisson equation
$4 \pi^2 a_j j^2 \int_0^1 \cos(2 j \pi t)^2\,\mathrm{d}t =
\int_0^1 \cos(2 j \pi t) h(t)\,\mathrm{d}t$ for $j \neq 0$ yields
$a_j = \int_0^1 \frac{1}{2 j^2 \pi^2}\cos(2 j \pi t) h(t)\,\mathrm{d}t$ (`1note.tex:310-314`). -/
theorem fourier_poisson_coeff_cos {j : ℕ} (hj : j ≠ 0) (a_j : ℝ) (h : ℝ → ℝ)
    (heq : 4 * Real.pi ^ 2 * a_j * (j : ℝ) ^ 2 *
      (∫ t in (0 : ℝ)..1, fourierCosBasis j t ^ 2) =
        ∫ t in (0 : ℝ)..1, fourierCosBasis j t * h t) :
    a_j = ∫ t in (0 : ℝ)..1,
      (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis j t * h t := by
  have hsq : (∫ t in (0 : ℝ)..1, fourierCosBasis j t ^ 2) = 1 / 2 := by
    simpa only [sq] using integral_fourierCosBasis_mul_self_of_ne_zero hj
  rw [hsq] at heq
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : (fun t ↦ (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis j t * h t) =
      fun t ↦ (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) * (fourierCosBasis j t * h t) :=
    funext fun _ ↦ by ring
  rw [hmul, intervalIntegral.integral_const_mul, ← heq]
  field_simp
  ring

/-- Solving the projected Poisson equation
$4 \pi^2 b_j j^2 \int_0^1 \sin(2 j \pi t)^2\,\mathrm{d}t =
\int_0^1 \sin(2 j \pi t) h(t)\,\mathrm{d}t$ for $j \neq 0$ yields
$b_j = \int_0^1 \frac{1}{2 j^2 \pi^2}\sin(2 j \pi t) h(t)\,\mathrm{d}t$ (`1note.tex:310-315`). -/
theorem fourier_poisson_coeff_sin {j : ℕ} (hj : j ≠ 0) (b_j : ℝ) (h : ℝ → ℝ)
    (heq : 4 * Real.pi ^ 2 * b_j * (j : ℝ) ^ 2 *
      (∫ t in (0 : ℝ)..1, fourierSinBasis j t ^ 2) =
        ∫ t in (0 : ℝ)..1, fourierSinBasis j t * h t) :
    b_j = ∫ t in (0 : ℝ)..1,
      (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) * fourierSinBasis j t * h t := by
  have hsq : (∫ t in (0 : ℝ)..1, fourierSinBasis j t ^ 2) = 1 / 2 := by
    simpa only [sq] using integral_fourierSinBasis_mul_self_of_ne_zero hj
  rw [hsq] at heq
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : (fun t ↦ (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) * fourierSinBasis j t * h t) =
      fun t ↦ (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) * (fourierSinBasis j t * h t) :=
    funext fun _ ↦ by ring
  rw [hmul, intervalIntegral.integral_const_mul, ← heq]
  field_simp
  ring

/-! ### 2. Example 2.8: Constant Fourier Coefficient and Integration by Parts -/

/-- The zeroth cosine Fourier coefficient is $a_0 = 2 \int_0^1 f(t)\,\mathrm{d}t$
(`1note.tex:284, 333`). -/
theorem fourierCoeffA_zero (f : ℝ → ℝ) :
    fourierCoeffA f 0 = 2 * ∫ t in (0 : ℝ)..1, f t := by
  simp [fourierCoeffA_apply]

/-- **Example 2.8** (`1note.tex:322-325`): the zeroth cosine Fourier coefficient $a_0$ vanishes if
and only if $\int_0^1 f(t)\,\mathrm{d}t = 0$. -/
theorem fourierCoeffA_zero_eq_zero_iff (f : ℝ → ℝ) :
    fourierCoeffA f 0 = 0 ↔ HasZeroIntegralOnUnit f := by
  rw [fourierCoeffA_zero, hasZeroIntegralOnUnit_iff, mul_eq_zero]
  simp

/-- General twice-integrated-by-parts identity for any quadratic polynomial
$a_2 t^2 + a_1 t + a_0$ against $-\partial_t^2 f(t)$ on $[u, v]$ (`1note.tex:333-336, 520-555`). -/
theorem integral_quad_mul_laplaceOp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (a₂ a₁ a₀ u v : ℝ) :
    (∫ t in u..v, (a₂ * t ^ 2 + a₁ * t + a₀) * laplaceOp f t) =
      ((2 * a₂ * v + a₁) * f v - (a₂ * v ^ 2 + a₁ * v + a₀) * deriv f v -
        ((2 * a₂ * u + a₁) * f u - (a₂ * u ^ 2 + a₁ * u + a₀) * deriv f u)) -
        2 * a₂ * ∫ t in u..v, f t := by
  have hdiff_f : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf).1
  have hcont_f : Continuous f := hf.continuous
  have hdiff_df : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hcont_ddf : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv_one
  let F : ℝ → ℝ := fun t ↦ (2 * a₂ * t + a₁) * f t - (a₂ * t ^ 2 + a₁ * t + a₀) * deriv f t
  have hF : ∀ t ∈ uIcc u v,
      HasDerivAt F (2 * a₂ * f t + (a₂ * t ^ 2 + a₁ * t + a₀) * laplaceOp f t) t := by
    intro t _
    have hlin : HasDerivAt (fun x ↦ 2 * a₂ * x + a₁) (2 * a₂) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * a₂)).add_const a₁
    have hquad : HasDerivAt (fun x ↦ a₂ * x ^ 2 + a₁ * x + a₀) (2 * a₂ * t + a₁) t := by
      have hp2 : HasDerivAt (fun x : ℝ ↦ a₂ * x ^ 2) (a₂ * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul a₂)
      have hp1 : HasDerivAt (fun x : ℝ ↦ a₁ * x) a₁ t := by
        simpa using (hasDerivAt_id t).const_mul a₁
      exact ((hp2.add hp1).add_const a₀).congr_deriv (by ring)
    refine ((hlin.mul (hdiff_f t).hasDerivAt).sub (hquad.mul (hdiff_df t).hasDerivAt)).congr_deriv
      ?_
    rw [laplaceOp_apply]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ 2 * a₂ * f t) volume u v :=
    (continuous_const.mul hcont_f).intervalIntegrable u v
  have hint2 : IntervalIntegrable
      (fun t ↦ (a₂ * t ^ 2 + a₁ * t + a₀) * laplaceOp f t) volume u v := by
    have hcont : Continuous (fun t ↦ (a₂ * t ^ 2 + a₁ * t + a₀) * laplaceOp f t) := by
      rw [laplaceOp_def]
      exact (((continuous_const.mul (continuous_pow 2)).add
        (continuous_const.mul continuous_id)).add continuous_const).mul hcont_ddf.neg
    exact hcont.intervalIntegrable u v
  have hsum := integral_eq_sub_of_hasDerivAt hF (hint1.add hint2)
  rw [integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hsum
  dsimp [F] at hsum
  linarith

/-- **Example 2.8** (`1note.tex:333-336`): twice-integrated-by-parts identity for the constant
Fourier coefficient $a_0 = 2 \int_0^1 f(s)\,\mathrm{d}s$ against any monic quadratic polynomial
$s^2 + c_1 s + c_0$. -/
theorem fourierCoeffA_zero_ibp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c₁ c₀ : ℝ) :
    fourierCoeffA f 0 =
      f 1 * (2 + c₁) - f 0 * c₁ - deriv f 1 * (1 + c₁ + c₀) + deriv f 0 * c₀ -
        ∫ s in (0 : ℝ)..1, (s ^ 2 + c₁ * s + c₀) * laplaceOp f s := by
  have hq := integral_quad_mul_laplaceOp hf 1 c₁ c₀ 0 1
  have hcongr : (∫ s in (0 : ℝ)..1, (1 * s ^ 2 + c₁ * s + c₀) * laplaceOp f s) =
      ∫ s in (0 : ℝ)..1, (s ^ 2 + c₁ * s + c₀) * laplaceOp f s :=
    integral_congr fun _ _ ↦ by ring
  rw [hcongr] at hq
  rw [fourierCoeffA_zero]
  linarith

/-- **Example 2.8** (`1note.tex:333-336`): halved form of the integration-by-parts identity for
$\frac{1}{2} a_0 = \int_0^1 f(s)\,\mathrm{d}s$. -/
theorem half_fourierCoeffA_zero_ibp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c₁ c₀ : ℝ) :
    (1 / 2 : ℝ) * fourierCoeffA f 0 =
      (1 / 2 : ℝ) *
        (f 1 * (2 + c₁) - f 0 * c₁ - deriv f 1 * (1 + c₁ + c₀) + deriv f 0 * c₀ -
          ∫ s in (0 : ℝ)..1, (s ^ 2 + c₁ * s + c₀) * laplaceOp f s) := by
  rw [fourierCoeffA_zero_ibp hf c₁ c₀]

/-- Explicit counterexample to the unhalved display on `1note.tex:333-336`: for the constant
function $f(s) = 1$ and $c_1 = c_0 = 0$, $\int_0^1 f(s)\,\mathrm{d}s = 1$, whereas the unhalved
right-hand side equals $2 \neq 1$. -/
theorem example2_8_unhalved_ibp_counterexample :
    let f : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let c₁ : ℝ := 0
    let c₀ : ℝ := 0
    ContDiff ℝ 2 f ∧
      (∫ s in (0 : ℝ)..1, f s) = 1 ∧
      f 1 * (2 + c₁) - f 0 * c₁ - deriv f 1 * (1 + c₁ + c₀) + deriv f 0 * c₀ -
        (∫ s in (0 : ℝ)..1, (s ^ 2 + c₁ * s + c₀) * laplaceOp f s) = 2 ∧
      (∫ s in (0 : ℝ)..1, f s) ≠
        f 1 * (2 + c₁) - f 0 * c₁ - deriv f 1 * (1 + c₁ + c₀) + deriv f 0 * c₀ -
          (∫ s in (0 : ℝ)..1, (s ^ 2 + c₁ * s + c₀) * laplaceOp f s) := by
  dsimp
  refine ⟨contDiff_const, by simp, ?_, ?_⟩
  · simp [laplaceOp_apply]
  · simp [laplaceOp_apply]

/-! ### 3. Example 2.9: Evaluation of the Cosine Series (`1note.tex:347-380`) -/

/-- **Example 2.9, Eq. (15)** (`1note.tex:364`): for all $s \in [0, 1]$,
the Fourier cosine series $\sum_{i=1}^\infty \frac{1}{4 i^2 \pi^2}\cos(2 i \pi s)$ converges to
$\frac{1}{4}(s(s - 1) + 1/6)$. -/
theorem hasSum_fourierCosBasis_div_four_sq_pi_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun i : ℕ ↦ (1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s)
      ((1 / 4 : ℝ) * (s * (s - 1) + 1 / 6)) := by
  have hzeta := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hs
  have hbern :
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval s =
        s ^ 2 - s + 6⁻¹ := by
    simpa [bernoulliFun] using bernoulliFun_two s
  rw [hbern] at hzeta
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h0 : HasSum (fun i : ℕ ↦ (1 / (4 * (i : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis i s)
      ((1 / 4 : ℝ) * (s * (s - 1) + 1 / 6)) := by
    convert hzeta.mul_left (1 / (4 * Real.pi ^ 2)) using 1
    · ext i
      rw [fourierCosBasis_apply]
      have harg : 2 * (i : ℝ) * Real.pi * s = 2 * Real.pi * (i : ℝ) * s := by ring
      rw [harg]
      ring
    · simp only [Nat.reduceMul, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]
      field_simp
  exact (hasSum_nat_add_iff
    (f := fun i : ℕ ↦ (1 / (4 * (i : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis i s) 1).mpr
    (by simpa using h0)

/-- Summability of the cosine series $\sum_{i=1}^\infty \frac{1}{4 i^2 \pi^2}\cos(2 i \pi s)$ for
$s \in [0, 1]$. -/
theorem summable_fourierCosBasis_div_four_sq_pi_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Summable
      (fun i : ℕ ↦ (1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s) :=
  (hasSum_fourierCosBasis_div_four_sq_pi_sq hs).summable

/-- **Example 2.9, Eq. (15)** (`1note.tex:364`): `tsum` form of the
Fourier cosine series identity $\sum_{i=1}^\infty \frac{1}{4 i^2 \pi^2}\cos(2 i \pi s) =
\frac{1}{4}(s(s - 1) + 1/6)$ for $s \in [0, 1]$. -/
theorem tsum_fourierCosBasis_div_four_sq_pi_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∑' i : ℕ, (1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s) =
      (1 / 4 : ℝ) * (s * (s - 1) + 1 / 6) :=
  (hasSum_fourierCosBasis_div_four_sq_pi_sq hs).tsum_eq

/-- Doubled `tsum` form $\sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2}\cos(2 i \pi s) =
\frac{1}{2}(s(s - 1) + 1/6)$ for $s \in [0, 1]$ (`1note.tex:416-418, 475-479`). -/
theorem tsum_fourierCosBasis_div_two_sq_pi_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∑' i : ℕ, (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s) =
      (1 / 2 : ℝ) * (s * (s - 1) + 1 / 6) := by
  have h := (hasSum_fourierCosBasis_div_four_sq_pi_sq hs).mul_left 2
  have heq :
      (fun i : ℕ ↦
        2 * ((1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s)) =
      fun i : ℕ ↦
        (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s :=
    funext fun _ ↦ by ring
  rw [heq] at h
  rw [h.tsum_eq]
  ring

/-- For $s, t \in [0, 1]$, the absolute difference $|s - t|$ lies in $[0, 1]$ (`1note.tex:360`). -/
theorem abs_sub_mem_Icc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |s - t| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg (s - t), abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩⟩

/-- Evenness reduction for the cosine Fourier basis:
$\cos(2 i \pi (s - t)) = \cos(2 i \pi |s - t|)$ (`1note.tex:360`). -/
theorem fourierCosBasis_sub_eq_abs (i : ℕ) (s t : ℝ) :
    fourierCosBasis i (s - t) = fourierCosBasis i |s - t| := by
  simp only [fourierCosBasis_apply]
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), ← Real.cos_neg]
    congr 1
    ring

/-- For $s, t \in [0, 1]$, the period-reduced sum $s + t - \mathbf{1}_{[1, 2]}(s + t)$ lies in
$[0, 1]$ (`1note.tex:360`). -/
theorem add_sub_indicator_mem_Icc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    s + t - (if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
  split_ifs with h
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hlt : s + t < 1 := by
      by_contra hge
      exact h ⟨not_lt.mp hge, by linarith [hs.2, ht.2]⟩
    exact ⟨by linarith [hs.1, ht.1], by linarith⟩

/-- $1$-periodicity reduction for the cosine Fourier basis:
$\cos(2 i \pi (s + t)) = \cos(2 i \pi (s + t - \mathbf{1}_{[1, 2]}(s + t)))$ (`1note.tex:360`). -/
theorem fourierCosBasis_add_eq_sub_indicator (i : ℕ) (s t : ℝ) :
    fourierCosBasis i (s + t) =
      fourierCosBasis i (s + t - if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) := by
  split_ifs with h
  · simp only [fourierCosBasis_apply]
    have heq : 2 * (i : ℝ) * Real.pi * (s + t - 1) =
        2 * (i : ℝ) * Real.pi * (s + t) + ((-i : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  · simp

/-- **Example 2.9** (`1note.tex:350-369`): for all $s, t \in [0, 1]$, the cosine series
$c(s, t) = \sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2}\cos(2 i \pi s)\cos(2 i \pi t)$ evaluates to
`cosineGreenClosedForm s t`
$= \frac{1}{12} + \frac{1}{2}(s^2 + t^2 - \max(s, t)) - \frac{1}{2}\mathbf{1}_{[1, 2]}(s + t)
(s + t - 1)$. -/
theorem cosineGreenSeries_eq_closedForm {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cosineGreenSeries s t = cosineGreenClosedForm s t := by
  have h1 := hasSum_fourierCosBasis_div_four_sq_pi_sq (abs_sub_mem_Icc hs ht)
  have h2 := hasSum_fourierCosBasis_div_four_sq_pi_sq (add_sub_indicator_mem_Icc hs ht)
  have hsum := h1.add h2
  have hterm :
      (fun i : ℕ ↦ (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t)) =
      fun i : ℕ ↦
        (1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) |s - t| +
          (1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
            fourierCosBasis (i + 1) (s + t - if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) := by
    ext i
    rw [fourierCosBasis_mul_self, fourierCosBasis_sub_eq_abs,
      fourierCosBasis_add_eq_sub_indicator]
    ring
  rw [cosineGreenSeries_def, hterm, hsum.tsum_eq, cosineGreenClosedForm_def]
  have habs_sq : |s - t| * |s - t| = (s - t) ^ 2 := by rw [← sq, sq_abs]
  have habs_max : |s - t| = 2 * max s t - s - t := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), max_eq_right hst]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), max_eq_left hts]; ring
  split_ifs <;> linarith [habs_sq, habs_max]

/-- **Example 2.9** (`1note.tex:372-375`): two-branch piecewise representation of
`cosineGreenClosedForm s t` on $[0, 1]^2$ depending on whether $s \le 1 - t$ or $1 - t < s$. -/
theorem cosineGreenClosedForm_piecewise {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cosineGreenClosedForm s t =
      if s ≤ 1 - t then
        1 / 12 + (1 / 2 : ℝ) * (s ^ 2 + t ^ 2 - max s t)
      else
        1 / 12 + (1 / 2 : ℝ) * (s * (s - 1) + t * (t - 1) + 1 - max s t) := by
  rw [cosineGreenClosedForm_def]
  split_ifs with h1 h2
  · have heq : s + t = 1 := by linarith [h1.1, h2]
    linarith
  · ring
  · ring
  · exfalso
    exact h1 ⟨by linarith, by linarith [hs.2, ht.2]⟩

/-- Concrete evaluation of `cosineGreenSeries` at $(s, t) = (0, 1/2)$:
$c(0, 1/2) = -1/24$ (`1note.tex:350, 368`). -/
theorem cosineGreenSeries_zero_half :
    cosineGreenSeries 0 (1 / 2) = -1 / 24 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cosineGreenSeries_eq_closedForm h0 hhalf, cosineGreenClosedForm_def]
  norm_num

/-- Concrete counterexample to the literal $\min(s, t)$ formula `cosineGreenPaperFormula` printed in
`1note.tex:368`: at $(s, t) = (0, 1/2)$, the literal formula evaluates to $5/24 \neq -1/24 =
c(0, 1/2)$. -/
theorem cosineGreenPaperFormula_zero_half_ne :
    cosineGreenPaperFormula 0 (1 / 2) = 5 / 24 ∧
      cosineGreenPaperFormula 0 (1 / 2) ≠ cosineGreenSeries 0 (1 / 2) := by
  rw [cosineGreenSeries_zero_half, cosineGreenPaperFormula_def]
  norm_num

/-! ### 4. Section 2.4: Examples 2.10–2.12 and Exercise 6 -/

private theorem fourierCosBasis_eval_zero (i : ℕ) : fourierCosBasis i 0 = 1 := by
  simp [fourierCosBasis_apply]

private theorem fourierSinBasis_eval_zero (i : ℕ) : fourierSinBasis i 0 = 0 := by
  simp [fourierSinBasis_apply]

private theorem fourierCosBasis_eval_one (i : ℕ) : fourierCosBasis i 1 = 1 := by
  rw [fourierCosBasis_apply]
  have heq : 2 * (i : ℝ) * Real.pi * 1 = 0 + ((i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [heq, Real.cos_add_int_mul_two_pi 0 (i : ℤ), Real.cos_zero]

private theorem fourierSinBasis_eval_one (i : ℕ) : fourierSinBasis i 1 = 0 := by
  rw [fourierSinBasis_apply]
  have heq : 2 * (i : ℝ) * Real.pi * 1 = ((2 * i : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [heq]
  exact Real.sin_nat_mul_pi (2 * i)

/-- **Example 2.10, Eq. (10), & Exercise 6** (`1note.tex:280, 390-395, 909`): for any
Fourier series $s_f(t) = \frac{1}{2} a_0 + \sum_{i=1}^\infty a_i \cos(2 i \pi t) +
\sum_{i=1}^\infty b_i \sin(2 i \pi t)$ with summable cosine coefficients $(a_{i+1})_{i \ge 0}$,
the endpoint values at $t = 0$ and $t = 1$ both equal $\frac{1}{2} a_0 + \sum_{i=1}^\infty a_i$. -/
theorem fourierSeries_eval_zero_and_one {a : ℕ → ℝ} (b : ℕ → ℝ)
    (ha : Summable (fun i : ℕ ↦ a (i + 1))) :
    let sf : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * a 0 + (∑' i : ℕ, a (i + 1) * fourierCosBasis (i + 1) t) +
        (∑' i : ℕ, b (i + 1) * fourierSinBasis (i + 1) t)
    sf 0 = (1 / 2 : ℝ) * a 0 + (∑' i : ℕ, a (i + 1)) ∧
      sf 1 = (1 / 2 : ℝ) * a 0 + (∑' i : ℕ, a (i + 1)) := by
  have h0 : HasSum (fun i : ℕ ↦ a (i + 1) * fourierCosBasis (i + 1) 0) (∑' i : ℕ, a (i + 1)) := by
    simp_rw [fourierCosBasis_eval_zero, mul_one]
    exact ha.hasSum
  have h1 : HasSum (fun i : ℕ ↦ a (i + 1) * fourierCosBasis (i + 1) 1) (∑' i : ℕ, a (i + 1)) := by
    simp_rw [fourierCosBasis_eval_one, mul_one]
    exact ha.hasSum
  dsimp
  simp_rw [h0.tsum_eq, h1.tsum_eq, fourierSinBasis_eval_zero, fourierSinBasis_eval_one, mul_zero,
    tsum_zero, add_zero]
  exact ⟨trivial, trivial⟩

/-- **Example 2.10, Eq. (10), & Exercise 6** (`1note.tex:280, 390-399, 909`): if a
Fourier series $s_f(t) = \frac{1}{2} a_0 + \sum_{i=1}^\infty a_i \cos(2 i \pi t) +
\sum_{i=1}^\infty b_i \sin(2 i \pi t)$ with summable $(a_{i+1})_{i \ge 0}$ satisfies homogeneous
Dirichlet boundary conditions $\frac{1}{2} a_0 + \sum_{i=1}^\infty a_i = 0$, then
$s_f(t) = \sum_{i=1}^\infty a_i (\cos(2 i \pi t) - 1) + \sum_{i=1}^\infty b_i \sin(2 i \pi t)$. -/
theorem fourierSeries_eq_of_dirichlet {a : ℕ → ℝ} (b : ℕ → ℝ)
    (ha : Summable (fun i : ℕ ↦ a (i + 1)))
    (hbc : (1 / 2 : ℝ) * a 0 + (∑' i : ℕ, a (i + 1)) = 0) (t : ℝ) :
    (1 / 2 : ℝ) * a 0 + (∑' i : ℕ, a (i + 1) * fourierCosBasis (i + 1) t) +
        (∑' i : ℕ, b (i + 1) * fourierSinBasis (i + 1) t) =
      (∑' i : ℕ, a (i + 1) * (fourierCosBasis (i + 1) t - 1)) +
        (∑' i : ℕ, b (i + 1) * fourierSinBasis (i + 1) t) := by
  have hcos_summable : Summable (fun i : ℕ ↦ a (i + 1) * fourierCosBasis (i + 1) t) := by
    refine Summable.of_norm_bounded (g := fun i ↦ |a (i + 1)|) ha.abs fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, fourierCosBasis_apply]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsub : (fun i : ℕ ↦ a (i + 1) * (fourierCosBasis (i + 1) t - 1)) =
      fun i : ℕ ↦ a (i + 1) * fourierCosBasis (i + 1) t - a (i + 1) := funext fun _ ↦ by ring
  rw [hsub, hcos_summable.tsum_sub ha]
  linarith

/-- **Exercise 6** (`1note.tex:390-395, 909`): a Fourier series
$s_f(t) = \frac{1}{2} a_0 + \sum_{i=1}^\infty a_i \cos(2 i \pi t) +
\sum_{i=1}^\infty b_i \sin(2 i \pi t)$ with summable $(a_{i+1})_{i \ge 0}$ satisfies homogeneous
Dirichlet boundary conditions $s_f(0) = s_f(1) = 0$ if and only if
$\frac{1}{2} a_0 + \sum_{i=1}^\infty a_i = 0$. -/
theorem exercise6_fourierSeries_dirichlet_iff {a : ℕ → ℝ} (b : ℕ → ℝ)
    (ha : Summable (fun i : ℕ ↦ a (i + 1))) :
    let sf : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * a 0 + (∑' i : ℕ, a (i + 1) * fourierCosBasis (i + 1) t) +
        (∑' i : ℕ, b (i + 1) * fourierSinBasis (i + 1) t)
    SatisfiesHomogeneousDirichlet sf ↔ (1 / 2 : ℝ) * a 0 + (∑' i : ℕ, a (i + 1)) = 0 := by
  have heval := fourierSeries_eval_zero_and_one b ha
  dsimp only at heval ⊢
  rw [satisfiesHomogeneousDirichlet_iff, heval.1, heval.2, and_self]

/-- **Exercise 6** (`1note.tex:390-395, 909`): for any function $f : \mathbb{R} \to \mathbb{R}$
whose Fourier series with coefficients `fourierCoeffA f` and `fourierCoeffB f` agrees with $f$ at
$0$ and $1$ and has summable positive cosine coefficients, $f$ satisfies homogeneous Dirichlet
boundary conditions if and only if $\frac{1}{2} a_0(f) + \sum_{i=1}^\infty a_i(f) = 0$. -/
theorem exercise6_dirichlet_fourierCoeffA_iff {f : ℝ → ℝ}
    (ha : Summable (fun i : ℕ ↦ fourierCoeffA f (i + 1)))
    (hf0 : f 0 = (1 / 2 : ℝ) * fourierCoeffA f 0 +
      (∑' i : ℕ, fourierCoeffA f (i + 1) * fourierCosBasis (i + 1) 0) +
      (∑' i : ℕ, fourierCoeffB f (i + 1) * fourierSinBasis (i + 1) 0))
    (hf1 : f 1 = (1 / 2 : ℝ) * fourierCoeffA f 0 +
      (∑' i : ℕ, fourierCoeffA f (i + 1) * fourierCosBasis (i + 1) 1) +
      (∑' i : ℕ, fourierCoeffB f (i + 1) * fourierSinBasis (i + 1) 1)) :
    SatisfiesHomogeneousDirichlet f ↔
      (1 / 2 : ℝ) * fourierCoeffA f 0 + (∑' i : ℕ, fourierCoeffA f (i + 1)) = 0 := by
  have heval := fourierSeries_eval_zero_and_one (fourierCoeffB f) ha
  dsimp only at heval
  rw [satisfiesHomogeneousDirichlet_iff, hf0, hf1, heval.1, heval.2, and_self]

/-- Intermediate algebraic identity from Example 2.10 (`1note.tex:418-422`):
$\frac{1}{2}((|s - t|(|s - t| - 1) + 1/6) + 1/6 - (s(s - 1) + 1/6) - (t(t - 1) + 1/6)) =
\min(s, t) - s t$. -/
theorem dirichletFourierGreen_algebraic_eq (s t : ℝ) :
    (1 / 2 : ℝ) *
        ((|s - t| * (|s - t| - 1) + 1 / 6) + 1 / 6 -
          (s * (s - 1) + 1 / 6) - (t * (t - 1) + 1 / 6)) =
      dirichletGreen s t := by
  rw [dirichletGreen_apply]
  have habs_sq : |s - t| * |s - t| = (s - t) ^ 2 := by rw [← sq, sq_abs]
  have habs_min : |s - t| = s + t - 2 * min s t := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), min_eq_left hst]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), min_eq_right hts]; ring
  linarith [habs_sq, habs_min]

/-- **Example 2.10** (`1note.tex:402-422`): for all $s, t \in [0, 1]$,
the Dirichlet Fourier Green's function series
$\sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2}((\cos(2 i \pi s) - 1)(\cos(2 i \pi t) - 1) +
\sin(2 i \pi s)\sin(2 i \pi t))$ sums explicitly to the Brownian bridge kernel
$\mathcal{G}(s, t) = \min(s, t) - s t$. -/
theorem dirichletFourierGreenSeries_eq_dirichletGreen {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dirichletFourierGreenSeries s t = dirichletGreen s t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := (hasSum_fourierCosBasis_div_four_sq_pi_sq (abs_sub_mem_Icc hs ht)).mul_left 2
  have h2 := (hasSum_fourierCosBasis_div_four_sq_pi_sq h0).mul_left 2
  have h3 := (hasSum_fourierCosBasis_div_four_sq_pi_sq hs).mul_left 2
  have h4 := (hasSum_fourierCosBasis_div_four_sq_pi_sq ht).mul_left 2
  have hcomb := ((h1.add h2).sub h3).sub h4
  have hterm :
      (fun i : ℕ ↦ (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        ((fourierCosBasis (i + 1) s - 1) * (fourierCosBasis (i + 1) t - 1) +
          fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t)) =
      fun i : ℕ ↦
        (2 * ((1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) |s - t|) +
          2 * ((1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) 0)) -
          2 * ((1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s) -
          2 * ((1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) t) := by
    ext i
    have htrig :
        (fourierCosBasis (i + 1) s - 1) * (fourierCosBasis (i + 1) t - 1) +
            fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t =
          fourierCosBasis (i + 1) |s - t| + fourierCosBasis (i + 1) 0 -
            fourierCosBasis (i + 1) s - fourierCosBasis (i + 1) t := by
      have hexp :
          (fourierCosBasis (i + 1) s - 1) * (fourierCosBasis (i + 1) t - 1) +
              fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t =
            (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t +
              fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t) + 1 -
              fourierCosBasis (i + 1) s - fourierCosBasis (i + 1) t := by ring
      rw [hexp, fourierCosBasis_mul_add_fourierSinBasis_mul, fourierCosBasis_sub_eq_abs]
      simp [fourierCosBasis_apply]
    rw [htrig]
    ring
  rw [dirichletFourierGreenSeries_def, hterm, hcomb.tsum_eq,
    ← dirichletFourierGreen_algebraic_eq s t]
  ring

private theorem continuous_fourierCosBasis (j : ℕ) : Continuous (fourierCosBasis j) := by
  have hdef : fourierCosBasis j = fun u ↦ Real.cos (2 * (j : ℝ) * Real.pi * u) :=
    funext (fourierCosBasis_def j)
  rw [hdef]
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

private theorem integral_sum_range (N : ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
    (∫ s in (0 : ℝ)..1, ∑ i ∈ Finset.range N, g i s) =
      ∑ i ∈ Finset.range N, ∫ s in (0 : ℝ)..1, g i s := by
  have hcont : ∀ n : ℕ, Continuous (fun s ↦ ∑ i ∈ Finset.range n, g i s) := by
    intro n
    induction n with
    | zero => simpa using continuous_const
    | succ k ih =>
      have hadd : (fun s ↦ ∑ i ∈ Finset.range (k + 1), g i s) =
          (fun s ↦ ∑ i ∈ Finset.range k, g i s) + g k :=
        funext fun s ↦ Finset.sum_range_succ (fun i ↦ g i s) k
      rw [hadd]
      exact ih.add (hg k)
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add ((hcont n).intervalIntegrable 0 1) ((hg n).intervalIntegrable 0 1), ih]

/-- **Example 2.11** (`1note.tex:427-434`): for a $\mathcal{C}^2$ function satisfying
$f'(0) = f'(1)$, applying the Laplace operator $-\partial_t^2$ multiplies every cosine Fourier
coefficient $a_j(f)$ by $4 \pi^2 j^2$. -/
theorem fourierCoeffA_laplaceOp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hd : SatisfiesEqualEndpointDeriv f) (j : ℕ) :
    fourierCoeffA (laplaceOp f) j = 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 * fourierCoeffA f j := by
  have hdiff_f : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf).1
  have hdiff_df : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  let F : ℝ → ℝ := fun t ↦
    (-(2 * (j : ℝ) * Real.pi) * fourierSinBasis j t) * f t - fourierCosBasis j t * deriv f t
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F
        (laplaceOp f t * fourierCosBasis j t -
          4 * Real.pi ^ 2 * (j : ℝ) ^ 2 * (f t * fourierCosBasis j t)) t := by
    intro t _
    have h1 := ((hasDerivAt_fourierSinBasis j t).const_mul (-(2 * (j : ℝ) * Real.pi))).mul
      (hdiff_f t).hasDerivAt
    have h2 := (hasDerivAt_fourierCosBasis j t).mul (hdiff_df t).hasDerivAt
    refine (h1.sub h2).congr_deriv ?_
    rw [laplaceOp_apply]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ laplaceOp f t * fourierCosBasis j t) volume 0 1 :=
    (hcont_L.mul (continuous_fourierCosBasis j)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 * (f t * fourierCosBasis j t)) volume 0 1 :=
    (continuous_const.mul (hf.continuous.mul (continuous_fourierCosBasis j))).intervalIntegrable
      0 1
  have hftc := integral_eq_sub_of_hasDerivAt hF (hint1.sub hint2)
  rw [integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hF01 : F 1 - F 0 = 0 := by
    dsimp [F]
    rw [fourierCosBasis_eval_one, fourierCosBasis_eval_zero, fourierSinBasis_eval_one,
      fourierSinBasis_eval_zero, (satisfiesEqualEndpointDeriv_iff f).mp hd]
    ring
  rw [hF01] at hftc
  simp only [fourierCoeffA_apply]
  linarith

/-- **Example 2.11** (`1note.tex:427-434`): for a $\mathcal{C}^2$ function satisfying
$f(0) = f(1)$, applying the Laplace operator $-\partial_t^2$ multiplies every sine Fourier
coefficient $b_j(f)$ by $4 \pi^2 j^2$. -/
theorem fourierCoeffB_laplaceOp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hp : HasPeriodicEndpoints f) (j : ℕ) :
    fourierCoeffB (laplaceOp f) j = 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 * fourierCoeffB f j := by
  have hdiff_f : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf).1
  have hdiff_df : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  have hcont_sin : Continuous (fourierSinBasis j) := by
    have hdef : fourierSinBasis j = fun u ↦ Real.sin (2 * (j : ℝ) * Real.pi * u) :=
      funext (fourierSinBasis_def j)
    rw [hdef]
    exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  let F : ℝ → ℝ := fun t ↦
    ((2 * (j : ℝ) * Real.pi) * fourierCosBasis j t) * f t - fourierSinBasis j t * deriv f t
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F
        (laplaceOp f t * fourierSinBasis j t -
          4 * Real.pi ^ 2 * (j : ℝ) ^ 2 * (f t * fourierSinBasis j t)) t := by
    intro t _
    have h1 := ((hasDerivAt_fourierCosBasis j t).const_mul (2 * (j : ℝ) * Real.pi)).mul
      (hdiff_f t).hasDerivAt
    have h2 := (hasDerivAt_fourierSinBasis j t).mul (hdiff_df t).hasDerivAt
    refine (h1.sub h2).congr_deriv ?_
    rw [laplaceOp_apply]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ laplaceOp f t * fourierSinBasis j t) volume 0 1 :=
    (hcont_L.mul hcont_sin).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 * (f t * fourierSinBasis j t)) volume 0 1 :=
    (continuous_const.mul (hf.continuous.mul hcont_sin)).intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt hF (hint1.sub hint2)
  rw [integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hF01 : F 1 - F 0 = 0 := by
    dsimp [F]
    rw [fourierCosBasis_eval_one, fourierCosBasis_eval_zero, fourierSinBasis_eval_one,
      fourierSinBasis_eval_zero, (hasPeriodicEndpoints_iff f).mp hp]
    ring
  rw [hF01] at hftc
  simp only [fourierCoeffB_apply]
  linarith

/-- **Example 2.11 (Zero coefficients)** (`1note.tex:427-434`): for $j \neq 0$, if $h$ has zero
$j$-th cosine Fourier coefficient $a_j(h) = 2 \int_0^1 h(s)\cos(2 j \pi s)\,\mathrm{d}s = 0$,
then the $j$-th cosine mode contributes zero to the Fourier solution integral Eq. (12). -/
theorem example2_11_zero_cosine_mode {h : ℝ → ℝ} {j : ℕ} (hj0 : j ≠ 0)
    (hj : fourierCoeffA h j = 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..1,
      (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierCosBasis j s * fourierCosBasis j t) * h s) = 0 := by
  rw [fourierCoeffA_apply, mul_eq_zero, or_iff_right two_ne_zero] at hj
  have hproj :
      4 * Real.pi ^ 2 * (0 : ℝ) * (j : ℝ) ^ 2 *
          (∫ s in (0 : ℝ)..1, fourierCosBasis j s ^ 2) =
        ∫ s in (0 : ℝ)..1, fourierCosBasis j s * h s := by
    have hcomm : (fun s ↦ fourierCosBasis j s * h s) = fun s ↦ h s * fourierCosBasis j s :=
      funext fun _ ↦ mul_comm _ _
    rw [hcomm, hj]
    ring
  have hcoeff := (fourier_poisson_coeff_cos hj0 0 h hproj).symm
  have hmul : (fun s ↦ (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierCosBasis j s * fourierCosBasis j t) * h s) =
      fun s ↦ fourierCosBasis j t *
        ((1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis j s * h s) :=
    funext fun _ ↦ by ring
  rw [hmul, intervalIntegral.integral_const_mul, hcoeff, mul_zero]

/-- **Example 2.11 (Zero coefficients)** (`1note.tex:427-434`): if a $\mathcal{C}^2$ function $f$
with equal endpoint derivatives $f'(0) = f'(1)$ has zero $j$-th cosine Fourier coefficient
$a_j(f) = 0$ ($j \neq 0$), then $h = -\partial_t^2 f$ also has $a_j(h) = 0$, and the $j$-th cosine
mode disappears from the Fourier solution integral Eq. (12). -/
theorem example2_11_zero_cosine_mode_of_periodic {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hd : SatisfiesEqualEndpointDeriv f) {j : ℕ} (hj0 : j ≠ 0) (hj : fourierCoeffA f j = 0)
    (t : ℝ) :
    (∫ s in (0 : ℝ)..1,
      (1 / (2 * (j : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierCosBasis j s * fourierCosBasis j t) * laplaceOp f s) = 0 := by
  apply example2_11_zero_cosine_mode hj0 _ t
  rw [fourierCoeffA_laplaceOp hf hd j, hj, mul_zero]

/-- The infinite-series diagonal compensating kernel
$\mathcal{G}_c(s, t) = \sum_{i=1}^\infty \frac{c_i}{2 i^2 \pi^2}\cos(2 i \pi s)\cos(2 i \pi t)$
from Example 2.12 (`1note.tex:448`), indexed by $i + 1$ for $i : \mathbb{N}$ (corresponding to
$c_0 = 0$). -/
noncomputable def diagCompensatingKernel (c : ℕ → ℝ) (s t : ℝ) : ℝ :=
  ∑' i : ℕ,
    (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
      (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t)

theorem diagCompensatingKernel_def (c : ℕ → ℝ) (s t : ℝ) :
    diagCompensatingKernel c s t =
      ∑' i : ℕ,
        (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
          (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t) := by rfl

@[simp]
theorem diagCompensatingKernel_apply (c : ℕ → ℝ) (s t : ℝ) :
    diagCompensatingKernel c s t =
      ∑' i : ℕ,
        (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
          (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t) := by rfl

/-- When $c_k = 0$ for all $k > N$, `diagCompensatingKernel c s t` reduces to the finite sum over
`Finset.range N`. -/
theorem diagCompensatingKernel_eq_sum_of_supp {N : ℕ} {c : ℕ → ℝ}
    (hsupp : ∀ i ≥ N, c (i + 1) = 0) (s t : ℝ) :
    diagCompensatingKernel c s t =
      ∑ i ∈ Finset.range N,
        (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
          (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t) := by
  rw [diagCompensatingKernel_apply]
  refine tsum_eq_sum fun i hi ↦ ?_
  have hiN : i ≥ N := by
    by_contra hlt
    exact hi (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  simp [hsupp i hiN]

private theorem summable_of_abs_le {F : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hM : Summable M) (hF : ∀ i x, |F i x| ≤ M i) (x : ℝ) :
    Summable (fun i ↦ F i x) :=
  hM.of_norm_bounded fun i ↦ by simpa only [Real.norm_eq_abs] using hF i x

private theorem tendstoUniformly_tsum_of_bound {F : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hM : Summable M) (hF : ∀ i x, |F i x| ≤ M i) :
    TendstoUniformly (fun n x ↦ ∑ i ∈ Finset.range n, F i x) (fun x ↦ ∑' i, F i x)
      Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hM_tail : Filter.Tendsto (fun n ↦ ∑' i : ℕ, M (i + n)) Filter.atTop (nhds 0) := by
    have hsum := hM.hasSum.tendsto_sum_nat
    have hsub :
        (fun n ↦ (∑' i, M i) - ∑ i ∈ Finset.range n, M i) = fun n ↦ ∑' i : ℕ, M (i + n) := by
      ext n
      linarith [hM.sum_add_tsum_nat_add n]
    rw [← hsub, ← sub_self (∑' i, M i)]
    exact (tendsto_const_nhds (x := ∑' i, M i)).sub hsum
  refine (hM_tail.eventually (Metric.ball_mem_nhds 0 hε)).mono fun n hn x ↦ ?_
  have hFx : Summable (fun i ↦ F i x) := summable_of_abs_le hM hF x
  have hdist : dist (∑' i, F i x) (∑ i ∈ Finset.range n, F i x) = |∑' i : ℕ, F (i + n) x| := by
    rw [Real.dist_eq]
    congr 1
    linarith [hFx.sum_add_tsum_nat_add n]
  have hle : |∑' i : ℕ, F (i + n) x| ≤ ∑' i : ℕ, M (i + n) := by
    have h1 := norm_tsum_le_tsum_norm (f := fun i : ℕ ↦ F (i + n) x)
      ((hFx.comp_injective (add_left_injective n)).norm)
    have h2 : (∑' i : ℕ, ‖F (i + n) x‖) ≤ ∑' i : ℕ, M (i + n) :=
      ((hFx.comp_injective (add_left_injective n)).norm).tsum_le_tsum
        (fun i ↦ by simpa only [Real.norm_eq_abs] using hF (i + n) x)
        (hM.comp_injective (add_left_injective n))
    simpa only [Real.norm_eq_abs] using h1.trans h2
  have hn_pos : 0 ≤ ∑' i : ℕ, M (i + n) :=
    tsum_nonneg fun i ↦ (abs_nonneg (F (i + n) 0)).trans (hF (i + n) 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn_pos] at hn
  exact hdist ▸ hle.trans_lt hn

private theorem hasDerivAt_tsum_of_bound {F F' : ℕ → ℝ → ℝ} {M M' : ℕ → ℝ}
    (hM : Summable M) (hM' : Summable M')
    (hF : ∀ i x, |F i x| ≤ M i) (hF' : ∀ i x, |F' i x| ≤ M' i)
    (hD : ∀ i x, HasDerivAt (F i) (F' i x) x) (x : ℝ) :
    HasDerivAt (fun u ↦ ∑' i, F i u) (∑' i, F' i x) x :=
  hasDerivAt_of_tendstoUniformly (f := fun n u ↦ ∑ i ∈ Finset.range n, F i u)
    (tendstoUniformly_tsum_of_bound hM' hF')
    (Filter.Eventually.of_forall fun _ u ↦ HasDerivAt.fun_sum fun i _ ↦ hD i u)
    (fun u ↦ (summable_of_abs_le hM hF u).hasSum.tendsto_sum_nat) x

private theorem abs_fourierCosBasis_le_one (k : ℕ) (x : ℝ) : |fourierCosBasis k x| ≤ 1 := by
  rw [fourierCosBasis_apply]; exact Real.abs_cos_le_one _

private theorem abs_fourierSinBasis_le_one (k : ℕ) (x : ℝ) : |fourierSinBasis k x| ≤ 1 := by
  rw [fourierSinBasis_apply]; exact Real.abs_sin_le_one _

private theorem succ_mul_pi_ge_one (i : ℕ) : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * Real.pi := by
  have hi : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  nlinarith [Real.two_le_pi]

private theorem two_sq_pi_sq_ge_one (i : ℕ) :
    (1 : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by
  have h1 := succ_mul_pi_ge_one i
  nlinarith [sq_nonneg (((i + 1 : ℕ) : ℝ) * Real.pi)]

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 :=
  (mul_le_mul ha hb (abs_nonneg b) zero_le_one).trans_eq (one_mul 1)

private theorem hasDerivAt_diagCompensatingKernel {c : ℕ → ℝ}
    (hc : Summable (fun i : ℕ ↦ |c (i + 1)|)) (s u : ℝ) :
    HasDerivAt (fun x ↦ diagCompensatingKernel c s x)
      (∑' i : ℕ,
        -(c (i + 1) / (((i + 1 : ℕ) : ℝ) * Real.pi)) *
          fourierCosBasis (i + 1) s * fourierSinBasis (i + 1) u) u := by
  let F : ℕ → ℝ → ℝ := fun i x ↦
    (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
      (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) x)
  let F' : ℕ → ℝ → ℝ := fun i x ↦
    -(c (i + 1) / (((i + 1 : ℕ) : ℝ) * Real.pi)) *
      fourierCosBasis (i + 1) s * fourierSinBasis (i + 1) x
  have hF_b : ∀ i x, |F i x| ≤ |c (i + 1)| := fun i x ↦ by
    dsimp [F]; rw [abs_mul, abs_mul, abs_div]
    have hden : (1 : ℝ) ≤ |2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2| := by
      rw [abs_of_nonneg (by positivity)]; exact two_sq_pi_sq_ge_one i
    calc |c (i + 1)| / |2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2| *
          (|fourierCosBasis (i + 1) s| * |fourierCosBasis (i + 1) x|)
        ≤ |c (i + 1)| * 1 := mul_le_mul (div_le_self (abs_nonneg _) hden)
            (abs_mul_le_one (abs_fourierCosBasis_le_one _ _) (abs_fourierCosBasis_le_one _ _))
            (by positivity) (abs_nonneg _)
      _ = |c (i + 1)| := mul_one _
  have hF'_b : ∀ i x, |F' i x| ≤ |c (i + 1)| := fun i x ↦ by
    dsimp [F']; rw [abs_mul, abs_mul, abs_neg, abs_div]
    have hden : (1 : ℝ) ≤ |((i + 1 : ℕ) : ℝ) * Real.pi| := by
      rw [abs_of_nonneg (by positivity)]; exact succ_mul_pi_ge_one i
    calc |c (i + 1)| / |((i + 1 : ℕ) : ℝ) * Real.pi| *
          |fourierCosBasis (i + 1) s| * |fourierSinBasis (i + 1) x|
        = (|c (i + 1)| / |((i + 1 : ℕ) : ℝ) * Real.pi|) *
            (|fourierCosBasis (i + 1) s| * |fourierSinBasis (i + 1) x|) := by ring
      _ ≤ |c (i + 1)| * 1 := mul_le_mul (div_le_self (abs_nonneg _) hden)
            (abs_mul_le_one (abs_fourierCosBasis_le_one _ _) (abs_fourierSinBasis_le_one _ _))
            (by positivity) (abs_nonneg _)
      _ = |c (i + 1)| := mul_one _
  have hD : ∀ i x, HasDerivAt (F i) (F' i x) x := fun i x ↦ by
    have hmul : F i = fun x ↦
        ((c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
          fourierCosBasis (i + 1) s) * fourierCosBasis (i + 1) x := by ext; dsimp [F]; ring
    rw [hmul]
    refine ((hasDerivAt_fourierCosBasis (i + 1) x).const_mul _).congr_deriv ?_
    have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [F']; field_simp
  simpa only [diagCompensatingKernel_apply] using hasDerivAt_tsum_of_bound hc hc hF_b hF'_b hD u

private theorem hasDerivAt_d1_diagCompensatingKernel {c : ℕ → ℝ}
    (hc : Summable (fun i : ℕ ↦ |c (i + 1)|)) (s t : ℝ) :
    HasDerivAt (deriv (fun x ↦ diagCompensatingKernel c s x))
      (-(∑' i : ℕ, 2 * c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t)))
      t := by
  have hd1 :
      deriv (fun u ↦ diagCompensatingKernel c s u) = fun u ↦
        ∑' i : ℕ,
          -(c (i + 1) / (((i + 1 : ℕ) : ℝ) * Real.pi)) *
            fourierCosBasis (i + 1) s * fourierSinBasis (i + 1) u :=
    funext fun u ↦ (hasDerivAt_diagCompensatingKernel hc s u).deriv
  let G : ℕ → ℝ → ℝ := fun i u ↦
    -(c (i + 1) / (((i + 1 : ℕ) : ℝ) * Real.pi)) *
      fourierCosBasis (i + 1) s * fourierSinBasis (i + 1) u
  let G' : ℕ → ℝ → ℝ := fun i u ↦
    -(2 * c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) u))
  have hG_b : ∀ i u, |G i u| ≤ |c (i + 1)| := fun i u ↦ by
    dsimp [G]; rw [abs_mul, abs_mul, abs_neg, abs_div]
    have hden : (1 : ℝ) ≤ |((i + 1 : ℕ) : ℝ) * Real.pi| := by
      rw [abs_of_nonneg (by positivity)]; exact succ_mul_pi_ge_one i
    calc |c (i + 1)| / |((i + 1 : ℕ) : ℝ) * Real.pi| *
          |fourierCosBasis (i + 1) s| * |fourierSinBasis (i + 1) u|
        = (|c (i + 1)| / |((i + 1 : ℕ) : ℝ) * Real.pi|) *
            (|fourierCosBasis (i + 1) s| * |fourierSinBasis (i + 1) u|) := by ring
      _ ≤ |c (i + 1)| * 1 := mul_le_mul (div_le_self (abs_nonneg _) hden)
            (abs_mul_le_one (abs_fourierCosBasis_le_one _ _) (abs_fourierSinBasis_le_one _ _))
            (by positivity) (abs_nonneg _)
      _ = |c (i + 1)| := mul_one _
  have hG'_b : ∀ i u, |G' i u| ≤ 2 * |c (i + 1)| := fun i u ↦ by
    dsimp [G']; rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : |fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) u| ≤ 1 := by
      rw [abs_mul]
      exact abs_mul_le_one (abs_fourierCosBasis_le_one _ _) (abs_fourierCosBasis_le_one _ _)
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (mul_one _)
  have hD2 : ∀ i u, HasDerivAt (G i) (G' i u) u := fun i u ↦ by
    have hmul : G i = fun x ↦
        (-(c (i + 1) / (((i + 1 : ℕ) : ℝ) * Real.pi)) * fourierCosBasis (i + 1) s) *
          fourierSinBasis (i + 1) x := by ext; dsimp [G]
    rw [hmul]
    refine ((hasDerivAt_fourierSinBasis (i + 1) u).const_mul _).congr_deriv ?_
    have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [G']; field_simp
  rw [hd1, ← tsum_neg]
  exact hasDerivAt_tsum_of_bound hc (hc.mul_left 2) hG_b hG'_b hD2 t

/-- Symmetry of the infinite-series diagonal compensating kernel:
$\mathcal{G}_c(s, t) = \mathcal{G}_c(t, s)$. -/
theorem diagCompensatingKernel_comm (c : ℕ → ℝ) (s t : ℝ) :
    diagCompensatingKernel c s t = diagCompensatingKernel c t s := by
  simp only [diagCompensatingKernel_apply]
  refine tsum_congr fun i ↦ ?_
  ring

/-- **Example 2.12** (`1note.tex:448-451`): for absolutely summable coefficients
$\sum_{i=1}^\infty |c_i| < \infty$, exact action of $-\partial_t^2$ on the infinite-series
diagonal compensating kernel `diagCompensatingKernel`, yielding a factor of $2 c_i$ per mode rather
than $c_i$. -/
theorem laplaceOp_diagCompensatingKernel {c : ℕ → ℝ}
    (hc : Summable (fun i : ℕ ↦ |c (i + 1)|)) (s t : ℝ) :
    laplaceOp (fun u ↦ diagCompensatingKernel c s u) t =
      ∑' i : ℕ, 2 * c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t) := by
  rw [laplaceOp_apply, (hasDerivAt_d1_diagCompensatingKernel hc s t).deriv, neg_neg]

private theorem intervalIntegral_tsum_cos_mul {w : ℕ → ℝ} {M : ℕ → ℝ}
    (hM : Summable M) (hw : ∀ i, |w i| ≤ M i) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0 : ℝ)..1, (∑' i : ℕ, w i * fourierCosBasis (i + 1) s) * f s) =
      ∑' i : ℕ, w i * (∫ s in (0 : ℝ)..1, f s * fourierCosBasis (i + 1) s) := by
  have hF_sum : ∀ s, Summable (fun i : ℕ ↦ w i * fourierCosBasis (i + 1) s) := fun s ↦
    hM.of_norm_bounded fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hw i) (abs_fourierCosBasis_le_one _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hw i))).trans_eq (mul_one _)
  have hcongr :
      (fun s ↦ (∑' i : ℕ, w i * fourierCosBasis (i + 1) s) * f s) =
        fun s ↦ ∑' i : ℕ, (w i * fourierCosBasis (i + 1) s * f s) := by
    ext s; exact ((hF_sum s).tsum_mul_right (f s)).symm
  rw [hcongr, intervalIntegral.integral_of_le zero_le_one]
  let F : ℕ → ℝ → ℝ := fun i s ↦ w i * fourierCosBasis (i + 1) s * f s
  have hF_int : ∀ i : ℕ, Integrable (F i) (volume.restrict (Ioc (0 : ℝ) 1)) := fun i ↦
    (((continuous_const.mul (continuous_fourierCosBasis (i + 1))).mul
      hf).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h_abs_int : Integrable (fun s ↦ |f s|) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hf.abs.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let C : ℝ := ∫ s in Ioc (0 : ℝ) 1, |f s|
  have hF_norm : Summable (fun i : ℕ ↦ ∫ s in Ioc (0 : ℝ) 1, ‖F i s‖) := by
    refine (hM.mul_right C).of_nonneg_of_le
      (fun i ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_
    have hle : ∀ s, ‖F i s‖ ≤ M i * |f s| := fun s ↦ by
      rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (mul_le_mul (hw i) (abs_fourierCosBasis_le_one _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hw i))).trans_eq (mul_one _)
    calc (∫ s in Ioc (0 : ℝ) 1, ‖F i s‖)
        ≤ ∫ s in Ioc (0 : ℝ) 1, M i * |f s| :=
          MeasureTheory.integral_mono (hF_int i).norm (h_abs_int.const_mul (M i)) hle
      _ = M i * C := MeasureTheory.integral_const_mul (M i) _
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm]
  refine tsum_congr fun i ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hFi : (fun s ↦ F i s) = fun s ↦ w i * (f s * fourierCosBasis (i + 1) s) := by
    ext s; dsimp [F]; ring
  rw [hFi, intervalIntegral.integral_const_mul]

/-- **Example 2.12** (`1note.tex:448-455`): for absolutely summable coefficients
$\sum_{i=1}^\infty |c_i| < \infty$, integrating $-\partial_t^2 \mathcal{G}_c(s, t)$ against a
continuous function $f(s)$ over $[0, 1]$ produces the $t$-dependent infinite sum
$\sum_{i=1}^\infty c_i a_i(f)\cos(2 i \pi t)$. -/
theorem integral_laplaceOp_diagCompensatingKernel_mul {c : ℕ → ℝ}
    (hc : Summable (fun i : ℕ ↦ |c (i + 1)|)) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ s in (0 : ℝ)..1, laplaceOp (fun u ↦ diagCompensatingKernel c s u) t * f s) =
      ∑' i : ℕ, c (i + 1) * fourierCoeffA f (i + 1) * fourierCosBasis (i + 1) t := by
  have hcongr :
      (fun s ↦ laplaceOp (fun u ↦ diagCompensatingKernel c s u) t * f s) =
        fun s ↦
          (∑' i : ℕ, (2 * c (i + 1) * fourierCosBasis (i + 1) t) * fourierCosBasis (i + 1) s) *
            f s := by
    ext s
    rw [laplaceOp_diagCompensatingKernel hc s t]
    congr 1
    exact tsum_congr fun i ↦ by ring
  have hw_b : ∀ i, |2 * c (i + 1) * fourierCosBasis (i + 1) t| ≤ 2 * |c (i + 1)| := fun i ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (abs_fourierCosBasis_le_one _ _) (by positivity)).trans_eq
      (mul_one _)
  rw [hcongr, intervalIntegral_tsum_cos_mul (hc.mul_left 2) hw_b hf]
  refine tsum_congr fun i ↦ ?_
  rw [fourierCoeffA_apply]; ring

/-- **Example 2.12** (`1note.tex:451-455`): for absolutely summable coefficients
$\sum_{i=1}^\infty |c_i| < \infty$, integrating the paper's unscaled operator
$\sum_{i=1}^\infty c_i \cos(2 i \pi s)\cos(2 i \pi t)$ against a continuous function $f(s)$ over
$[0, 1]$ produces $\frac{1}{2}\sum_{i=1}^\infty c_i a_i(f)\cos(2 i \pi t)$, which still retains the
$t$-dependent factor $\cos(2 i \pi t)$. -/
theorem integral_paperDiagCompensatingOp_mul {c : ℕ → ℝ}
    (hc : Summable (fun i : ℕ ↦ |c (i + 1)|)) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ s in (0 : ℝ)..1,
      (∑' i : ℕ,
        c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t)) * f s) =
      (1 / 2 : ℝ) * ∑' i : ℕ,
        c (i + 1) * fourierCoeffA f (i + 1) * fourierCosBasis (i + 1) t := by
  have hcongr :
      (fun s ↦
        (∑' i : ℕ, c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t)) * f s) =
        fun s ↦
          (∑' i : ℕ, (c (i + 1) * fourierCosBasis (i + 1) t) * fourierCosBasis (i + 1) s) *
            f s := by
    ext s; congr 1; exact tsum_congr fun i ↦ by ring
  have hw_b : ∀ i, |c (i + 1) * fourierCosBasis (i + 1) t| ≤ |c (i + 1)| := fun i ↦ by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_fourierCosBasis_le_one _ _) (abs_nonneg _)).trans_eq
      (mul_one _)
  rw [hcongr, intervalIntegral_tsum_cos_mul hc hw_b hf, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [fourierCoeffA_apply]; ring

/-- **Example 2.12 counterexample** (`1note.tex:448-456`): for $c_1 = 1$, $c_2 = -1$, $c_i = 0$
($i \ge 3$), and $f(s) = \cos(2\pi s) + \cos(4\pi s)$, we have $f \in \mathcal{C}^2$ and
$\sum_{i=1}^\infty c_i a_i(f) = 0$, yet at $t = 1/2$ the true compensating integral
$\int_0^1 (-\partial_t^2 \mathcal{G}_c(s, 1/2)) f(s)\,\mathrm{d}s = -2 \neq 0$ and the paper's
unscaled integral equals $-1 \neq 0$. -/
theorem example2_12_diagonal_counterexample :
    let c : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then -1 else 0
    let f : ℝ → ℝ := fun s ↦ fourierCosBasis 1 s + fourierCosBasis 2 s
    ContDiff ℝ 2 f ∧
      (∑' i : ℕ, c (i + 1) * fourierCoeffA f (i + 1)) = 0 ∧
      (∫ s in (0 : ℝ)..1,
        laplaceOp (fun u ↦ diagCompensatingKernel c s u) (1 / 2) * f s) = -2 ∧
      (∫ s in (0 : ℝ)..1,
        laplaceOp (fun u ↦ diagCompensatingKernel c s u) (1 / 2) * f s) ≠ 0 ∧
      (∫ s in (0 : ℝ)..1,
        (∑' i : ℕ,
          c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) (1 / 2))) * f s) =
        -1 ∧
      (∫ s in (0 : ℝ)..1,
        (∑' i : ℕ,
          c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) (1 / 2))) * f s) ≠
        0 := by
  intro c f
  have hc_supp : ∀ i ≥ 2, c (i + 1) = 0 := fun i hi ↦ by
    have h1 : i ≠ 0 := by omega
    have h2 : i + 1 ≠ 2 := by omega
    simp [c, h1, h2]
  have hc_summable : Summable (fun i : ℕ ↦ |c (i + 1)|) :=
    summable_of_ne_finset_zero (s := Finset.range 2) fun i hi ↦ by
      have hi2 : i ≥ 2 := by by_contra hlt; exact hi (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
      simp [hc_supp i hi2]
  have hcos_smooth : ∀ k : ℕ, ContDiff ℝ 2 (fourierCosBasis k) := fun k ↦ by
    have hdef : fourierCosBasis k = fun u ↦ Real.cos (2 * (k : ℝ) * Real.pi * u) :=
      funext (fourierCosBasis_def k)
    rw [hdef]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hf_smooth : ContDiff ℝ 2 f := (hcos_smooth 1).add (hcos_smooth 2)
  have hf_cont : Continuous f := hf_smooth.continuous
  have hcoeff1 : fourierCoeffA f 1 = 1 := by
    rw [fourierCoeffA_apply]
    have hsplit : (fun s ↦ f s * fourierCosBasis 1 s) =
        fun s ↦ fourierCosBasis 1 s * fourierCosBasis 1 s +
          fourierCosBasis 2 s * fourierCosBasis 1 s := funext fun _ ↦ by dsimp [f]; ring
    have hi1 : IntervalIntegrable (fun s ↦ fourierCosBasis 1 s * fourierCosBasis 1 s)
        volume 0 1 := ((hcos_smooth 1).continuous.mul (hcos_smooth 1).continuous).intervalIntegrable
      0 1
    have hi2 : IntervalIntegrable (fun s ↦ fourierCosBasis 2 s * fourierCosBasis 1 s)
        volume 0 1 := ((hcos_smooth 2).continuous.mul (hcos_smooth 1).continuous).intervalIntegrable
      0 1
    rw [hsplit, intervalIntegral.integral_add hi1 hi2,
      integral_fourierCosBasis_mul_self_of_ne_zero (by decide),
      integral_fourierCosBasis_mul_of_ne (by decide)]
    norm_num
  have hcoeff2 : fourierCoeffA f 2 = 1 := by
    rw [fourierCoeffA_apply]
    have hsplit : (fun s ↦ f s * fourierCosBasis 2 s) =
        fun s ↦ fourierCosBasis 1 s * fourierCosBasis 2 s +
          fourierCosBasis 2 s * fourierCosBasis 2 s := funext fun _ ↦ by dsimp [f]; ring
    have hi1 : IntervalIntegrable (fun s ↦ fourierCosBasis 1 s * fourierCosBasis 2 s)
        volume 0 1 := ((hcos_smooth 1).continuous.mul (hcos_smooth 2).continuous).intervalIntegrable
      0 1
    have hi2 : IntervalIntegrable (fun s ↦ fourierCosBasis 2 s * fourierCosBasis 2 s)
        volume 0 1 := ((hcos_smooth 2).continuous.mul (hcos_smooth 2).continuous).intervalIntegrable
      0 1
    rw [hsplit, intervalIntegral.integral_add hi1 hi2,
      integral_fourierCosBasis_mul_of_ne (by decide),
      integral_fourierCosBasis_mul_self_of_ne_zero (by decide)]
    norm_num
  have hcos1_half : fourierCosBasis 1 (1 / 2) = -1 := by
    rw [fourierCosBasis_apply]
    have harg : 2 * ((1 : ℕ) : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi := by push_cast; ring
    rw [harg, Real.cos_pi]
  have hcos2_half : fourierCosBasis 2 (1 / 2) = 1 := by
    rw [fourierCosBasis_apply]
    have harg : 2 * ((2 : ℕ) : ℝ) * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by push_cast; ring
    rw [harg, Real.cos_two_pi]
  have hlin : (∑' i : ℕ, c (i + 1) * fourierCoeffA f (i + 1)) = 0 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun i hi ↦ by
      have hi2 : i ≥ 2 := by by_contra hlt; exact hi (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
      simp [hc_supp i hi2], Finset.sum_range_succ, Finset.sum_range_one]
    change c 1 * fourierCoeffA f 1 + c 2 * fourierCoeffA f 2 = 0
    rw [hcoeff1, hcoeff2]; norm_num [c]
  have htrue :
      (∫ s in (0 : ℝ)..1,
        laplaceOp (fun u ↦ diagCompensatingKernel c s u) (1 / 2) * f s) = -2 := by
    rw [integral_laplaceOp_diagCompensatingKernel_mul hc_summable hf_cont (1 / 2),
      tsum_eq_sum (s := Finset.range 2) fun i hi ↦ by
        have hi2 : i ≥ 2 := by by_contra hlt; exact hi (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
        simp [hc_supp i hi2], Finset.sum_range_succ, Finset.sum_range_one]
    change c 1 * fourierCoeffA f 1 * fourierCosBasis 1 (1 / 2) +
      c 2 * fourierCoeffA f 2 * fourierCosBasis 2 (1 / 2) = -2
    rw [hcoeff1, hcoeff2, hcos1_half, hcos2_half]; norm_num [c]
  have hpaper :
      (∫ s in (0 : ℝ)..1,
        (∑' i : ℕ,
          c (i + 1) * (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) (1 / 2))) * f s) =
        -1 := by
    rw [integral_paperDiagCompensatingOp_mul hc_summable hf_cont (1 / 2),
      tsum_eq_sum (s := Finset.range 2) fun i hi ↦ by
        have hi2 : i ≥ 2 := by by_contra hlt; exact hi (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
        simp [hc_supp i hi2], Finset.sum_range_succ, Finset.sum_range_one]
    change (1 / 2 : ℝ) * (c 1 * fourierCoeffA f 1 * fourierCosBasis 1 (1 / 2) +
      c 2 * fourierCoeffA f 2 * fourierCosBasis 2 (1 / 2)) = -1
    rw [hcoeff1, hcoeff2, hcos1_half, hcos2_half]; norm_num [c]
  exact ⟨hf_smooth, hlin, htrue, by rw [htrue]; norm_num, hpaper, by rw [hpaper]; norm_num⟩

/-- **Example 2.12 (endpoint repair)** (`1note.tex:448-456`): at $t = 0$ and $t = 1$, where
$\cos(2 i \pi t) = 1$ for every $i$, the infinite-series diagonal compensating integral vanishes
whenever $\sum_{i=1}^\infty |c_i| < \infty$ and $\sum_{i=1}^\infty c_i a_i(f) = 0$. -/
theorem example2_12_diagonal_vanishes_at_zero {c : ℕ → ℝ}
    (hc : Summable (fun i : ℕ ↦ |c (i + 1)|)) {f : ℝ → ℝ} (hf : Continuous f)
    (hlin : (∑' i : ℕ, c (i + 1) * fourierCoeffA f (i + 1)) = 0) :
    (∫ s in (0 : ℝ)..1, laplaceOp (fun u ↦ diagCompensatingKernel c s u) 0 * f s) = 0 ∧
      (∫ s in (0 : ℝ)..1, laplaceOp (fun u ↦ diagCompensatingKernel c s u) 1 * f s) = 0 := by
  rw [integral_laplaceOp_diagCompensatingKernel_mul hc hf 0,
    integral_laplaceOp_diagCompensatingKernel_mul hc hf 1]
  simp_rw [fourierCosBasis_eval_zero, fourierCosBasis_eval_one, mul_one]
  exact ⟨hlin, hlin⟩

/-- A rank-one infinite-series compensating kernel
$\mathcal{G}_c(s, t) = \big(\sum_{i=1}^\infty \frac{c_i}{2 i^2 \pi^2}\cos(2 i \pi s)\big) g(t)$
for Example 2.12 (`1note.tex:448-457`). -/
noncomputable def rankOneCompensatingKernel (c : ℕ → ℝ) (g : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (∑' i : ℕ,
    (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) s) * g t

theorem rankOneCompensatingKernel_def (c : ℕ → ℝ) (g : ℝ → ℝ) (s t : ℝ) :
    rankOneCompensatingKernel c g s t =
      (∑' i : ℕ,
        (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
          fourierCosBasis (i + 1) s) * g t := by rfl

@[simp]
theorem rankOneCompensatingKernel_apply (c : ℕ → ℝ) (g : ℝ → ℝ) (s t : ℝ) :
    rankOneCompensatingKernel c g s t =
      (∑' i : ℕ,
        (c (i + 1) / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
          fourierCosBasis (i + 1) s) * g t := by rfl

/-- **Example 2.12 (rank-one repair)** (`1note.tex:448-457`): for any continuous $f$ satisfying
$\sum_{i=1}^\infty c_i a_i(f) = 0$ (with $\sum_{i=1}^\infty |c_i| < \infty$) and any
$g : \mathbb{R} \to \mathbb{R}$, the rank-one compensating kernel satisfies
$\int_0^1 (-\partial_s^2 \mathcal{G}_c(s, t)) f(s)\,\mathrm{d}s = 0$ for every
$t \in \mathbb{R}$. -/
theorem example2_12_rankOneCompensatingKernel_vanishes {c : ℕ → ℝ}
    (hc : Summable (fun i : ℕ ↦ |c (i + 1)|)) (g : ℝ → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hlin : (∑' i : ℕ, c (i + 1) * fourierCoeffA f (i + 1)) = 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..1,
      laplaceOp (fun u ↦ rankOneCompensatingKernel c g u t) s * f s) = 0 := by
  have heq : (fun u ↦ rankOneCompensatingKernel c g u t) =
      fun u ↦ g t * diagCompensatingKernel c 0 u := by
    ext u
    simp only [rankOneCompensatingKernel_apply, diagCompensatingKernel_apply,
      fourierCosBasis_eval_zero, one_mul, mul_comm _ (g t), ← tsum_mul_left]
  have hL : ∀ s : ℝ,
      laplaceOp (fun u ↦ rankOneCompensatingKernel c g u t) s =
        g t * laplaceOp (fun u ↦ diagCompensatingKernel c 0 u) s := by
    intro s
    rw [heq]
    have hd1 : deriv (fun u ↦ g t * diagCompensatingKernel c 0 u) =
        fun u ↦ g t * deriv (fun x ↦ diagCompensatingKernel c 0 x) u := funext fun u ↦
      deriv_const_mul (g t) (hasDerivAt_diagCompensatingKernel hc 0 u).differentiableAt
    have hd2 := (hasDerivAt_d1_diagCompensatingKernel hc 0 s).const_mul (g t)
    rw [laplaceOp_apply, hd1, hd2.deriv, laplaceOp_apply,
      (hasDerivAt_d1_diagCompensatingKernel hc 0 s).deriv]
    ring
  have hcongr :
      (fun s ↦ laplaceOp (fun u ↦ rankOneCompensatingKernel c g u t) s * f s) =
        fun s ↦ g t * (laplaceOp (fun u ↦ diagCompensatingKernel c s u) 0 * f s) := by
    ext s
    rw [hL s, show laplaceOp (fun u ↦ diagCompensatingKernel c 0 u) s =
        laplaceOp (fun u ↦ diagCompensatingKernel c s u) 0 by
      rw [laplaceOp_diagCompensatingKernel hc, laplaceOp_diagCompensatingKernel hc]
      exact tsum_congr fun i ↦ by ring]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    (example2_12_diagonal_vanishes_at_zero hc hf hlin).1, mul_zero]

end Papers.arxiv_2102_03306

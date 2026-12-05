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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_09129.Analytic
public import Papers.arxiv_2104_09129.Defs
public import Papers.arxiv_2104_09129.Identities
public import Papers.arxiv_2104_09129.UmbralCalculus

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Compiled-Source Discrepancies in `arXiv:2104.09129`

This module formalizes compiling counterexamples on genuine carriers ($\mathbb{R}$, $\mathbb{C}$,
$\mathbb{Q}$, $\mathbb{Q}[X]$, $\mathbb{Q}\llbracket X \rrbracket$, $\mathbb{C}[X]$) refuting the
literal printed statements of the compiled-source discrepancies in Nabiullah Khan and Saddam Husain,
*Analysis of Bell Based Euler polynomial and their Application* (`arXiv:2104.09129`). Every
counterexample satisfies all standing assumptions of the paper.

## Main declarations

- `Papers.arxiv_2104_09129.erratum_disk_two_pi_complex_singularity`,
  `Papers.arxiv_2104_09129.erratum_disk_two_pi_real_diverges`,
  `Papers.arxiv_2104_09129.erratum_disk_two_pi_higherOrderEuler_real_diverges`: counterexamples
  to the stated convergence radius $|t| < 2\pi$
- `Papers.arxiv_2104_09129.erratum_eq_6_18_missing_exponent`: counterexample to the omitted
  order exponent $\alpha$ in Eq. (6.18)
- `Papers.arxiv_2104_09129.erratum_stirling_egf_power_formal`,
  `Papers.arxiv_2104_09129.erratum_stirling_egf_power_real`: formal and real counterexamples to
  the Stirling generating factor $((e^t - 1)/k!)^k$ in Eqs. (2.6)–(2.7)
- `Papers.arxiv_2104_09129.erratum_eq_3_5_missing_subscript`,
  `Papers.arxiv_2104_09129.erratum_eq_3_5_missing_subscript_complex`: counterexamples to the
  omitted $\mathcal{B}$ subscript in Eq. (3.5)
- `Papers.arxiv_2104_09129.erratum_eq_4_7_unshifted_index`,
  `Papers.arxiv_2104_09129.erratum_eq_4_7_unshifted_index_complex`: counterexamples to the
  constant index $n$ instead of $n - j$ in Eq. (4.7)
- `Papers.arxiv_2104_09129.erratum_eq_6_21_constant_index`,
  `Papers.arxiv_2104_09129.erratum_eq_6_21_constant_index_complex`,
  `Papers.arxiv_2104_09129.erratum_eq_6_21_missing_degree_bound`: counterexamples to the constant
  summand index and omitted degree bound $\deg q \le n$ in Eq. (6.21)
- `Papers.arxiv_2104_09129.erratum_eq_6_24_constant_poly`: counterexample to the constant $x = 0$
  evaluation in Eq. (6.24)
- `Papers.arxiv_2104_09129.erratum_eq_6_27_zero_order`: counterexample at $\mu = 0$ to Eq. (6.27)
- `Papers.arxiv_2104_09129.erratum_eq_6_31_constant_index`,
  `Papers.arxiv_2104_09129.erratum_eq_6_31_constant_index_complex`: counterexamples to the
  constant summand index $n$ in Eq. (6.31)

## Source correspondence

- `main.tex`:
  - `\label{2.4}`, `\label{3.1}`, `\label{3.2}`, `\label{6.18}`, `\label{6.26}` (radius $|t|<2\pi$)
  - `\label{6.18}` (line 528, omitted order exponent `^\alpha`)
  - `\label{2.6}`, `\label{2.7}` (lines 101, 106, `((e^t - 1)/k!)^k`)
  - `\label{3.5}` (line 193, omitted `\mathcal{B}` subscript)
  - `\label{4.7}` (line 318, unshifted index `n`)
  - `\label{6.21}` (line 550, constant index `n` and omitted degree bound `deg q ≤ n`)
  - `\label{6.24}` (line 596, constant `x = 0` evaluation `{_{\mathcal{B}}\mathcal{E}_n}(y)`)
  - `\label{6.27}` (lines 614, 646, zero-order `\mu = 0` case)
  - `\label{6.31}` (lines 668, 678, constant index `n`)

## Formalization notes

- This module collects the Lean 4 counterexamples corresponding to the compiled-source
  discrepancies documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09129

open Finset Filter Topology
open scoped Nat Polynomial PowerSeries

/-! ### 1. Analytic convergence radius `‖t‖ < 2 * π` -/

section RadiusCounterexamples

private lemma abs_bellBasedEuler_one_zero_odd_div_factorial_gt (k : ℕ) :
    3 / Real.pi ^ (2 * k + 2) <
      |bellBasedEuler (1 : ℝ) (2 * k + 1) 0 0| / ((2 * k + 1).factorial : ℝ) := by
  have heul :
      bellBasedEuler (1 : ℝ) (2 * k + 1) 0 0 =
        -(2 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) / (2 * ((k : ℝ) + 1))) *
          (_root_.bernoulli (2 * (k + 1)) : ℝ) := by
    rw [bellBasedEuler_one_zero_right, Polynomial.aeval_euler_zero,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    simp only [eq_ratCast, Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_sub, Rat.cast_pow, Rat.cast_one]
    push_cast
    ring_nf
  have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1)) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * (k + 1)) := pow_le_pow_right₀ one_le_two (by omega)
  have hsub_pos : 0 < (2 : ℝ) ^ (2 * (k + 1)) - 1 := by linarith
  have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hcoeff_pos : 0 < 2 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) / (2 * ((k : ℝ) + 1)) :=
    div_pos (mul_pos two_pos hsub_pos) hk_pos
  have habs :
      |bellBasedEuler (1 : ℝ) (2 * k + 1) 0 0| =
        (2 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) / (2 * ((k : ℝ) + 1))) *
          |(_root_.bernoulli (2 * (k + 1)) : ℝ)| := by
    rw [heul, abs_mul, abs_neg, abs_of_pos hcoeff_pos]
  have hbern := Bernoulli.two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli (n := k + 1) (by omega)
  have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlt :
      (2 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) / (2 * ((k : ℝ) + 1))) *
          (2 * ((2 * (k + 1))! : ℝ) / (2 * Real.pi) ^ (2 * (k + 1))) /
          ((2 * k + 1).factorial : ℝ) <
        |bellBasedEuler (1 : ℝ) (2 * k + 1) 0 0| / ((2 * k + 1).factorial : ℝ) := by
    rw [habs]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hbern hcoeff_pos) hfac_pos
  have hfac_eq :
      ((2 * (k + 1))! : ℝ) = (2 * ((k : ℝ) + 1)) * ((2 * k + 1).factorial : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (k + 1)) := by positivity
  have hpipow_pos : (0 : ℝ) < Real.pi ^ (2 * (k + 1)) := pow_pos Real.pi_pos _
  have hsimp :
      (2 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) / (2 * ((k : ℝ) + 1))) *
          (2 * ((2 * (k + 1))! : ℝ) / (2 * Real.pi) ^ (2 * (k + 1))) /
          ((2 * k + 1).factorial : ℝ) =
        4 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) /
          ((2 : ℝ) ^ (2 * (k + 1)) * Real.pi ^ (2 * (k + 1))) := by
    rw [hfac_eq, mul_pow]
    field_simp [hk_pos.ne', hfac_pos.ne', h2pow_pos.ne', hpipow_pos.ne']
    ring
  have hlow :
      3 / Real.pi ^ (2 * k + 2) ≤
        4 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) /
          ((2 : ℝ) ^ (2 * (k + 1)) * Real.pi ^ (2 * (k + 1))) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega,
      div_le_div_iff₀ hpipow_pos (mul_pos h2pow_pos hpipow_pos)]
    have h4sub : 3 * (2 : ℝ) ^ (2 * (k + 1)) ≤ 4 * ((2 : ℝ) ^ (2 * (k + 1)) - 1) := by
      linarith
    calc
      3 * ((2 : ℝ) ^ (2 * (k + 1)) * Real.pi ^ (2 * (k + 1)))
          = (3 * (2 : ℝ) ^ (2 * (k + 1))) * Real.pi ^ (2 * (k + 1)) := by ring
      _ ≤ (4 * ((2 : ℝ) ^ (2 * (k + 1)) - 1)) * Real.pi ^ (2 * (k + 1)) :=
          mul_le_mul_of_nonneg_right h4sub hpipow_pos.le
  exact hlow.trans_lt (hsimp ▸ hlt)

/-- Complex singularity counterexample to the disk $|t| < 2\pi$: at $t = \pi i$, one has
$\|t\| < 2\pi$, yet $e^t + 1 = 0$ and the complex Bell-based Euler exponential generating series
at $\alpha = 1, x = 0, y = 0$ fails to be summable. -/
theorem erratum_disk_two_pi_complex_singularity :
    ‖Real.pi * Complex.I‖ < 2 * Real.pi ∧
      Complex.exp (Real.pi * Complex.I) + 1 = 0 ∧
      ¬ Summable (fun n : ℕ ↦
        bellBasedEuler (1 : ℂ) n 0 0 * (Real.pi * Complex.I) ^ n / (n.factorial : ℂ)) := by
  have hnorm : ‖Real.pi * Complex.I‖ = Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
      mul_one]
  refine ⟨by rw [hnorm]; linarith [Real.pi_pos], by rw [Complex.exp_pi_mul_I, neg_add_cancel], ?_⟩
  intro hsum
  have htend :
      Tendsto (fun n : ℕ ↦
        ‖bellBasedEuler (1 : ℂ) n 0 0 * (Real.pi * Complex.I) ^ n / (n.factorial : ℂ)‖)
        atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
  have hlt := hN (2 * N + 1) (by omega)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hlt
  have hcast :
      bellBasedEuler (1 : ℂ) (2 * N + 1) 0 0 =
        ((bellBasedEuler (1 : ℝ) (2 * N + 1) 0 0 : ℝ) : ℂ) := by
    simpa using (map_bellBasedEuler Complex.ofRealHom (1 : ℝ) (2 * N + 1) 0 0).symm
  have hterm_norm :
      ‖bellBasedEuler (1 : ℂ) (2 * N + 1) 0 0 * (Real.pi * Complex.I) ^ (2 * N + 1) /
          ((2 * N + 1).factorial : ℂ)‖ =
        (|bellBasedEuler (1 : ℝ) (2 * N + 1) 0 0| / ((2 * N + 1).factorial : ℝ)) *
          Real.pi ^ (2 * N + 1) := by
    rw [hcast, norm_div, norm_mul, norm_pow, hnorm, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, div_mul_eq_mul_div]
  have hgt_pi :
      3 / Real.pi <
        (|bellBasedEuler (1 : ℝ) (2 * N + 1) 0 0| / ((2 * N + 1).factorial : ℝ)) *
          Real.pi ^ (2 * N + 1) := by
    have hlow := abs_bellBasedEuler_one_zero_odd_div_factorial_gt N
    have hmul := mul_lt_mul_of_pos_right hlow (pow_pos Real.pi_pos (2 * N + 1))
    have hpi_eq :
        (3 / Real.pi ^ (2 * N + 2)) * Real.pi ^ (2 * N + 1) = 3 / Real.pi := by
      rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, pow_succ]
      field_simp [Real.pi_ne_zero]
    exact hpi_eq ▸ hmul
  have hhalf : (1 / 2 : ℝ) < 3 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  linarith [hterm_norm, hlt, hgt_pi, hhalf]

/-- Real divergence counterexample inside $|t| < 2\pi$: at $t = 4$, one has $|4| < 2\pi$, yet
the real Bell-based Euler exponential generating series at $\alpha = 1, x = 0, y = 0$ diverges. -/
theorem erratum_disk_two_pi_real_diverges :
    |(4 : ℝ)| < 2 * Real.pi ∧
      ¬ Summable (fun n : ℕ ↦ bellBasedEuler (1 : ℝ) n 0 0 * (4 : ℝ) ^ n / (n.factorial : ℝ)) := by
  refine ⟨by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three], ?_⟩
  intro hsum
  have htend :
      Tendsto (fun n : ℕ ↦
        ‖bellBasedEuler (1 : ℝ) n 0 0 * (4 : ℝ) ^ n / (n.factorial : ℝ)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Metric.ball_mem_nhds 0 one_pos))
  have hlt := hN (2 * N + 1) (by omega)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    at hlt
  have hterm_abs :
      |bellBasedEuler (1 : ℝ) (2 * N + 1) 0 0 * (4 : ℝ) ^ (2 * N + 1) /
          ((2 * N + 1).factorial : ℝ)| =
        (|bellBasedEuler (1 : ℝ) (2 * N + 1) 0 0| / ((2 * N + 1).factorial : ℝ)) *
          (4 : ℝ) ^ (2 * N + 1) := by
    have h4_abs : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
    have hfac_abs : |((2 * N + 1).factorial : ℝ)| = ((2 * N + 1).factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * N + 1)))
    rw [abs_div, abs_mul, abs_pow, h4_abs, hfac_abs, div_mul_eq_mul_div]
  have hlow := mul_lt_mul_of_pos_right (abs_bellBasedEuler_one_zero_odd_div_factorial_gt N)
    (by positivity : (0 : ℝ) < (4 : ℝ) ^ (2 * N + 1))
  have hpow_ge : (1 : ℝ) ≤ (4 / Real.pi) ^ (2 * N) :=
    one_le_pow₀ ((one_le_div Real.pi_pos).mpr Real.pi_lt_four.le)
  have hpi2 : Real.pi ^ 2 < 12 := by
    have hlt2 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hlead : (1 : ℝ) < 12 / Real.pi ^ 2 := by
    rw [one_lt_div (pow_pos Real.pi_pos 2)]
    exact hpi2
  have hrearr :
      (3 / Real.pi ^ (2 * N + 2)) * (4 : ℝ) ^ (2 * N + 1) =
        (12 / Real.pi ^ 2) * (4 / Real.pi) ^ (2 * N) := by
    rw [show 2 * N + 2 = 2 * N + 2 by rfl, pow_add, pow_succ (4 : ℝ), div_pow]
    field_simp [Real.pi_ne_zero]
    ring
  have hge1 : (1 : ℝ) < (3 / Real.pi ^ (2 * N + 2)) * (4 : ℝ) ^ (2 * N + 1) := by
    rw [hrearr]
    calc
      (1 : ℝ) ≤ (4 / Real.pi) ^ (2 * N) := hpow_ge
      _ = 1 * (4 / Real.pi) ^ (2 * N) := (one_mul _).symm
      _ < (12 / Real.pi ^ 2) * (4 / Real.pi) ^ (2 * N) :=
          mul_lt_mul_of_pos_right hlead (by positivity)
  linarith [hterm_abs, hlt, hlow, hge1]

/-- Real divergence counterexample for the higher-order Euler exponential generating series at
$\alpha = 1, x = 0, t = 4$ inside $|t| < 2\pi$. -/
theorem erratum_disk_two_pi_higherOrderEuler_real_diverges :
    |(4 : ℝ)| < 2 * Real.pi ∧
      ¬ Summable (fun n : ℕ ↦ higherOrderEuler (1 : ℝ) n 0 * (4 : ℝ) ^ n / (n.factorial : ℝ)) := by
  have h := erratum_disk_two_pi_real_diverges
  refine ⟨h.1, ?_⟩
  simpa only [bellBasedEuler_zero_right] using h.2

end RadiusCounterexamples

/-! ### 2. Missing order exponent `α` in the umbral-section generating relation -/

section MissingOrderExponent

/-- Counterexample to omitting the order exponent $\alpha$ on $\frac{2}{e^t + 1}$: at
$\alpha = 0, x = 0, y = 0, t = 1$ (inside $|t| < \pi$), the convergent exponential generating
series sums to $1$ and the complex kernel evaluates to $1$, whereas the exponent-free right-hand
side evaluates strictly below $1$. -/
theorem erratum_eq_6_18_missing_exponent :
    |(1 : ℝ)| < Real.pi ∧
      (∑' n : ℕ, bellBasedEuler (0 : ℝ) n 0 0 * (1 : ℝ) ^ n / (n.factorial : ℝ)) = 1 ∧
      bellBasedEulerKernel 0 0 0 1 = 1 ∧
      (2 / (Real.exp 1 + 1)) * Real.exp ((0 : ℝ) * 1 + 0 * (Real.exp 1 - 1)) ≠ 1 := by
  have ht : |(1 : ℝ)| < Real.pi := by
    rw [abs_one]
    linarith [Real.pi_gt_three]
  have htsum := tsum_bellBasedEuler_real (0 : ℝ) 0 0 ht
  have hsum1 : (∑' n : ℕ, bellBasedEuler (0 : ℝ) n 0 0 * (1 : ℝ) ^ n / (n.factorial : ℝ)) = 1 := by
    simpa only [Real.rpow_zero, zero_mul, add_zero, Real.exp_zero, mul_one] using htsum
  have hker : bellBasedEulerKernel 0 0 0 1 = 1 := by
    rw [bellBasedEulerKernel_zero_order]
    simp
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hrhs_lt :
      (2 / (Real.exp 1 + 1)) * Real.exp ((0 : ℝ) * 1 + 0 * (Real.exp 1 - 1)) < 1 := by
    simp only [zero_mul, add_zero, Real.exp_zero, mul_one]
    rw [div_lt_one (by positivity)]
    linarith
  exact ⟨ht, hsum1, hker, hrhs_lt.ne⟩

end MissingOrderExponent

/-! ### 3. Stirling exponential generating factor `((e^t - 1) / k!)^k` vs `(e^t - 1)^k / k!` -/

section StirlingEgfCounterexamples

/-- Formal power series counterexample over $\mathbb{Q}\llbracket X \rrbracket$: at $k = 2, n = 2$,
extracting $2!\,[t^2]\left(\frac{e^t - 1}{2!}\right)^2$ gives $1 / 2 \ne 1 = \mathcal{S}_2(2, 2; 0)
= \mathcal{S}_2(2, 2)$. -/
theorem erratum_stirling_egf_power_formal :
    (Nat.factorial 2 : ℚ) *
        PowerSeries.coeff 2
          (((PowerSeries.exp ℚ - 1) * PowerSeries.C (1 / (Nat.factorial 2 : ℚ))) ^ 2) = 1 / 2 ∧
      stirlingSecondPolyEval 2 2 (0 : ℚ) = 1 ∧
      (Nat.stirlingSecond 2 2 : ℚ) = 1 ∧
      (Nat.factorial 2 : ℚ) *
          PowerSeries.coeff 2
            (((PowerSeries.exp ℚ - 1) * PowerSeries.C (1 / (Nat.factorial 2 : ℚ))) ^ 2) ≠
        stirlingSecondPolyEval 2 2 (0 : ℚ) := by
  have hpow :
      ((PowerSeries.exp ℚ - 1) * PowerSeries.C (1 / (Nat.factorial 2 : ℚ))) ^ 2 =
        PowerSeries.C (((Nat.factorial 2 : ℚ) * (1 / (Nat.factorial 2 : ℚ)) ^ 2)) *
          PowerSeries.stirlingSecondPow ℚ 2 := by
    rw [mul_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      PowerSeries.smul_eq_C_mul, ← map_pow, map_mul]
    ring
  have hlhs :
      (Nat.factorial 2 : ℚ) *
          PowerSeries.coeff 2
            (((PowerSeries.exp ℚ - 1) * PowerSeries.C (1 / (Nat.factorial 2 : ℚ))) ^ 2) =
        1 / 2 := by
    rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_stirlingSecondPow,
      Algebra.algebraMap_self, RingHom.id_apply, Nat.stirlingSecond_self]
    norm_num [Nat.factorial_two]
  have hpoly : stirlingSecondPolyEval 2 2 (0 : ℚ) = 1 := by
    rw [stirlingSecondPolyEval_zero, Nat.stirlingSecond_self, Nat.cast_one]
  have hnum : (Nat.stirlingSecond 2 2 : ℚ) = 1 := by
    rw [Nat.stirlingSecond_self, Nat.cast_one]
  refine ⟨hlhs, hpoly, hnum, ?_⟩
  rw [hlhs, hpoly]
  norm_num

/-- Real analytic counterexample at $k = 2, t = 1$: $\left(\frac{e - 1}{2!}\right)^2 \ne
\frac{(e - 1)^2}{2!}$, and the convergent Stirling generating series does not sum to
$\left(\frac{e - 1}{2!}\right)^2$. -/
theorem erratum_stirling_egf_power_real :
    ((Real.exp 1 - 1) / (Nat.factorial 2 : ℝ)) ^ 2 ≠
      (Real.exp 1 - 1) ^ 2 / (Nat.factorial 2 : ℝ) ∧
      (∑' n : ℕ, (Nat.stirlingSecond n 2 : ℝ) * (1 : ℝ) ^ n / (n.factorial : ℝ)) ≠
        ((Real.exp 1 - 1) / (Nat.factorial 2 : ℝ)) ^ 2 := by
  have hexp_gt : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsq_pos : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp_gt)
  have hlt :
      ((Real.exp 1 - 1) / (Nat.factorial 2 : ℝ)) ^ 2 <
        (Real.exp 1 - 1) ^ 2 / (Nat.factorial 2 : ℝ) := by
    rw [div_pow, Nat.factorial_two]
    norm_num
    linarith
  have htsum :
      (∑' n : ℕ, (Nat.stirlingSecond n 2 : ℝ) * (1 : ℝ) ^ n / (n.factorial : ℝ)) =
        (Real.exp 1 - 1) ^ 2 / (Nat.factorial 2 : ℝ) :=
    (Real.hasSum_stirlingSecond_div_factorial 2 1).tsum_eq
  exact ⟨hlt.ne, by rw [htsum]; exact hlt.ne'⟩

end StirlingEgfCounterexamples

/-! ### 4. Omitted `\mathcal{B}` subscript in the $x$-expansion -/

section MissingSubscriptCounterexamples

/-- Rational counterexample to omitting the $\mathcal{B}$ subscript on the right-hand side of the
$x$-expansion: at $\alpha = 1, n = 2, x = 0, y = 1$,
${}_{\mathcal{B}}\mathcal{E}_2^{(1)}(0; 1) = 1$, whereas replacing
${}_{\mathcal{B}}\mathcal{E}_k^{(1)}(0; y)$ by $\mathcal{E}_k^{(1)}(y)$ yields $0$. -/
theorem erratum_eq_3_5_missing_subscript :
    bellBasedEuler (1 : ℚ) 2 0 1 = 1 ∧
      (∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℚ) * higherOrderEuler (1 : ℚ) k 1 * (0 : ℚ) ^ (2 - k)) = 0 ∧
      bellBasedEuler (1 : ℚ) 2 0 1 ≠
        ∑ k ∈ Finset.range 3,
          (Nat.choose 2 k : ℚ) * higherOrderEuler (1 : ℚ) k 1 * (0 : ℚ) ^ (2 - k) := by
  have hlhs : bellBasedEuler (1 : ℚ) 2 0 1 = 1 := bellBasedEuler_rat_one_two_zero_one
  have hrhs :
      (∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℚ) * higherOrderEuler (1 : ℚ) k 1 * (0 : ℚ) ^ (2 - k)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.sub_zero,
      Nat.sub_self, show 2 - 1 = 1 from rfl, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 1 ≠ 0), pow_zero, mul_zero, add_zero, Nat.cast_one,
      one_mul, mul_one, higherOrderEuler_one, Polynomial.euler_two, map_sub, map_pow,
      Polynomial.aeval_X, one_pow, sub_self]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Complex counterexample to omitting the $\mathcal{B}$ subscript at $\alpha = 1, n = 2, x = 0,
y = 1$. -/
theorem erratum_eq_3_5_missing_subscript_complex :
    bellBasedEuler (1 : ℂ) 2 0 1 ≠
      ∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℂ) * higherOrderEuler (1 : ℂ) k 1 * (0 : ℂ) ^ (2 - k) := by
  have h := erratum_eq_3_5_missing_subscript
  have hC := congrArg (algebraMap ℚ ℂ) h.1
  have hR := congrArg (algebraMap ℚ ℂ) h.2.1
  simp only [map_bellBasedEuler, map_sum, map_mul, map_pow, map_natCast, map_one, map_zero,
    map_higherOrderEuler] at hC hR
  rw [hC, hR]
  exact one_ne_zero

end MissingSubscriptCounterexamples

/-! ### 5. Constant index `n` instead of `n - j` in the Stirling-Pochhammer expansion -/

section UnshiftedIndexCounterexamples

/-- Rational counterexample to keeping constant index $n$ instead of $n - j$ in the
falling-factorial / Stirling-second-kind expansion: at $\alpha = 1, n = 1, x = 1, y = 0$,
${}_{\mathcal{B}}\mathcal{E}_1^{(1)}(1; 0) = 1 / 2$, whereas the unshifted sum evaluates to $-1$. -/
theorem erratum_eq_4_7_unshifted_index :
    bellBasedEuler (1 : ℚ) 1 1 0 = 1 / 2 ∧
      (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1),
        (Nat.choose 1 j : ℚ) * (descPochhammer ℚ k).eval 1 *
          (Nat.stirlingSecond j k : ℚ) * bellBasedEuler (1 : ℚ) 1 0 0) = -1 ∧
      bellBasedEuler (1 : ℚ) 1 1 0 ≠
        ∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1),
          (Nat.choose 1 j : ℚ) * (descPochhammer ℚ k).eval 1 *
            (Nat.stirlingSecond j k : ℚ) * bellBasedEuler (1 : ℚ) 1 0 0 := by
  have hlhs : bellBasedEuler (1 : ℚ) 1 1 0 = 1 / 2 := by
    rw [bellBasedEuler_rat_one_one]
    norm_num
  have h00 : bellBasedEuler (1 : ℚ) 1 0 0 = -1 / 2 := by
    rw [bellBasedEuler_rat_one_one]
    norm_num
  have hrhs :
      (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1),
        (Nat.choose 1 j : ℚ) * (descPochhammer ℚ k).eval 1 *
          (Nat.stirlingSecond j k : ℚ) * bellBasedEuler (1 : ℚ) 1 0 0) = -1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, Finset.sum_range_succ, h00,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, descPochhammer_zero,
      descPochhammer_one, Polynomial.eval_one, Polynomial.eval_X, mul_one, Nat.stirlingSecond_self]
    have hs10 : Nat.stirlingSecond 1 0 = 0 := by decide
    rw [hs10]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Complex infinite-sum counterexample to keeping constant index $n$ instead of $n - j$ in the
falling-factorial / Stirling-second-kind expansion at $\alpha = 1, n = 1, x = 1, y = 0$. -/
theorem erratum_eq_4_7_unshifted_index_complex :
    bellBasedEuler (1 : ℂ) 1 1 0 ≠
      ∑ j ∈ Finset.range 2, ∑' k : ℕ,
        (Nat.choose 1 j : ℂ) * (descPochhammer ℂ k).eval 1 *
          (Nat.stirlingSecond j k : ℂ) * bellBasedEulerZero (1 : ℂ) 0 1 := by
  have h := erratum_eq_4_7_unshifted_index
  have hlhs : bellBasedEuler (1 : ℂ) 1 1 0 = algebraMap ℚ ℂ (1 / 2) := by
    have hq := congrArg (algebraMap ℚ ℂ) h.1
    simpa only [map_bellBasedEuler, map_one, map_zero] using hq
  have hrhs_fin :
      (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1),
        (Nat.choose 1 j : ℂ) * (descPochhammer ℂ k).eval 1 *
          (Nat.stirlingSecond j k : ℂ) * bellBasedEuler (1 : ℂ) 1 0 0) =
        algebraMap ℚ ℂ (-1) := by
    have hq := congrArg (algebraMap ℚ ℂ) h.2.1
    simp only [map_sum, map_mul, map_natCast, map_one, map_zero, map_bellBasedEuler] at hq
    have hdp : ∀ k : ℕ, algebraMap ℚ ℂ ((descPochhammer ℚ k).eval 1) =
        (descPochhammer ℂ k).eval 1 := fun k ↦ by
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
        ← Polynomial.eval_map_algebraMap, descPochhammer_map, map_one]
    simpa only [hdp] using hq
  have htsum :
      (∑ j ∈ Finset.range 2, ∑' k : ℕ,
        (Nat.choose 1 j : ℂ) * (descPochhammer ℂ k).eval 1 *
          (Nat.stirlingSecond j k : ℂ) * bellBasedEulerZero (1 : ℂ) 0 1) =
        ∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range (j + 1),
          (Nat.choose 1 j : ℂ) * (descPochhammer ℂ k).eval 1 *
            (Nat.stirlingSecond j k : ℂ) * bellBasedEuler (1 : ℂ) 1 0 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [bellBasedEuler_zero_left]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.stirlingSecond_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, zero_mul]
  rw [hlhs, htsum, hrhs_fin]
  norm_num

end UnshiftedIndexCounterexamples

/-! ### 6. Constant index and missing degree bound in polynomial expansion -/

section ExpansionCounterexamples

private lemma not_exists_sum_const_bellBasedEulerPoly_one
    {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] (α y : R) :
    ¬ ∃ b : ℕ → R, (1 : R[X]) = ∑ k ∈ Finset.range 2, b k • bellBasedEulerPoly α y 1 := by
  rintro ⟨b, hb⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, ← add_smul] at hb
  have hc1 := congrArg (fun p : R[X] ↦ p.coeff 1) hb
  rw [Polynomial.coeff_one, ite_eq_right one_ne_zero, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, coeff_bellBasedEulerPoly, ite_eq_left le_rfl, Nat.choose_self, Nat.sub_self,
    bellBasedEulerZero_zero, Nat.cast_one, mul_one, mul_one] at hc1
  rw [← hc1, zero_smul] at hb
  exact one_ne_zero hb

/-- Counterexample to keeping constant index $n$ in the order-$1$ Bell-based Euler polynomial
expansion: at $n = 1, y = 0$, the constant polynomial $1 \in \mathbb{Q}[X]$ cannot be written as
$\sum_{k=0}^1 b_k\, {}_{\mathcal{B}}\mathcal{E}_1^{(1)}(X; 0)$. -/
theorem erratum_eq_6_21_constant_index :
    ¬ ∃ b : ℕ → ℚ, (1 : ℚ[X]) = ∑ k ∈ Finset.range 2, b k • bellBasedEulerPoly (1 : ℚ) 0 1 :=
  not_exists_sum_const_bellBasedEulerPoly_one (1 : ℚ) 0

/-- Complex polynomial counterexample to keeping constant index $n$ in the order-$1$ Bell-based
Euler polynomial expansion at $n = 1, y = 0$. -/
theorem erratum_eq_6_21_constant_index_complex :
    ¬ ∃ b : ℕ → ℂ, (1 : ℂ[X]) = ∑ k ∈ Finset.range 2, b k • bellBasedEulerPoly (1 : ℂ) 0 1 :=
  not_exists_sum_const_bellBasedEulerPoly_one (1 : ℂ) 0

/-- Counterexample to omitting the degree bound $\deg q \le n$ in the polynomial expansion
theorem: even with the summand index corrected to $k$, at $n = 1, y = 0$, the quadratic
polynomial $X^2 \in \mathbb{Q}[X]$ cannot lie in the span of
${}_{\mathcal{B}}\mathcal{E}_k^{(1)}(X; 0)$ for $k \le 1$. -/
theorem erratum_eq_6_21_missing_degree_bound :
    ¬ ∃ b : ℕ → ℚ,
      (Polynomial.X ^ 2 : ℚ[X]) = ∑ k ∈ Finset.range 2, b k • bellBasedEulerPoly (1 : ℚ) 0 k := by
  rintro ⟨b, hb⟩
  have hdeg : (Polynomial.X ^ 2 : ℚ[X]).natDegree ≤ 1 := by
    rw [hb]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [natDegree_bellBasedEulerPoly]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.natDegree_X_pow] at hdeg
  omega

end ExpansionCounterexamples

/-! ### 7. Constant `x = 0` evaluation in the umbral definite-integral identity -/

section IntegralCounterexample

private lemma bellBasedEuler_real_one_one (v : ℝ) :
    bellBasedEuler (1 : ℝ) 1 v 1 = v + 1 / 2 := by
  rw [bellBasedEuler_eq_sum_higherOrderEuler_touchard, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
    one_mul, higherOrderEuler_one, Polynomial.euler_zero, Polynomial.euler_one, map_one,
    map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, ← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one, mul_one]
  ring

/-- Counterexample to evaluating the integrand polynomial at $x = 0$ inside the umbral pairing for
$\int_0^z {}_{\mathcal{B}}\mathcal{E}_n(v; y)\,dv$: at $n = 1, y = 1, z = 1$, for the formal
difference-quotient series $S(t) = \frac{e^{zt} - 1}{t}$, the definite integral equals $1$ whereas
$\langle S(t) \mid C({}_{\mathcal{B}}\mathcal{E}_1(0; 1)) \rangle = 1 / 2$. -/
theorem erratum_eq_6_24_constant_poly :
    PowerSeries.X *
        (PowerSeries.mk fun k ↦ (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1)) =
          PowerSeries.rescale (1 : ℝ) (PowerSeries.exp ℝ) - 1 ∧
      (∫ v in (0 : ℝ)..1, bellBasedEuler (1 : ℝ) 1 v 1) = 1 ∧
      umbralFunctional
          (PowerSeries.mk fun k ↦ (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1))
          (Polynomial.C (bellBasedEuler (1 : ℝ) 1 0 1)) = 1 / 2 ∧
      (∫ v in (0 : ℝ)..1, bellBasedEuler (1 : ℝ) 1 v 1) ≠
        umbralFunctional
          (PowerSeries.mk fun k ↦ (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1))
          (Polynomial.C (bellBasedEuler (1 : ℝ) 1 0 1)) := by
  have hS :
      PowerSeries.X *
          (PowerSeries.mk fun k ↦ (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1)) =
        PowerSeries.rescale (1 : ℝ) (PowerSeries.exp ℝ) - 1 := by
    ext n
    cases n with
    | zero =>
      simp [PowerSeries.constantCoeff_exp]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, map_sub,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), sub_zero, eq_ratCast]
      push_cast
      ring
  have hint : (∫ v in (0 : ℝ)..1, bellBasedEuler (1 : ℝ) 1 v 1) = 1 := by
    simp_rw [bellBasedEuler_real_one_one]
    let F : ℝ → ℝ := fun v ↦ v ^ 2 / 2 + v / 2
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (v + 1 / 2) v := fun v _ ↦ by
      have hd := ((hasDerivAt_pow 2 v).div_const 2).add ((hasDerivAt_id v).div_const 2)
      exact hd.congr_deriv (by ring)
    have hcont : IntervalIntegrable (fun v : ℝ ↦ v + 1 / 2) MeasureTheory.volume 0 1 :=
      (continuous_id.add continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    dsimp [F]
    norm_num
  have humbral :
      umbralFunctional
          (PowerSeries.mk fun k ↦ (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1))
          (Polynomial.C (bellBasedEuler (1 : ℝ) 1 0 1)) = 1 / 2 := by
    rw [umbralFunctional_C, bellBasedEuler_real_one_one, zero_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    norm_num
  refine ⟨hS, hint, humbral, ?_⟩
  rw [hint, humbral]
  norm_num

end IntegralCounterexample

/-! ### 8. Zero-order `μ = 0` failure in the multinomial expansion -/

section ZeroOrderMultinomialCounterexample

/-- Counterexample at $\mu = 0$ to the multinomial expansion of
${}_{\mathcal{B}}\mathcal{E}_n^{(\mu)}(y)$: for $\mu = 0, n = 1, y = 1$,
${}_{\mathcal{B}}\mathcal{E}_1^{(0)}(1) = 1$, whereas the index set of length-$0$ tuples summing
to $1$ is empty so any sum over it equals $0$. -/
theorem erratum_eq_6_27_zero_order :
    bellBasedEulerZero ((0 : ℕ) : ℚ) 1 1 = 1 ∧
      Finset.Nat.antidiagonalTuple 0 1 = ∅ ∧
      ∀ F : (Fin 0 → ℕ) → ℚ,
        bellBasedEulerZero ((0 : ℕ) : ℚ) 1 1 ≠
          ∑ l ∈ Finset.Nat.antidiagonalTuple 0 1,
            (Nat.multinomial Finset.univ l : ℚ) * F l := by
  have hlhs : bellBasedEulerZero ((0 : ℕ) : ℚ) 1 1 = 1 := by
    rw [Nat.cast_zero, ← bellBasedEuler_zero_left, bellBasedEuler_zero_order,
      bivariateBell_zero_one, Nat.bell_one, Nat.cast_one]
  refine ⟨hlhs, Finset.Nat.antidiagonalTuple_zero_succ 0, fun F ↦ ?_⟩
  rw [hlhs, Finset.Nat.antidiagonalTuple_zero_succ 0, Finset.sum_empty]
  exact one_ne_zero

end ZeroOrderMultinomialCounterexample

/-! ### 9. Constant index `n` in the higher-order polynomial expansion -/

section HigherOrderExpansionCounterexample

/-- Counterexample to keeping constant index $n$ in the higher-order polynomial expansion theorem:
at $n = 1, \mu = 1, y = 0$, the polynomial $1 \in \mathbb{Q}[X]$ satisfies $\deg(1) \le 1$ yet
cannot be written as $\sum_{k=0}^1 b_k^\mu\, {}_{\mathcal{B}}\mathcal{E}_1^{(\mu)}(X; 0)$. -/
theorem erratum_eq_6_31_constant_index :
    (1 : ℚ[X]).natDegree ≤ 1 ∧
      ¬ ∃ b : ℕ → ℚ,
        (1 : ℚ[X]) = ∑ k ∈ Finset.range 2, b k • bellBasedEulerPoly ((1 : ℕ) : ℚ) 0 1 :=
  ⟨by simp, not_exists_sum_const_bellBasedEulerPoly_one ((1 : ℕ) : ℚ) 0⟩

/-- Complex polynomial counterexample to keeping constant index $n$ in the higher-order
polynomial expansion at $n = 1, \mu = 1, y = 0$. -/
theorem erratum_eq_6_31_constant_index_complex :
    (1 : ℂ[X]).natDegree ≤ 1 ∧
      ¬ ∃ b : ℕ → ℂ,
        (1 : ℂ[X]) = ∑ k ∈ Finset.range 2, b k • bellBasedEulerPoly ((1 : ℕ) : ℂ) 0 1 :=
  ⟨by simp, not_exists_sum_const_bellBasedEulerPoly_one ((1 : ℕ) : ℂ) 0⟩

end HigherOrderExpansionCounterexample

end Papers.arxiv_2104_09129

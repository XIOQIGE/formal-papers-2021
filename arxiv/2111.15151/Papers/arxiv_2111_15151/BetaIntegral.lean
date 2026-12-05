module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Jongkyum Kwon, "On Some Summation Formulas", arXiv:2111.15151v1,
   https://arxiv.org/abs/2111.15151. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2111_15151.Defs
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Beta Integrals, Logarithmic-Power Integrals, and Finite Alternating Sums

This module develops the Beta-function evaluation, factorial-product representation, higher-order
derivative formulas, logarithmic-power integral representation, and finite alternating odd-power
summation identities for the parametric Beta integral
$F_n(x) = \int_0^1 (1 - t^2)^n t^x \, dt$ from Taekyun Kim, Dae San Kim, Hyunseok Lee, and
Jongkyum Kwon, *On Some Summation Formulas* (`arXiv:2111.15151v1`).

## Main declarations

- `Papers.arxiv_2111_15151.paramIntegral_eq_half_beta`,
  `Papers.arxiv_2111_15151.paramIntegral_eq_factorial_div_prod`,
  `Papers.arxiv_2111_15151.paramIntegral_zero`:
  Beta-function and factorial-product evaluations of $F_n(x)$ for $x > -1$ and at $x = 0$
- `Papers.arxiv_2111_15151.integral_one_sub_sq_pow_eq_sum`,
  `Papers.arxiv_2111_15151.centralBinom_mul_sum_odd_inv_eq`:
  integral and central-binomial identities for $\sum_{k=0}^n \binom{n}{k} (-1)^k (2k + 1)^{-1}$
- `Papers.arxiv_2111_15151.iteratedDeriv_paramIntegral_eq_sum`,
  `Papers.arxiv_2111_15151.integral_one_sub_sq_pow_mul_log_pow_mul_rpow`:
  higher-order derivatives $F_n^{(r)}(x)$ as finite alternating sums and as logarithmic-power
  integrals $\int_0^1 (1 - t^2)^n (\log t)^r t^x \, dt$
- `Papers.arxiv_2111_15151.hasDerivAt_paramIntegral`,
  `Papers.arxiv_2111_15151.iteratedDeriv_paramIntegral_eq_mul_iterLogDeriv`:
  differential equation $F_n'(x) = F_n(x) \beta_n(x)$ and general higher-order factorization
  $F_n^{(s)}(x) = F_n(x) f_{n,s}(x)$
- `Papers.arxiv_2111_15151.alternating_odd_pow_sum_eq`,
  `Papers.arxiv_2111_15151.alternating_odd_pow_sum_zero_eq`,
  `Papers.arxiv_2111_15151.deriv_paramIntegral_zero`,
  `Papers.arxiv_2111_15151.deriv_paramIntegral_zero_harmonic`,
  `Papers.arxiv_2111_15151.centralBinom_mul_sum_odd_sq_inv_eq`,
  `Papers.arxiv_2111_15151.centralBinom_mul_sum_odd_sq_inv_eq_harmonic`,
  `Papers.arxiv_2111_15151.iteratedDeriv_two_paramIntegral_zero`,
  `Papers.arxiv_2111_15151.two_mul_centralBinom_mul_sum_odd_cube_inv_eq`:
  finite alternating odd-power summation identities for general order $r \in \mathbb{N}$ and
  explicit specializations at $r = 1$ and $r = 2$

## Source correspondence

- `main.tex` (`arXiv:2111.15151v1`), Section 1: compiled Eq. (5) (`\label{A}`):
  `alternating_odd_pow_sum_zero_eq`
- `main.tex` (`arXiv:2111.15151v1`), Section 2: compiled Eqs. (9)–(11) (`\label{5}`–`\label{7}`),
  Eqs. (14)–(18) (`\label{10}`–`\label{14}`), Eqs. (21)–(25) (`\label{17}`–`\label{21}`), and
  Eqs. (28)–(34) (`\label{24}`–`\label{30}`):
  `integral_one_sub_sq_pow_eq_sum`, `paramIntegral_zero`, `centralBinom_mul_sum_odd_inv_eq`,
  `paramIntegral_eq_half_beta`, `paramIntegral_eq_factorial_div_prod`, `hasDerivAt_paramIntegral`,
  `deriv_paramIntegral_zero`, `centralBinom_mul_sum_odd_sq_inv_eq`,
  `iteratedDeriv_paramIntegral_eq_sum`, `integral_one_sub_sq_pow_mul_log_pow_mul_rpow`,
  `iteratedDeriv_paramIntegral_eq_mul_iterLogDeriv`, `alternating_odd_pow_sum_eq`,
  `iteratedDeriv_two_paramIntegral_zero`, `two_mul_centralBinom_mul_sum_odd_cube_inv_eq`
-/

public section

namespace Papers.arxiv_2111_15151

open Finset

private lemma add_two_mul_cast_add_one_ne_zero {x : ℝ} (hx : -1 < x) (k : ℕ) :
    x + 2 * (k : ℝ) + 1 ≠ 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-! ### Beta Function and Factorial-Product Evaluation of $F_n(x)$ -/

/-- Beta-function evaluation of the parametric integral $F_n(x)$ for $x > -1$:
$\int_0^1 (1 - t^2)^n t^x \, dt = \frac{1}{2} B\!\left(\frac{x + 1}{2}, n + 1\right)$. -/
theorem paramIntegral_eq_half_beta (n : ℕ) {x : ℝ} (hx : -1 < x) :
    paramIntegral n x = (1 / 2 : ℝ) * ProbabilityTheory.beta ((x + 1) / 2) (n + 1) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ ((x + 1) / 2 - 1) * (1 - u) ^ (((n + 1 : ℕ) : ℝ) - 1)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (2 * t) (Set.Ioo 0 1) t := by
    intro t _
    exact ((hasDerivAt_pow 2 t).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    exact (sq_eq_sq₀ hu.1.le hv.1.le).mp huv
  have himage : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩
    · intro hu
      exact ⟨Real.sqrt u,
        ⟨Real.sqrt_pos.mpr hu.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hu.2)⟩,
        Real.sq_sqrt hu.1.le⟩
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj g
  have hlhs : (∫ u in f '' Set.Ioo (0 : ℝ) 1, g u) =
      ProbabilityTheory.beta ((x + 1) / 2) (n + 1) := by
    rw [himage, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simpa [g] using TauCeti.integral_rpow_mul_one_sub_rpow
      (a := (x + 1) / 2) (b := ((n + 1 : ℕ) : ℝ)) (by linarith) (by positivity)
  have hrhs : (∫ t in Set.Ioo (0 : ℝ) 1, |(2 : ℝ) * t| • g (f t)) =
      2 * paramIntegral n x := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ |(2 : ℝ) * t| • g (f t))
        (fun t : ℝ ↦ 2 * ((1 - t ^ 2) ^ n * t ^ x)) (Set.Ioo (0 : ℝ) 1) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hpow1 : (t ^ 2) ^ ((x + 1) / 2 - 1) = t ^ (x - 1) := by
        rw [← Real.rpow_two t, ← Real.rpow_mul ht0.le]
        congr 1
        ring
      have hpow2 : (1 - t ^ 2) ^ (((n + 1 : ℕ) : ℝ) - 1) = (1 - t ^ 2) ^ n := by
        have hexp : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_natCast]
      have hpow3 : t * t ^ (x - 1) = t ^ x := by
        calc
          t * t ^ (x - 1) = t ^ (1 : ℝ) * t ^ (x - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (x - 1)) := (Real.rpow_add ht0 1 (x - 1)).symm
          _ = t ^ x := by rw [add_sub_cancel]
      simp only [smul_eq_mul, f, g, abs_of_pos (by positivity : 0 < (2 : ℝ) * t), hpow1, hpow2]
      calc
        2 * t * (t ^ (x - 1) * (1 - t ^ 2) ^ n) =
            2 * ((1 - t ^ 2) ^ n * (t * t ^ (x - 1))) := by ring
        _ = 2 * ((1 - t ^ 2) ^ n * t ^ x) := by rw [hpow3]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← paramIntegral_def]
  rw [hlhs, hrhs] at himg
  linarith

/-- Closed-form factorial-product evaluation of $F_n(x)$ for $x > -1$:
$\int_0^1 (1 - t^2)^n t^x \, dt = \frac{n! \, 2^n}{\prod_{k=0}^n (x + 2k + 1)}$. -/
theorem paramIntegral_eq_factorial_div_prod (n : ℕ) {x : ℝ} (hx : -1 < x) :
    paramIntegral n x =
      (n.factorial : ℝ) * (2 : ℝ) ^ n / ∏ k ∈ Finset.range (n + 1), (x + 2 * (k : ℝ) + 1) := by
  rw [paramIntegral_eq_half_beta n hx]
  have hbeta : ProbabilityTheory.beta ((x + 1) / 2) (n + 1) =
      (n.factorial : ℝ) / ∏ k ∈ Finset.range (n + 1), ((x + 1) / 2 + (k : ℝ)) := by
    have hb1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hb1, ProbabilityTheory.beta_eq_betaIntegralReal ((x + 1) / 2) ((n + 1 : ℕ) : ℝ)
      (by linarith) (by positivity)]
    let u : ℂ := (((x + 1) / 2 : ℝ) : ℂ)
    have hu : 0 < u.re := by
      rw [Complex.ofReal_re]
      linarith
    have hc : Complex.betaIntegral u (n + 1) =
        (((n.factorial : ℝ) / ∏ k ∈ Finset.range (n + 1), ((x + 1) / 2 + (k : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.betaIntegral_eval_nat_add_one_right hu n]
      push_cast [u]
      rfl
    have hb2 : (((n + 1 : ℕ) : ℝ) : ℂ) = (n : ℂ) + 1 := by
      push_cast
      rfl
    rw [hb2, hc, Complex.ofReal_re]
  have hprod :
      ∏ k ∈ Finset.range (n + 1), (x + 2 * (k : ℝ) + 1) =
        (2 : ℝ) ^ (n + 1) * ∏ k ∈ Finset.range (n + 1), ((x + 1) / 2 + (k : ℝ)) := by
    have h2 : (2 : ℝ) ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), (2 : ℝ) := by simp
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  rw [hbeta, hprod, pow_succ]
  set P : ℝ := ∏ k ∈ Finset.range (n + 1), ((x + 1) / 2 + (k : ℝ))
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  calc
    (1 / 2 : ℝ) * ((n.factorial : ℝ) / P) =
        ((n.factorial : ℝ) / (2 * P)) * ((2 : ℝ) ^ n / (2 : ℝ) ^ n) := by
      rw [div_self h2n]
      ring
    _ = (n.factorial : ℝ) * (2 : ℝ) ^ n / ((2 : ℝ) ^ n * 2 * P) := by ring

private lemma prod_two_mul_add_one_mul_two_pow_mul_factorial (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), (2 * k + 1)) * (2 ^ n * n.factorial) =
      (2 * n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    calc
      ((∏ k ∈ Finset.range (n + 1), (2 * k + 1)) * (2 * (n + 1) + 1)) *
          (2 ^ n * 2 * ((n + 1) * n.factorial))
        = ((∏ k ∈ Finset.range (n + 1), (2 * k + 1)) * (2 ^ n * n.factorial)) *
            (2 * (n + 1)) * (2 * (n + 1) + 1) := by ring
      _ = ((2 * n + 1) + 2) * (((2 * n + 1) + 1) * (2 * n + 1).factorial) := by
          rw [ih, h1, h2]
          ring
      _ = ((2 * n + 1) + 2).factorial := by
          rw [← Nat.factorial_succ (2 * n + 1), ← Nat.factorial_succ ((2 * n + 1) + 1)]
      _ = (2 * (n + 1) + 1).factorial := by ring_nf

/-- Value of $F_n(0)$ in terms of the central binomial coefficient:
$\int_0^1 (1 - t^2)^n \, dt = \frac{2^{2n}}{(2n + 1) \binom{2n}{n}}$. -/
theorem paramIntegral_zero (n : ℕ) :
    paramIntegral n 0 = (2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  have hfact_nat :
      (∏ k ∈ Finset.range (n + 1), (2 * k + 1)) * (2 ^ n * n.factorial) =
        (2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by
    rw [prod_two_mul_add_one_mul_two_pow_mul_factorial]
    have hsub : 2 * n - n = n := by omega
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [hsub] at hch
    rw [Nat.factorial_succ, hch]
  have hfact_real :
      (∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1)) * ((2 : ℝ) ^ n * (n.factorial : ℝ)) =
        (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
    have hcast :
        ((∏ k ∈ Finset.range (n + 1), (2 * k + 1)) * (2 ^ n * n.factorial) : ℝ) =
          ((2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) : ℝ) := by
      exact_mod_cast hfact_nat
    push_cast at hcast
    linarith
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod_rel :
      (∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1)) * (2 : ℝ) ^ n =
        (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) * (n.factorial : ℝ) := by
    apply mul_right_cancel₀ hn_ne
    calc
      (∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1)) * (2 : ℝ) ^ n * (n.factorial : ℝ) =
          (∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1)) *
            ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by ring
      _ = (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) *
            (n.factorial : ℝ) * (n.factorial : ℝ) := hfact_real
  rw [paramIntegral_eq_factorial_div_prod n (by norm_num : (-1 : ℝ) < 0)]
  have hzero_prod :
      (∏ k ∈ Finset.range (n + 1), ((0 : ℝ) + 2 * (k : ℝ) + 1)) =
        ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [zero_add]
  rw [hzero_prod]
  let P : ℝ := ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1)
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
  have hden_ne : (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) ≠ 0 := by
    have hcb : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    positivity
  rw [div_eq_div_iff hP_ne hden_ne]
  calc
    (n.factorial : ℝ) * (2 : ℝ) ^ n * ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) =
        (2 : ℝ) ^ n * ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) * (n.factorial : ℝ)) := by
      ring
    _ = (2 : ℝ) ^ n * (P * (2 : ℝ) ^ n) := by rw [hprod_rel]
    _ = (2 : ℝ) ^ (2 * n) * P := by
      rw [two_mul, pow_add]
      ring

/-- Evaluation of $\int_0^1 (1 - x^2)^n \, dx$ as a finite alternating binomial sum of odd
reciprocals:
$\int_0^1 (1 - x^2)^n \, dx = \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{2k + 1}$. -/
theorem integral_one_sub_sq_pow_eq_sum (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) := by
  have hint : (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ n) = paramIntegral n 0 := by
    rw [paramIntegral_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.rpow_zero, mul_one]
  rw [hint, paramIntegral_eq_sum n (by norm_num : (-1 : ℝ) < 0)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zero_add]

/-- Central-binomial identity for the alternating sum of reciprocal odd integers:
$\binom{2n}{n} \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{2k + 1} = \frac{2^{2n}}{2n + 1}$. -/
theorem centralBinom_mul_sum_odd_inv_eq (n : ℕ) :
    ((2 * n).choose n : ℝ) *
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) =
      (2 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1) := by
  have hsum :
      (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1)) =
        paramIntegral n 0 := by
    rw [paramIntegral_eq_sum n (by norm_num : (-1 : ℝ) < 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zero_add]
  have hcb : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [hsum, paramIntegral_zero n]
  field_simp

/-! ### Higher-Order Derivatives and Logarithmic-Power Integrals -/

/-- Closed-form series expansion for the $r$-th derivative of $F_n(x)$ on $(-1, \infty)$:
$F_n^{(r)}(x) = (-1)^r r! \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(x + 2k + 1)^{r+1}}$. -/
theorem iteratedDeriv_paramIntegral_eq_sum (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv r (paramIntegral n) x =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (x + 2 * (k : ℝ) + 1) ^ (r + 1) := by
  induction r generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul,
      paramIntegral_eq_sum n hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_one]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    let g : ℝ → ℝ := fun y ↦
      (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (y + 2 * (k : ℝ) + 1) ^ (r + 1)
    have hev : iteratedDeriv r (paramIntegral n) =ᶠ[nhds x] g :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ ih hy
    rw [hev.deriv_eq]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt
          (fun y : ℝ ↦ ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (y + 2 * (k : ℝ) + 1) ^ (r + 1))
          (((n.choose k : ℝ) * (-1 : ℝ) ^ k) *
            (-((r + 1 : ℕ) : ℝ) / (x + 2 * (k : ℝ) + 1) ^ (r + 2))) x := by
      intro k _
      have hu : HasDerivAt (fun y : ℝ ↦ y + 2 * (k : ℝ) + 1) 1 x := by
        simpa using ((hasDerivAt_id x).add_const (2 * (k : ℝ))).add_const (1 : ℝ)
      have hux : x + 2 * (k : ℝ) + 1 ≠ 0 := add_two_mul_cast_add_one_ne_zero hx k
      have hinv := (hu.pow (r + 1)).inv (pow_ne_zero (r + 1) hux)
      have hfn_eq :
          (fun y : ℝ ↦ ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (y + 2 * (k : ℝ) + 1) ^ (r + 1)) =
            fun y : ℝ ↦
              ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * ((y + 2 * (k : ℝ) + 1) ^ (r + 1))⁻¹ := by
        ext y
        exact div_eq_mul_inv _ _
      rw [hfn_eq]
      refine (hinv.const_mul ((n.choose k : ℝ) * (-1 : ℝ) ^ k)).congr_deriv ?_
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      field_simp
      ring
    have hsum := HasDerivAt.fun_sum hterm
    have hg := hsum.const_mul ((-1 : ℝ) ^ r * (r.factorial : ℝ))
    rw [hg.deriv]
    have hcoeff :
        (-1 : ℝ) ^ r * (r.factorial : ℝ) * (-((r + 1 : ℕ) : ℝ)) =
          (-1 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) := by
      rw [pow_succ (-1 : ℝ) r, Nat.factorial_succ]
      push_cast
      ring
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hcoeff]
    ring

private lemma tendsto_log_pow_mul_rpow_nhdsGT_zero (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun t : ℝ ↦ (Real.log t) ^ m * t ^ b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (m : ℝ)
    (by linarith : -b < 0)).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.rpow_natCast, ← abs_pow, Real.rpow_neg ht.le, div_inv_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht b)]

private lemma intervalIntegrable_log_pow_mul_rpow (r : ℕ) {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ r * t ^ a) MeasureTheory.volume 0 1 := by
  let ε : ℝ := (a + 1) / 2
  have hε_eq : ε = (a + 1) / 2 := rfl
  have hε : 0 < ε := by linarith
  have ho := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (r : ℝ)
    (by linarith : -ε < 0)).bound zero_lt_one
  rcases Metric.mem_nhdsWithin_iff.mp ho with ⟨u, hu, hsub⟩
  let δ : ℝ := min u (1 / 2)
  have hδ_pos : 0 < δ := lt_min hu (by norm_num)
  have hδ_le : δ ≤ 1 := (min_le_right u (1 / 2)).trans (by norm_num)
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - ε)) MeasureTheory.volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - ε)
  have hpow_on : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (a - ε)) (Set.Ioo 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_pos.le).mp hpow_int
  have hcont_left : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ r * t ^ a) (Set.Ioo 0 δ) := by
    refine ContinuousOn.mul
      ((Real.continuousOn_log.mono fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) δ) ↦ ne_of_gt ht.1).pow r)
      (ContinuousOn.rpow_const continuousOn_id fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) δ) ↦
        Or.inl (ne_of_gt ht.1))
  have hint_left : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ r * t ^ a)
      MeasureTheory.volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_pos.le]
    refine hpow_on.mono' (hcont_left.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hdist : dist t 0 < u := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 (min_le_left u (1 / 2))
    have hbound : ‖|Real.log t| ^ (r : ℝ)‖ ≤ 1 * ‖t ^ (-ε)‖ :=
      hsub ⟨Metric.mem_ball.mpr hdist, ht.1⟩
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_natCast, ← abs_pow,
      Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at hbound
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 a)]
    calc
      |(Real.log t) ^ r| * t ^ a ≤ t ^ (-ε) * t ^ a :=
        mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg ht.1.le a)
      _ = t ^ (a - ε) := by
        rw [← Real.rpow_add ht.1, neg_add_eq_sub]
  have hcont_right :
      ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ r * t ^ a) (Set.uIcc δ 1) := by
    rw [Set.uIcc_of_le hδ_le]
    refine ContinuousOn.mul
      ((Real.continuousOn_log.mono fun (t : ℝ) (ht : t ∈ Set.Icc δ 1) ↦
        ne_of_gt (lt_of_lt_of_le hδ_pos ht.1)).pow r)
      (ContinuousOn.rpow_const continuousOn_id fun (t : ℝ) (ht : t ∈ Set.Icc δ 1) ↦
        Or.inl (ne_of_gt (lt_of_lt_of_le hδ_pos ht.1)))
  exact hint_left.trans hcont_right.intervalIntegrable

private lemma integral_log_pow_mul_rpow (r : ℕ) {a : ℝ} (ha : -1 < a) :
    (∫ t in (0 : ℝ)..1, (Real.log t) ^ r * t ^ a) =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) / (a + 1) ^ (r + 1) := by
  induction r with
  | zero =>
    have hfn : (fun t : ℝ ↦ (Real.log t) ^ 0 * t ^ a) = fun t : ℝ ↦ t ^ a := by
      ext t
      simp
    rw [hfn, integral_rpow (Or.inl ha), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    simp
  | succ r ih =>
    let F : ℝ → ℝ := fun t ↦ (Real.log t) ^ (r + 1) * t ^ (a + 1) / (a + 1)
    let f' : ℝ → ℝ := fun t ↦
      (((r + 1 : ℕ) : ℝ) / (a + 1)) * ((Real.log t) ^ r * t ^ a) +
        (Real.log t) ^ (r + 1) * t ^ a
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f' t) t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have ha1 : a + 1 ≠ 0 := by linarith
      have h1 : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (r + 1))
          (((r + 1 : ℕ) : ℝ) * (Real.log t) ^ r * t⁻¹) t :=
        (Real.hasDerivAt_log ht0).pow (r + 1)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (a + 1)) ((a + 1) * t ^ (a + 1 - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0)
      have hF : HasDerivAt F
          ((((r + 1 : ℕ) : ℝ) * (Real.log t) ^ r * t⁻¹ * t ^ (a + 1) +
            (Real.log t) ^ (r + 1) * ((a + 1) * t ^ (a + 1 - 1))) / (a + 1)) t :=
        (h1.mul h2).div_const (a + 1)
      refine hF.congr_deriv ?_
      have ht_pow : t⁻¹ * t ^ (a + 1) = t ^ a := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht.1]
        congr 1
        ring
      have ha_sub : a + 1 - 1 = a := add_sub_cancel_right a 1
      rw [mul_assoc _ t⁻¹ (t ^ (a + 1)), ht_pow, ha_sub]
      dsimp only [f']
      field_simp
    have hint_f' : IntervalIntegrable f' MeasureTheory.volume 0 1 :=
      ((intervalIntegrable_log_pow_mul_rpow r ha).const_mul (((r + 1 : ℕ) : ℝ) / (a + 1))).add
        (intervalIntegrable_log_pow_mul_rpow (r + 1) ha)
    have h0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hlim :=
        (tendsto_log_pow_mul_rpow_nhdsGT_zero (r + 1) (by linarith : 0 < a + 1)).div_const (a + 1)
      simpa [F] using hlim
    have h1 : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hcont : ContinuousAt F 1 := by
        refine ContinuousAt.div_const (ContinuousAt.mul ?_ ?_) (a + 1)
        · exact (Real.continuousAt_log one_ne_zero).pow (r + 1)
        · exact Real.continuousAt_rpow_const 1 (a + 1) (Or.inl one_ne_zero)
      have hF1 : F 1 = 0 := by simp [F]
      rw [← hF1]
      exact hcont.continuousWithinAt.tendsto
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      zero_lt_one hderiv hint_f' h0 h1
    rw [sub_zero] at hftc
    have hlin : (∫ t in (0 : ℝ)..1, f' t) =
        (((r + 1 : ℕ) : ℝ) / (a + 1)) * (∫ t in (0 : ℝ)..1, (Real.log t) ^ r * t ^ a) +
          ∫ t in (0 : ℝ)..1, (Real.log t) ^ (r + 1) * t ^ a := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_log_pow_mul_rpow r ha).const_mul _)
        (intervalIntegrable_log_pow_mul_rpow (r + 1) ha),
        intervalIntegral.integral_const_mul]
    rw [hlin, ih] at hftc
    have hstep :
        (∫ t in (0 : ℝ)..1, (Real.log t) ^ (r + 1) * t ^ a) =
          -((((r + 1 : ℕ) : ℝ) / (a + 1)) *
            ((-1 : ℝ) ^ r * (r.factorial : ℝ) / (a + 1) ^ (r + 1))) := by
      linarith
    rw [hstep, pow_succ (-1 : ℝ) r, Nat.factorial_succ, pow_succ (a + 1) (r + 1),
      div_mul_div_comm, ← neg_div]
    congr 1 <;> · push_cast; ring

/-- Logarithmic-power integral evaluation for $x > -1$ and $r \in \mathbb{N}$:
$\int_0^1 (1 - t^2)^n (\log t)^r t^x \, dt =
(-1)^r r! \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(x + 2k + 1)^{r+1}}$. -/
theorem integral_one_sub_sq_pow_mul_log_pow_mul_rpow (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n * (Real.log t) ^ r * t ^ x =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (x + 2 * (k : ℝ) + 1) ^ (r + 1) := by
  have hcongr :
      Set.EqOn (fun t : ℝ ↦ (1 - t ^ 2) ^ n * (Real.log t) ^ r * t ^ x)
        (fun t : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * ((Real.log t) ^ r * t ^ (x + 2 * (k : ℝ))))
        (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_nonneg : 0 ≤ t := ht.1
    rw [sub_eq_neg_add, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-t ^ 2) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    have hrpow : t ^ (2 * k) * t ^ x = t ^ (x + 2 * (k : ℝ)) := by
      rcases lt_or_eq_of_le ht_nonneg with ht_pos | rfl
      · rw [← Real.rpow_natCast t (2 * k), ← Real.rpow_add ht_pos]
        congr 1
        push_cast
        ring
      · cases k with
        | zero => simp
        | succ m =>
          have hzp : (0 : ℝ) ^ (2 * (m + 1)) = 0 := zero_pow (by positivity)
          have hexp : x + 2 * ((m + 1 : ℕ) : ℝ) ≠ 0 := by
            push_cast
            linarith
          rw [hzp, zero_mul, Real.zero_rpow hexp]
    rw [one_pow, mul_one, hpow]
    calc
      ((-1 : ℝ) ^ k * t ^ (2 * k) * (n.choose k : ℝ)) * (Real.log t) ^ r * t ^ x =
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * ((Real.log t) ^ r * (t ^ (2 * k) * t ^ x)) := by
        ring
      _ = ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * ((Real.log t) ^ r * t ^ (x + 2 * (k : ℝ))) := by
        rw [hrpow]
  rw [intervalIntegral.integral_congr hcongr]
  have hint :
      ∀ k ∈ Finset.range (n + 1),
        IntervalIntegrable
          (fun t : ℝ ↦
            ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * ((Real.log t) ^ r * t ^ (x + 2 * (k : ℝ))))
          MeasureTheory.volume 0 1 := by
    intro k _
    have hk_gt : -1 < x + 2 * (k : ℝ) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact (intervalIntegrable_log_pow_mul_rpow r hk_gt).const_mul _
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_gt : -1 < x + 2 * (k : ℝ) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [intervalIntegral.integral_const_mul, integral_log_pow_mul_rpow r hk_gt]
  ring

/-! ### Differential Equation and Finite Alternating Odd-Power Summation Formulas -/

private lemma hasDerivAt_prod_inv (m : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun y : ℝ ↦ ∏ k ∈ Finset.range m, (y + 2 * (k : ℝ) + 1)⁻¹)
      (-(∏ k ∈ Finset.range m, (x + 2 * (k : ℝ) + 1)⁻¹) *
        ∑ k ∈ Finset.range m, (x + 2 * (k : ℝ) + 1)⁻¹) x := by
  induction m with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    have hfn :
        (fun y : ℝ ↦ ∏ k ∈ Finset.range (m + 1), (y + 2 * (k : ℝ) + 1)⁻¹) =
          fun y : ℝ ↦
            (∏ k ∈ Finset.range m, (y + 2 * (k : ℝ) + 1)⁻¹) * (y + 2 * (m : ℝ) + 1)⁻¹ := by
      ext y
      exact Finset.prod_range_succ _ m
    rw [hfn]
    have hu : HasDerivAt (fun y : ℝ ↦ y + 2 * (m : ℝ) + 1) 1 x := by
      simpa using ((hasDerivAt_id x).add_const (2 * (m : ℝ))).add_const (1 : ℝ)
    have hux : x + 2 * (m : ℝ) + 1 ≠ 0 := add_two_mul_cast_add_one_ne_zero hx m
    have hinv := hu.inv hux
    refine (ih.mul hinv).congr_deriv ?_
    simp only [Pi.inv_apply]
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    field_simp
    ring

/-- First-order logarithmic-derivative relation for $F_n(x)$ on $(-1, \infty)$:
$F_n'(x) = F_n(x) \beta_n(x)$. -/
theorem hasDerivAt_paramIntegral (n : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (paramIntegral n) (paramIntegral n x * betaFn n x) x := by
  let c : ℝ := (n.factorial : ℝ) * (2 : ℝ) ^ n
  let Q : ℝ → ℝ := fun y ↦ ∏ k ∈ Finset.range (n + 1), (y + 2 * (k : ℝ) + 1)⁻¹
  have hQ : HasDerivAt Q (Q x * betaFn n x) x := by
    convert hasDerivAt_prod_inv (n + 1) hx using 1
    rw [betaFn_def]
    ring
  have hcQ : HasDerivAt (fun y : ℝ ↦ c * Q y) ((c * Q x) * betaFn n x) x := by
    simpa [mul_assoc] using hQ.const_mul c
  have hval : ∀ {y : ℝ}, -1 < y → c * Q y = paramIntegral n y := by
    intro y hy
    rw [paramIntegral_eq_factorial_div_prod n hy, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  have hev : (fun y : ℝ ↦ c * Q y) =ᶠ[nhds x] paramIntegral n :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hval hy
  rw [← hval hx]
  exact hcQ.congr_of_eventuallyEq hev.symm

/-- General higher-order derivative factorization for $F_n(x)$ on $(-1, \infty)$:
$F_n^{(s)}(x) = F_n(x) f_{n,s}(x)$ for every $s \in \mathbb{N}$. -/
theorem iteratedDeriv_paramIntegral_eq_mul_iterLogDeriv (n s : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv s (paramIntegral n) x = paramIntegral n x * iterLogDeriv n s x := by
  induction s generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, iterLogDeriv_zero, mul_one]
  | succ s ih =>
    rw [iteratedDeriv_succ]
    have hev :
        iteratedDeriv s (paramIntegral n) =ᶠ[nhds x]
          fun y : ℝ ↦ paramIntegral n y * iterLogDeriv n s y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ ih hy
    rw [hev.deriv_eq]
    have hF := hasDerivAt_paramIntegral n hx
    have hf := (differentiableAt_iterLogDeriv n s hx).hasDerivAt
    have hmul :
        HasDerivAt (fun y : ℝ ↦ paramIntegral n y * iterLogDeriv n s y)
          (paramIntegral n x * betaFn n x * iterLogDeriv n s x +
            paramIntegral n x * deriv (iterLogDeriv n s) x) x :=
      hF.mul hf
    rw [hmul.deriv, iterLogDeriv_succ]
    ring

/-- Finite alternating odd-power summation identity with real shift $x > -1$:
$(-1)^r r! \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(x + 2k + 1)^{r+1}} =
\frac{n! \, 2^n}{\prod_{k=0}^n (x + 2k + 1)} f_{n,r}(x)$. -/
theorem alternating_odd_pow_sum_eq (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (x + 2 * (k : ℝ) + 1) ^ (r + 1) =
      ((n.factorial : ℝ) * (2 : ℝ) ^ n /
        ∏ k ∈ Finset.range (n + 1), (x + 2 * (k : ℝ) + 1)) * iterLogDeriv n r x := by
  rw [← iteratedDeriv_paramIntegral_eq_sum n r hx,
    iteratedDeriv_paramIntegral_eq_mul_iterLogDeriv n r hx,
    paramIntegral_eq_factorial_div_prod n hx]

/-- Finite alternating odd-power summation identity at $x = 0$:
$(-1)^r r! \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(2k + 1)^{r+1}} =
\frac{2^{2n}}{(2n + 1) \binom{2n}{n}} f_{n,r}(0)$. -/
theorem alternating_odd_pow_sum_zero_eq (n r : ℕ) :
    (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ (r + 1) =
      ((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        iterLogDeriv n r 0 := by
  have h := alternating_odd_pow_sum_eq n r (by norm_num : (-1 : ℝ) < 0)
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / ((0 : ℝ) + 2 * (k : ℝ) + 1) ^ (r + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ (r + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zero_add]
  have hpref :
      ((n.factorial : ℝ) * (2 : ℝ) ^ n /
        ∏ k ∈ Finset.range (n + 1), ((0 : ℝ) + 2 * (k : ℝ) + 1)) =
      (2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
    rw [← paramIntegral_eq_factorial_div_prod n (by norm_num : (-1 : ℝ) < 0), paramIntegral_zero n]
  rw [hsum, hpref] at h
  exact h

/-- First derivative of $F_n$ at $x = 0$ in terms of generalized harmonic numbers:
$F_n'(0) = -\frac{2^{2n}}{(2n + 1) \binom{2n}{n}}
\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)$. -/
theorem deriv_paramIntegral_zero (n : ℕ) :
    deriv (paramIntegral n) 0 =
      -((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) := by
  rw [(hasDerivAt_paramIntegral n (by norm_num : (-1 : ℝ) < 0)).deriv,
    paramIntegral_zero n, betaFn_zero_point n]
  ring

/-- First derivative of $F_n$ at $x = 0$ in terms of classical rational harmonic numbers:
$F_n'(0) = -\frac{2^{2n}}{(2n + 1) \binom{2n}{n}}
\left(H_{2n+1} - \frac{1}{2} H_n\right)$. -/
theorem deriv_paramIntegral_zero_harmonic (n : ℕ) :
    deriv (paramIntegral n) 0 =
      -((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        ((harmonic (2 * n + 1) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ)) := by
  rw [deriv_paramIntegral_zero n, Harmonic.genHarmonic_one, Harmonic.genHarmonic_one]

/-- Central-binomial identity for the alternating sum of reciprocal odd squares:
$\binom{2n}{n} \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(2k + 1)^2} =
\frac{2^{2n}}{2n + 1} \left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)$. -/
theorem centralBinom_mul_sum_odd_sq_inv_eq (n : ℕ) :
    ((2 * n).choose n : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ 2 =
      ((2 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1)) *
        (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) := by
  have h := alternating_odd_pow_sum_zero_eq n 1
  rw [iterLogDeriv_one n 0, betaFn_zero_point n] at h
  have hcb : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ 2) =
      ((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        (Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) := by
    linarith
  rw [hsum]
  field_simp

/-- Central-binomial identity for the alternating sum of reciprocal odd squares in terms of
classical rational harmonic numbers:
$\binom{2n}{n} \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(2k + 1)^2} =
\frac{2^{2n}}{2n + 1} \left(H_{2n+1} - \frac{1}{2} H_n\right)$. -/
theorem centralBinom_mul_sum_odd_sq_inv_eq_harmonic (n : ℕ) :
    ((2 * n).choose n : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ 2 =
      ((2 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1)) *
        ((harmonic (2 * n + 1) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ)) := by
  rw [centralBinom_mul_sum_odd_sq_inv_eq n, Harmonic.genHarmonic_one, Harmonic.genHarmonic_one]

/-- Second derivative of $F_n$ at $x = 0$ in terms of generalized harmonic numbers:
$F_n''(0) = \frac{2^{2n}}{(2n + 1) \binom{2n}{n}}
\left\{\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)^2 +
\left(H_{2n+1, 2} - \frac{1}{2^2} H_{n, 2}\right)\right\}$. -/
theorem iteratedDeriv_two_paramIntegral_zero (n : ℕ) :
    iteratedDeriv 2 (paramIntegral n) 0 =
      ((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        ((Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 2 +
          (Harmonic.genHarmonic (2 * n + 1) 2 -
            (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2)) := by
  rw [iteratedDeriv_paramIntegral_eq_mul_iterLogDeriv n 2 (by norm_num : (-1 : ℝ) < 0),
    paramIntegral_zero n, iterLogDeriv_two_zero n]

/-- Central-binomial identity for twice the alternating sum of reciprocal odd cubes:
$2 \binom{2n}{n} \sum_{k=0}^n \frac{\binom{n}{k} (-1)^k}{(2k + 1)^3} =
\frac{2^{2n}}{2n + 1} \left\{\left(H_{2n+1, 1} - \frac{1}{2} H_{n, 1}\right)^2 +
\left(H_{2n+1, 2} - \frac{1}{2^2} H_{n, 2}\right)\right\}$. -/
theorem two_mul_centralBinom_mul_sum_odd_cube_inv_eq (n : ℕ) :
    2 * ((2 * n).choose n : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ 3 =
      ((2 : ℝ) ^ (2 * n) / (2 * (n : ℝ) + 1)) *
        ((Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 2 +
          (Harmonic.genHarmonic (2 * n + 1) 2 -
            (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2)) := by
  have h := alternating_odd_pow_sum_zero_eq n 2
  rw [iterLogDeriv_two_zero n] at h
  have hcb : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hcoeff : (-1 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hcoeff] at h
  have hsum :
      2 * (∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k) / (2 * (k : ℝ) + 1) ^ 3) =
      ((2 : ℝ) ^ (2 * n) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) *
        ((Harmonic.genHarmonic (2 * n + 1) 1 - (1 / 2 : ℝ) * Harmonic.genHarmonic n 1) ^ 2 +
          (Harmonic.genHarmonic (2 * n + 1) 2 -
            (1 / 2 ^ 2 : ℝ) * Harmonic.genHarmonic n 2)) := by
    simpa [Nat.succ_eq_add_one] using h
  rw [mul_assoc 2 ((2 * n).choose n : ℝ), mul_comm ((2 * n).choose n : ℝ), ← mul_assoc 2, hsum]
  field_simp

end Papers.arxiv_2111_15151

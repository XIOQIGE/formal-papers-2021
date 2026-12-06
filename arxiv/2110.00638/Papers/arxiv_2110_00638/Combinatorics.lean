module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638v1,
   https://arxiv.org/abs/2110.00638v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial, Trigonometric, and Complex-Logarithm Identities

This module formalizes the trigonometric, combinatorial, and complex-logarithmic identities
supporting the closed-form evaluation of the generalized Dirichlet integrals
$$I(m, n) := \int_{0}^{\infty} \frac{\sin^{n} x}{x^{m}} \, \mathrm{d}x$$
in Cyril Belardinelli, *A short study of generalized Dirichlet Integrals via tempered
distributions*, `arXiv:2110.00638v1`.

## Contents

1. **Euler binomial expansion** of $\sin^n x$ (`sin_pow_eq_sum_exp`) and damped exponential
   products (`sin_pow_mul_exp_neg_eq_sum`).
2. **Appendix B alternating binomial identities** proved via repeated differentiation of
   $(1 - X)^n$ (`sum_neg_one_pow_choose_mul_descFactorial_eq_zero`,
   `sum_neg_one_pow_choose_mul_pow_eq_zero`,
   `sum_neg_one_pow_choose_mul_sub_two_mul_pow_eq_zero`, `sum_neg_one_pow_choose_eq_zero`).
3. **Complex logarithm on the imaginary axis** (`complex_log_I_mul_real`,
   `complex_log_I_mul_two_mul_sub`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Finset BigOperators

/-! ### 1. Euler Binomial Expansion of $\sin^n x$ -/

private lemma complex_sin_ofReal_eq_exp (x : ℝ) :
    (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ))) /
        (2 * Complex.I) := by
  have h1 : Complex.exp (Complex.I * (x : ℂ)) = Real.cos x + Real.sin x * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (x : ℂ)) = Real.cos x - Real.sin x * Complex.I := by
    have hneg : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h2]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Euler binomial expansion of $\sin^n x$ (`arXiv:2110.00638v1`, Eq. `(2.4)`):
$$\sin^n x = \frac{1}{(2i)^n} \sum_{l=0}^{n} \binom{n}{l} (-1)^l \mathrm{e}^{-ix(2l - n)}.$$ -/
theorem sin_pow_eq_sum_exp (n : ℕ) (x : ℝ) :
    ((Real.sin x : ℂ) ^ n) =
      (1 / (2 * Complex.I) ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
            Complex.exp (-Complex.I * (x : ℂ) * (2 * (l : ℂ) - (n : ℂ))) := by
  rw [complex_sin_ofReal_eq_exp, div_pow, one_div, inv_mul_eq_div]
  congr 1
  have hsub :
      Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
        (-Complex.exp (-Complex.I * (x : ℂ))) + Complex.exp (Complex.I * (x : ℂ)) := by ring
  rw [hsub, add_pow]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hneg_pow :
      (-Complex.exp (-Complex.I * (x : ℂ))) ^ l =
        (-1 : ℂ) ^ l * Complex.exp (-Complex.I * (x : ℂ) * (l : ℂ)) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    ring_nf
  have hpos_pow :
      Complex.exp (Complex.I * (x : ℂ)) ^ (n - l) =
        Complex.exp (Complex.I * (x : ℂ) * ((n - l : ℕ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    ring_nf
  rw [hneg_pow, hpos_pow, Nat.cast_sub hle]
  have hexp_mul :
      Complex.exp (-Complex.I * (x : ℂ) * (l : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ) * ((n : ℂ) - (l : ℂ))) =
        Complex.exp (-Complex.I * (x : ℂ) * (2 * (l : ℂ) - (n : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    (-1 : ℂ) ^ l * Complex.exp (-Complex.I * (x : ℂ) * (l : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * ((n : ℂ) - (l : ℂ))) * (Nat.choose n l : ℂ)
      = (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
          (Complex.exp (-Complex.I * (x : ℂ) * (l : ℂ)) *
            Complex.exp (Complex.I * (x : ℂ) * ((n : ℂ) - (l : ℂ)))) := by ring
    _ = (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
          Complex.exp (-Complex.I * (x : ℂ) * (2 * (l : ℂ) - (n : ℂ))) := by rw [hexp_mul]

/-- Variant of `sin_pow_eq_sum_exp` written with exponent $ix(n - 2l)$. -/
theorem sin_pow_eq_sum_exp_sub (n : ℕ) (x : ℝ) :
    ((Real.sin x : ℂ) ^ n) =
      (1 / (2 * Complex.I) ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
            Complex.exp (Complex.I * (x : ℂ) * ((n : ℂ) - 2 * (l : ℂ))) := by
  rw [sin_pow_eq_sum_exp]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  ring

/-- Damped expansion for $\sin^n x \, \mathrm{e}^{-\varepsilon x}$ with wavevector
$k = 2l - n - i\varepsilon$ (`arXiv:2110.00638v1`, Eq. `(2.5)`). -/
theorem sin_pow_mul_exp_neg_eq_sum (n : ℕ) (ε x : ℝ) :
    ((Real.sin x : ℂ) ^ n) * Complex.exp (-(ε : ℂ) * (x : ℂ)) =
      (1 / (2 * Complex.I) ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
            Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) := by
  rw [sin_pow_eq_sum_exp, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  calc
    -Complex.I * (x : ℂ) * (2 * (l : ℂ) - (n : ℂ)) + -(ε : ℂ) * (x : ℂ)
      = -Complex.I * (2 * (l : ℂ) - (n : ℂ)) * (x : ℂ) +
          (Complex.I * Complex.I) * (ε : ℂ) * (x : ℂ) := by
          rw [Complex.I_mul_I]
          ring
    _ = -Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ) := by ring

/-! ### 2. Appendix B Alternating Binomial Sum Identities -/

private lemma one_sub_X_pow_eq_sum (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ n) =
      ∑ l ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ)) * Polynomial.X ^ l := by
  have h1 : (1 - Polynomial.X : Polynomial ℂ) = (-Polynomial.X) + 1 := by ring
  rw [h1, add_pow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul, Polynomial.C_pow,
    Polynomial.C_neg, map_one, ← Polynomial.C_eq_natCast]
  ring

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (Polynomial.derivative^[k]) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.derivative^[k]) (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]

private lemma iterate_derivative_one_sub_X_pow (n k : ℕ) :
    (Polynomial.derivative^[k]) ((1 - Polynomial.X : Polynomial ℂ) ^ n) =
      Polynomial.C ((-1 : ℂ) ^ k * (Nat.descFactorial n k : ℂ)) *
        (1 - Polynomial.X : Polynomial ℂ) ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
    have hpow :
        Polynomial.derivative ((1 - Polynomial.X : Polynomial ℂ) ^ (n - k)) =
          Polynomial.C (-((n - k : ℕ) : ℂ)) *
            (1 - Polynomial.X : Polynomial ℂ) ^ (n - (k + 1)) := by
      cases hnk : n - k with
      | zero =>
        have hnk1 : n - (k + 1) = 0 := by omega
        simp [hnk1]
      | succ d =>
        have hnk1 : n - (k + 1) = d := by omega
        rw [hnk1, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_one, Polynomial.derivative_X]
        simp only [Nat.cast_add, Nat.cast_one, zero_sub, mul_neg, mul_one, Nat.add_sub_cancel]
        rw [← neg_mul, ← Polynomial.C_neg]
    rw [hpow, ← mul_assoc, ← Polynomial.C_mul, Nat.descFactorial_succ, Nat.cast_mul]
    congr 2
    rw [pow_succ]
    ring

/-- Alternating binomial sum weighted by falling factorials vanishes for $k < n$, proved via
$k$-fold differentiation of $(1 - X)^n$ at $X = 1$ (`arXiv:2110.00638v1`, Appendix B). -/
theorem sum_neg_one_pow_choose_mul_descFactorial_eq_zero {n k : ℕ} (hkn : k < n) :
    ∑ l ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Nat.descFactorial l k : ℂ) = 0 := by
  have hpoly :
      (Polynomial.derivative^[k]) ((1 - Polynomial.X : Polynomial ℂ) ^ n) =
        ∑ l ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Nat.descFactorial l k : ℂ)) *
            Polynomial.X ^ (l - k) := by
    rw [one_sub_X_pow_eq_sum, iterate_derivative_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
      ← mul_assoc, ← Polynomial.C_mul]
  have heval := congrArg (Polynomial.evalRingHom (1 : ℂ)) hpoly
  rw [map_sum] at heval
  simp only [Polynomial.coe_evalRingHom, iterate_derivative_one_sub_X_pow] at heval
  have hnk : n - k ≠ 0 := Nat.sub_ne_zero_of_lt hkn
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow hnk, mul_zero,
    one_pow, mul_one] at heval
  exact heval.symm

private lemma descFactorial_cast_mul_self (l k : ℕ) :
    (Nat.descFactorial l k : ℂ) * (l : ℂ) =
      (Nat.descFactorial l (k + 1) : ℂ) + (k : ℂ) * (Nat.descFactorial l k : ℂ) := by
  by_cases hkl : k ≤ l
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkl]
    ring
  · have hlt : l < k := Nat.lt_of_not_ge hkl
    have hlt1 : l < k + 1 := Nat.lt_succ_of_lt hlt
    rw [Nat.descFactorial_of_lt hlt, Nat.descFactorial_of_lt hlt1]
    simp

private lemma exists_coeff_pow_eq_descFactorial_add (k : ℕ) :
    ∃ c : ℕ → ℂ, (∀ j, k ≤ j → c j = 0) ∧ ∀ l : ℕ,
      (l : ℂ) ^ k = (Nat.descFactorial l k : ℂ) + ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ j := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun l ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨c, hc_zero, hc⟩ := ih
    let c' : ℕ → ℂ := fun j ↦
      (if j = k then (k : ℂ) else 0) - (k : ℂ) * c j + (if 0 < j then c (j - 1) else 0)
    refine ⟨c', fun j hj ↦ ?_, fun l ↦ ?_⟩
    · have hne : j ≠ k := by omega
      have hjk : k ≤ j := by omega
      have hj1 : k ≤ j - 1 := by omega
      simp only [c', hne, ↓reduceIte, hc_zero j hjk, mul_zero, sub_zero, zero_add]
      split_ifs
      · exact hc_zero (j - 1) hj1
      · rfl
    · have hstep :
          (l : ℂ) ^ (k + 1) =
            (Nat.descFactorial l (k + 1) : ℂ) + (k : ℂ) * (Nat.descFactorial l k : ℂ) +
              ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ (j + 1) := by
        calc
          (l : ℂ) ^ (k + 1) = (l : ℂ) ^ k * (l : ℂ) := by ring
          _ = ((Nat.descFactorial l k : ℂ) + ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ j) *
                (l : ℂ) := by rw [hc]
          _ = (Nat.descFactorial l k : ℂ) * (l : ℂ) +
                ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ (j + 1) := by
                rw [add_mul, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
          _ = (Nat.descFactorial l (k + 1) : ℂ) + (k : ℂ) * (Nat.descFactorial l k : ℂ) +
                ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ (j + 1) := by
                rw [descFactorial_cast_mul_self]
      have hdesc :
          (Nat.descFactorial l k : ℂ) = (l : ℂ) ^ k - ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ j := by
        linear_combination -hc l
      have hrhs :
          ∑ j ∈ Finset.range (k + 1), c' j * (l : ℂ) ^ j =
            (k : ℂ) * (l : ℂ) ^ k - (k : ℂ) * (∑ j ∈ Finset.range k, c j * (l : ℂ) ^ j) +
              ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ (j + 1) := by
        have hsum1 :
            ∑ j ∈ Finset.range (k + 1), (if j = k then (k : ℂ) else 0) * (l : ℂ) ^ j =
              (k : ℂ) * (l : ℂ) ^ k := by
          rw [Finset.sum_range_succ]
          simp
        have hsum2 :
            ∑ j ∈ Finset.range (k + 1), ((k : ℂ) * c j) * (l : ℂ) ^ j =
              (k : ℂ) * ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ j := by
          rw [Finset.sum_range_succ, hc_zero k le_rfl, mul_zero, zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hsum3 :
            ∑ j ∈ Finset.range (k + 1), (if 0 < j then c (j - 1) else 0) * (l : ℂ) ^ j =
              ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ (j + 1) := by
          rw [Finset.sum_range_succ']
          simp
        calc
          ∑ j ∈ Finset.range (k + 1), c' j * (l : ℂ) ^ j
            = ∑ j ∈ Finset.range (k + 1),
                ((if j = k then (k : ℂ) else 0) * (l : ℂ) ^ j -
                  ((k : ℂ) * c j) * (l : ℂ) ^ j +
                  (if 0 < j then c (j - 1) else 0) * (l : ℂ) ^ j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp only [c']
                ring
          _ = (∑ j ∈ Finset.range (k + 1), (if j = k then (k : ℂ) else 0) * (l : ℂ) ^ j) -
                (∑ j ∈ Finset.range (k + 1), ((k : ℂ) * c j) * (l : ℂ) ^ j) +
                ∑ j ∈ Finset.range (k + 1), (if 0 < j then c (j - 1) else 0) * (l : ℂ) ^ j := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (k : ℂ) * (l : ℂ) ^ k - (k : ℂ) * (∑ j ∈ Finset.range k, c j * (l : ℂ) ^ j) +
                ∑ j ∈ Finset.range k, c j * (l : ℂ) ^ (j + 1) := by
                rw [hsum1, hsum2, hsum3]
      rw [hstep, hdesc, hrhs]
      ring

/-- Alternating binomial sum weighted by $l^k$ vanishes for $k < n$ (`arXiv:2110.00638v1`,
Appendix B):
$$\sum_{l=0}^{n} (-1)^l \binom{n}{l} l^k = 0 \quad (0 \le k < n).$$ -/
theorem sum_neg_one_pow_choose_mul_pow_eq_zero {n k : ℕ} (hkn : k < n) :
    ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨c, _, hc⟩ := exists_coeff_pow_eq_descFactorial_add k
    have hdecomp :
        ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ k =
          (∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Nat.descFactorial l k : ℂ)) +
            ∑ j ∈ Finset.range k,
              c j * ∑ l ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ j := by
      calc
        ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ k
          = ∑ l ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Nat.descFactorial l k : ℂ) +
                ∑ j ∈ Finset.range k,
                  c j * ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ j)) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [hc l, mul_add, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = (∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Nat.descFactorial l k : ℂ)) +
            ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range k,
              c j * ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ j) := by
              rw [Finset.sum_add_distrib]
        _ = (∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Nat.descFactorial l k : ℂ)) +
            ∑ j ∈ Finset.range k,
              c j * ∑ l ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ j := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
    rw [hdecomp, sum_neg_one_pow_choose_mul_descFactorial_eq_zero hkn, zero_add]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [ih j hjk (lt_trans hjk hkn), mul_zero]

/-- Symmetric alternating binomial sum identity for $n \ge m \ge 2$ (`arXiv:2110.00638v1`,
Section 2 & Appendix B):
$$\sum_{l=0}^{n} (-1)^l \binom{n}{l} (n - 2l)^{m-1} = 0.$$ -/
theorem sum_neg_one_pow_choose_mul_sub_two_mul_pow_eq_zero {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∑ l ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) = 0 := by
  have hsub : ∀ l : ℕ,
      ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) =
        ∑ k ∈ Finset.range m,
          (Nat.choose (m - 1) k : ℂ) * (n : ℂ) ^ (m - 1 - k) * (-2 : ℂ) ^ k * (l : ℂ) ^ k := by
    intro l
    have hrew : (n : ℂ) - 2 * (l : ℂ) = (-2 * (l : ℂ)) + (n : ℂ) := by ring
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (le_trans (by omega) hm)
    rw [hrew, add_pow, hm1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  calc
    ∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1)
      = ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range m,
          ((Nat.choose (m - 1) k : ℂ) * (n : ℂ) ^ (m - 1 - k) * (-2 : ℂ) ^ k) *
            ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ k) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hsub l, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ k ∈ Finset.range m,
          ((Nat.choose (m - 1) k : ℂ) * (n : ℂ) ^ (m - 1 - k) * (-2 : ℂ) ^ k) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (l : ℂ) ^ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
    _ = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          rw [sum_neg_one_pow_choose_mul_pow_eq_zero (lt_of_lt_of_le hkm hmn), mul_zero]

/-- Alternating binomial sum identity for $n \ge 1$ (`arXiv:2110.00638v1`, Section 2):
$$\sum_{l=0}^{n} (-1)^l \binom{n}{l} = 0.$$ -/
theorem sum_neg_one_pow_choose_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) = 0 := by
  have h :=
    sum_neg_one_pow_choose_mul_pow_eq_zero (n := n) (k := 0) (lt_of_lt_of_le Nat.zero_lt_one hn)
  simpa only [pow_zero, mul_one] using h

/-! ### 3. Complex Logarithm on the Imaginary Axis -/

/-- Complex logarithm identity along the punctured imaginary axis (`arXiv:2110.00638v1`, Section 1
and Remark 2.1):
$$\ln(ir) = \ln|r| + i \frac{\pi}{2} \mathrm{sign}(r) \quad (r \in \mathbb{R} \setminus \{0\}).$$ -/
theorem complex_log_I_mul_real {r : ℝ} (hr : r ≠ 0) :
    Complex.log (Complex.I * (r : ℂ)) =
      (Real.log |r| : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Real.sign r : ℂ) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · have hpos' : 0 < -r := neg_pos.mpr hneg
    have hmul : Complex.I * (r : ℂ) = (-Complex.I) * ((-r : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.log_mul_ofReal (-r) hpos' (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_neg_I, abs_of_neg hneg, Real.sign_of_neg hneg]
    push_cast
    ring
  · exact (hr rfl).elim
  · rw [Complex.log_mul_ofReal r hpos Complex.I Complex.I_ne_zero, Complex.log_I,
      abs_of_pos hpos, Real.sign_of_pos hpos]
    push_cast
    ring

/-- Special case of `complex_log_I_mul_real` at $r = 2l - n$ for $2l \ne n$. -/
theorem complex_log_I_mul_two_mul_sub {l n : ℕ} (h : 2 * l ≠ n) :
    Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) =
      (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ) +
        Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by
  have hr : 2 * (l : ℝ) - (n : ℝ) ≠ 0 := by
    intro hzero
    apply h
    exact_mod_cast sub_eq_zero.mp hzero
  have hcast :
      Complex.I * (2 * (l : ℂ) - (n : ℂ)) =
        Complex.I * ((2 * (l : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, complex_log_I_mul_real hr]

end Papers.arxiv_2110_00638

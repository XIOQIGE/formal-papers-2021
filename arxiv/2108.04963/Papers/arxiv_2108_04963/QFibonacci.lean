module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Carde, "The $q$-golden ratio, Catalan
   numbers, and an identity of Sauermann--Wigderson", arXiv:2108.04963 (v1),
   https://arxiv.org/abs/2108.04963. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Ring

/-!
# $q$-Fibonacci Polynomials and Their Binomial Expansion

This module formalizes Section 1 of Kevin Carde, *"The $q$-golden ratio, Catalan numbers, and an
identity of Sauermann--Wigderson"* (`arXiv:2108.04963v1`), under standard Lean axioms.

We define the $q$-Fibonacci polynomials $F_n(X) \in R[X]$ recursively by $F_0(X) = F_1(X) = 1$
and $F_{n+2}(X) = F_{n+1}(X) + X F_n(X)$, prove their explicit non-recursive binomial expansion
$$F_n(X) = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n-k}{k} X^k,$$
verify that $F_n(0) = 1$ so that $F_n(X)$ is a unit in the formal power series ring $R⟦X⟧$, and
specialize at $X = 1$ to obtain the diagonal binomial-sum identity for the shifted Fibonacci
numbers $F_n(1) = \mathrm{fib}(n + 1)$.

## Main declarations

* `Papers.arxiv_2108_04963.qFib`: the $q$-Fibonacci polynomial $F_n(X) \in R[X]$.
* `Papers.arxiv_2108_04963.qFib_zero`, `Papers.arxiv_2108_04963.qFib_one`,
  `Papers.arxiv_2108_04963.qFib_add_two`, `Papers.arxiv_2108_04963.qFib_rec`: defining
  recurrence relations.
* `Papers.arxiv_2108_04963.eval_one_qFib`, `Papers.arxiv_2108_04963.eval_one_qFib_nat`:
  specialization $F_n(1) = \mathrm{fib}(n + 1)$ recovering the standard Fibonacci numbers.
* `Papers.arxiv_2108_04963.coeff_qFib`: coefficient identity $[X^k] F_n(X) = \binom{n-k}{k}$ for
  $k \le n$ (and `coeff_qFib_eq_zero_of_gt` for $k > \lfloor n / 2 \rfloor$).
* `Papers.arxiv_2108_04963.qFib_eq_sum_Icc`, `Papers.arxiv_2108_04963.qFib_eq_sum_range`:
  explicit non-recursive polynomial expansion up to $\lfloor n / 2 \rfloor$.
* `Papers.arxiv_2108_04963.fib_succ_eq_sum_choose`: specialization at $X = 1$ expressing
  $\mathrm{fib}(n + 1)$ as $\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n-k}{k}$.

## Source correspondence

* `main.tex` (`arXiv:2108.04963v1`), Section 1:
  * Definition (`main.tex:26-28`): `qFib`, `qFib_zero`, `qFib_one`, `qFib_add_two`, `qFib_rec`.
  * Remark (`main.tex:29`): `eval_one_qFib`, `eval_one_qFib_nat`.
  * Proposition (`main.tex:33-37`, proof `main.tex:38-46`): `coeff_qFib`, `qFib_eq_sum_Icc`,
    `qFib_eq_sum_range`.
  * Consequence at $q = 1$ (`main.tex:48-52`): `fib_succ_eq_sum_choose`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04963

open Polynomial
open scoped PowerSeries

/-- The `n`-th `q`-Fibonacci polynomial `F_n(X) ∈ R[X]`, defined recursively by
`F_0(X) = 1`, `F_1(X) = 1`, and `F_{n+2}(X) = F_{n+1}(X) + X * F_n(X)`. -/
noncomputable def qFib (R : Type*) [Semiring R] : ℕ → R[X]
  | 0 => 1
  | 1 => 1
  | n + 2 => qFib R (n + 1) + X * qFib R n

/-- The zeroth `q`-Fibonacci polynomial is `1`. -/
@[simp]
theorem qFib_zero (R : Type*) [Semiring R] : qFib R 0 = 1 := by
  rfl

/-- The first `q`-Fibonacci polynomial is `1`. -/
@[simp]
theorem qFib_one (R : Type*) [Semiring R] : qFib R 1 = 1 := by
  rfl

/-- Two-step recurrence `F_{n+2}(X) = F_{n+1}(X) + X * F_n(X)` for `q`-Fibonacci polynomials. -/
theorem qFib_add_two (R : Type*) [Semiring R] (n : ℕ) :
    qFib R (n + 2) = qFib R (n + 1) + X * qFib R n := by
  rfl

/-- Subtraction-indexed recurrence `F_n(X) = F_{n-1}(X) + X * F_{n-2}(X)` for `n ≥ 2`. -/
theorem qFib_rec (R : Type*) [Semiring R] {n : ℕ} (hn : 2 ≤ n) :
    qFib R n = qFib R (n - 1) + X * qFib R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- The second `q`-Fibonacci polynomial is `1 + X`. -/
theorem qFib_two (R : Type*) [Semiring R] : qFib R 2 = 1 + X := by
  rw [qFib_add_two, qFib_one, qFib_zero, mul_one]

/-- The third `q`-Fibonacci polynomial is `1 + 2 * X`. -/
theorem qFib_three (R : Type*) [Semiring R] : qFib R 3 = 1 + 2 * X := by
  rw [qFib_add_two, qFib_two, qFib_one, mul_one, add_assoc, ← two_mul]

/-- Ring homomorphisms commute with `qFib` via `Polynomial.map`. -/
@[simp]
theorem map_qFib {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    Polynomial.map f (qFib R n) = qFib S n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [qFib_add_two, qFib_add_two, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
        ih (k + 1) (by omega), ih k (by omega)]

/-- The constant coefficient of every `q`-Fibonacci polynomial is `1`. -/
@[simp]
theorem coeff_qFib_zero (R : Type*) [Semiring R] (n : ℕ) :
    (qFib R n).coeff 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [qFib_add_two, coeff_add, coeff_X_mul_zero, add_zero, ih (k + 1) (by omega)]

/-- Evaluating `F_n(X)` at `X = 0` gives `1` for every `n`. -/
@[simp]
theorem eval_zero_qFib (R : Type*) [Semiring R] (n : ℕ) :
    (qFib R n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_qFib_zero]

/-- Viewed as a formal power series in `R⟦X⟧`, `F_n(X)` has constant coefficient `1`. -/
theorem constantCoeff_coe_qFib (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.constantCoeff (qFib R n : R⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_qFib_zero]

/-- Viewed as a formal power series over a ring `R`, every `q`-Fibonacci polynomial `F_n(X)` is a
unit in `R⟦X⟧`. -/
theorem isUnit_coe_qFib (R : Type*) [Ring R] (n : ℕ) :
    IsUnit (qFib R n : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe_qFib]
  exact isUnit_one

/-- Evaluating the `n`-th `q`-Fibonacci polynomial at `X = 1` recovers the shifted Fibonacci
number `Nat.fib (n + 1)` cast to `R`. -/
@[simp]
theorem eval_one_qFib (R : Type*) [Semiring R] (n : ℕ) :
    (qFib R n).eval 1 = (Nat.fib (n + 1) : R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hX : (X * qFib R k).eval 1 = (qFib R k).eval 1 := by
        rw [eval, eval₂_X_mul, ← eval, mul_one]
      rw [qFib_add_two, eval_add, hX, ih (k + 1) (by omega), ih k (by omega),
        ← Nat.cast_add, add_comm, ← Nat.fib_add_two]

/-- Over `ℕ`, evaluating `F_n(X)` at `X = 1` equals `Nat.fib (n + 1)`. -/
theorem eval_one_qFib_nat (n : ℕ) :
    (qFib ℕ n).eval 1 = Nat.fib (n + 1) := by
  simp

/-- Every coefficient of `F_n(X)` above degree `n / 2` vanishes. -/
theorem coeff_qFib_eq_zero_of_gt (R : Type*) [Semiring R] {n k : ℕ} (hk : n / 2 < k) :
    (qFib R n).coeff k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    match n with
    | 0 =>
      rw [qFib_zero, coeff_one, ite_eq_right (by omega)]
    | 1 =>
      rw [qFib_one, coeff_one, ite_eq_right (by omega)]
    | m + 2 =>
      cases k with
      | zero => omega
      | succ j =>
        rw [qFib_add_two, coeff_add, coeff_X_mul, ih (m + 1) (by omega) (by omega),
          ih m (by omega) (by omega), add_zero]

/-- The degree of `F_n(X)` is at most `n / 2`. -/
theorem natDegree_qFib_le (R : Type*) [Semiring R] (n : ℕ) :
    (qFib R n).natDegree ≤ n / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact coeff_qFib_eq_zero_of_gt R hk

private lemma choose_recurrence_step {n k : ℕ} (hkn : k ≤ n) :
    (n - k).choose (k + 1) + (n - k).choose k = (n + 1 - k).choose (k + 1) := by
  have hsub : n + 1 - k = n - k + 1 := by omega
  rw [hsub, add_comm, Nat.choose_succ_succ]

/-- For every `k ≤ n`, the `X^k` coefficient of `F_n(X)` is `\binom{n - k}{k}` (which vanishes when
`n / 2 < k ≤ n`; see `coeff_qFib_eq_zero_of_gt` for all `k > n / 2`). -/
theorem coeff_qFib (R : Type*) [Semiring R] {n k : ℕ} (hk : k ≤ n) :
    (qFib R n).coeff k = (((n - k).choose k : ℕ) : R) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    match n, k with
    | 0, 0 => simp
    | 0, k + 1 => omega
    | 1, 0 => simp
    | 1, k + 1 =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp [coeff_one]
    | m + 2, 0 => simp
    | m + 2, k + 1 =>
      by_cases hkm : k ≤ m
      · rw [qFib_add_two, coeff_add, coeff_X_mul, ih (m + 1) (by omega) (by omega),
          ih m (by omega) hkm]
        have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have hsub2 : m + 2 - (k + 1) = m + 1 - k := by omega
        rw [hsub1, hsub2, ← Nat.cast_add, choose_recurrence_step hkm]
      · have hgt : (m + 2) / 2 < k + 1 := by omega
        have hlt : m + 2 - (k + 1) < k + 1 := by omega
        rw [coeff_qFib_eq_zero_of_gt R hgt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Non-recursive binomial expansion of the `q`-Fibonacci polynomial over `Finset.Icc 0 (n / 2)`:
`F_n(X) = ∑_{k = 0}^{\lfloor n / 2 \rfloor} \binom{n - k}{k} X^k`. -/
theorem qFib_eq_sum_Icc (R : Type*) [Semiring R] (n : ℕ) :
    qFib R n =
      ∑ k ∈ Finset.Icc 0 (n / 2), C (((n - k).choose k : ℕ) : R) * X ^ k := by
  ext k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_Icc, zero_le, true_and]
  split_ifs with hk
  · exact coeff_qFib R (by omega)
  · exact coeff_qFib_eq_zero_of_gt R (by omega)

/-- Non-recursive binomial expansion of `F_n(X)` over `Finset.range (n / 2 + 1)`. -/
theorem qFib_eq_sum_range (R : Type*) [Semiring R] (n : ℕ) :
    qFib R n =
      ∑ k ∈ Finset.range (n / 2 + 1), C (((n - k).choose k : ℕ) : R) * X ^ k := by
  rw [qFib_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero]

/-- Evaluating the binomial expansion of `F_n(X)` at `X = 1` expresses the shifted Fibonacci
number `Nat.fib (n + 1)` as the diagonal binomial sum
`∑_{k = 0}^{\lfloor n / 2 \rfloor} \binom{n - k}{k}`, whose final summand at `k = n / 2` has upper
index `n - n / 2 = (n + 1) / 2 = \lceil n / 2 \rceil`. -/
theorem fib_succ_eq_sum_choose (n : ℕ) :
    Nat.fib (n + 1) = ∑ k ∈ Finset.Icc 0 (n / 2), (n - k).choose k := by
  have heval := congrArg (evalRingHom (1 : ℕ)) (qFib_eq_sum_Icc ℕ n)
  rw [map_sum, coe_evalRingHom, eval_one_qFib_nat] at heval
  simpa using heval

end Papers.arxiv_2108_04963

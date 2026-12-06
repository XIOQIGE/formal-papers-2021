module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "One level summations for
   powers of Fibonacci and Lucas polynomials", arXiv:2107.13030 (v1),
   https://arxiv.org/abs/2107.13030. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2107_13030.BinetAndReduction

/-!
# Shifted Products of Fibonacci Polynomials as Single-Level Summations

This module formalizes the shifted Fibonacci-polynomial product identity
$$F_n(x) F_{n + d}(x) = \frac{1}{x^2 + 4} L_{2n + d}(x) - \frac{L_d(x)}{x^2 + 4} (-1)^n,$$
its Binet-form algebraic justification, its consecutive-index specialization $F_n(x) F_{n + 1}(x)$,
its Fibonacci-number specialization at $x = 1$, and the resulting explicit single-level binomial
summation expansions from Section 3 (`Conclusion`) of Helmut Prodinger, *One level summations for
powers of Fibonacci and Lucas polynomials* (`arXiv:2107.13030v1`).

## Main declarations

* Binet product expansion:
  * `Papers.arxiv_2107_13030.sub_pow_mul_sub_pow_add_eq`: algebraic identity
    `(α ^ n - β ^ n) * (α ^ (n + d) - β ^ (n + d)) = (α ^ (2 * n + d) + β ^ (2 * n + d)) -
    (α ^ d + β ^ d) * (-1) ^ n` whenever `α * β = -1` in a commutative ring.
* Shifted Fibonacci-polynomial product $F_n F_{n + d}$:
  * `Papers.arxiv_2107_13030.mul_fibonacciPoly_mul_fibonacciPoly_add`: cleared-denominator
    polynomial identity `(X ^ 2 + 4) * (F_n(X) * F_{n + d}(X)) = L_{2n + d}(X) - L_d(X) * (-1) ^ n`
    over any commutative ring `R`.
  * `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_mul_add`: rational-function identity in
    `RatFunc K` over any field `K`.
  * `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_add`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_add`: pointwise field evaluation for
    `x ^ 2 + 4 ≠ 0` and unconditional evaluation over `ℝ`.
* Consecutive product $F_n F_{n + 1}$ and Fibonacci-number specializations ($x = 1$):
  * `Papers.arxiv_2107_13030.mul_fibonacciPoly_mul_fibonacciPoly_succ`,
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_mul_succ`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_succ`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_succ`: specializations at $d = 1$ using
    $L_1(X) = X$.
  * `Papers.arxiv_2107_13030.fib_mul_fib_add_eq_lucas_div_five`,
    `Papers.arxiv_2107_13030.fib_mul_fib_succ_eq_lucas_div_five`: rational identities for
    `F_n * F_{n + d}` and `F_n * F_{n + 1}` in terms of `Nat.lucas`.
* Explicit single-level binomial summation expansions and higher-degree check:
  * `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_add_eq_single_sum`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_add_eq_single_sum`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_add_eq_sub_single_sum`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_add_eq_sub_single_sum`: single-level
    binomial summation formulas for $F_n(x) F_{n + d}(x)$ over characteristic-zero fields and `ℝ`.
  * `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_succ_eq_single_sum`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_succ_eq_single_sum`,
    `Papers.arxiv_2107_13030.fib_mul_fib_add_eq_single_sum`,
    `Papers.arxiv_2107_13030.fib_mul_fib_succ_eq_single_sum`: single-level binomial summation
    formulas for $F_n(x) F_{n + 1}(x)$ and for Fibonacci numbers over `ℚ`.
  * `Papers.arxiv_2107_13030.fibonacciPoly_three_mul_five_int_check`: concrete degree-`6` /
    degree-`8` polynomial verification at $(n, d) = (3, 2)$ in `ℤ[X]`.

## Source correspondence

* `main.tex` (`arXiv:2107.13030v1`, Section 3, lines 212–219):
  * Lines 216–218 (Binet-form product expansion):
    `Papers.arxiv_2107_13030.sub_pow_mul_sub_pow_add_eq`.
  * Line 216 (general shifted product formula for $F_n F_{n + d}$):
    `Papers.arxiv_2107_13030.mul_fibonacciPoly_mul_fibonacciPoly_add`,
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_mul_add`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_add`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_add`,
    `Papers.arxiv_2107_13030.fib_mul_fib_add_eq_lucas_div_five`,
    `Papers.arxiv_2107_13030.fibonacciPoly_three_mul_five_int_check`.
  * Line 214 (consecutive product $F_n F_{n + 1}$):
    `Papers.arxiv_2107_13030.mul_fibonacciPoly_mul_fibonacciPoly_succ`,
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_mul_succ`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_succ`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_succ`,
    `Papers.arxiv_2107_13030.fib_mul_fib_succ_eq_lucas_div_five`.
  * Line 218 (single-level summation expansion of $F_n F_{n + d}$ and $F_n F_{n + 1}$):
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_add_eq_single_sum`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_add_eq_single_sum`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_add_eq_sub_single_sum`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_add_eq_sub_single_sum`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_mul_succ_eq_single_sum`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_mul_succ_eq_single_sum`,
    `Papers.arxiv_2107_13030.fib_mul_fib_add_eq_single_sum`,
    `Papers.arxiv_2107_13030.fib_mul_fib_succ_eq_single_sum`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13030

open Polynomial
open scoped Polynomial

/-! ### Binet numerator product identity -/

section BinetProduct

/-- **Binet product identity.** In any commutative ring `A`, if `α * β = -1`, then for all
`n, d : ℕ`,
`(α ^ n - β ^ n) * (α ^ (n + d) - β ^ (n + d)) = (α ^ (2 * n + d) + β ^ (2 * n + d)) -
(α ^ d + β ^ d) * (-1) ^ n`. -/
theorem sub_pow_mul_sub_pow_add_eq {A : Type*} [CommRing A] {α β : A} (hαβ : α * β = -1)
    (n d : ℕ) :
    (α ^ n - β ^ n) * (α ^ (n + d) - β ^ (n + d)) =
      (α ^ (2 * n + d) + β ^ (2 * n + d)) - (α ^ d + β ^ d) * (-1 : A) ^ n := by
  have hprod : α ^ n * β ^ n = (-1 : A) ^ n := by
    rw [← mul_pow, hαβ]
  have h2n : 2 * n + d = n + (n + d) := by omega
  rw [h2n, pow_add α n (n + d), pow_add β n (n + d), pow_add α n d, pow_add β n d]
  calc
    (α ^ n - β ^ n) * (α ^ n * α ^ d - β ^ n * β ^ d)
      = (α ^ n * (α ^ n * α ^ d) + β ^ n * (β ^ n * β ^ d)) -
          (α ^ d + β ^ d) * (α ^ n * β ^ n) := by ring
    _ = (α ^ n * (α ^ n * α ^ d) + β ^ n * (β ^ n * β ^ d)) -
          (α ^ d + β ^ d) * (-1 : A) ^ n := by rw [hprod]

end BinetProduct

/-! ### Shifted Fibonacci-polynomial product identity -/

section ShiftedProduct

private lemma eval_real_mul_fibonacciPoly_mul_add_aux (x : ℝ) (n d : ℕ) :
    (x ^ 2 + 4) * ((fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + d)).eval x) =
      (lucasPoly ℝ (2 * n + d)).eval x - (lucasPoly ℝ d).eval x * (-1 : ℝ) ^ n := by
  set α := fibonacciRootPos x
  set β := fibonacciRootNeg x
  have hprod : α * β = -1 := fibonacciRootPos_mul_fibonacciRootNeg x
  have hsum : α + β = x := fibonacciRootPos_add_fibonacciRootNeg x
  have hF (m : ℕ) : (α - β) * (fibonacciPoly ℝ m).eval x = α ^ m - β ^ m := by
    simpa only [hsum] using sub_mul_eval_fibonacciPoly_add hprod m
  calc
    (x ^ 2 + 4) * ((fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + d)).eval x)
      = (α - β) ^ 2 * ((fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + d)).eval x) := by
          rw [fibonacciRootPos_sub_sq]
    _ = ((α - β) * (fibonacciPoly ℝ n).eval x) *
          ((α - β) * (fibonacciPoly ℝ (n + d)).eval x) := by ring
    _ = (α ^ n - β ^ n) * (α ^ (n + d) - β ^ (n + d)) := by rw [hF n, hF (n + d)]
    _ = (α ^ (2 * n + d) + β ^ (2 * n + d)) - (α ^ d + β ^ d) * (-1 : ℝ) ^ n :=
          sub_pow_mul_sub_pow_add_eq hprod n d
    _ = (lucasPoly ℝ (2 * n + d)).eval x - (lucasPoly ℝ d).eval x * (-1 : ℝ) ^ n := by
          rw [eval_lucasPoly_eq_binet, eval_lucasPoly_eq_binet]

private lemma mul_fibonacciPoly_mul_fibonacciPoly_add_real (n d : ℕ) :
    (X ^ 2 + 4) * (fibonacciPoly ℝ n * fibonacciPoly ℝ (n + d)) =
      lucasPoly ℝ (2 * n + d) - lucasPoly ℝ d * (-1) ^ n := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_neg, eval_one, eval_ofNat, eval_X]
  exact eval_real_mul_fibonacciPoly_mul_add_aux x n d

private lemma mul_fibonacciPoly_mul_fibonacciPoly_add_int (n d : ℕ) :
    (X ^ 2 + 4) * (fibonacciPoly ℤ n * fibonacciPoly ℤ (n + d)) =
      lucasPoly ℤ (2 * n + d) - lucasPoly ℤ d * (-1) ^ n := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat, map_X, map_fibonacciPoly,
    map_lucasPoly] using mul_fibonacciPoly_mul_fibonacciPoly_add_real n d

/-- **Cleared-denominator shifted Fibonacci-polynomial product identity.** Over any commutative
ring `R` and for all `n, d : ℕ`,
`(X ^ 2 + 4) * (F_n(X) * F_{n + d}(X)) = L_{2 * n + d}(X) - L_d(X) * (-1) ^ n` in `R[X]`. -/
theorem mul_fibonacciPoly_mul_fibonacciPoly_add (R : Type*) [CommRing R] (n d : ℕ) :
    (X ^ 2 + 4) * (fibonacciPoly R n * fibonacciPoly R (n + d)) =
      lucasPoly R (2 * n + d) - lucasPoly R d * (-1) ^ n := by
  simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat, map_X, map_fibonacciPoly,
    map_lucasPoly] using
      congrArg (Polynomial.map (Int.castRingHom R))
        (mul_fibonacciPoly_mul_fibonacciPoly_add_int n d)

/-- **Rational-function shifted Fibonacci-polynomial product identity.** Over any field `K` and for
all `n, d : ℕ`,
`F_n(X) * F_{n + d}(X) = (1 / (X ^ 2 + 4)) * L_{2 * n + d}(X) - (L_d(X) / (X ^ 2 + 4)) * (-1) ^ n`
in `RatFunc K`. -/
theorem ratFunc_fibonacciPoly_mul_add (K : Type*) [Field K] (n d : ℕ) :
    algebraMap K[X] (RatFunc K) (fibonacciPoly K n) *
        algebraMap K[X] (RatFunc K) (fibonacciPoly K (n + d)) =
      (1 / (RatFunc.X ^ 2 + 4)) * algebraMap K[X] (RatFunc K) (lucasPoly K (2 * n + d)) -
        (algebraMap K[X] (RatFunc K) (lucasPoly K d) / (RatFunc.X ^ 2 + 4)) *
          (-1 : RatFunc K) ^ n := by
  have hden : (RatFunc.X : RatFunc K) ^ 2 + 4 ≠ 0 := ratFunc_X_sq_add_four_ne_zero K
  have hmap := congrArg (algebraMap K[X] (RatFunc K))
    (mul_fibonacciPoly_mul_fibonacciPoly_add K n d)
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat,
    RatFunc.algebraMap_X] at hmap
  apply mul_left_cancel₀ hden
  rw [hmap]
  field_simp

/-- **Evaluated shifted Fibonacci-polynomial product identity.** Over any field `K`, for every
`x : K` with `x ^ 2 + 4 ≠ 0` and all `n, d : ℕ`,
`F_n(x) * F_{n + d}(x) = (1 / (x ^ 2 + 4)) * L_{2 * n + d}(x) -
(L_d(x) / (x ^ 2 + 4)) * (-1) ^ n`. -/
theorem eval_fibonacciPoly_mul_add {K : Type*} [Field K] {x : K} (hx : x ^ 2 + 4 ≠ 0) (n d : ℕ) :
    (fibonacciPoly K n).eval x * (fibonacciPoly K (n + d)).eval x =
      (1 / (x ^ 2 + 4)) * (lucasPoly K (2 * n + d)).eval x -
        ((lucasPoly K d).eval x / (x ^ 2 + 4)) * (-1 : K) ^ n := by
  have heval := congrArg (eval x) (mul_fibonacciPoly_mul_fibonacciPoly_add K n d)
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_neg, eval_one, eval_ofNat,
    eval_X] at heval
  apply mul_left_cancel₀ hx
  rw [heval]
  field_simp

/-- Over `ℝ`, for every `x : ℝ` and all `n, d : ℕ`,
`F_n(x) * F_{n + d}(x) = (1 / (x ^ 2 + 4)) * L_{2 * n + d}(x) -
(L_d(x) / (x ^ 2 + 4)) * (-1) ^ n`. -/
theorem eval_real_fibonacciPoly_mul_add (x : ℝ) (n d : ℕ) :
    (fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + d)).eval x =
      (1 / (x ^ 2 + 4)) * (lucasPoly ℝ (2 * n + d)).eval x -
        ((lucasPoly ℝ d).eval x / (x ^ 2 + 4)) * (-1 : ℝ) ^ n :=
  eval_fibonacciPoly_mul_add (by positivity) n d

/-! ### Consecutive Fibonacci-polynomial product ($d = 1$) -/

/-- Cleared-denominator consecutive Fibonacci-polynomial product identity over any commutative
ring `R`: `(X ^ 2 + 4) * (F_n(X) * F_{n + 1}(X)) = L_{2 * n + 1}(X) - X * (-1) ^ n`. -/
theorem mul_fibonacciPoly_mul_fibonacciPoly_succ (R : Type*) [CommRing R] (n : ℕ) :
    (X ^ 2 + 4) * (fibonacciPoly R n * fibonacciPoly R (n + 1)) =
      lucasPoly R (2 * n + 1) - X * (-1) ^ n := by
  simpa only [lucasPoly_one] using mul_fibonacciPoly_mul_fibonacciPoly_add R n 1

/-- Rational-function consecutive Fibonacci-polynomial product identity over any field `K`:
`F_n(X) * F_{n + 1}(X) = (1 / (X ^ 2 + 4)) * L_{2 * n + 1}(X) - (X / (X ^ 2 + 4)) * (-1) ^ n`
in `RatFunc K`. -/
theorem ratFunc_fibonacciPoly_mul_succ (K : Type*) [Field K] (n : ℕ) :
    algebraMap K[X] (RatFunc K) (fibonacciPoly K n) *
        algebraMap K[X] (RatFunc K) (fibonacciPoly K (n + 1)) =
      (1 / (RatFunc.X ^ 2 + 4)) * algebraMap K[X] (RatFunc K) (lucasPoly K (2 * n + 1)) -
        (RatFunc.X / (RatFunc.X ^ 2 + 4)) * (-1 : RatFunc K) ^ n := by
  simpa only [lucasPoly_one, RatFunc.algebraMap_X] using ratFunc_fibonacciPoly_mul_add K n 1

/-- Pointwise evaluation of the consecutive Fibonacci-polynomial product identity over any field `K`
at `x : K` satisfying `x ^ 2 + 4 ≠ 0`. -/
theorem eval_fibonacciPoly_mul_succ {K : Type*} [Field K] {x : K} (hx : x ^ 2 + 4 ≠ 0) (n : ℕ) :
    (fibonacciPoly K n).eval x * (fibonacciPoly K (n + 1)).eval x =
      (1 / (x ^ 2 + 4)) * (lucasPoly K (2 * n + 1)).eval x -
        (x / (x ^ 2 + 4)) * (-1 : K) ^ n := by
  simpa only [lucasPoly_one, eval_X] using eval_fibonacciPoly_mul_add hx n 1

/-- Unconditional real evaluation of the consecutive Fibonacci-polynomial product identity:
`F_n(x) * F_{n + 1}(x) = (1 / (x ^ 2 + 4)) * L_{2 * n + 1}(x) - (x / (x ^ 2 + 4)) * (-1) ^ n`. -/
theorem eval_real_fibonacciPoly_mul_succ (x : ℝ) (n : ℕ) :
    (fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + 1)).eval x =
      (1 / (x ^ 2 + 4)) * (lucasPoly ℝ (2 * n + 1)).eval x -
        (x / (x ^ 2 + 4)) * (-1 : ℝ) ^ n :=
  eval_fibonacciPoly_mul_succ (by positivity) n

end ShiftedProduct

/-! ### Explicit single-level binomial summation expansions -/

section SingleSum

/-- Single-level binomial summation formula for `F_n(x) * F_{n + d}(x)` over any characteristic-zero
field `K` at `x : K` with `x ^ 2 + 4 ≠ 0` when `1 ≤ 2 * n + d`. -/
theorem eval_fibonacciPoly_mul_add_eq_single_sum {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : x ^ 2 + 4 ≠ 0) {n d : ℕ} (hnd : 1 ≤ 2 * n + d) :
    (fibonacciPoly K n).eval x * (fibonacciPoly K (n + d)).eval x =
      (1 / (x ^ 2 + 4)) *
          (∑ k ∈ Finset.range ((2 * n + d) / 2 + 1),
            (((2 * n + d : ℕ) : K) / ((2 * n + d - k : ℕ) : K)) *
              ((2 * n + d - k).choose k : K) * x ^ (2 * n + d - 2 * k)) -
        ((lucasPoly K d).eval x / (x ^ 2 + 4)) * (-1 : K) ^ n := by
  rw [eval_fibonacciPoly_mul_add hx n d, eval_lucasPoly_eq_sum_div x hnd]

/-- Single-level binomial summation formula for `F_n(x) * F_{n + d}(x)` over `ℝ` when
`1 ≤ 2 * n + d`. -/
theorem eval_real_fibonacciPoly_mul_add_eq_single_sum (x : ℝ) {n d : ℕ} (hnd : 1 ≤ 2 * n + d) :
    (fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + d)).eval x =
      (1 / (x ^ 2 + 4)) *
          (∑ k ∈ Finset.range ((2 * n + d) / 2 + 1),
            (((2 * n + d : ℕ) : ℝ) / ((2 * n + d - k : ℕ) : ℝ)) *
              ((2 * n + d - k).choose k : ℝ) * x ^ (2 * n + d - 2 * k)) -
        ((lucasPoly ℝ d).eval x / (x ^ 2 + 4)) * (-1 : ℝ) ^ n :=
  eval_fibonacciPoly_mul_add_eq_single_sum (by positivity) hnd

/-- Full single-level binomial summation expansion of `F_n(x) * F_{n + d}(x)` expanding both
`L_{2 * n + d}(x)` and `L_d(x)` over any characteristic-zero field `K` at `x : K` with
`x ^ 2 + 4 ≠ 0` for `1 ≤ d` and all `n : ℕ`. -/
theorem eval_fibonacciPoly_mul_add_eq_sub_single_sum {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : x ^ 2 + 4 ≠ 0) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (fibonacciPoly K n).eval x * (fibonacciPoly K (n + d)).eval x =
      (1 / (x ^ 2 + 4)) *
          (∑ k ∈ Finset.range ((2 * n + d) / 2 + 1),
            (((2 * n + d : ℕ) : K) / ((2 * n + d - k : ℕ) : K)) *
              ((2 * n + d - k).choose k : K) * x ^ (2 * n + d - 2 * k)) -
        ((∑ k ∈ Finset.range (d / 2 + 1),
            ((d : K) / ((d - k : ℕ) : K)) * ((d - k).choose k : K) * x ^ (d - 2 * k)) /
          (x ^ 2 + 4)) * (-1 : K) ^ n := by
  rw [eval_fibonacciPoly_mul_add_eq_single_sum hx (by omega : 1 ≤ 2 * n + d),
    eval_lucasPoly_eq_sum_div x hd]

/-- Full single-level binomial summation expansion of `F_n(x) * F_{n + d}(x)` expanding both
`L_{2 * n + d}(x)` and `L_d(x)` over `ℝ` for `1 ≤ d` and all `n : ℕ`. -/
theorem eval_real_fibonacciPoly_mul_add_eq_sub_single_sum (x : ℝ) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + d)).eval x =
      (1 / (x ^ 2 + 4)) *
          (∑ k ∈ Finset.range ((2 * n + d) / 2 + 1),
            (((2 * n + d : ℕ) : ℝ) / ((2 * n + d - k : ℕ) : ℝ)) *
              ((2 * n + d - k).choose k : ℝ) * x ^ (2 * n + d - 2 * k)) -
        ((∑ k ∈ Finset.range (d / 2 + 1),
            ((d : ℝ) / ((d - k : ℕ) : ℝ)) * ((d - k).choose k : ℝ) * x ^ (d - 2 * k)) /
          (x ^ 2 + 4)) * (-1 : ℝ) ^ n :=
  eval_fibonacciPoly_mul_add_eq_sub_single_sum (by positivity) n hd

/-- Single-level binomial summation formula for the consecutive product `F_n(x) * F_{n + 1}(x)` over
any characteristic-zero field `K` at `x : K` with `x ^ 2 + 4 ≠ 0`. -/
theorem eval_fibonacciPoly_mul_succ_eq_single_sum {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : x ^ 2 + 4 ≠ 0) (n : ℕ) :
    (fibonacciPoly K n).eval x * (fibonacciPoly K (n + 1)).eval x =
      (1 / (x ^ 2 + 4)) *
          (∑ k ∈ Finset.range (n + 1),
            (((2 * n + 1 : ℕ) : K) / ((2 * n + 1 - k : ℕ) : K)) *
              ((2 * n + 1 - k).choose k : K) * x ^ (2 * n + 1 - 2 * k)) -
        (x / (x ^ 2 + 4)) * (-1 : K) ^ n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simpa only [lucasPoly_one, eval_X, hdiv] using
    eval_fibonacciPoly_mul_add_eq_single_sum hx (n := n) (d := 1) (by omega)

/-- Unconditional single-level binomial summation formula for `F_n(x) * F_{n + 1}(x)` over `ℝ` for
all `x : ℝ` and `n : ℕ`. -/
theorem eval_real_fibonacciPoly_mul_succ_eq_single_sum (x : ℝ) (n : ℕ) :
    (fibonacciPoly ℝ n).eval x * (fibonacciPoly ℝ (n + 1)).eval x =
      (1 / (x ^ 2 + 4)) *
          (∑ k ∈ Finset.range (n + 1),
            (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 1 - k : ℕ) : ℝ)) *
              ((2 * n + 1 - k).choose k : ℝ) * x ^ (2 * n + 1 - 2 * k)) -
        (x / (x ^ 2 + 4)) * (-1 : ℝ) ^ n :=
  eval_fibonacciPoly_mul_succ_eq_single_sum (by positivity) n

end SingleSum

/-! ### Higher-degree polynomial verification in `ℤ[X]` -/

/-- Concrete higher-degree check in `ℤ[X]` at `(n, d) = (3, 2)` (where `(-1) ^ 3 = -1`):
`(X ^ 2 + 4) * (F_3(X) * F_5(X)) = L_8(X) + L_2(X)` and
`F_3(X) * F_5(X) = X ^ 6 + 4 * X ^ 4 + 4 * X ^ 2 + 1`. -/
theorem fibonacciPoly_three_mul_five_int_check :
    (X ^ 2 + 4) * (fibonacciPoly ℤ 3 * fibonacciPoly ℤ 5) = lucasPoly ℤ 8 + lucasPoly ℤ 2 ∧
      fibonacciPoly ℤ 3 * fibonacciPoly ℤ 5 = X ^ 6 + 4 * X ^ 4 + 4 * X ^ 2 + 1 := by
  constructor
  · have h := mul_fibonacciPoly_mul_fibonacciPoly_add ℤ 3 2
    rw [h]
    ring
  · rw [show (5 : ℕ) = 3 + 2 from rfl, fibonacciPoly_add_two ℤ 3, fibonacciPoly_four,
      fibonacciPoly_three]
    ring

/-! ### Fibonacci- and Lucas-number specializations at `x = 1` -/

section NumberSpecializations

/-- Shifted Fibonacci-number product formula in terms of Lucas numbers over `ℚ`:
`F_n * F_{n + d} = (1 / 5) * L_{2 * n + d} - (L_d / 5) * (-1) ^ n`. -/
theorem fib_mul_fib_add_eq_lucas_div_five (n d : ℕ) :
    (Nat.fib n : ℚ) * Nat.fib (n + d) =
      (1 / 5 : ℚ) * Nat.lucas (2 * n + d) - ((Nat.lucas d : ℚ) / 5) * (-1 : ℚ) ^ n := by
  have h := eval_fibonacciPoly_mul_add (K := ℚ) (x := 1) (by norm_num) n d
  simp only [eval_one_fibonacciPoly, eval_one_lucasPoly] at h
  norm_num at h
  exact h

/-- Consecutive Fibonacci-number product formula in terms of Lucas numbers over `ℚ`:
`F_n * F_{n + 1} = (1 / 5) * L_{2 * n + 1} - (1 / 5) * (-1) ^ n`. -/
theorem fib_mul_fib_succ_eq_lucas_div_five (n : ℕ) :
    (Nat.fib n : ℚ) * Nat.fib (n + 1) =
      (1 / 5 : ℚ) * Nat.lucas (2 * n + 1) - (1 / 5 : ℚ) * (-1 : ℚ) ^ n := by
  simpa only [Nat.lucas_one, Nat.cast_one] using fib_mul_fib_add_eq_lucas_div_five n 1

/-- Single-level binomial summation formula for `F_n * F_{n + d}` over `ℚ` when `1 ≤ 2 * n + d`. -/
theorem fib_mul_fib_add_eq_single_sum {n d : ℕ} (hnd : 1 ≤ 2 * n + d) :
    (Nat.fib n : ℚ) * Nat.fib (n + d) =
      (1 / 5 : ℚ) *
          (∑ k ∈ Finset.range ((2 * n + d) / 2 + 1),
            (((2 * n + d : ℕ) : ℚ) / ((2 * n + d - k : ℕ) : ℚ)) *
              ((2 * n + d - k).choose k : ℚ)) -
        ((Nat.lucas d : ℚ) / 5) * (-1 : ℚ) ^ n := by
  have h := eval_fibonacciPoly_mul_add_eq_single_sum (K := ℚ) (x := 1) (by norm_num) hnd
  simp only [eval_one_fibonacciPoly, eval_one_lucasPoly, one_pow, mul_one] at h
  rw [show ((1 : ℚ) + 4 : ℚ) = 5 by norm_num] at h
  exact h

/-- Unconditional single-level binomial summation formula for consecutive Fibonacci products
`F_n * F_{n + 1}` over `ℚ`. -/
theorem fib_mul_fib_succ_eq_single_sum (n : ℕ) :
    (Nat.fib n : ℚ) * Nat.fib (n + 1) =
      (1 / 5 : ℚ) *
          (∑ k ∈ Finset.range (n + 1),
            (((2 * n + 1 : ℕ) : ℚ) / ((2 * n + 1 - k : ℕ) : ℚ)) *
              ((2 * n + 1 - k).choose k : ℚ)) -
        (1 / 5 : ℚ) * (-1 : ℚ) ^ n := by
  have h := eval_fibonacciPoly_mul_succ_eq_single_sum (K := ℚ) (x := 1) (by norm_num) n
  simp only [eval_one_fibonacciPoly, one_pow, mul_one] at h
  rw [show ((1 : ℚ) + 4 : ℚ) = 5 by norm_num] at h
  exact h

end NumberSpecializations

end Papers.arxiv_2107_13030

end

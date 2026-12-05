module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy,
   "Chebyshev-Fibonacci polynomial relations using generating functions", arXiv:2103.08015v1,
   https://arxiv.org/abs/2103.08015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08015.OrdinaryIdentities
public import Papers.arxiv_2103_08015.Specializations

/-!
# Fibonacci and Lucas Identities from Chebyshev–Fibonacci Relations

This module formalizes Section 5 (Corollaries 9, 10, and 11, together with the counterexample
and repair for Erratum 10) of Robert Frontczak and Taras Goy, *Chebyshev-Fibonacci polynomial
relations using generating functions* (`arXiv:2103.08015v1`).

## Main declarations

* **Corollary 9** (specialization at `3 / 2` over any field `K` of characteristic zero, `n ≥ 1`):
  * `ChebyshevFibonacci.fifteen_mul_fib_two_mul_sub_one`:
    `15 * F_{2(2n - 1)} = 5 * 4 ^ n - 20 * 4 ^ (-n) + 11 * ∑ k ∈ Icc 1 (n - 1), ...`.
  * `ChebyshevFibonacci.fifteen_mul_fib_four_mul`:
    `15 * F_{4n} = 12 * (4 ^ n - 4 ^ (-n)) + 11 * ∑ k ∈ Icc 1 (n - 1), ...`.
  * `ChebyshevFibonacci.fifteen_mul_fib_two_mul`:
    `15 * F_{2n} = 4 * (4 ^ n - 4 ^ (-n)) - 5 * ∑ k ∈ Icc 1 (n - 1), ...`.
  * `ChebyshevFibonacci.fifteen_mul_lucas_four_mul_sub`:
    `15 * L_{4(n - 1)} = 4 ^ n + 104 * 4 ^ (-n) + 11 * ∑ k ∈ Icc 1 (n - 1), ...`.
  * `ChebyshevFibonacci.fifteen_mul_lucas_two_mul_sub_one`: **Erratum 10 repaired** —
    `15 * L_{2(2n - 1)} = 9 * 4 ^ n + 36 * 4 ^ (-n) + 11 * ∑ k ∈ Icc 1 (n - 1), ...`.
  * `ChebyshevFibonacci.three_mul_lucas_two_mul_sub_two`:
    `3 * L_{2n - 2} = 4 ^ n + 8 * 4 ^ (-n) - ∑ k ∈ range n, ...`.
  * `ChebyshevFibonacci.erratum_cor9_eq5_counterexample`: refutation in `ℚ` at `n = 1` (`15 ≠ 45`)
    of the printed factor `5` in the fifth Corollary 9 identity.
* **Corollary 10** (specialization at `-Real.sqrt 5`, lifted to `ℤ` for all `n : ℕ`):
  * `ChebyshevFibonacci.eleven_mul_sum_fib_four_mul_lucas_six_mul`,
  * `ChebyshevFibonacci.eleven_mul_sum_fib_four_mul_lucas_six_mul_add_three`,
  * `ChebyshevFibonacci.eleven_mul_sum_lucas_four_mul_add_two_fib_six_mul_add_three`,
  * `ChebyshevFibonacci.eleven_mul_sum_lucas_four_mul_add_two_fib_six_mul_add_six`.
* **Corollary 11** (specialization at `4` over any commutative ring `R` and binomial forms over
  any field `K` of characteristic zero, `n ≥ 1`):
  * `ChebyshevFibonacci.fib_three_mul_eq_chebyshevT_four`,
  * `ChebyshevFibonacci.fib_three_mul_add_four_mul_eq_chebyshevU_four`,
  * `ChebyshevFibonacci.fib_three_mul_eq_binomial_four`,
  * `ChebyshevFibonacci.fib_three_mul_add_four_mul_eq_binomial_four`.

## Source correspondence

* `main.tex` Section 5:
  * Corollary 9 (lines 431–443): `ChebyshevFibonacci.fifteen_mul_fib_two_mul_sub_one` (line 434),
    `ChebyshevFibonacci.fifteen_mul_fib_four_mul` (line 435),
    `ChebyshevFibonacci.fifteen_mul_fib_two_mul` (line 437),
    `ChebyshevFibonacci.fifteen_mul_lucas_four_mul_sub` (line 438),
    `ChebyshevFibonacci.fifteen_mul_lucas_two_mul_sub_one` (line 439, repaired),
    `ChebyshevFibonacci.three_mul_lucas_two_mul_sub_two` (line 441), and
    `ChebyshevFibonacci.erratum_cor9_eq5_counterexample`.
  * Corollary 10 (lines 470–480): `ChebyshevFibonacci.eleven_mul_sum_fib_four_mul_lucas_six_mul`
    (line 473), `ChebyshevFibonacci.eleven_mul_sum_fib_four_mul_lucas_six_mul_add_three`
    (line 474), `ChebyshevFibonacci.eleven_mul_sum_lucas_four_mul_add_two_fib_six_mul_add_three`
    (line 477), `ChebyshevFibonacci.eleven_mul_sum_lucas_four_mul_add_two_fib_six_mul_add_six`
    (line 478).
  * Corollary 11 (lines 483–494): `ChebyshevFibonacci.fib_three_mul_eq_chebyshevT_four`
    (line 486), `ChebyshevFibonacci.fib_three_mul_add_four_mul_eq_chebyshevU_four` (line 487),
    `ChebyshevFibonacci.fib_three_mul_eq_binomial_four` (lines 486, 491),
    `ChebyshevFibonacci.fib_three_mul_add_four_mul_eq_binomial_four` (lines 487, 492).

## Formalization Notes

1. **Erratum 10** (Section 5, Corollary 9, line 439): the printed identity has `5 * L_{2(2n - 1)}`
   on the left-hand side instead of `15 * L_{2(2n - 1)}`. At `n = 1`, the printed left-hand side is
   `5 * L_2 = 15`, whereas the right-hand side evaluates to `9 * 4 + 36 / 4 = 45`. Refuted in
   `ChebyshevFibonacci.erratum_cor9_eq5_counterexample` and repaired in
   `ChebyshevFibonacci.fifteen_mul_lucas_two_mul_sub_one`.
-/

public section

namespace Papers.arxiv_2103_08015

namespace ChebyshevFibonacci

section Helpers

private lemma four_pow_sub_one (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (4 : K) ^ (n - 1) = (4 : K) ^ n / 4 := by
  have hpow : (4 : K) ^ n = (4 : K) ^ (n - 1) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]
  field_simp

private lemma inv_four_pow_sub_one (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    ((4 : K) ^ (n - 1))⁻¹ = 4 * ((4 : K) ^ n)⁻¹ := by
  rw [four_pow_sub_one K hn, inv_div, div_eq_mul_inv, mul_comm]

private lemma eval_fibPoly_three_halves_two_mul_sub_two (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.fibonacciPoly K (2 * n - 2)).eval (3 / 2 : K) =
      (2 / 5 : K) * ((4 : K) ^ n / 4 - 4 * ((4 : K) ^ n)⁻¹) := by
  rw [show 2 * n - 2 = 2 * (n - 1) from by omega, eval_fibonacciPoly_three_halves_two_mul,
    inv_four_pow_sub_one K hn, four_pow_sub_one K hn]

private lemma eval_fibPoly_three_halves_two_mul_sub_one (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.fibonacciPoly K (2 * n - 1)).eval (3 / 2 : K) =
      (1 / 5 : K) * ((4 : K) ^ n + 4 * ((4 : K) ^ n)⁻¹) := by
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 from by omega,
    eval_fibonacciPoly_three_halves_two_mul_add_one,
    inv_four_pow_sub_one K hn, four_pow_sub_one K hn]
  ring

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf0 : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f k = ∑ k ∈ Finset.range n, f k := by
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), hf0, zero_add]

private lemma eq_of_sqrt_five_mul_sub_eq_zero {a b : ℝ}
    (h : Real.sqrt 5 * (a - b) = 0) : a = b := by
  rcases mul_eq_zero.mp h with hsqrt | hdiff
  · exact absurd hsqrt (Real.sqrt_ne_zero'.mpr (by norm_num))
  · exact sub_eq_zero.mp hdiff

private lemma neg_sqrt_five_sq : (-Real.sqrt 5) ^ 2 = 5 := by
  rw [neg_sq, Real.sq_sqrt (by positivity)]

end Helpers

/-! ### Identities from specialization at `3 / 2` -/

section ThreeHalves

/-- Identity expressing `15 * F_{2(2n - 1)}` via powers of `4` and a weighted Fibonacci sum
for `n ≥ 1`. -/
theorem fifteen_mul_fib_two_mul_sub_one (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    15 * (Nat.fib (2 * (2 * n - 1)) : K) =
      5 * (4 : K) ^ n - 20 * ((4 : K) ^ n)⁻¹ +
        11 * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.fib (2 * (2 * n - 2 * k - 1)) : K) := by
  have h := congrArg (Polynomial.eval (3 / 2 : K)) (fibonacciPoly_two_mul_add K hn)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_finsetSum,
    eval_fibonacciPoly_three_halves_two_mul, eval_fibPoly_three_halves_two_mul_sub_two K hn,
    eval_chebyshevU_three_halves] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (2 / 5 : K) * ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) *
            (Nat.fib (2 * (2 * (n - k - 1)) + 2) : K) =
        (2 / 5 : K) * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.fib (2 * (2 * n - 2 * k - 1)) : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (2 * (n - k - 1)) + 2 = 2 * (2 * n - 2 * k - 1) from by omega]
    ring
  rw [hsum, show 2 * (2 * n - 2) + 2 = 2 * (2 * n - 1) from by omega] at h
  linear_combination -10 * h

/-- Identity expressing `15 * F_{4n}` via `4 ^ n - 4 ^ (-n)` and a weighted Fibonacci sum
for `n ≥ 1`. -/
theorem fifteen_mul_fib_four_mul (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    15 * (Nat.fib (4 * n) : K) =
      12 * ((4 : K) ^ n - ((4 : K) ^ n)⁻¹) +
        11 * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.fib (4 * (n - k)) : K) := by
  have h := congrArg (Polynomial.eval (3 / 2 : K)) (two_mul_X_mul_fibonacciPoly_two_mul K hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_finsetSum, eval_fibonacciPoly_three_halves_two_mul,
    eval_chebyshevU_three_halves] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (Nat.fib (2 * (2 * (n - k) - 1) + 2) : K) *
            ((2 / 5 : K) * ((4 : K) ^ k - ((4 : K) ^ k)⁻¹)) =
        (2 / 5 : K) * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.fib (4 * (n - k)) : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (2 * (n - k) - 1) + 2 = 4 * (n - k) from by omega]
    ring
  rw [hsum, show 2 * (2 * n - 1) + 2 = 4 * n from by omega] at h
  linear_combination -10 * h

/-- Identity expressing `15 * F_{2n}` via `4 ^ n - 4 ^ (-n)` and a weighted Fibonacci sum
for `n ≥ 1`. -/
theorem fifteen_mul_fib_two_mul (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    15 * (Nat.fib (2 * n) : K) =
      4 * ((4 : K) ^ n - ((4 : K) ^ n)⁻¹) -
        5 * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.fib (2 * (n - k)) : K) := by
  have h := congrArg (Polynomial.eval (3 / 2 : K)) (fibonacciPoly_two_mul_eq_X_mul_chebyshevU K hn)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_finsetSum,
    eval_fibonacciPoly_three_halves_two_mul, eval_chebyshevU_three_halves] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (Nat.fib (2 * (n - 1 - k) + 2) : K) *
            ((2 / 5 : K) * ((4 : K) ^ k - ((4 : K) ^ k)⁻¹)) =
        (2 / 5 : K) * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.fib (2 * (n - k)) : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (n - 1 - k) + 2 = 2 * (n - k) from by omega]
    ring
  rw [hsum, show 2 * (n - 1) + 2 = 2 * n from by omega] at h
  linear_combination -10 * h

/-- Identity expressing `15 * L_{4(n - 1)}` via powers of `4` and a weighted Lucas sum
for `n ≥ 1`. -/
theorem fifteen_mul_lucas_four_mul_sub (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    15 * (Nat.lucas (4 * (n - 1)) : K) =
      (4 : K) ^ n + 104 * ((4 : K) ^ n)⁻¹ +
        11 * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.lucas (4 * (n - k - 1)) : K) := by
  have h := congrArg (Polynomial.eval (3 / 2 : K)) (fibonacciPoly_two_mul_sub_mul K hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum,
    eval_fibonacciPoly_three_halves_two_mul, eval_fibPoly_three_halves_two_mul_sub_two K hn,
    eval_chebyshevT_three_halves] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (2 / 5 : K) * ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) *
            ((Nat.lucas (2 * (2 * (n - k - 1))) : K) / 2) =
        (1 / 5 : K) * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.lucas (4 * (n - k - 1)) : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (2 * (n - k - 1)) = 4 * (n - k - 1) from by omega]
    ring
  rw [hsum, show 2 * (2 * n - 2) = 4 * (n - 1) from by omega] at h
  linear_combination -20 * h

/-- Repaired identity expressing `15 * L_{2(2n - 1)}` via powers of `4` and a weighted Lucas sum
for `n ≥ 1`. -/
theorem fifteen_mul_lucas_two_mul_sub_one (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    15 * (Nat.lucas (2 * (2 * n - 1)) : K) =
      9 * (4 : K) ^ n + 36 * ((4 : K) ^ n)⁻¹ +
        11 * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.lucas (2 * (2 * n - 2 * k - 1)) : K) := by
  have h := congrArg (Polynomial.eval (3 / 2 : K)) (X_sq_mul_fibonacciPoly_two_mul_sub_one K hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_finsetSum, eval_fibPoly_three_halves_two_mul_sub_one K hn,
    eval_fibonacciPoly_three_halves_two_mul, eval_chebyshevT_three_halves] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          ((Nat.lucas (2 * (2 * (n - k) - 1)) : K) / 2) *
            ((2 / 5 : K) * ((4 : K) ^ k - ((4 : K) ^ k)⁻¹)) =
        (1 / 5 : K) * ∑ k ∈ Finset.Icc 1 (n - 1),
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.lucas (2 * (2 * n - 2 * k - 1)) : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (2 * (n - k) - 1) = 2 * (2 * n - 2 * k - 1) from by omega]
    ring
  rw [hsum] at h
  linear_combination -20 * h

/-- Identity expressing `3 * L_{2n - 2}` via powers of `4` and a weighted Lucas sum over
`0 ≤ k < n` for `n ≥ 1`. -/
theorem three_mul_lucas_two_mul_sub_two (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    3 * (Nat.lucas (2 * n - 2) : K) =
      (4 : K) ^ n + 8 * ((4 : K) ^ n)⁻¹ -
        ∑ k ∈ Finset.range n,
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.lucas (2 * (n - k - 1)) : K) := by
  have h := congrArg (Polynomial.eval (3 / 2 : K)) (fibonacciPoly_two_mul_sub_X_mul K hn)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_finsetSum,
    eval_fibonacciPoly_three_halves_two_mul, eval_fibPoly_three_halves_two_mul_sub_two K hn,
    eval_chebyshevT_three_halves] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          ((Nat.lucas (2 * (n - 1 - k)) : K) / 2) *
            ((2 / 5 : K) * ((4 : K) ^ k - ((4 : K) ^ k)⁻¹)) =
        (1 / 5 : K) * ∑ k ∈ Finset.range n,
          ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.lucas (2 * (n - k - 1)) : K) := by
    rw [← sum_Icc_one_eq_sum_range (f := fun k ↦
        ((4 : K) ^ k - ((4 : K) ^ k)⁻¹) * (Nat.lucas (2 * (n - k - 1)) : K)) (by simp) hn,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show 2 * (n - 1 - k) = 2 * (n - k - 1) from by omega]
    ring
  rw [hsum, show 2 * (n - 1) = 2 * n - 2 from by omega] at h
  linear_combination -4 * h

/-- Counterexample in `ℚ` refuting the printed leading coefficient `5` in the fifth `3 / 2`
specialization: at `n = 1`, the left-hand side evaluates to `15` while the right-hand side
evaluates to `45`. -/
theorem erratum_cor9_eq5_counterexample :
    ¬ ∀ n : ℕ, 1 ≤ n →
      5 * (Nat.lucas (2 * (2 * n - 1)) : ℚ) =
        9 * (4 : ℚ) ^ n + 36 * ((4 : ℚ) ^ n)⁻¹ +
          11 * ∑ k ∈ Finset.Icc 1 (n - 1),
            ((4 : ℚ) ^ k - ((4 : ℚ) ^ k)⁻¹) * (Nat.lucas (2 * (2 * n - 2 * k - 1)) : ℚ) := by
  intro h
  have h1 := h 1 le_rfl
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    mul_zero, add_zero, pow_one] at h1
  rw [show 2 * (2 * 1 - 1) = 2 from rfl, Nat.lucas_two] at h1
  norm_num at h1

end ThreeHalves

/-! ### Identities from specialization at `-Real.sqrt 5` -/

section NegSqrtFive

/-- Integer summation identity:
`11 * ∑ k ∈ Icc 1 n, F_{4k} * L_{6(n - k)} = 3 * L_{6n} - 2 * F_{4n + 4} + 18 * F_{4n}`. -/
theorem eleven_mul_sum_fib_four_mul_lucas_six_mul (n : ℕ) :
    11 * ∑ k ∈ Finset.Icc 1 n, (Nat.fib (4 * k) : ℤ) * (Nat.lucas (6 * (n - k)) : ℤ) =
      3 * (Nat.lucas (6 * n) : ℤ) - 2 * (Nat.fib (4 * n + 4) : ℤ) +
        18 * (Nat.fib (4 * n) : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  have h := congrArg (Polynomial.eval (-Real.sqrt 5))
    (fibonacciPoly_two_mul_sub_mul ℝ (by omega : 1 ≤ n + 1))
  simp only [Nat.add_sub_cancel, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum,
    show 2 * (n + 1) - 2 = 2 * n from by omega, eval_fibonacciPoly_neg_sqrt_five_two_mul,
    eval_chebyshevT_neg_sqrt_five_two_mul] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
          (-(Real.sqrt 5 / 3) * (Nat.fib (4 * k) : ℝ)) *
            ((Nat.lucas (6 * (n + 1 - k - 1)) : ℝ) / 2) =
        -(Real.sqrt 5 / 6) *
          ∑ k ∈ Finset.Icc 1 n, (Nat.fib (4 * k) : ℝ) * (Nat.lucas (6 * (n - k)) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - k - 1 = n - k from by omega]
    ring
  rw [hsum, show 4 * (n + 1) = 4 * n + 4 from by omega, neg_sqrt_five_sq] at h
  refine eq_of_sqrt_five_mul_sub_eq_zero ?_
  linear_combination -6 * h

/-- Integer summation identity:
`11 * ∑ k ∈ Icc 1 n, F_{4k} * L_{6(n - k) + 3} = 3 * L_{6n + 3} - 4 * F_{4n + 4} - 4 * F_{4n}`. -/
theorem eleven_mul_sum_fib_four_mul_lucas_six_mul_add_three (n : ℕ) :
    11 * ∑ k ∈ Finset.Icc 1 n, (Nat.fib (4 * k) : ℤ) * (Nat.lucas (6 * (n - k) + 3) : ℤ) =
      3 * (Nat.lucas (6 * n + 3) : ℤ) - 4 * (Nat.fib (4 * n + 4) : ℤ) -
        4 * (Nat.fib (4 * n) : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  have h := congrArg (Polynomial.eval (-Real.sqrt 5))
    (fibonacciPoly_two_mul_add ℝ (by omega : 1 ≤ n + 1))
  simp only [Nat.add_sub_cancel, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_finsetSum,
    show 2 * (n + 1) - 2 = 2 * n from by omega, eval_fibonacciPoly_neg_sqrt_five_two_mul,
    eval_chebyshevU_neg_sqrt_five_two_mul] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
          (-(Real.sqrt 5 / 3) * (Nat.fib (4 * k) : ℝ)) *
            ((Nat.lucas (6 * (n + 1 - k - 1) + 3) : ℝ) / 4) =
        -(Real.sqrt 5 / 12) *
          ∑ k ∈ Finset.Icc 1 n, (Nat.fib (4 * k) : ℝ) * (Nat.lucas (6 * (n - k) + 3) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - k - 1 = n - k from by omega]
    ring
  rw [hsum, show 4 * (n + 1) = 4 * n + 4 from by omega, neg_sqrt_five_sq] at h
  refine eq_of_sqrt_five_mul_sub_eq_zero ?_
  linear_combination -12 * h

/-- Integer summation identity:
`11 * ∑ k ∈ range (n + 1), L_{4k + 2} * F_{6(n - k) + 3} =`
`3 * (F_{6n + 9} - F_{6n + 3}) - 2 * (L_{4n + 6} - L_{4n + 2})`. -/
theorem eleven_mul_sum_lucas_four_mul_add_two_fib_six_mul_add_three (n : ℕ) :
    11 * ∑ k ∈ Finset.range (n + 1),
        (Nat.lucas (4 * k + 2) : ℤ) * (Nat.fib (6 * (n - k) + 3) : ℤ) =
      3 * ((Nat.fib (6 * n + 9) : ℤ) - (Nat.fib (6 * n + 3) : ℤ)) -
        2 * ((Nat.lucas (4 * n + 6) : ℤ) - (Nat.lucas (4 * n + 2) : ℤ)) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  have h := congrArg (Polynomial.eval (-Real.sqrt 5))
    (X_mul_fibonacciPoly_two_mul_add_one_sub ℝ (by omega : 1 ≤ n + 1))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_finsetSum, show 2 * (n + 1) - 1 = 2 * n + 1 from by omega,
    eval_fibonacciPoly_neg_sqrt_five_two_mul_add_one,
    eval_chebyshevT_neg_sqrt_five_two_mul_add_one] at h
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((Nat.lucas (4 * k + 2) : ℝ) / 3) *
            ((Polynomial.Chebyshev.T ℝ ((2 * (n + 1 - k) - 1 : ℕ) : ℤ)).eval (-Real.sqrt 5)) =
        -(Real.sqrt 5 / 6) * ∑ k ∈ Finset.range (n + 1),
          (Nat.lucas (4 * k + 2) : ℝ) * (Nat.fib (6 * (n - k) + 3) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show 2 * (n + 1 - k) - 1 = 2 * (n - k) + 1 from by omega,
      eval_chebyshevT_neg_sqrt_five_two_mul_add_one]
    ring
  rw [hsum, show 4 * (n + 1) + 2 = 4 * n + 6 from by omega,
    show 6 * (n + 1) + 3 = 6 * n + 9 from by omega, neg_sqrt_five_sq] at h
  refine eq_of_sqrt_five_mul_sub_eq_zero ?_
  linear_combination -6 * h

/-- Integer summation identity:
`11 * ∑ k ∈ range (n + 1), L_{4k + 2} * F_{6(n - k) + 6} =`
`3 * (F_{6n + 12} - F_{6n + 6}) - 8 * L_{4n + 6}`. -/
theorem eleven_mul_sum_lucas_four_mul_add_two_fib_six_mul_add_six (n : ℕ) :
    11 * ∑ k ∈ Finset.range (n + 1),
        (Nat.lucas (4 * k + 2) : ℤ) * (Nat.fib (6 * (n - k) + 6) : ℤ) =
      3 * ((Nat.fib (6 * n + 12) : ℤ) - (Nat.fib (6 * n + 6) : ℤ)) -
        8 * (Nat.lucas (4 * n + 6) : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  have h := congrArg (Polynomial.eval (-Real.sqrt 5))
    (two_mul_X_mul_fibonacciPoly_two_mul_add_one ℝ (by omega : 1 ≤ n + 1))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_finsetSum, show 2 * (n + 1) - 1 = 2 * n + 1 from by omega,
    eval_fibonacciPoly_neg_sqrt_five_two_mul_add_one,
    eval_chebyshevU_neg_sqrt_five_two_mul_add_one] at h
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((Nat.lucas (4 * k + 2) : ℝ) / 3) *
            ((Polynomial.Chebyshev.U ℝ ((2 * (n + 1 - k) - 1 : ℕ) : ℤ)).eval (-Real.sqrt 5)) =
        -(Real.sqrt 5 / 12) * ∑ k ∈ Finset.range (n + 1),
          (Nat.lucas (4 * k + 2) : ℝ) * (Nat.fib (6 * (n - k) + 6) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show 2 * (n + 1 - k) - 1 = 2 * (n - k) + 1 from by omega,
      eval_chebyshevU_neg_sqrt_five_two_mul_add_one]
    ring
  rw [hsum, show 4 * (n + 1) + 2 = 4 * n + 6 from by omega,
    show 6 * (n + 1) + 6 = 6 * n + 12 from by omega, neg_sqrt_five_sq] at h
  refine eq_of_sqrt_five_mul_sub_eq_zero ?_
  linear_combination -12 * h

end NegSqrtFive

/-! ### Identities from specialization at `4` -/

section EvalFour

/-- Mixed identity expressing `F_{3n}` in terms of `T_m(4)` over any commutative ring `R` for
`n ≥ 1`. -/
theorem fib_three_mul_eq_chebyshevT_four (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (3 * n) : R) =
      2 * (Polynomial.Chebyshev.T R (n - 1 : ℕ)).eval 4 -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * (Polynomial.Chebyshev.T R (n - 1 - k : ℕ)).eval 4 -
            2 * (Polynomial.Chebyshev.T R (n - 2 - k : ℕ)).eval 4) *
            (Nat.fib (3 * k) : R) := by
  have h := congrArg (fun p : Polynomial R ↦ 2 * p.eval 4)
    (fibonacciPoly_eq_chebyshevT_sub_sum R hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_finsetSum, mul_sub, Finset.mul_sum, two_mul_eval_fibonacciPoly_four] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 2),
          2 * ((4 * (Polynomial.Chebyshev.T R (n - 1 - k : ℕ)).eval 4 -
              2 * (Polynomial.Chebyshev.T R (n - 2 - k : ℕ)).eval 4) *
            (Polynomial.fibonacciPoly R k).eval 4) =
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * (Polynomial.Chebyshev.T R (n - 1 - k : ℕ)).eval 4 -
            2 * (Polynomial.Chebyshev.T R (n - 2 - k : ℕ)).eval 4) *
            (Nat.fib (3 * k) : R) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← two_mul_eval_fibonacciPoly_four R k]
      ring
  rwa [hsum] at h

/-- Mixed identity expressing `F_{3n} + 4 * F_{3n - 3}` in terms of `U_m(4)` over any commutative
ring `R` for `n ≥ 1`. -/
theorem fib_three_mul_add_four_mul_eq_chebyshevU_four (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (3 * n) : R) + 4 * (Nat.fib (3 * n - 3) : R) =
      2 * (Polynomial.Chebyshev.U R (n - 1 : ℕ)).eval 4 -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * (Polynomial.Chebyshev.U R (n - 1 - k : ℕ)).eval 4 -
            2 * (Polynomial.Chebyshev.U R (n - 2 - k : ℕ)).eval 4) *
            (Nat.fib (3 * k) : R) := by
  have h := congrArg (fun p : Polynomial R ↦ 2 * p.eval 4)
    (fibonacciPoly_add_X_mul_eq_chebyshevU_sub_sum R hn)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_finsetSum, mul_add, mul_sub, Finset.mul_sum] at h
  have h1 : 2 * (4 * (Polynomial.fibonacciPoly R (n - 1)).eval 4) =
      4 * (Nat.fib (3 * n - 3) : R) := by
    rw [mul_left_comm, two_mul_eval_fibonacciPoly_four, show 3 * (n - 1) = 3 * n - 3 from by omega]
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 2),
          2 * ((4 * (Polynomial.Chebyshev.U R (n - 1 - k : ℕ)).eval 4 -
              2 * (Polynomial.Chebyshev.U R (n - 2 - k : ℕ)).eval 4) *
            (Polynomial.fibonacciPoly R k).eval 4) =
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * (Polynomial.Chebyshev.U R (n - 1 - k : ℕ)).eval 4 -
            2 * (Polynomial.Chebyshev.U R (n - 2 - k : ℕ)).eval 4) *
            (Nat.fib (3 * k) : R) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← two_mul_eval_fibonacciPoly_four R k]
      ring
  rwa [two_mul_eval_fibonacciPoly_four, h1, hsum] at h

/-- Explicit binomial expansion of `F_{3n}` obtained by substituting the binomial formula for
`T_m(4)` over any field `K` of characteristic zero for `n ≥ 1`. -/
theorem fib_three_mul_eq_binomial_four (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (3 * n) : K) =
      2 * ((4 : K) ^ (n - 1) * ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          ((n - 1).choose (2 * j) : K) * (15 / 16 : K) ^ j) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * ((4 : K) ^ (n - 1 - k) * ∑ j ∈ Finset.range ((n - 1 - k) / 2 + 1),
              ((n - 1 - k).choose (2 * j) : K) * (15 / 16 : K) ^ j) -
            2 * ((4 : K) ^ (n - 2 - k) * ∑ j ∈ Finset.range ((n - 2 - k) / 2 + 1),
              ((n - 2 - k).choose (2 * j) : K) * (15 / 16 : K) ^ j)) *
            (Nat.fib (3 * k) : K) := by
  simpa only [eval_chebyshevT_four] using fib_three_mul_eq_chebyshevT_four K hn

/-- Explicit binomial expansion of `F_{3n} + 4 * F_{3n - 3}` obtained by substituting the binomial
formula for `U_m(4)` over any field `K` of characteristic zero for `n ≥ 1`. -/
theorem fib_three_mul_add_four_mul_eq_binomial_four (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (3 * n) : K) + 4 * (Nat.fib (3 * n - 3) : K) =
      2 * ((4 : K) ^ (n - 1) * ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          (n.choose (2 * j + 1) : K) * (15 / 16 : K) ^ j) -
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * ((4 : K) ^ (n - 1 - k) * ∑ j ∈ Finset.range ((n - 1 - k) / 2 + 1),
              ((n - k).choose (2 * j + 1) : K) * (15 / 16 : K) ^ j) -
            2 * ((4 : K) ^ (n - 2 - k) * ∑ j ∈ Finset.range ((n - 2 - k) / 2 + 1),
              ((n - 1 - k).choose (2 * j + 1) : K) * (15 / 16 : K) ^ j)) *
            (Nat.fib (3 * k) : K) := by
  have h := fib_three_mul_add_four_mul_eq_chebyshevU_four K hn
  rw [eval_chebyshevU_four, Nat.sub_add_cancel hn] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * (Polynomial.Chebyshev.U K (n - 1 - k : ℕ)).eval 4 -
            2 * (Polynomial.Chebyshev.U K (n - 2 - k : ℕ)).eval 4) *
            (Nat.fib (3 * k) : K) =
        ∑ k ∈ Finset.Icc 1 (n - 2),
          (4 * ((4 : K) ^ (n - 1 - k) * ∑ j ∈ Finset.range ((n - 1 - k) / 2 + 1),
              ((n - k).choose (2 * j + 1) : K) * (15 / 16 : K) ^ j) -
            2 * ((4 : K) ^ (n - 2 - k) * ∑ j ∈ Finset.range ((n - 2 - k) / 2 + 1),
              ((n - 1 - k).choose (2 * j + 1) : K) * (15 / 16 : K) ^ j)) *
            (Nat.fib (3 * k) : K) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [eval_chebyshevU_four, eval_chebyshevU_four, show n - 1 - k + 1 = n - k from by omega,
      show n - 2 - k + 1 = n - 1 - k from by omega]
  rwa [hsum] at h

end EvalFour

/-! ### Concrete small-`n` sanity checks -/

section Examples

example :
    15 * (Nat.fib (2 * (2 * 2 - 1)) : ℚ) =
      5 * (4 : ℚ) ^ 2 - 20 * ((4 : ℚ) ^ 2)⁻¹ +
        11 * ∑ k ∈ Finset.Icc 1 (2 - 1),
          ((4 : ℚ) ^ k - ((4 : ℚ) ^ k)⁻¹) * (Nat.fib (2 * (2 * 2 - 2 * k - 1)) : ℚ) :=
  fifteen_mul_fib_two_mul_sub_one ℚ (by omega)

example :
    15 * (Nat.lucas (2 * (2 * 1 - 1)) : ℚ) =
      9 * (4 : ℚ) ^ 1 + 36 * ((4 : ℚ) ^ 1)⁻¹ +
        11 * ∑ k ∈ Finset.Icc 1 (1 - 1),
          ((4 : ℚ) ^ k - ((4 : ℚ) ^ k)⁻¹) * (Nat.lucas (2 * (2 * 1 - 2 * k - 1)) : ℚ) :=
  fifteen_mul_lucas_two_mul_sub_one ℚ le_rfl

example :
    3 * (Nat.lucas (2 * 2 - 2) : ℚ) =
      (4 : ℚ) ^ 2 + 8 * ((4 : ℚ) ^ 2)⁻¹ -
        ∑ k ∈ Finset.range 2,
          ((4 : ℚ) ^ k - ((4 : ℚ) ^ k)⁻¹) * (Nat.lucas (2 * (2 - k - 1)) : ℚ) :=
  three_mul_lucas_two_mul_sub_two ℚ (by omega)

example :
    11 * ∑ k ∈ Finset.Icc 1 1, (Nat.fib (4 * k) : ℤ) * (Nat.lucas (6 * (1 - k)) : ℤ) = 66 := by
  rw [eleven_mul_sum_fib_four_mul_lucas_six_mul 1]
  have hl6 : Nat.lucas 6 = 18 := by
    rw [show (6 : ℕ) = 0 + 6 from rfl, lucas_add_six 0, show (3 : ℕ) = 1 + 2 from rfl,
      Nat.lucas_add_two, Nat.lucas_zero, Nat.lucas_one, Nat.lucas_two]
  norm_num [hl6, show Nat.fib 8 = 21 by decide, show Nat.fib 4 = 3 by decide]

example :
    11 * ∑ k ∈ Finset.range 1,
        (Nat.lucas (4 * k + 2) : ℤ) * (Nat.fib (6 * (0 - k) + 3) : ℤ) = 66 := by
  rw [eleven_mul_sum_lucas_four_mul_add_two_fib_six_mul_add_three 0]
  have hl6 : Nat.lucas 6 = 18 := by
    rw [show (6 : ℕ) = 0 + 6 from rfl, lucas_add_six 0, show (3 : ℕ) = 1 + 2 from rfl,
      Nat.lucas_add_two, Nat.lucas_zero, Nat.lucas_one, Nat.lucas_two]
  norm_num [hl6, Nat.lucas_two, show Nat.fib 9 = 34 by decide, show Nat.fib 3 = 2 by decide]

example : (Nat.fib (3 * 3) : ℤ) = 34 := by
  rw [fib_three_mul_eq_chebyshevT_four ℤ (by omega)]
  simp [Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one, show Nat.fib 3 = 2 by decide]

example : (Nat.fib (3 * 3) : ℚ) + 4 * (Nat.fib (3 * 3 - 3) : ℚ) = 66 := by
  rw [fib_three_mul_add_four_mul_eq_binomial_four ℚ (by omega)]
  simp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [show Nat.fib 3 = 2 by decide]

end Examples

end ChebyshevFibonacci

end Papers.arxiv_2103_08015

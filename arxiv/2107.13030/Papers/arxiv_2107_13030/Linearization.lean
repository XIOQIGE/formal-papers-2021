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
# Linearizing Powers of Fibonacci and Lucas Polynomials

This module formalizes Theorem 1, the worked sample derivations for `F_n ^ 7` and `F_n ^ 6`, the
specialization of Theorem 1 to Fibonacci and Lucas numbers (Remark, Section 2), and the odd- and
even-power linearizations of companion Lucas polynomials and Lucas numbers from Section 2 of Helmut
Prodinger, *One level summations for powers of Fibonacci and Lucas polynomials*
(`arXiv:2107.13030v1`).

## Main declarations

* Linearizing odd and even powers of Fibonacci polynomials (Theorem 1 and number specializations):
  `Papers.arxiv_2107_13030.neg_one_zpow_mul_sub_one`,
  `Papers.arxiv_2107_13030.pow_mul_fibonacciPoly_pow_two_mul_add_one`,
  `Papers.arxiv_2107_13030.pow_mul_fibonacciPoly_pow_two_mul`,
  `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_two_mul_add_one`,
  `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_two_mul`,
  `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_two_mul_of_one_le`,
  `Papers.arxiv_2107_13030.eval_fibonacciPoly_pow_two_mul_add_one`,
  `Papers.arxiv_2107_13030.eval_fibonacciPoly_pow_two_mul`,
  `Papers.arxiv_2107_13030.eval_fibonacciPoly_pow_two_mul_of_one_le`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_two_mul_add_one`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_two_mul`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_two_mul_of_one_le`,
  `Papers.arxiv_2107_13030.fib_pow_two_mul_add_one`,
  `Papers.arxiv_2107_13030.fib_pow_two_mul`.
* Worked expansions for `F_n ^ 7` and `F_n ^ 6`:
  `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_seven`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_binet_step`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_binet_chain`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_literal_line183_ne`,
  `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_six`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_six`,
  `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_six_binet_chain`.
* Powers of companion Lucas polynomials and Lucas numbers:
  `Papers.arxiv_2107_13030.eval_real_lucasPoly_pow_two_mul_add_one_binet_chain`,
  `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul_add_one`,
  `Papers.arxiv_2107_13030.eval_real_lucasPoly_pow_two_mul_binet_chain`,
  `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul`,
  `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul_literal_line208_ne`,
  `Papers.arxiv_2107_13030.lucas_pow_two_mul_add_one`,
  `Papers.arxiv_2107_13030.lucas_pow_two_mul`,
  `Papers.arxiv_2107_13030.lucas_pow_two_mul_literal_line208_ne`.

## Source correspondence

* `main.tex` (`arXiv:2107.13030v1`, lines 166–210):
  * Lines 166–176 (Theorem 1) & lines 196–197 (Remark on Fibonacci/Lucas numbers):
    `Papers.arxiv_2107_13030.neg_one_zpow_mul_sub_one`,
    `Papers.arxiv_2107_13030.pow_mul_fibonacciPoly_pow_two_mul_add_one`,
    `Papers.arxiv_2107_13030.pow_mul_fibonacciPoly_pow_two_mul`,
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_two_mul_add_one`,
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_two_mul`,
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_two_mul_of_one_le`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_pow_two_mul_add_one`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_pow_two_mul`,
    `Papers.arxiv_2107_13030.eval_fibonacciPoly_pow_two_mul_of_one_le`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_two_mul_add_one`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_two_mul`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_two_mul_of_one_le`,
    `Papers.arxiv_2107_13030.fib_pow_two_mul_add_one`,
    `Papers.arxiv_2107_13030.fib_pow_two_mul`.
  * Lines 178–195:
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_seven`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_binet_step`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_binet_chain`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_literal_line183_ne`,
    `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_six`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_six`,
    `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_six_binet_chain`.
  * Lines 199–209:
    `Papers.arxiv_2107_13030.eval_real_lucasPoly_pow_two_mul_add_one_binet_chain`,
    `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul_add_one`,
    `Papers.arxiv_2107_13030.eval_real_lucasPoly_pow_two_mul_binet_chain`,
    `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul`,
    `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul_literal_line208_ne`,
    `Papers.arxiv_2107_13030.lucas_pow_two_mul_add_one`,
    `Papers.arxiv_2107_13030.lucas_pow_two_mul`,
    `Papers.arxiv_2107_13030.lucas_pow_two_mul_literal_line208_ne`.

## Formalization notes

Two typographical statement discrepancies in `main.tex`
(`arXiv:2107.13030v1`, Section 2) are recorded here with counterexamples and repaired statements:

1. **Line 183 (intermediate Binet numerator for `F_n ^ 7`)**: The final paired summands are
   printed as `-35 (-1)^n α + 35 (-1)^n β` without the exponent `n` on `α` and `β`
   (`Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_literal_line183_ne` at
   `x = 1, n = 3`); restoring `-35 (-1)^n α^n + 35 (-1)^n β^n`
   (`Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_binet_step`) yields line 185
   (`Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven`).
2. **Line 208 (even powers `L_n ^ (2d)` of Lucas polynomials)**: Following line 207
   (`α^((2d - 2s)n) + β^((2d - 2s)n)`), line 208 prints the odd-case index `L_{(2d + 1 - 2s)n}` in
   place of `L_{(2d - 2s)n}` (`Papers.arxiv_2107_13030.lucas_pow_two_mul_literal_line208_ne` and
   `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul_literal_line208_ne` at `d = 1, n = 1`); the
   repaired identity with `L_{(2d - 2s)n}` is proved in
   `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul` and
   `Papers.arxiv_2107_13030.lucas_pow_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2107_13030

open Polynomial
open scoped Polynomial

/-! ### Symmetric binomial pairing helpers and polynomial lifting -/

section BinomialPairingHelpers

private lemma add_pow_eq_sum_choose_mul {A : Type*} [CommRing A] (a b : A) (m : ℕ) :
    (a + b) ^ m = ∑ s ∈ Finset.range (m + 1), (m.choose s : A) * a ^ (m - s) * b ^ s := by
  rw [add_comm, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma symm_sum_add_pow_odd {A : Type*} [CommRing A] (a b : A) (d : ℕ) :
    (∑ s ∈ Finset.range (2 * d + 2), ((2 * d + 1).choose s : A) * a ^ (2 * d + 1 - s) * b ^ s) =
      ∑ s ∈ Finset.range (d + 1), ((2 * d + 1).choose s : A) * (a * b) ^ s *
        (a ^ (2 * d + 1 - 2 * s) + b ^ (2 * d + 1 - 2 * s)) := by
  let f : ℕ → A := fun s ↦ ((2 * d + 1).choose s : A) * a ^ (2 * d + 1 - s) * b ^ s
  change ∑ s ∈ Finset.range (2 * d + 2), f s = _
  rw [show 2 * d + 2 = (d + 1) + (d + 1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun k ↦ f (d + 1 + k)) (d + 1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  dsimp only [f]
  rw [show d + 1 + (d + 1 - 1 - s) = 2 * d + 1 - s by omega,
    Nat.choose_symm (by omega : s ≤ 2 * d + 1), show 2 * d + 1 - (2 * d + 1 - s) = s by omega,
    show 2 * d + 1 - s = (2 * d + 1 - 2 * s) + s by omega, pow_add, pow_add]
  ring

private lemma symm_sum_add_pow_even {A : Type*} [CommRing A] (a b : A) (d : ℕ) :
    (∑ s ∈ Finset.range (2 * d + 1), ((2 * d).choose s : A) * a ^ (2 * d - s) * b ^ s) =
      (∑ s ∈ Finset.range d, ((2 * d).choose s : A) * (a * b) ^ s *
        (a ^ (2 * d - 2 * s) + b ^ (2 * d - 2 * s))) + ((2 * d).choose d : A) * (a * b) ^ d := by
  let f : ℕ → A := fun s ↦ ((2 * d).choose s : A) * a ^ (2 * d - s) * b ^ s
  change ∑ s ∈ Finset.range (2 * d + 1), f s = _
  rw [show 2 * d + 1 = (d + 1) + d by omega, Finset.sum_range_add, Finset.sum_range_succ,
    ← Finset.sum_range_reflect (fun k ↦ f (d + 1 + k)) d]
  have hcomb : ∀ x y z : A, x + y + z = (x + z) + y := fun _ _ _ ↦ by ring
  rw [hcomb, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd : s < d := Finset.mem_range.mp hs
    dsimp only [f]
    rw [show d + 1 + (d - 1 - s) = 2 * d - s by omega,
      Nat.choose_symm (by omega : s ≤ 2 * d), show 2 * d - (2 * d - s) = s by omega,
      show 2 * d - s = (2 * d - 2 * s) + s by omega, pow_add, pow_add]
    ring
  · dsimp only [f]
    rw [show 2 * d - d = d by omega, mul_pow]
    ring

private lemma sub_pow_odd_eq_symm_sum {A : Type*} [CommRing A] (a b : A) (d : ℕ) :
    (a - b) ^ (2 * d + 1) =
      ∑ s ∈ Finset.range (d + 1), (-1 : A) ^ s * (a * b) ^ s * ((2 * d + 1).choose s : A) *
        (a ^ (2 * d + 1 - 2 * s) - b ^ (2 * d + 1 - 2 * s)) := by
  rw [sub_eq_add_neg, add_pow_eq_sum_choose_mul, symm_sum_add_pow_odd]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hneg_b : (-b) ^ (2 * d + 1 - 2 * s) = -b ^ (2 * d + 1 - 2 * s) := by
    rw [show 2 * d + 1 - 2 * s = 2 * (d - s) + 1 by omega, Odd.neg_pow ⟨d - s, rfl⟩]
  rw [hneg_b, show a * -b = (-1 : A) * (a * b) by ring, mul_pow]
  ring

private lemma sub_pow_even_eq_symm_sum {A : Type*} [CommRing A] (a b : A) (d : ℕ) :
    (a - b) ^ (2 * d) =
      (∑ s ∈ Finset.range d, (-1 : A) ^ s * (a * b) ^ s * ((2 * d).choose s : A) *
        (a ^ (2 * d - 2 * s) + b ^ (2 * d - 2 * s))) +
        ((2 * d).choose d : A) * (-1 : A) ^ d * (a * b) ^ d := by
  rw [sub_eq_add_neg, add_pow_eq_sum_choose_mul, symm_sum_add_pow_even]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd : s < d := Finset.mem_range.mp hs
    have hneg_b : (-b) ^ (2 * d - 2 * s) = b ^ (2 * d - 2 * s) := by
      rw [show 2 * d - 2 * s = 2 * (d - s) by omega, Even.neg_pow ⟨d - s, two_mul (d - s)⟩]
    rw [hneg_b, show a * -b = (-1 : A) * (a * b) by ring, mul_pow]
    ring
  · rw [show a * -b = (-1 : A) * (a * b) by ring, mul_pow]
    ring

private lemma neg_one_pow_add_mul {A : Type*} [CommRing A] (s n : ℕ) :
    (-1 : A) ^ s * ((-1 : A) ^ n) ^ s = (-1 : A) ^ (s * (n + 1)) := by
  rw [← pow_mul, ← pow_add, show s + n * s = s * (n + 1) by ring]

private lemma int_poly_eq_of_eval_real_eq {p q : ℤ[X]}
    (h : ∀ x : ℝ, (p.map (Int.castRingHom ℝ)).eval x = (q.map (Int.castRingHom ℝ)).eval x) :
    p = q :=
  Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (Polynomial.funext h)

end BinomialPairingHelpers

/-! ### Linearizing odd and even powers of Fibonacci polynomials (Theorem 1) -/

section LinearizeFibonacciPowers

/-- In any field `K`, the integer-exponent sign `(-1) ^ (s * (n - 1))` equals the natural-exponent
sign `(-1) ^ (s * (n + 1))`. -/
theorem neg_one_zpow_mul_sub_one {K : Type*} [Field K] (s n : ℕ) :
    (-1 : K) ^ ((s : ℤ) * ((n : ℤ) - 1)) = (-1 : K) ^ (s * (n + 1)) := by
  have h2s : (-1 : K) ^ ((2 : ℤ) * (s : ℤ)) = 1 := by
    rw [zpow_mul, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hexp : ((s * (n + 1) : ℕ) : ℤ) = (s : ℤ) * ((n : ℤ) - 1) + (2 : ℤ) * (s : ℤ) := by
    push_cast
    ring
  rw [← zpow_natCast, hexp, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), h2s, mul_one]

private lemma eval_real_pow_mul_fib_odd (x : ℝ) (n d : ℕ) :
    (x ^ 2 + 4) ^ d * ((fibonacciPoly ℝ n).eval x) ^ (2 * d + 1) =
      ∑ s ∈ Finset.range (d + 1), (-1 : ℝ) ^ (s * (n + 1)) * ((2 * d + 1).choose s : ℝ) *
        (fibonacciPoly ℝ ((2 * d + 1 - 2 * s) * n)).eval x := by
  set α := fibonacciRootPos x
  set β := fibonacciRootNeg x
  have hne : α - β ≠ 0 := sub_ne_zero.mpr (fibonacciRootPos_ne_fibonacciRootNeg x)
  have hab : α ^ n * β ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, fibonacciRootPos_mul_fibonacciRootNeg]
  rw [eval_fibonacciPoly_eq_binet, div_pow]
  have hlhs : (x ^ 2 + 4) ^ d * ((α ^ n - β ^ n) ^ (2 * d + 1) / (α - β) ^ (2 * d + 1)) =
      (α ^ n - β ^ n) ^ (2 * d + 1) / (α - β) := by
    rw [pow_succ (α - β), pow_mul, fibonacciRootPos_sub_sq]
    have h4 : (x ^ 2 + 4) ^ d ≠ 0 := by positivity
    field_simp
  rw [hlhs, div_eq_iff hne, sub_pow_odd_eq_symm_sum (α ^ n) (β ^ n) d, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hab, neg_one_pow_add_mul, ← pow_mul, ← pow_mul, mul_comm (2 * d + 1 - 2 * s) n,
    eval_fibonacciPoly_eq_binet x (n * (2 * d + 1 - 2 * s))]
  have hdiv := div_mul_cancel₀ (α ^ (n * (2 * d + 1 - 2 * s)) - β ^ (n * (2 * d + 1 - 2 * s))) hne
  linear_combination (-1 : ℝ) ^ (s * (n + 1)) * ((2 * d + 1).choose s : ℝ) * hdiv.symm

private lemma eval_real_pow_mul_fib_even (x : ℝ) (n d : ℕ) :
    (x ^ 2 + 4) ^ d * ((fibonacciPoly ℝ n).eval x) ^ (2 * d) =
      (∑ s ∈ Finset.range d, (-1 : ℝ) ^ (s * (n + 1)) * ((2 * d).choose s : ℝ) *
        (lucasPoly ℝ ((2 * d - 2 * s) * n)).eval x) +
        ((2 * d).choose d : ℝ) * (-1 : ℝ) ^ (d * (n + 1)) := by
  set α := fibonacciRootPos x
  set β := fibonacciRootNeg x
  have hab : α ^ n * β ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, fibonacciRootPos_mul_fibonacciRootNeg]
  rw [eval_fibonacciPoly_eq_binet, div_pow, pow_mul (α - β) 2 d, fibonacciRootPos_sub_sq,
    mul_div_cancel₀ _ (by positivity : (x ^ 2 + 4) ^ d ≠ 0),
    sub_pow_even_eq_symm_sum (α ^ n) (β ^ n) d]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hab, neg_one_pow_add_mul, ← pow_mul, ← pow_mul, mul_comm n (2 * d - 2 * s),
      ← eval_lucasPoly_eq_binet]
  · rw [hab, mul_assoc, neg_one_pow_add_mul]

/-- **Theorem 1 (odd powers, cleared-denominator polynomial form).** Over any commutative ring `R`,
`(X ^ 2 + 4) ^ d * F_n(X) ^ (2d + 1) = ∑_{s = 0}^d (-1) ^ (s(n + 1)) * (2d + 1).choose s *
F_{(2d + 1 - 2s)n}(X)`. -/
theorem pow_mul_fibonacciPoly_pow_two_mul_add_one (R : Type*) [CommRing R] (n d : ℕ) :
    (X ^ 2 + 4) ^ d * fibonacciPoly R n ^ (2 * d + 1) =
      ∑ s ∈ Finset.range (d + 1), (-1 : R[X]) ^ (s * (n + 1)) * ((2 * d + 1).choose s : R[X]) *
        fibonacciPoly R ((2 * d + 1 - 2 * s) * n) := by
  have hint : (X ^ 2 + 4 : ℤ[X]) ^ d * fibonacciPoly ℤ n ^ (2 * d + 1) =
      ∑ s ∈ Finset.range (d + 1), (-1 : ℤ[X]) ^ (s * (n + 1)) * ((2 * d + 1).choose s : ℤ[X]) *
        fibonacciPoly ℤ ((2 * d + 1 - 2 * s) * n) := by
    refine int_poly_eq_of_eval_real_eq fun x ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_sum, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_natCast, map_fibonacciPoly, eval_mul, eval_pow, eval_add, eval_X, eval_ofNat,
      eval_finsetSum, eval_neg, eval_one, eval_natCast]
    exact eval_real_pow_mul_fib_odd x n d
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.map_sum, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_natCast, map_fibonacciPoly] using
      congrArg (Polynomial.map (Int.castRingHom R)) hint

/-- **Theorem 1 (even powers, cleared-denominator polynomial form).** Over any commutative ring `R`,
`(X ^ 2 + 4) ^ d * F_n(X) ^ (2d) = ∑_{s = 0}^{d - 1} (-1) ^ (s(n + 1)) * (2d).choose s *
L_{(2d - 2s)n}(X) + (2d).choose d * (-1) ^ (d(n + 1))`. -/
theorem pow_mul_fibonacciPoly_pow_two_mul (R : Type*) [CommRing R] (n d : ℕ) :
    (X ^ 2 + 4) ^ d * fibonacciPoly R n ^ (2 * d) =
      (∑ s ∈ Finset.range d, (-1 : R[X]) ^ (s * (n + 1)) * ((2 * d).choose s : R[X]) *
        lucasPoly R ((2 * d - 2 * s) * n)) +
        ((2 * d).choose d : R[X]) * (-1 : R[X]) ^ (d * (n + 1)) := by
  have hint : (X ^ 2 + 4 : ℤ[X]) ^ d * fibonacciPoly ℤ n ^ (2 * d) =
      (∑ s ∈ Finset.range d, (-1 : ℤ[X]) ^ (s * (n + 1)) * ((2 * d).choose s : ℤ[X]) *
        lucasPoly ℤ ((2 * d - 2 * s) * n)) +
        ((2 * d).choose d : ℤ[X]) * (-1 : ℤ[X]) ^ (d * (n + 1)) := by
    refine int_poly_eq_of_eval_real_eq fun x ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_sum, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_natCast, map_fibonacciPoly, map_lucasPoly, eval_mul, eval_pow, eval_add,
      eval_X, eval_ofNat, eval_finsetSum, eval_neg, eval_one, eval_natCast]
    exact eval_real_pow_mul_fib_even x n d
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.map_sum, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_natCast, map_fibonacciPoly, map_lucasPoly] using
      congrArg (Polynomial.map (Int.castRingHom R)) hint

/-- **Theorem 1 (odd powers, rational-function form).** Rational-function linearization of odd
powers of Fibonacci polynomials in `RatFunc K` over any field `K`. -/
theorem ratFunc_fibonacciPoly_pow_two_mul_add_one (K : Type*) [Field K] (n d : ℕ) :
    (algebraMap K[X] (RatFunc K) (fibonacciPoly K n)) ^ (2 * d + 1) =
      (1 / (RatFunc.X ^ 2 + 4) ^ d) *
        ∑ s ∈ Finset.range (d + 1), (-1 : RatFunc K) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
          ((2 * d + 1).choose s : RatFunc K) *
          algebraMap K[X] (RatFunc K) (fibonacciPoly K ((2 * d + 1 - 2 * s) * n)) := by
  have hden : ((RatFunc.X ^ 2 + 4 : RatFunc K) ^ d) ≠ 0 :=
    pow_ne_zero d (ratFunc_X_sq_add_four_ne_zero K)
  have h := congrArg (algebraMap K[X] (RatFunc K))
    (pow_mul_fibonacciPoly_pow_two_mul_add_one K n d)
  simp only [map_mul, map_pow, map_add, RatFunc.algebraMap_X, map_ofNat, map_sum, map_neg,
    map_one, map_natCast] at h
  simp_rw [neg_one_zpow_mul_sub_one]
  rwa [one_div, eq_inv_mul_iff_mul_eq₀ hden]

/-- **Theorem 1 (even powers, rational-function form).** Rational-function linearization of even
powers of Fibonacci polynomials in `RatFunc K` over any field `K`. -/
theorem ratFunc_fibonacciPoly_pow_two_mul (K : Type*) [Field K] (n d : ℕ) :
    (algebraMap K[X] (RatFunc K) (fibonacciPoly K n)) ^ (2 * d) =
      (1 / (RatFunc.X ^ 2 + 4) ^ d) *
          (∑ s ∈ Finset.range d, (-1 : RatFunc K) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
            ((2 * d).choose s : RatFunc K) *
            algebraMap K[X] (RatFunc K) (lucasPoly K ((2 * d - 2 * s) * n))) +
        (1 / (RatFunc.X ^ 2 + 4) ^ d) * ((2 * d).choose d : RatFunc K) *
          (-1 : RatFunc K) ^ ((d : ℤ) * ((n : ℤ) - 1)) := by
  have hden : ((RatFunc.X ^ 2 + 4 : RatFunc K) ^ d) ≠ 0 :=
    pow_ne_zero d (ratFunc_X_sq_add_four_ne_zero K)
  have h := congrArg (algebraMap K[X] (RatFunc K)) (pow_mul_fibonacciPoly_pow_two_mul K n d)
  simp only [map_mul, map_pow, map_add, RatFunc.algebraMap_X, map_ofNat, map_sum, map_neg,
    map_one, map_natCast] at h
  simp_rw [neg_one_zpow_mul_sub_one]
  rw [← inv_mul_cancel_left₀ hden (_ ^ (2 * d)), h, ← one_div]
  ring

/-- **Theorem 1 (positive even powers `1 ≤ d`, rational-function form).** Rational-function
linearization of positive even powers of Fibonacci polynomials in `RatFunc K`, written over
`0 ≤ s ≤ d - 1`. -/
theorem ratFunc_fibonacciPoly_pow_two_mul_of_one_le (K : Type*) [Field K] (n : ℕ) {d : ℕ}
    (hd : 1 ≤ d) :
    (algebraMap K[X] (RatFunc K) (fibonacciPoly K n)) ^ (2 * d) =
      (1 / (RatFunc.X ^ 2 + 4) ^ d) *
          (∑ s ∈ Finset.range (d - 1 + 1), (-1 : RatFunc K) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
            ((2 * d).choose s : RatFunc K) *
            algebraMap K[X] (RatFunc K) (lucasPoly K ((2 * d - 2 * s) * n))) +
        (1 / (RatFunc.X ^ 2 + 4) ^ d) * ((2 * d).choose d : RatFunc K) *
          (-1 : RatFunc K) ^ ((d : ℤ) * ((n : ℤ) - 1)) := by
  rw [Nat.sub_add_cancel hd]
  exact ratFunc_fibonacciPoly_pow_two_mul K n d

/-- **Theorem 1 (odd powers, field evaluation).** Pointwise linearization of odd powers of Fibonacci
polynomials at `x ∈ K` over any field `K` whenever `x ^ 2 + 4 ≠ 0`. -/
theorem eval_fibonacciPoly_pow_two_mul_add_one {K : Type*} [Field K] {x : K}
    (hx : x ^ 2 + 4 ≠ 0) (n d : ℕ) :
    ((fibonacciPoly K n).eval x) ^ (2 * d + 1) =
      (1 / (x ^ 2 + 4) ^ d) *
        ∑ s ∈ Finset.range (d + 1), (-1 : K) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
          ((2 * d + 1).choose s : K) * (fibonacciPoly K ((2 * d + 1 - 2 * s) * n)).eval x := by
  have hden : (x ^ 2 + 4) ^ d ≠ 0 := pow_ne_zero d hx
  have h := congrArg (eval x) (pow_mul_fibonacciPoly_pow_two_mul_add_one K n d)
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_finsetSum, eval_neg, eval_one,
    eval_natCast] at h
  simp_rw [neg_one_zpow_mul_sub_one]
  rwa [one_div, eq_inv_mul_iff_mul_eq₀ hden]

/-- **Theorem 1 (even powers, field evaluation).** Pointwise linearization of even powers of
Fibonacci polynomials at `x ∈ K` over any field `K` whenever `x ^ 2 + 4 ≠ 0`. -/
theorem eval_fibonacciPoly_pow_two_mul {K : Type*} [Field K] {x : K} (hx : x ^ 2 + 4 ≠ 0)
    (n d : ℕ) :
    ((fibonacciPoly K n).eval x) ^ (2 * d) =
      (1 / (x ^ 2 + 4) ^ d) *
          (∑ s ∈ Finset.range d, (-1 : K) ^ ((s : ℤ) * ((n : ℤ) - 1)) * ((2 * d).choose s : K) *
            (lucasPoly K ((2 * d - 2 * s) * n)).eval x) +
        (1 / (x ^ 2 + 4) ^ d) * ((2 * d).choose d : K) *
          (-1 : K) ^ ((d : ℤ) * ((n : ℤ) - 1)) := by
  have hden : (x ^ 2 + 4) ^ d ≠ 0 := pow_ne_zero d hx
  have h := congrArg (eval x) (pow_mul_fibonacciPoly_pow_two_mul K n d)
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_finsetSum, eval_neg, eval_one,
    eval_natCast] at h
  simp_rw [neg_one_zpow_mul_sub_one]
  rw [← inv_mul_cancel_left₀ hden (_ ^ (2 * d)), h, ← one_div]
  ring

/-- **Theorem 1 (positive even powers `1 ≤ d`, field evaluation).** Pointwise linearization of
positive even powers of Fibonacci polynomials at `x ∈ K` (`x ^ 2 + 4 ≠ 0`), written over
`0 ≤ s ≤ d - 1`. -/
theorem eval_fibonacciPoly_pow_two_mul_of_one_le {K : Type*} [Field K] {x : K} (hx : x ^ 2 + 4 ≠ 0)
    (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((fibonacciPoly K n).eval x) ^ (2 * d) =
      (1 / (x ^ 2 + 4) ^ d) *
          (∑ s ∈ Finset.range (d - 1 + 1), (-1 : K) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
            ((2 * d).choose s : K) * (lucasPoly K ((2 * d - 2 * s) * n)).eval x) +
        (1 / (x ^ 2 + 4) ^ d) * ((2 * d).choose d : K) *
          (-1 : K) ^ ((d : ℤ) * ((n : ℤ) - 1)) := by
  rw [Nat.sub_add_cancel hd]
  exact eval_fibonacciPoly_pow_two_mul hx n d

/-- **Theorem 1 (odd powers, real evaluation).** Unconditional pointwise linearization of odd powers
of real Fibonacci polynomials. -/
theorem eval_real_fibonacciPoly_pow_two_mul_add_one (x : ℝ) (n d : ℕ) :
    ((fibonacciPoly ℝ n).eval x) ^ (2 * d + 1) =
      (1 / (x ^ 2 + 4) ^ d) *
        ∑ s ∈ Finset.range (d + 1), (-1 : ℝ) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
          ((2 * d + 1).choose s : ℝ) * (fibonacciPoly ℝ ((2 * d + 1 - 2 * s) * n)).eval x :=
  eval_fibonacciPoly_pow_two_mul_add_one (by positivity) n d

/-- **Theorem 1 (even powers, real evaluation).** Unconditional pointwise linearization of even
powers of real Fibonacci polynomials. -/
theorem eval_real_fibonacciPoly_pow_two_mul (x : ℝ) (n d : ℕ) :
    ((fibonacciPoly ℝ n).eval x) ^ (2 * d) =
      (1 / (x ^ 2 + 4) ^ d) *
          (∑ s ∈ Finset.range d, (-1 : ℝ) ^ ((s : ℤ) * ((n : ℤ) - 1)) * ((2 * d).choose s : ℝ) *
            (lucasPoly ℝ ((2 * d - 2 * s) * n)).eval x) +
        (1 / (x ^ 2 + 4) ^ d) * ((2 * d).choose d : ℝ) *
          (-1 : ℝ) ^ ((d : ℤ) * ((n : ℤ) - 1)) :=
  eval_fibonacciPoly_pow_two_mul (by positivity) n d

/-- **Theorem 1 (positive even powers `1 ≤ d`, real evaluation).** Unconditional pointwise
linearization of positive even powers of real Fibonacci polynomials over `0 ≤ s ≤ d - 1`. -/
theorem eval_real_fibonacciPoly_pow_two_mul_of_one_le (x : ℝ) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((fibonacciPoly ℝ n).eval x) ^ (2 * d) =
      (1 / (x ^ 2 + 4) ^ d) *
          (∑ s ∈ Finset.range (d - 1 + 1), (-1 : ℝ) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
            ((2 * d).choose s : ℝ) * (lucasPoly ℝ ((2 * d - 2 * s) * n)).eval x) +
        (1 / (x ^ 2 + 4) ^ d) * ((2 * d).choose d : ℝ) *
          (-1 : ℝ) ^ ((d : ℤ) * ((n : ℤ) - 1)) := by
  rw [Nat.sub_add_cancel hd]
  exact eval_real_fibonacciPoly_pow_two_mul x n d

/-- Specialization of Theorem 1 (odd powers) at `x = 1` over `ℚ`, expressing `F_n ^ (2d + 1)` as a
single sum of Fibonacci numbers (Section 2 Remark). -/
theorem fib_pow_two_mul_add_one (n d : ℕ) :
    (Nat.fib n : ℚ) ^ (2 * d + 1) =
      (1 / (5 : ℚ) ^ d) *
        ∑ s ∈ Finset.range (d + 1), (-1 : ℚ) ^ ((s : ℤ) * ((n : ℤ) - 1)) *
          ((2 * d + 1).choose s : ℚ) * (Nat.fib ((2 * d + 1 - 2 * s) * n) : ℚ) := by
  have h := eval_fibonacciPoly_pow_two_mul_add_one (K := ℚ) (x := 1) (by norm_num) n d
  simp only [eval_one_fibonacciPoly] at h
  rw [show ((1 : ℚ) ^ 2 + 4) = 5 by norm_num] at h
  exact h

/-- Specialization of Theorem 1 (even powers) at `x = 1` over `ℚ`, expressing `F_n ^ (2d)` cleanly
in terms of companion Lucas numbers `Nat.lucas` (Section 2 Remark). -/
theorem fib_pow_two_mul (n d : ℕ) :
    (Nat.fib n : ℚ) ^ (2 * d) =
      (1 / (5 : ℚ) ^ d) *
          (∑ s ∈ Finset.range d, (-1 : ℚ) ^ ((s : ℤ) * ((n : ℤ) - 1)) * ((2 * d).choose s : ℚ) *
            (Nat.lucas ((2 * d - 2 * s) * n) : ℚ)) +
        (1 / (5 : ℚ) ^ d) * ((2 * d).choose d : ℚ) *
          (-1 : ℚ) ^ ((d : ℤ) * ((n : ℤ) - 1)) := by
  have h := eval_fibonacciPoly_pow_two_mul (K := ℚ) (x := 1) (by norm_num) n d
  simp only [eval_one_fibonacciPoly, eval_one_lucasPoly] at h
  rw [show ((1 : ℚ) ^ 2 + 4) = 5 by norm_num] at h
  exact h

end LinearizeFibonacciPowers

/-! ### Worked expansions for `F_n ^ 7` and `F_n ^ 6` -/

section SamplePowers

private lemma neg_one_pow_two_mul_succ {A : Type*} [CommRing A] (n : ℕ) :
    (-1 : A) ^ (2 * (n + 1)) = 1 := by
  rw [pow_mul]
  norm_num

private lemma neg_one_pow_three_mul_succ {A : Type*} [CommRing A] (n : ℕ) :
    (-1 : A) ^ (3 * (n + 1)) = -((-1 : A) ^ n) := by
  rw [show 3 * (n + 1) = 2 * (n + 1) + n + 1 by omega, pow_succ, pow_add,
    neg_one_pow_two_mul_succ]
  ring

private lemma pow_mul_fibonacciPoly_pow_seven (R : Type*) [CommRing R] (n : ℕ) :
    (X ^ 2 + 4) ^ 3 * fibonacciPoly R n ^ 7 =
      fibonacciPoly R (7 * n) - 7 * (-1 : R[X]) ^ n * fibonacciPoly R (5 * n) +
        21 * fibonacciPoly R (3 * n) - 35 * (-1 : R[X]) ^ n * fibonacciPoly R n := by
  rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, pow_mul_fibonacciPoly_pow_two_mul_add_one R n 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul,
    pow_zero, one_mul, Nat.choose_zero_right]
  have h1 : (-1 : R[X]) ^ (n + 1) = -((-1 : R[X]) ^ n) := by
    rw [pow_succ]
    ring
  rw [show 2 * 3 + 1 - 2 * 0 = 7 from rfl, show 2 * 3 + 1 - 2 * 1 = 5 from rfl,
    show 2 * 3 + 1 - 2 * 2 = 3 from rfl, show (2 * 3 + 1 - 2 * 3) * n = n by omega,
    show (2 * 3 + 1 : ℕ) = 7 from rfl, show Nat.choose 7 1 = 7 from rfl,
    show Nat.choose 7 2 = 21 from rfl, show Nat.choose 7 3 = 35 from rfl,
    h1, neg_one_pow_two_mul_succ, neg_one_pow_three_mul_succ]
  push_cast
  ring

private lemma pow_mul_fibonacciPoly_pow_six (R : Type*) [CommRing R] (n : ℕ) :
    (X ^ 2 + 4) ^ 3 * fibonacciPoly R n ^ 6 =
      lucasPoly R (6 * n) - 6 * (-1 : R[X]) ^ n * lucasPoly R (4 * n) +
        15 * lucasPoly R (2 * n) - 20 * (-1 : R[X]) ^ n := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul_fibonacciPoly_pow_two_mul R n 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul,
    pow_zero, one_mul, Nat.choose_zero_right]
  have h1 : (-1 : R[X]) ^ (n + 1) = -((-1 : R[X]) ^ n) := by
    rw [pow_succ]
    ring
  rw [show 2 * 3 - 2 * 0 = 6 from rfl, show 2 * 3 - 2 * 1 = 4 from rfl,
    show 2 * 3 - 2 * 2 = 2 from rfl, show (2 * 3 : ℕ) = 6 from rfl,
    show Nat.choose 6 1 = 6 from rfl, show Nat.choose 6 2 = 15 from rfl,
    show Nat.choose 6 3 = 20 from rfl, h1, neg_one_pow_two_mul_succ, neg_one_pow_three_mul_succ]
  push_cast
  ring

/-- Seventh-power linearization of `fibonacciPoly K n` in `RatFunc K` over any field `K`. -/
theorem ratFunc_fibonacciPoly_pow_seven (K : Type*) [Field K] (n : ℕ) :
    (algebraMap K[X] (RatFunc K) (fibonacciPoly K n)) ^ 7 =
      (algebraMap K[X] (RatFunc K) (fibonacciPoly K (7 * n)) -
          7 * (-1 : RatFunc K) ^ n * algebraMap K[X] (RatFunc K) (fibonacciPoly K (5 * n)) +
          21 * algebraMap K[X] (RatFunc K) (fibonacciPoly K (3 * n)) -
          35 * (-1 : RatFunc K) ^ n * algebraMap K[X] (RatFunc K) (fibonacciPoly K n)) /
        (RatFunc.X ^ 2 + 4) ^ 3 := by
  have hden : ((RatFunc.X ^ 2 + 4 : RatFunc K) ^ 3) ≠ 0 :=
    pow_ne_zero 3 (ratFunc_X_sq_add_four_ne_zero K)
  have h := congrArg (algebraMap K[X] (RatFunc K)) (pow_mul_fibonacciPoly_pow_seven K n)
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_X, map_ofNat, map_neg,
    map_one] at h
  rw [eq_div_iff hden, mul_comm, h]

/-- Pointwise seventh-power linearization of real Fibonacci polynomials. -/
theorem eval_real_fibonacciPoly_pow_seven (x : ℝ) (n : ℕ) :
    ((fibonacciPoly ℝ n).eval x) ^ 7 =
      ((fibonacciPoly ℝ (7 * n)).eval x - 7 * (-1 : ℝ) ^ n * (fibonacciPoly ℝ (5 * n)).eval x +
          21 * (fibonacciPoly ℝ (3 * n)).eval x - 35 * (-1 : ℝ) ^ n * (fibonacciPoly ℝ n).eval x) /
        (x ^ 2 + 4) ^ 3 := by
  have hden : (x ^ 2 + 4) ^ 3 ≠ 0 := by positivity
  have h := congrArg (eval x) (pow_mul_fibonacciPoly_pow_seven ℝ n)
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_ofNat, eval_neg, eval_one] at h
  rw [eq_div_iff hden, mul_comm, h]

/-- Paired intermediate Binet representation of `((fibonacciPoly ℝ n).eval x) ^ 7` with final
terms `-35 * (-1) ^ n * α ^ n + 35 * (-1) ^ n * β ^ n` in the numerator. -/
theorem eval_real_fibonacciPoly_pow_seven_binet_step (x : ℝ) (n : ℕ) :
    ((fibonacciPoly ℝ n).eval x) ^ 7 =
      (fibonacciRootPos x ^ (7 * n) - fibonacciRootNeg x ^ (7 * n) -
          7 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ (5 * n) +
          7 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ (5 * n) +
          21 * fibonacciRootPos x ^ (3 * n) - 21 * fibonacciRootNeg x ^ (3 * n) -
          35 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ n +
          35 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ n) /
        ((fibonacciRootPos x - fibonacciRootNeg x) * (x ^ 2 + 4) ^ 3) := by
  have hne : fibonacciRootPos x - fibonacciRootNeg x ≠ 0 :=
    sub_ne_zero.mpr (fibonacciRootPos_ne_fibonacciRootNeg x)
  have hden : (x ^ 2 + 4) ^ 3 ≠ 0 := by positivity
  rw [eval_real_fibonacciPoly_pow_seven, eval_fibonacciPoly_eq_binet x (7 * n),
    eval_fibonacciPoly_eq_binet x (5 * n), eval_fibonacciPoly_eq_binet x (3 * n),
    eval_fibonacciPoly_eq_binet x n]
  field_simp
  ring

/-- Complete four-step real Binet derivation chain for the `F_n ^ 7` sample computation
(`main.tex`, Section 2, lines 180–185, with the repaired exponent `n` on line 183). -/
theorem eval_real_fibonacciPoly_pow_seven_binet_chain (x : ℝ) (n : ℕ) :
    ((fibonacciPoly ℝ n).eval x) ^ 7 =
        (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 7 /
          (fibonacciRootPos x - fibonacciRootNeg x) ^ 7 ∧
      (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 7 /
          (fibonacciRootPos x - fibonacciRootNeg x) ^ 7 =
        (fibonacciRootPos x ^ (7 * n) - 7 * fibonacciRootPos x ^ (6 * n) * fibonacciRootNeg x ^ n +
            21 * fibonacciRootPos x ^ (5 * n) * fibonacciRootNeg x ^ (2 * n) -
            35 * fibonacciRootPos x ^ (4 * n) * fibonacciRootNeg x ^ (3 * n) +
            35 * fibonacciRootPos x ^ (3 * n) * fibonacciRootNeg x ^ (4 * n) -
            21 * fibonacciRootPos x ^ (2 * n) * fibonacciRootNeg x ^ (5 * n) +
            7 * fibonacciRootPos x ^ n * fibonacciRootNeg x ^ (6 * n) -
            fibonacciRootNeg x ^ (7 * n)) /
          ((fibonacciRootPos x - fibonacciRootNeg x) * (x ^ 2 + 4) ^ 3) ∧
      (fibonacciRootPos x ^ (7 * n) - 7 * fibonacciRootPos x ^ (6 * n) * fibonacciRootNeg x ^ n +
            21 * fibonacciRootPos x ^ (5 * n) * fibonacciRootNeg x ^ (2 * n) -
            35 * fibonacciRootPos x ^ (4 * n) * fibonacciRootNeg x ^ (3 * n) +
            35 * fibonacciRootPos x ^ (3 * n) * fibonacciRootNeg x ^ (4 * n) -
            21 * fibonacciRootPos x ^ (2 * n) * fibonacciRootNeg x ^ (5 * n) +
            7 * fibonacciRootPos x ^ n * fibonacciRootNeg x ^ (6 * n) -
            fibonacciRootNeg x ^ (7 * n)) /
          ((fibonacciRootPos x - fibonacciRootNeg x) * (x ^ 2 + 4) ^ 3) =
        (fibonacciRootPos x ^ (7 * n) - fibonacciRootNeg x ^ (7 * n) -
            7 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ (5 * n) +
            7 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ (5 * n) +
            21 * fibonacciRootPos x ^ (3 * n) - 21 * fibonacciRootNeg x ^ (3 * n) -
            35 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ n +
            35 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ n) /
          ((fibonacciRootPos x - fibonacciRootNeg x) * (x ^ 2 + 4) ^ 3) ∧
      (fibonacciRootPos x ^ (7 * n) - fibonacciRootNeg x ^ (7 * n) -
            7 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ (5 * n) +
            7 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ (5 * n) +
            21 * fibonacciRootPos x ^ (3 * n) - 21 * fibonacciRootNeg x ^ (3 * n) -
            35 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ n +
            35 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ n) /
          ((fibonacciRootPos x - fibonacciRootNeg x) * (x ^ 2 + 4) ^ 3) =
        ((fibonacciPoly ℝ (7 * n)).eval x -
            7 * (-1 : ℝ) ^ n * (fibonacciPoly ℝ (5 * n)).eval x +
            21 * (fibonacciPoly ℝ (3 * n)).eval x -
            35 * (-1 : ℝ) ^ n * (fibonacciPoly ℝ n).eval x) /
          (x ^ 2 + 4) ^ 3 := by
  have h1 : ((fibonacciPoly ℝ n).eval x) ^ 7 =
      (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 7 /
        (fibonacciRootPos x - fibonacciRootNeg x) ^ 7 := by
    rw [eval_fibonacciPoly_eq_binet, div_pow]
  have h2 : (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 7 /
        (fibonacciRootPos x - fibonacciRootNeg x) ^ 7 =
      (fibonacciRootPos x ^ (7 * n) - 7 * fibonacciRootPos x ^ (6 * n) * fibonacciRootNeg x ^ n +
          21 * fibonacciRootPos x ^ (5 * n) * fibonacciRootNeg x ^ (2 * n) -
          35 * fibonacciRootPos x ^ (4 * n) * fibonacciRootNeg x ^ (3 * n) +
          35 * fibonacciRootPos x ^ (3 * n) * fibonacciRootNeg x ^ (4 * n) -
          21 * fibonacciRootPos x ^ (2 * n) * fibonacciRootNeg x ^ (5 * n) +
          7 * fibonacciRootPos x ^ n * fibonacciRootNeg x ^ (6 * n) -
          fibonacciRootNeg x ^ (7 * n)) /
        ((fibonacciRootPos x - fibonacciRootNeg x) * (x ^ 2 + 4) ^ 3) := by
    have hden7 : (fibonacciRootPos x - fibonacciRootNeg x) ^ 7 =
        (fibonacciRootPos x - fibonacciRootNeg x) * (x ^ 2 + 4) ^ 3 := by
      rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, pow_succ, pow_mul, fibonacciRootPos_sub_sq, mul_comm]
    rw [hden7]
    congr 1
    simp only [mul_comm _ n, pow_mul]
    ring
  have hstep := eval_real_fibonacciPoly_pow_seven_binet_step x n
  have hfin := eval_real_fibonacciPoly_pow_seven x n
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← h2, ← h1, hstep]
  · rw [← hstep, hfin]

/-- Counterexample at `x = 1, n = 3` refuting the unexponentiated `-35 * (-1) ^ n * α +
35 * (-1) ^ n * β` numerator in the seventh-power Binet computation. -/
theorem eval_real_fibonacciPoly_pow_seven_literal_line183_ne :
    ((fibonacciPoly ℝ 3).eval 1) ^ 7 ≠
      (fibonacciRootPos 1 ^ 21 - fibonacciRootNeg 1 ^ 21 -
          7 * (-1 : ℝ) ^ 3 * fibonacciRootPos 1 ^ 15 +
          7 * (-1 : ℝ) ^ 3 * fibonacciRootNeg 1 ^ 15 +
          21 * fibonacciRootPos 1 ^ 9 - 21 * fibonacciRootNeg 1 ^ 9 -
          35 * (-1 : ℝ) ^ 3 * fibonacciRootPos 1 +
          35 * (-1 : ℝ) ^ 3 * fibonacciRootNeg 1) /
        ((fibonacciRootPos 1 - fibonacciRootNeg 1) * (1 ^ 2 + 4) ^ 3) := by
  intro hlit
  have htrue := eval_real_fibonacciPoly_pow_seven_binet_step 1 3
  simp only [Nat.reduceMul] at htrue
  rw [htrue] at hlit
  have hne : fibonacciRootPos 1 - fibonacciRootNeg 1 ≠ 0 :=
    sub_ne_zero.mpr (fibonacciRootPos_ne_fibonacciRootNeg 1)
  have hden : (fibonacciRootPos 1 - fibonacciRootNeg 1) * ((1 : ℝ) ^ 2 + 4) ^ 3 ≠ 0 :=
    mul_ne_zero hne (by positivity)
  have hnum := (div_left_inj₀ hden).mp hlit
  have hdiff : fibonacciRootPos 1 ^ 3 - fibonacciRootNeg 1 ^ 3 =
      2 * (fibonacciRootPos 1 - fibonacciRootNeg 1) := by
    have hb := eval_fibonacciPoly_eq_binet 1 3
    have hf3 : (fibonacciPoly ℝ 3).eval 1 = 2 := by
      rw [eval_one_fibonacciPoly, show Nat.fib 3 = 2 from rfl]
      norm_num
    rw [hf3] at hb
    exact ((eq_div_iff hne).mp hb).symm
  have hsub0 : 35 * (fibonacciRootPos 1 - fibonacciRootNeg 1) = 0 := by
    rw [show (-1 : ℝ) ^ 3 = -1 by norm_num] at hnum
    linarith [hnum, hdiff]
  exact mul_ne_zero (by norm_num) hne hsub0

/-- Sixth-power linearization of `fibonacciPoly K n` in `RatFunc K` over any field `K`. -/
theorem ratFunc_fibonacciPoly_pow_six (K : Type*) [Field K] (n : ℕ) :
    (algebraMap K[X] (RatFunc K) (fibonacciPoly K n)) ^ 6 =
      (algebraMap K[X] (RatFunc K) (lucasPoly K (6 * n)) -
          6 * (-1 : RatFunc K) ^ n * algebraMap K[X] (RatFunc K) (lucasPoly K (4 * n)) +
          15 * algebraMap K[X] (RatFunc K) (lucasPoly K (2 * n)) -
          20 * (-1 : RatFunc K) ^ n) /
        (RatFunc.X ^ 2 + 4) ^ 3 := by
  have hden : ((RatFunc.X ^ 2 + 4 : RatFunc K) ^ 3) ≠ 0 :=
    pow_ne_zero 3 (ratFunc_X_sq_add_four_ne_zero K)
  have h := congrArg (algebraMap K[X] (RatFunc K)) (pow_mul_fibonacciPoly_pow_six K n)
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_X, map_ofNat, map_neg,
    map_one] at h
  rw [eq_div_iff hden, mul_comm, h]

/-- Pointwise sixth-power linearization of real Fibonacci polynomials. -/
theorem eval_real_fibonacciPoly_pow_six (x : ℝ) (n : ℕ) :
    ((fibonacciPoly ℝ n).eval x) ^ 6 =
      ((lucasPoly ℝ (6 * n)).eval x - 6 * (-1 : ℝ) ^ n * (lucasPoly ℝ (4 * n)).eval x +
          15 * (lucasPoly ℝ (2 * n)).eval x - 20 * (-1 : ℝ) ^ n) /
        (x ^ 2 + 4) ^ 3 := by
  have hden : (x ^ 2 + 4) ^ 3 ≠ 0 := by positivity
  have h := congrArg (eval x) (pow_mul_fibonacciPoly_pow_six ℝ n)
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_ofNat, eval_neg, eval_one] at h
  rw [eq_div_iff hden, mul_comm, h]

/-- Complete four-step real Binet derivation chain for the `F_n ^ 6` sample computation
(`main.tex`, Section 2, lines 189–194). -/
theorem eval_real_fibonacciPoly_pow_six_binet_chain (x : ℝ) (n : ℕ) :
    ((fibonacciPoly ℝ n).eval x) ^ 6 =
        (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 6 /
          (fibonacciRootPos x - fibonacciRootNeg x) ^ 6 ∧
      (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 6 /
          (fibonacciRootPos x - fibonacciRootNeg x) ^ 6 =
        (fibonacciRootPos x ^ (6 * n) - 6 * fibonacciRootPos x ^ (5 * n) * fibonacciRootNeg x ^ n +
            15 * fibonacciRootPos x ^ (4 * n) * fibonacciRootNeg x ^ (2 * n) -
            20 * fibonacciRootPos x ^ (3 * n) * fibonacciRootNeg x ^ (3 * n) +
            15 * fibonacciRootPos x ^ (2 * n) * fibonacciRootNeg x ^ (4 * n) -
            6 * fibonacciRootPos x ^ n * fibonacciRootNeg x ^ (5 * n) +
            fibonacciRootNeg x ^ (6 * n)) /
          (x ^ 2 + 4) ^ 3 ∧
      (fibonacciRootPos x ^ (6 * n) - 6 * fibonacciRootPos x ^ (5 * n) * fibonacciRootNeg x ^ n +
            15 * fibonacciRootPos x ^ (4 * n) * fibonacciRootNeg x ^ (2 * n) -
            20 * fibonacciRootPos x ^ (3 * n) * fibonacciRootNeg x ^ (3 * n) +
            15 * fibonacciRootPos x ^ (2 * n) * fibonacciRootNeg x ^ (4 * n) -
            6 * fibonacciRootPos x ^ n * fibonacciRootNeg x ^ (5 * n) +
            fibonacciRootNeg x ^ (6 * n)) /
          (x ^ 2 + 4) ^ 3 =
        (fibonacciRootPos x ^ (6 * n) - 6 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ (4 * n) +
            15 * fibonacciRootPos x ^ (2 * n) - 20 * (-1 : ℝ) ^ n +
            15 * fibonacciRootNeg x ^ (2 * n) - 6 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ (4 * n) +
            fibonacciRootNeg x ^ (6 * n)) /
          (x ^ 2 + 4) ^ 3 ∧
      (fibonacciRootPos x ^ (6 * n) - 6 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ (4 * n) +
            15 * fibonacciRootPos x ^ (2 * n) - 20 * (-1 : ℝ) ^ n +
            15 * fibonacciRootNeg x ^ (2 * n) - 6 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ (4 * n) +
            fibonacciRootNeg x ^ (6 * n)) /
          (x ^ 2 + 4) ^ 3 =
        ((lucasPoly ℝ (6 * n)).eval x - 6 * (-1 : ℝ) ^ n * (lucasPoly ℝ (4 * n)).eval x +
            15 * (lucasPoly ℝ (2 * n)).eval x - 20 * (-1 : ℝ) ^ n) /
          (x ^ 2 + 4) ^ 3 := by
  have h1 : ((fibonacciPoly ℝ n).eval x) ^ 6 =
      (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 6 /
        (fibonacciRootPos x - fibonacciRootNeg x) ^ 6 := by
    rw [eval_fibonacciPoly_eq_binet, div_pow]
  have h2 : (fibonacciRootPos x ^ n - fibonacciRootNeg x ^ n) ^ 6 /
        (fibonacciRootPos x - fibonacciRootNeg x) ^ 6 =
      (fibonacciRootPos x ^ (6 * n) - 6 * fibonacciRootPos x ^ (5 * n) * fibonacciRootNeg x ^ n +
          15 * fibonacciRootPos x ^ (4 * n) * fibonacciRootNeg x ^ (2 * n) -
          20 * fibonacciRootPos x ^ (3 * n) * fibonacciRootNeg x ^ (3 * n) +
          15 * fibonacciRootPos x ^ (2 * n) * fibonacciRootNeg x ^ (4 * n) -
          6 * fibonacciRootPos x ^ n * fibonacciRootNeg x ^ (5 * n) +
          fibonacciRootNeg x ^ (6 * n)) /
        (x ^ 2 + 4) ^ 3 := by
    have hden6 : (fibonacciRootPos x - fibonacciRootNeg x) ^ 6 = (x ^ 2 + 4) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, fibonacciRootPos_sub_sq]
    rw [hden6]
    congr 1
    simp only [mul_comm _ n, pow_mul]
    ring
  have h4 : (fibonacciRootPos x ^ (6 * n) - 6 * (-1 : ℝ) ^ n * fibonacciRootPos x ^ (4 * n) +
          15 * fibonacciRootPos x ^ (2 * n) - 20 * (-1 : ℝ) ^ n +
          15 * fibonacciRootNeg x ^ (2 * n) - 6 * (-1 : ℝ) ^ n * fibonacciRootNeg x ^ (4 * n) +
          fibonacciRootNeg x ^ (6 * n)) /
        (x ^ 2 + 4) ^ 3 =
      ((lucasPoly ℝ (6 * n)).eval x - 6 * (-1 : ℝ) ^ n * (lucasPoly ℝ (4 * n)).eval x +
          15 * (lucasPoly ℝ (2 * n)).eval x - 20 * (-1 : ℝ) ^ n) /
        (x ^ 2 + 4) ^ 3 := by
    rw [eval_lucasPoly_eq_binet x (6 * n), eval_lucasPoly_eq_binet x (4 * n),
      eval_lucasPoly_eq_binet x (2 * n)]
    ring
  have hfin := eval_real_fibonacciPoly_pow_six x n
  refine ⟨h1, h2, ?_, h4⟩
  rw [← h2, ← h1, h4, hfin]

end SamplePowers

/-! ### Linearizing odd and even powers of companion Lucas polynomials -/

section LinearizeLucasPowers

/-- Full three-step Binet derivation chain for odd powers `((lucasPoly ℝ n).eval x) ^ (2d + 1)` of
real companion Lucas polynomials. -/
theorem eval_real_lucasPoly_pow_two_mul_add_one_binet_chain (x : ℝ) (n d : ℕ) :
    ((lucasPoly ℝ n).eval x) ^ (2 * d + 1) =
        ∑ s ∈ Finset.range (2 * d + 2), ((2 * d + 1).choose s : ℝ) *
          fibonacciRootPos x ^ ((2 * d + 1 - s) * n) * fibonacciRootNeg x ^ (s * n) ∧
      (∑ s ∈ Finset.range (2 * d + 2), ((2 * d + 1).choose s : ℝ) *
          fibonacciRootPos x ^ ((2 * d + 1 - s) * n) * fibonacciRootNeg x ^ (s * n)) =
        ∑ s ∈ Finset.range (d + 1), ((2 * d + 1).choose s : ℝ) * (-1 : ℝ) ^ (s * n) *
          (fibonacciRootPos x ^ ((2 * d + 1 - 2 * s) * n) +
            fibonacciRootNeg x ^ ((2 * d + 1 - 2 * s) * n)) ∧
      (∑ s ∈ Finset.range (d + 1), ((2 * d + 1).choose s : ℝ) * (-1 : ℝ) ^ (s * n) *
          (fibonacciRootPos x ^ ((2 * d + 1 - 2 * s) * n) +
            fibonacciRootNeg x ^ ((2 * d + 1 - 2 * s) * n))) =
        ∑ s ∈ Finset.range (d + 1), ((2 * d + 1).choose s : ℝ) * (-1 : ℝ) ^ (s * n) *
          (lucasPoly ℝ ((2 * d + 1 - 2 * s) * n)).eval x := by
  set α := fibonacciRootPos x
  set β := fibonacciRootNeg x
  have hab : α ^ n * β ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, fibonacciRootPos_mul_fibonacciRootNeg]
  refine ⟨?_, ?_, Finset.sum_congr rfl fun s _ ↦ by rw [eval_lucasPoly_eq_binet]⟩
  · rw [eval_lucasPoly_eq_binet, add_pow_eq_sum_choose_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← pow_mul, ← pow_mul, mul_comm n (2 * d + 1 - s), mul_comm n s]
  · trans ∑ s ∈ Finset.range (2 * d + 2),
        ((2 * d + 1).choose s : ℝ) * (α ^ n) ^ (2 * d + 1 - s) * (β ^ n) ^ s
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm n, mul_comm n]
    · rw [symm_sum_add_pow_odd]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hab, ← pow_mul, mul_comm n s, ← pow_mul, ← pow_mul, mul_comm n (2 * d + 1 - 2 * s)]

/-- Linearization of odd powers of companion Lucas polynomials over any commutative ring `R`:
`L_n(X) ^ (2d + 1) = ∑_{s = 0}^d (2d + 1).choose s * (-1) ^ (sn) * L_{(2d + 1 - 2s)n}(X)`. -/
theorem lucasPoly_pow_two_mul_add_one (R : Type*) [CommRing R] (n d : ℕ) :
    lucasPoly R n ^ (2 * d + 1) =
      ∑ s ∈ Finset.range (d + 1), ((2 * d + 1).choose s : R[X]) * (-1 : R[X]) ^ (s * n) *
        lucasPoly R ((2 * d + 1 - 2 * s) * n) := by
  have hint : lucasPoly ℤ n ^ (2 * d + 1) =
      ∑ s ∈ Finset.range (d + 1), ((2 * d + 1).choose s : ℤ[X]) * (-1 : ℤ[X]) ^ (s * n) *
        lucasPoly ℤ ((2 * d + 1 - 2 * s) * n) := by
    refine int_poly_eq_of_eval_real_eq fun x ↦ ?_
    simp only [Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_natCast,
      Polynomial.map_neg, Polynomial.map_one, map_lucasPoly, eval_pow, eval_finsetSum, eval_mul,
      eval_natCast, eval_neg, eval_one]
    have hc := eval_real_lucasPoly_pow_two_mul_add_one_binet_chain x n d
    exact hc.1.trans (hc.2.1.trans hc.2.2)
  simpa only [Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_natCast,
    Polynomial.map_neg, Polynomial.map_one, map_lucasPoly] using
      congrArg (Polynomial.map (Int.castRingHom R)) hint

/-- Full three-step Binet derivation chain for even powers `((lucasPoly ℝ n).eval x) ^ (2d)` of
real companion Lucas polynomials. -/
theorem eval_real_lucasPoly_pow_two_mul_binet_chain (x : ℝ) (n d : ℕ) :
    ((lucasPoly ℝ n).eval x) ^ (2 * d) =
        ∑ s ∈ Finset.range (2 * d + 1), ((2 * d).choose s : ℝ) *
          fibonacciRootPos x ^ ((2 * d - s) * n) * fibonacciRootNeg x ^ (s * n) ∧
      (∑ s ∈ Finset.range (2 * d + 1), ((2 * d).choose s : ℝ) *
          fibonacciRootPos x ^ ((2 * d - s) * n) * fibonacciRootNeg x ^ (s * n)) =
        (∑ s ∈ Finset.range d, ((2 * d).choose s : ℝ) * (-1 : ℝ) ^ (s * n) *
           (fibonacciRootPos x ^ ((2 * d - 2 * s) * n) +
            fibonacciRootNeg x ^ ((2 * d - 2 * s) * n))) +
          ((2 * d).choose d : ℝ) * (-1 : ℝ) ^ (d * n) ∧
      ((∑ s ∈ Finset.range d, ((2 * d).choose s : ℝ) * (-1 : ℝ) ^ (s * n) *
          (fibonacciRootPos x ^ ((2 * d - 2 * s) * n) +
            fibonacciRootNeg x ^ ((2 * d - 2 * s) * n))) +
          ((2 * d).choose d : ℝ) * (-1 : ℝ) ^ (d * n)) =
        (∑ s ∈ Finset.range d, ((2 * d).choose s : ℝ) * (-1 : ℝ) ^ (s * n) *
          (lucasPoly ℝ ((2 * d - 2 * s) * n)).eval x) +
          ((2 * d).choose d : ℝ) * (-1 : ℝ) ^ (d * n) := by
  set α := fibonacciRootPos x
  set β := fibonacciRootNeg x
  have hab : α ^ n * β ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, fibonacciRootPos_mul_fibonacciRootNeg]
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_lucasPoly_eq_binet, add_pow_eq_sum_choose_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← pow_mul, ← pow_mul, mul_comm n (2 * d - s), mul_comm n s]
  · trans ∑ s ∈ Finset.range (2 * d + 1),
        ((2 * d).choose s : ℝ) * (α ^ n) ^ (2 * d - s) * (β ^ n) ^ s
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm n, mul_comm n]
    · rw [symm_sum_add_pow_even]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hab, ← pow_mul, mul_comm n s, ← pow_mul, ← pow_mul, mul_comm n (2 * d - 2 * s)]
      · rw [hab, ← pow_mul, mul_comm n d]
  · congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [eval_lucasPoly_eq_binet]

/-- Linearization of even powers of companion Lucas polynomials over any commutative ring `R`:
`L_n(X) ^ (2d) = ∑_{s = 0}^{d - 1} (2d).choose s * (-1) ^ (sn) * L_{(2d - 2s)n}(X) +
(2d).choose d * (-1) ^ (dn)`. -/
theorem lucasPoly_pow_two_mul (R : Type*) [CommRing R] (n d : ℕ) :
    lucasPoly R n ^ (2 * d) =
      (∑ s ∈ Finset.range d, ((2 * d).choose s : R[X]) * (-1 : R[X]) ^ (s * n) *
        lucasPoly R ((2 * d - 2 * s) * n)) + ((2 * d).choose d : R[X]) * (-1 : R[X]) ^ (d * n) := by
  have hint : lucasPoly ℤ n ^ (2 * d) =
      (∑ s ∈ Finset.range d, ((2 * d).choose s : ℤ[X]) * (-1 : ℤ[X]) ^ (s * n) *
        lucasPoly ℤ ((2 * d - 2 * s) * n)) + ((2 * d).choose d : ℤ[X]) * (-1 : ℤ[X]) ^ (d * n) := by
    refine int_poly_eq_of_eval_real_eq fun x ↦ ?_
    simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_one, map_lucasPoly, eval_pow,
      eval_add, eval_finsetSum, eval_mul, eval_natCast, eval_neg, eval_one]
    have hc := eval_real_lucasPoly_pow_two_mul_binet_chain x n d
    exact hc.1.trans (hc.2.1.trans hc.2.2)
  simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_natCast, Polynomial.map_neg, Polynomial.map_one, map_lucasPoly] using
      congrArg (Polynomial.map (Int.castRingHom R)) hint

/-- Counterexample in `ℤ[X]` at `d = 1, n = 1` showing that replacing the even-power index
`(2d - 2s) * n` by `(2d + 1 - 2s) * n` in the `L_n ^ (2d)` expansion fails (`X ^ 2 ≠ X ^ 3 +
3 * X - 2`). -/
theorem lucasPoly_pow_two_mul_literal_line208_ne :
    lucasPoly ℤ 1 ^ (2 * 1) ≠
      (∑ s ∈ Finset.range 1, ((2 * 1).choose s : ℤ[X]) * (-1 : ℤ[X]) ^ (s * 1) *
        lucasPoly ℤ ((2 * 1 + 1 - 2 * s) * 1)) +
        ((2 * 1).choose 1 : ℤ[X]) * (-1 : ℤ[X]) ^ (1 * 1) := by
  intro h
  have h1 := congrArg (eval 1) h
  simp only [eval_pow, eval_one_lucasPoly, eval_add, Finset.sum_range_one, eval_mul, eval_natCast,
    eval_neg, eval_one] at h1
  have hl3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  rw [Nat.lucas_one, show (2 * 1 + 1 - 2 * 0) * 1 = 3 from rfl, hl3,
    show Nat.choose (2 * 1) 0 = 1 from rfl, show Nat.choose (2 * 1) 1 = 2 from rfl] at h1
  norm_num at h1

/-- Linearization of odd powers of companion Lucas numbers in `ℤ`:
`lucas n ^ (2d + 1) = ∑_{s = 0}^d (2d + 1).choose s * (-1) ^ (sn) * lucas ((2d + 1 - 2s)n)`. -/
theorem lucas_pow_two_mul_add_one (n d : ℕ) :
    (Nat.lucas n : ℤ) ^ (2 * d + 1) =
      ∑ s ∈ Finset.range (d + 1),
        ((2 * d + 1).choose s : ℤ) * (-1 : ℤ) ^ (s * n) * Nat.lucas ((2 * d + 1 - 2 * s) * n) := by
  have h := congrArg (eval 1) (lucasPoly_pow_two_mul_add_one ℤ n d)
  simpa only [eval_pow, eval_one_lucasPoly, eval_finsetSum, eval_mul, eval_natCast, eval_neg,
    eval_one] using h

/-- Linearization of even powers of companion Lucas numbers in `ℤ`:
`lucas n ^ (2d) = ∑_{s = 0}^{d - 1} (2d).choose s * (-1) ^ (sn) * lucas ((2d - 2s)n) +
(2d).choose d * (-1) ^ (dn)`. -/
theorem lucas_pow_two_mul (n d : ℕ) :
    (Nat.lucas n : ℤ) ^ (2 * d) =
      (∑ s ∈ Finset.range d,
        ((2 * d).choose s : ℤ) * (-1 : ℤ) ^ (s * n) * Nat.lucas ((2 * d - 2 * s) * n)) +
        ((2 * d).choose d : ℤ) * (-1 : ℤ) ^ (d * n) := by
  have h := congrArg (eval 1) (lucasPoly_pow_two_mul ℤ n d)
  simpa only [eval_pow, eval_one_lucasPoly, eval_add, eval_finsetSum, eval_mul, eval_natCast,
    eval_neg, eval_one] using h

/-- Counterexample in `ℤ` at `d = 1, n = 1` showing that replacing `(2d - 2s) * n` by
`(2d + 1 - 2s) * n` in the `lucas n ^ (2d)` expansion fails (`1 ≠ 2`). -/
theorem lucas_pow_two_mul_literal_line208_ne :
    (Nat.lucas 1 : ℤ) ^ (2 * 1) ≠
      (∑ s ∈ Finset.range 1,
        ((2 * 1).choose s : ℤ) * (-1 : ℤ) ^ (s * 1) * Nat.lucas ((2 * 1 + 1 - 2 * s) * 1)) +
        ((2 * 1).choose 1 : ℤ) * (-1 : ℤ) ^ (1 * 1) := by
  have hl3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  rw [Finset.sum_range_one, Nat.lucas_one, show (2 * 1 + 1 - 2 * 0) * 1 = 3 from rfl, hl3,
    show Nat.choose (2 * 1) 0 = 1 from rfl, show Nat.choose (2 * 1) 1 = 2 from rfl]
  norm_num

end LinearizeLucasPowers

end Papers.arxiv_2107_13030

end

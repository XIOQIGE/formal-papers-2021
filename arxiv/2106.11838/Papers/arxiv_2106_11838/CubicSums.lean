module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Some Weighted
   Generalized Fibonacci Number Summation Identities, Part 2", arXiv:2106.11838,
   https://arxiv.org/abs/2106.11838. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11838.Identities
public import Mathlib.Data.Rat.Cast.CharZero

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic and Quartic Weighted Generalized Fibonacci Summation Identities

This module formalizes under standard Lean axioms the general weighted cubic generalized
Fibonacci summation identities, their derivation identities, the cubic and quartic Fibonacci and
Lucas summation identities, and all generalized cubic and weighted cubic Fibonacci/Lucas examples
from M. J. Kronenburg's paper *Some Weighted Generalized Fibonacci Number Summation Identities,
Part 2* (`arXiv:2106.11838`).

## Main declarations

* General weighted cubic summation identities (division-free ring forms, field forms, and
  unconditional rational specializations): `sum_weighted_cubic_add_add_add`,
  `sum_weighted_cubic_add_add_sub`, `sum_weighted_cubic_add_sub_sub`,
  `sum_weighted_cubic_two_mul`.
* Cubic derivation identities: `genFib_mul_three_eq`, `sum_weighted_genFib_two_mul_mul`,
  `sum_weighted_alt_genFib`, `sum_weighted_alt_genFib_expanded`.
* Cubic and quartic Fibonacci/Lucas sums: `sum_fib_pow_three`, `sum_fib_pow_three_cassini`,
  `sum_fib_three_mul`, `sum_alt_fib`, `sum_fib_pow_three_eq_fib_three_mul`,
  `sum_fib_two_mul_pow_three`, `sum_fib_pow_four`, `sum_lucas_pow_three`,
  `sum_lucas_pow_three_cassini`, `sum_lucas_three_mul`, `sum_alt_lucas`,
  `sum_lucas_pow_three_eq_lucas_three_mul`, `sum_lucas_pow_four`.
* Generalized cubic examples and weighted cubic Fibonacci/Lucas sums: `sum_cubic_add_add_add`,
  `sum_alt_cubic_add_add_add`, `sum_cubic_add_add_sub`, `sum_alt_cubic_add_add_sub` (with
  erratum witness `sum_alt_cubic_add_add_sub_printed_counterexample`), `sum_cubic_add_sub_sub`,
  `sum_alt_cubic_add_sub_sub`, `sum_cubic_two_mul`, `sum_mul_fib_pow_three`,
  `sum_sq_mul_fib_pow_three`, `sum_inv_two_pow_mul_fib_pow_three`,
  `sum_inv_three_pow_mul_fib_pow_three`, `sum_alt_fib_pow_three`,
  `sum_alt_fib_pow_three_eq_fib_three_mul`, `sum_alt_mul_fib_pow_three`,
  `sum_alt_sq_mul_fib_pow_three`, `sum_mul_lucas_pow_three`, `sum_sq_mul_lucas_pow_three`.

## Source correspondence

From `main.tex`:
* Section 3 (lines 179–214): ``–``.
* Section 6 (lines 489–515): triple-product expansion and auxiliary sums.
* Section 7 (lines 561–640) & Section 12 (lines 1380–1384, 1401, 1419–1423, 1434–1438):
  cubic and quartic Fibonacci/Lucas sums.
* Section 12 (lines 1330–1432): ``–`` and all generalized and
  weighted cubic examples.

## Formalization Notes

* Section 12 (line 1355): in the alternating mixed cubic sum `\sum_{k=0}^n (-1)^k G_{p+k}
  H_{q+k} K_{r-k}`, the printed last term `- G_{p-1} H_{q-1} G_{r+2}` should be
  `- G_{p-1} H_{q-1} K_{r+2}`; proved in `sum_alt_cubic_add_add_sub` and refuted as printed in
  `sum_alt_cubic_add_add_sub_printed_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2106_11838

/-! ### Private recurrence-offset reduction and rational nonvanishing helpers -/

private theorem gf_sub_eq {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m k a b : ℤ)
    (ha : Int.fib (-k - 1) = a) (hb : Int.fib (-k) = b) :
    G (m - k) = (a : R) * G m + (b : R) * G (m + 1) := by
  have h := hG.apply_add m (-k)
  rw [← sub_eq_add_neg, ha, hb] at h; rw [h]; ring

private theorem gf_add_eq {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m k a b : ℤ)
    (ha : Int.fib (k - 1) = a) (hb : Int.fib k = b) :
    G (m + k) = (a : R) * G m + (b : R) * G (m + 1) := by
  have h := hG.apply_add m k
  rw [ha, hb] at h; rw [h]; ring

private theorem gf_sub6 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m - 6) = 13 * G m - 8 * G (m + 1) := by
  simpa [sub_eq_add_neg] using gf_sub_eq hG m 6 13 (-8) (by decide) (by decide)
private theorem gf_sub5 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m - 5) = -8 * G m + 5 * G (m + 1) := by
  simpa [sub_eq_add_neg] using gf_sub_eq hG m 5 (-8) 5 (by decide) (by decide)
private theorem gf_sub4 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m - 4) = 5 * G m - 3 * G (m + 1) := by
  simpa [sub_eq_add_neg] using gf_sub_eq hG m 4 5 (-3) (by decide) (by decide)
private theorem gf_sub3 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m - 3) = -3 * G m + 2 * G (m + 1) := by
  simpa [sub_eq_add_neg] using gf_sub_eq hG m 3 (-3) 2 (by decide) (by decide)
private theorem gf_sub2 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m - 2) = 2 * G m - G (m + 1) := by
  simpa [sub_eq_add_neg] using gf_sub_eq hG m 2 2 (-1) (by decide) (by decide)
private theorem gf_sub1 {R : Type*} [Ring R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m - 1) = G (m + 1) - G m := hG.apply_sub_one m
private theorem gf_add2 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 2) = G m + G (m + 1) := by
  simpa using gf_add_eq hG m 2 1 1 (by decide) (by decide)
private theorem gf_add3 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 3) = G m + 2 * G (m + 1) := by
  simpa using gf_add_eq hG m 3 1 2 (by decide) (by decide)
private theorem gf_add4 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 4) = 2 * G m + 3 * G (m + 1) := by
  simpa using gf_add_eq hG m 4 2 3 (by decide) (by decide)
private theorem gf_add5 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 5) = 3 * G m + 5 * G (m + 1) := by
  simpa using gf_add_eq hG m 5 3 5 (by decide) (by decide)
private theorem gf_add6 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 6) = 5 * G m + 8 * G (m + 1) := by
  simpa using gf_add_eq hG m 6 5 8 (by decide) (by decide)
private theorem gf_add7 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 7) = 8 * G m + 13 * G (m + 1) := by
  simpa using gf_add_eq hG m 7 8 13 (by decide) (by decide)
private theorem gf_add8 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 8) = 13 * G m + 21 * G (m + 1) := by
  simpa using gf_add_eq hG m 8 13 21 (by decide) (by decide)
private theorem gf_add9 {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G) (m : ℤ) :
    G (m + 9) = 21 * G m + 34 * G (m + 1) := by
  simpa using gf_add_eq hG m 9 21 34 (by decide) (by decide)

private theorem negOnePow_natCast_cast {R : Type*} [Ring R] (n : ℕ) :
    (((n : ℤ).negOnePow : ℤ) : R) = (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih,
      pow_succ, mul_neg_one]

private theorem five_mul_fib_succ_pow_three {R : Type*} [CommRing R] (n : ℕ) :
    5 * (Int.fib ((n : ℤ) + 1) : R) ^ 3 =
      (Int.fib (3 * (n : ℤ)) : R) + 2 * (Int.fib (3 * (n : ℤ) + 1) : R) +
        3 * (-1 : R) ^ n * (Int.fib ((n : ℤ) + 1) : R) := by
  have hF := isGenFib_int_fib (R := R)
  have hpow := five_mul_fib_pow_three (R := R) ((n + 1 : ℕ) : ℤ)
  rw [negOnePow_natCast_cast, pow_succ (-1 : R) n,
    show 3 * ((n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 3 by omega,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, gf_add3 hF (3 * (n : ℤ))] at hpow
  linear_combination hpow

private theorem lucas_succ_pow_three {R : Type*} [CommRing R] (n : ℕ) :
    (Int.lucas ((n : ℤ) + 1) : R) ^ 3 =
      (Int.lucas (3 * (n : ℤ)) : R) + 2 * (Int.lucas (3 * (n : ℤ) + 1) : R) -
        3 * (-1 : R) ^ n * (Int.lucas ((n : ℤ) + 1) : R) := by
  have hL := isGenFib_int_lucas (R := R)
  have hpow := lucas_pow_three_ring (R := R) ((n + 1 : ℕ) : ℤ)
  rw [negOnePow_natCast_cast, pow_succ (-1 : R) n,
    show 3 * ((n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 3 by omega,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, gf_add3 hL (3 * (n : ℤ))] at hpow
  linear_combination hpow

private theorem gf_succ_three_add_two {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G)
    (n : ℕ) :
    G (3 * ((n + 1 : ℕ) : ℤ) + 2) = 3 * G (3 * (n : ℤ)) + 5 * G (3 * (n : ℤ) + 1) := by
  rw [show 3 * ((n + 1 : ℕ) : ℤ) + 2 = 3 * (n : ℤ) + 5 by omega, gf_add5 hG]

private theorem gf_succ_three_add_one {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G)
    (n : ℕ) :
    G (3 * ((n + 1 : ℕ) : ℤ) + 1) = 2 * G (3 * (n : ℤ)) + 3 * G (3 * (n : ℤ) + 1) := by
  rw [show 3 * ((n + 1 : ℕ) : ℤ) + 1 = 3 * (n : ℤ) + 4 by omega, gf_add4 hG]

private theorem gf_succ_sub_three {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G)
    (n : ℕ) :
    G (((n + 1 : ℕ) : ℤ) - 3) = 2 * G (n : ℤ) - G ((n : ℤ) + 1) := by
  rw [show ((n + 1 : ℕ) : ℤ) - 3 = (n : ℤ) - 2 by omega, gf_sub2 hG]

private theorem gf_succ_sub_six {R : Type*} [CommRing R] {G : ℤ → R} (hG : IsGenFib G)
    (n : ℕ) :
    G (((n + 1 : ℕ) : ℤ) - 6) = -8 * G (n : ℤ) + 5 * G ((n : ℤ) + 1) := by
  rw [show ((n + 1 : ℕ) : ℤ) - 6 = (n : ℤ) - 5 by omega, gf_sub5 hG]

private theorem nat_five_dvd_of_sq_eq {a b : ℕ} (h : a ^ 2 = 5 * b ^ 2) : 5 ∣ a := by
  have hm : a % 5 = 0 := by
    have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
    have hdiv : a = 5 * (a / 5) + a % 5 := (Nat.div_add_mod a 5).symm
    have hsq : (a % 5) ^ 2 % 5 = 0 := by
      have h1 : a ^ 2 % 5 = 0 := by rw [h]; omega
      have h2 : a ^ 2 = 5 * (5 * (a / 5) ^ 2 + 2 * (a / 5) * (a % 5)) + (a % 5) ^ 2 := by
        conv_lhs => rw [hdiv]
        ring
      rw [h2] at h1; omega
    rcases (by omega : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4) with
      h0 | h0 | h0 | h0 | h0 <;> simp [h0] at hsq ⊢
  exact Nat.dvd_of_mod_eq_zero hm

private theorem rat_sq_ne_five (y : ℚ) : y ^ 2 ≠ 5 := by
  intro hy
  have hq : (y.num : ℚ) ^ 2 = 5 * (y.den : ℚ) ^ 2 := by
    have hd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hnum := y.num_div_den
    calc
      (y.num : ℚ) ^ 2 = ((y.num : ℚ) / (y.den : ℚ) * (y.den : ℚ)) ^ 2 := by
        rw [div_mul_cancel₀ _ hd]
      _ = y ^ 2 * (y.den : ℚ) ^ 2 := by rw [hnum]; ring
      _ = 5 * (y.den : ℚ) ^ 2 := by rw [hy]
  have hz : (y.num : ℤ) ^ 2 = 5 * (y.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : y.num.natAbs ^ 2 = 5 * y.den ^ 2 := by
    have hnat := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using hnat
  obtain ⟨k, hk⟩ := nat_five_dvd_of_sq_eq hn
  have hnb : y.den ^ 2 = 5 * k ^ 2 := by
    have h1 : 5 * y.den ^ 2 = 5 * (5 * k ^ 2) := by
      calc
        5 * y.den ^ 2 = y.num.natAbs ^ 2 := hn.symm
        _ = 5 * (5 * k ^ 2) := by rw [hk]; ring
    omega
  have hdvd : 5 ∣ y.den := nat_five_dvd_of_sq_eq hnb
  have hg : 5 ∣ Nat.gcd y.num.natAbs y.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd
  rw [y.reduced] at hg
  exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)

private theorem rat_one_add_sub_sq_ne_zero (x : ℚ) : 1 + x - x ^ 2 ≠ 0 := by
  intro h; apply rat_sq_ne_five (2 * x - 1); linear_combination -4 * h
private theorem rat_one_sub_four_sub_sq_ne_zero (x : ℚ) : 1 - 4 * x - x ^ 2 ≠ 0 := by
  intro h; apply rat_sq_ne_five (x + 2); linear_combination -h
private theorem rat_one_sub_sub_sq_ne_zero (x : ℚ) : 1 - x - x ^ 2 ≠ 0 := by
  intro h; apply rat_sq_ne_five (2 * x + 1); linear_combination -4 * h
private theorem rat_one_add_four_sub_sq_ne_zero (x : ℚ) : 1 + 4 * x - x ^ 2 ≠ 0 := by
  intro h; apply rat_sq_ne_five (x - 2); linear_combination -h
private theorem rat_one_sub_three_add_sq_ne_zero (x : ℚ) : 1 - 3 * x + x ^ 2 ≠ 0 := by
  intro h; apply rat_sq_ne_five (2 * x - 3); linear_combination 4 * h
private theorem rat_one_sub_eighteen_add_sq_ne_zero (x : ℚ) : 1 - 18 * x + x ^ 2 ≠ 0 := by
  intro h; apply rat_sq_ne_five ((x - 9) / 4); linear_combination 1 / 16 * h

/-! ### Section 3: General Weighted Cubic Summation Identities -/

/-- Division-free weighted cubic generalized Fibonacci sum with parallel shifts
`G (p + k) * H (q + k) * K (r + k)` over any commutative ring. -/
theorem sum_weighted_cubic_add_add_add_ring {R : Type*} [CommRing R]
    {G H K : ℤ → R} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : R) (n : ℕ) :
    (1 + x - x ^ 2) * (1 - 4 * x - x ^ 2) *
        ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q + k) * K (r + k) =
      x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + n) * H (q + n) * K (r + n) +
        (3 * x - 1) * G (p + n + 1) * H (q + n + 1) * K (r + n + 1) +
        x ^ 2 * G (p + n - 1) * H (q + n - 1) * K (r + n - 1) -
        x * G (p + n + 2) * H (q + n + 2) * K (r + n + 2)) -
        x ^ 2 * (x + 3) * G (p - 1) * H (q - 1) * K (r - 1) -
        (3 * x - 1) * G p * H q * K r -
        x ^ 2 * G (p - 2) * H (q - 2) * K (r - 2) +
        x * G (p + 1) * H (q + 1) * K (r + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, add_zero]
    rw [gf_sub2 hG p, gf_sub2 hH q, gf_sub2 hK r, gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r,
      gf_add2 hG p, gf_add2 hH q, gf_add2 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + ((n + 1 : ℕ) : ℤ) - 1 = p + n by omega,
      show q + ((n + 1 : ℕ) : ℤ) - 1 = q + n by omega,
      show r + ((n + 1 : ℕ) : ℤ) - 1 = r + n by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 1 = (q + n) + 2 by omega,
      show r + ((n + 1 : ℕ) : ℤ) + 1 = (r + n) + 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 2 = (p + n) + 3 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 2 = (q + n) + 3 by omega,
      show r + ((n + 1 : ℕ) : ℤ) + 2 = (r + n) + 3 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q + ((n + 1 : ℕ) : ℤ) = (q + n) + 1 by omega,
      show r + ((n + 1 : ℕ) : ℤ) = (r + n) + 1 by omega]
    rw [gf_sub1 hG, gf_sub1 hH, gf_sub1 hK, gf_add2 hG, gf_add2 hH, gf_add2 hK,
      gf_add3 hG, gf_add3 hH, gf_add3 hK]
    ring

/-- Weighted cubic generalized Fibonacci sum with parallel shifts
`G (p + k) * H (q + k) * K (r + k)` over any field where `(1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)`
is nonzero. -/
theorem sum_weighted_cubic_add_add_add {F : Type*} [Field F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : F} (hden : (1 + x - x ^ 2) * (1 - 4 * x - x ^ 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q + k) * K (r + k) =
      1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + n) * H (q + n) * K (r + n) +
          (3 * x - 1) * G (p + n + 1) * H (q + n + 1) * K (r + n + 1) +
          x ^ 2 * G (p + n - 1) * H (q + n - 1) * K (r + n - 1) -
          x * G (p + n + 2) * H (q + n + 2) * K (r + n + 2)) -
          x ^ 2 * (x + 3) * G (p - 1) * H (q - 1) * K (r - 1) -
          (3 * x - 1) * G p * H q * K r -
          x ^ 2 * G (p - 2) * H (q - 2) * K (r - 2) +
          x * G (p + 1) * H (q + 1) * K (r + 1)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hden]
  exact (sum_weighted_cubic_add_add_add_ring hG hH hK p q r x n).symm

/-- Unconditional rational specialization of the weighted cubic generalized Fibonacci sum with
parallel shifts `G (p + k) * H (q + k) * K (r + k)`. -/
theorem sum_weighted_cubic_add_add_add_rat
    {G H K : ℤ → ℚ} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q + k) * K (r + k) =
      1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + n) * H (q + n) * K (r + n) +
          (3 * x - 1) * G (p + n + 1) * H (q + n + 1) * K (r + n + 1) +
          x ^ 2 * G (p + n - 1) * H (q + n - 1) * K (r + n - 1) -
          x * G (p + n + 2) * H (q + n + 2) * K (r + n + 2)) -
          x ^ 2 * (x + 3) * G (p - 1) * H (q - 1) * K (r - 1) -
          (3 * x - 1) * G p * H q * K r -
          x ^ 2 * G (p - 2) * H (q - 2) * K (r - 2) +
          x * G (p + 1) * H (q + 1) * K (r + 1)) :=
  sum_weighted_cubic_add_add_add hG hH hK p q r
    (mul_ne_zero (rat_one_add_sub_sq_ne_zero x) (rat_one_sub_four_sub_sq_ne_zero x)) n

/-- Division-free weighted cubic generalized Fibonacci sum with mixed shifts
`G (p + k) * H (q + k) * K (r - k)` over any commutative ring. -/
theorem sum_weighted_cubic_add_add_sub_ring {R : Type*} [CommRing R]
    {G H K : ℤ → R} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : R) (n : ℕ) :
    (1 - x - x ^ 2) * (1 + 4 * x - x ^ 2) *
        ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q + k) * K (r - k) =
      x ^ (n + 1) * (x ^ 2 * (x - 3) * G (p + n) * H (q + n) * K (r - n) -
        (3 * x + 1) * G (p + n + 1) * H (q + n + 1) * K (r - n - 1) +
        x ^ 2 * G (p + n - 1) * H (q + n - 1) * K (r - n + 1) -
        x * G (p + n + 2) * H (q + n + 2) * K (r - n - 2)) -
        x ^ 2 * (x - 3) * G (p - 1) * H (q - 1) * K (r + 1) +
        (3 * x + 1) * G p * H q * K r -
        x ^ 2 * G (p - 2) * H (q - 2) * K (r + 2) +
        x * G (p + 1) * H (q + 1) * K (r - 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, add_zero,
      sub_zero]
    rw [gf_sub2 hG p, gf_sub2 hH q, gf_sub2 hK r, gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r,
      gf_add2 hG p, gf_add2 hH q, gf_add2 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + ((n + 1 : ℕ) : ℤ) - 1 = p + n by omega,
      show q + ((n + 1 : ℕ) : ℤ) - 1 = q + n by omega,
      show r - ((n + 1 : ℕ) : ℤ) + 1 = r - n by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 1 = (q + n) + 2 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 1 = (r - n) - 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 2 = (p + n) + 3 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 2 = (q + n) + 3 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 2 = (r - n) - 3 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q + ((n + 1 : ℕ) : ℤ) = (q + n) + 1 by omega,
      show r - ((n + 1 : ℕ) : ℤ) = (r - n) - 1 by omega]
    rw [gf_sub1 hG, gf_sub1 hH, gf_add2 hG, gf_add2 hH, gf_add3 hG, gf_add3 hH,
      gf_sub1 hK, gf_sub2 hK, gf_sub3 hK]
    ring

/-- Weighted cubic generalized Fibonacci sum with mixed shifts
`G (p + k) * H (q + k) * K (r - k)` over any field where `(1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)`
is nonzero. -/
theorem sum_weighted_cubic_add_add_sub {F : Type*} [Field F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : F} (hden : (1 - x - x ^ 2) * (1 + 4 * x - x ^ 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q + k) * K (r - k) =
      1 / ((1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x - 3) * G (p + n) * H (q + n) * K (r - n) -
          (3 * x + 1) * G (p + n + 1) * H (q + n + 1) * K (r - n - 1) +
          x ^ 2 * G (p + n - 1) * H (q + n - 1) * K (r - n + 1) -
          x * G (p + n + 2) * H (q + n + 2) * K (r - n - 2)) -
          x ^ 2 * (x - 3) * G (p - 1) * H (q - 1) * K (r + 1) +
          (3 * x + 1) * G p * H q * K r -
          x ^ 2 * G (p - 2) * H (q - 2) * K (r + 2) +
          x * G (p + 1) * H (q + 1) * K (r - 1)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hden]
  exact (sum_weighted_cubic_add_add_sub_ring hG hH hK p q r x n).symm

/-- Unconditional rational specialization of the weighted cubic generalized Fibonacci sum with
mixed shifts `G (p + k) * H (q + k) * K (r - k)`. -/
theorem sum_weighted_cubic_add_add_sub_rat
    {G H K : ℤ → ℚ} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q + k) * K (r - k) =
      1 / ((1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x - 3) * G (p + n) * H (q + n) * K (r - n) -
          (3 * x + 1) * G (p + n + 1) * H (q + n + 1) * K (r - n - 1) +
          x ^ 2 * G (p + n - 1) * H (q + n - 1) * K (r - n + 1) -
          x * G (p + n + 2) * H (q + n + 2) * K (r - n - 2)) -
          x ^ 2 * (x - 3) * G (p - 1) * H (q - 1) * K (r + 1) +
          (3 * x + 1) * G p * H q * K r -
          x ^ 2 * G (p - 2) * H (q - 2) * K (r + 2) +
          x * G (p + 1) * H (q + 1) * K (r - 1)) :=
  sum_weighted_cubic_add_add_sub hG hH hK p q r
    (mul_ne_zero (rat_one_sub_sub_sq_ne_zero x) (rat_one_add_four_sub_sq_ne_zero x)) n

/-- Division-free weighted cubic generalized Fibonacci sum with shifts
`G (p + k) * H (q - k) * K (r - k)` over any commutative ring. -/
theorem sum_weighted_cubic_add_sub_sub_ring {R : Type*} [CommRing R]
    {G H K : ℤ → R} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : R) (n : ℕ) :
    (1 + x - x ^ 2) * (1 - 4 * x - x ^ 2) *
        ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q - k) * K (r - k) =
      x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + n) * H (q - n) * K (r - n) +
        (3 * x - 1) * G (p + n + 1) * H (q - n - 1) * K (r - n - 1) +
        x ^ 2 * G (p + n - 1) * H (q - n + 1) * K (r - n + 1) -
        x * G (p + n + 2) * H (q - n - 2) * K (r - n - 2)) -
        x ^ 2 * (x + 3) * G (p - 1) * H (q + 1) * K (r + 1) -
        (3 * x - 1) * G p * H q * K r -
        x ^ 2 * G (p - 2) * H (q + 2) * K (r + 2) +
        x * G (p + 1) * H (q - 1) * K (r - 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, add_zero,
      sub_zero]
    rw [gf_sub2 hG p, gf_sub2 hH q, gf_sub2 hK r, gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r,
      gf_add2 hG p, gf_add2 hH q, gf_add2 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + ((n + 1 : ℕ) : ℤ) - 1 = p + n by omega,
      show q - ((n + 1 : ℕ) : ℤ) + 1 = q - n by omega,
      show r - ((n + 1 : ℕ) : ℤ) + 1 = r - n by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show q - ((n + 1 : ℕ) : ℤ) - 1 = (q - n) - 2 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 1 = (r - n) - 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 2 = (p + n) + 3 by omega,
      show q - ((n + 1 : ℕ) : ℤ) - 2 = (q - n) - 3 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 2 = (r - n) - 3 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q - ((n + 1 : ℕ) : ℤ) = (q - n) - 1 by omega,
      show r - ((n + 1 : ℕ) : ℤ) = (r - n) - 1 by omega]
    rw [gf_sub1 hG, gf_add2 hG, gf_add3 hG, gf_sub1 hH, gf_sub2 hH, gf_sub3 hH,
      gf_sub1 hK, gf_sub2 hK, gf_sub3 hK]
    ring

/-- Weighted cubic generalized Fibonacci sum with shifts
`G (p + k) * H (q - k) * K (r - k)` over any field where `(1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)`
is nonzero. -/
theorem sum_weighted_cubic_add_sub_sub {F : Type*} [Field F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : F} (hden : (1 + x - x ^ 2) * (1 - 4 * x - x ^ 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q - k) * K (r - k) =
      1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + n) * H (q - n) * K (r - n) +
          (3 * x - 1) * G (p + n + 1) * H (q - n - 1) * K (r - n - 1) +
          x ^ 2 * G (p + n - 1) * H (q - n + 1) * K (r - n + 1) -
          x * G (p + n + 2) * H (q - n - 2) * K (r - n - 2)) -
          x ^ 2 * (x + 3) * G (p - 1) * H (q + 1) * K (r + 1) -
          (3 * x - 1) * G p * H q * K r -
          x ^ 2 * G (p - 2) * H (q + 2) * K (r + 2) +
          x * G (p + 1) * H (q - 1) * K (r - 1)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hden]
  exact (sum_weighted_cubic_add_sub_sub_ring hG hH hK p q r x n).symm

/-- Unconditional rational specialization of the weighted cubic generalized Fibonacci sum with
shifts `G (p + k) * H (q - k) * K (r - k)`. -/
theorem sum_weighted_cubic_add_sub_sub_rat
    {G H K : ℤ → ℚ} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + k) * H (q - k) * K (r - k) =
      1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + n) * H (q - n) * K (r - n) +
          (3 * x - 1) * G (p + n + 1) * H (q - n - 1) * K (r - n - 1) +
          x ^ 2 * G (p + n - 1) * H (q - n + 1) * K (r - n + 1) -
          x * G (p + n + 2) * H (q - n - 2) * K (r - n - 2)) -
          x ^ 2 * (x + 3) * G (p - 1) * H (q + 1) * K (r + 1) -
          (3 * x - 1) * G p * H q * K r -
          x ^ 2 * G (p - 2) * H (q + 2) * K (r + 2) +
          x * G (p + 1) * H (q - 1) * K (r - 1)) :=
  sum_weighted_cubic_add_sub_sub hG hH hK p q r
    (mul_ne_zero (rat_one_add_sub_sq_ne_zero x) (rat_one_sub_four_sub_sq_ne_zero x)) n

/-- Division-free weighted cubic generalized Fibonacci sum with double-step shifts
`G (p + 2 * k) * H (q + 2 * k) * K (r + 2 * k)` over any commutative ring. -/
theorem sum_weighted_cubic_two_mul_ring {R : Type*} [CommRing R]
    {G H K : ℤ → R} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : R) (n : ℕ) :
    (1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2) *
        ∑ k ∈ Finset.range (n + 1),
          x ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) * K (r + 2 * (k : ℤ)) =
      x ^ (n + 1) * (x ^ 2 * (x - 21) *
          G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) * K (r + 2 * (n : ℤ)) +
        (21 * x - 1) *
          G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ) + 2) * K (r + 2 * (n : ℤ) + 2) +
        x ^ 2 *
          G (p + 2 * (n : ℤ) - 2) * H (q + 2 * (n : ℤ) - 2) * K (r + 2 * (n : ℤ) - 2) -
        x *
          G (p + 2 * (n : ℤ) + 4) * H (q + 2 * (n : ℤ) + 4) * K (r + 2 * (n : ℤ) + 4)) -
        x ^ 2 * (x - 21) * G (p - 2) * H (q - 2) * K (r - 2) -
        (21 * x - 1) * G p * H q * K r -
        x ^ 2 * G (p - 4) * H (q - 4) * K (r - 4) +
        x * G (p + 2) * H (q + 2) * K (r + 2) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, mul_zero,
      add_zero]
    rw [gf_sub4 hG p, gf_sub4 hH q, gf_sub4 hK r, gf_sub2 hG p, gf_sub2 hH q, gf_sub2 hK r,
      gf_add2 hG p, gf_add2 hH q, gf_add2 hK r, gf_add4 hG p, gf_add4 hH q, gf_add4 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + 2 * ((n + 1 : ℕ) : ℤ) - 2 = p + 2 * (n : ℤ) by omega,
      show q + 2 * ((n + 1 : ℕ) : ℤ) - 2 = q + 2 * (n : ℤ) by omega,
      show r + 2 * ((n + 1 : ℕ) : ℤ) - 2 = r + 2 * (n : ℤ) by omega,
      show p + 2 * ((n + 1 : ℕ) : ℤ) + 2 = (p + 2 * (n : ℤ)) + 4 by omega,
      show q + 2 * ((n + 1 : ℕ) : ℤ) + 2 = (q + 2 * (n : ℤ)) + 4 by omega,
      show r + 2 * ((n + 1 : ℕ) : ℤ) + 2 = (r + 2 * (n : ℤ)) + 4 by omega,
      show p + 2 * ((n + 1 : ℕ) : ℤ) + 4 = (p + 2 * (n : ℤ)) + 6 by omega,
      show q + 2 * ((n + 1 : ℕ) : ℤ) + 4 = (q + 2 * (n : ℤ)) + 6 by omega,
      show r + 2 * ((n + 1 : ℕ) : ℤ) + 4 = (r + 2 * (n : ℤ)) + 6 by omega,
      show p + 2 * ((n + 1 : ℕ) : ℤ) = (p + 2 * (n : ℤ)) + 2 by omega,
      show q + 2 * ((n + 1 : ℕ) : ℤ) = (q + 2 * (n : ℤ)) + 2 by omega,
      show r + 2 * ((n + 1 : ℕ) : ℤ) = (r + 2 * (n : ℤ)) + 2 by omega]
    rw [gf_sub2 hG, gf_sub2 hH, gf_sub2 hK, gf_add2 hG, gf_add2 hH, gf_add2 hK,
      gf_add4 hG, gf_add4 hH, gf_add4 hK, gf_add6 hG, gf_add6 hH, gf_add6 hK]
    ring

/-- Weighted cubic generalized Fibonacci sum with double-step shifts
`G (p + 2 * k) * H (q + 2 * k) * K (r + 2 * k)` over any field where
`(1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)` is nonzero. -/
theorem sum_weighted_cubic_two_mul {F : Type*} [Field F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : F} (hden : (1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) * K (r + 2 * (k : ℤ)) =
      1 / ((1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x - 21) *
            G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) * K (r + 2 * (n : ℤ)) +
          (21 * x - 1) *
            G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ) + 2) * K (r + 2 * (n : ℤ) + 2) +
          x ^ 2 *
            G (p + 2 * (n : ℤ) - 2) * H (q + 2 * (n : ℤ) - 2) * K (r + 2 * (n : ℤ) - 2) -
          x *
            G (p + 2 * (n : ℤ) + 4) * H (q + 2 * (n : ℤ) + 4) * K (r + 2 * (n : ℤ) + 4)) -
          x ^ 2 * (x - 21) * G (p - 2) * H (q - 2) * K (r - 2) -
          (21 * x - 1) * G p * H q * K r -
          x ^ 2 * G (p - 4) * H (q - 4) * K (r - 4) +
          x * G (p + 2) * H (q + 2) * K (r + 2)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hden]
  exact (sum_weighted_cubic_two_mul_ring hG hH hK p q r x n).symm

/-- Unconditional rational specialization of the weighted cubic generalized Fibonacci sum with
double-step shifts `G (p + 2 * k) * H (q + 2 * k) * K (r + 2 * k)`. -/
theorem sum_weighted_cubic_two_mul_rat
    {G H K : ℤ → ℚ} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (x : ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) * K (r + 2 * (k : ℤ)) =
      1 / ((1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)) *
        (x ^ (n + 1) * (x ^ 2 * (x - 21) *
            G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) * K (r + 2 * (n : ℤ)) +
          (21 * x - 1) *
            G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ) + 2) * K (r + 2 * (n : ℤ) + 2) +
          x ^ 2 *
            G (p + 2 * (n : ℤ) - 2) * H (q + 2 * (n : ℤ) - 2) * K (r + 2 * (n : ℤ) - 2) -
          x *
            G (p + 2 * (n : ℤ) + 4) * H (q + 2 * (n : ℤ) + 4) * K (r + 2 * (n : ℤ) + 4)) -
          x ^ 2 * (x - 21) * G (p - 2) * H (q - 2) * K (r - 2) -
          (21 * x - 1) * G p * H q * K r -
          x ^ 2 * G (p - 4) * H (q - 4) * K (r - 4) +
          x * G (p + 2) * H (q + 2) * K (r + 2)) :=
  sum_weighted_cubic_two_mul hG hH hK p q r
    (mul_ne_zero (rat_one_sub_three_add_sq_ne_zero x) (rat_one_sub_eighteen_add_sq_ne_zero x)) n

/-! ### Section 6: Derivation Identities for Cubic Sums -/

/-- Division-free triple-product expansion reducing `5 * (G (a + k) * H (b + k) * K (c + k))` to
linear combinations of `G (a + b + 2 * k + ...) * K (c + k)` and `(-1)^k * K (c + k)`. -/
theorem genFib_mul_three_five_mul {R : Type*} [CommRing R]
    {G H K : ℤ → R} (hG : IsGenFib G) (hH : IsGenFib H) (a b c k : ℤ) :
    5 * (G (a + k) * H (b + k) * K (c + k)) =
      ((3 * H 0 - H 1) * G (a + b + 2 * k) + (2 * H 1 - H 0) * G (a + b + 2 * k + 1)) *
          K (c + k) +
        ((b.negOnePow : ℤ) : R) *
          ((2 * H 0 + H 1) * G (a - b) - (2 * H 1 - H 0) * G (a - b + 1)) *
          ((k.negOnePow : ℤ) : R) * K (c + k) := by
  have h := hG.five_mul_mul_swap hH (a + k) (b + k)
  rw [show a + k + (b + k) = a + b + 2 * k by omega,
    show a + k - (b + k) = a - b by omega, Int.negOnePow_add, Units.val_mul, Int.cast_mul] at h
  linear_combination K (c + k) * h

/-- Triple-product expansion expressing `G (a + k) * H (b + k) * K (c + k)` over a
characteristic-zero field. -/
theorem genFib_mul_three_eq {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (a b c k : ℤ) :
    G (a + k) * H (b + k) * K (c + k) =
      1 / 5 * (((3 * H 0 - H 1) * G (a + b + 2 * k) +
          (2 * H 1 - H 0) * G (a + b + 2 * k + 1)) * K (c + k) +
        (-1 : F) ^ b * ((2 * H 0 + H 1) * G (a - b) - (2 * H 1 - H 0) * G (a - b + 1)) *
          (-1 : F) ^ k * K (c + k)) := by
  have h := genFib_mul_three_five_mul hG hH (K := K) a b c k
  simp only [Int.cast_negOnePow F] at h
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (5 : F) ≠ 0)]
  exact h.symm

/-- Division-free weighted mixed-stride quadratic sum `G (a + b + 2 * k) * K (c + k)` over any
commutative ring. -/
theorem sum_weighted_genFib_two_mul_mul_ring {R : Type*} [CommRing R]
    {G K : ℤ → R} (hG : IsGenFib G) (hK : IsGenFib K) (a b c : ℤ) (x : R) (n : ℕ) :
    (1 - 4 * x - x ^ 2) * (1 + x - x ^ 2) *
        ∑ k ∈ Finset.range (n + 1), x ^ k * G (a + b + 2 * (k : ℤ)) * K (c + k) =
      x ^ (n + 1) * (x ^ 3 * G (a + b + 2 * (n : ℤ)) * K (c + n) +
          x ^ 2 * (G (a + b + 2 * (n : ℤ) + 2) * K (c + n) +
            G (a + b + 2 * (n : ℤ) - 2) * K (c + n + 1)) +
          x * (G (a + b + 2 * (n : ℤ)) * K (c + n + 1) -
            G (a + b + 2 * (n : ℤ) + 4) * K (c + n)) -
          G (a + b + 2 * (n : ℤ) + 2) * K (c + n + 1)) -
        (x ^ 3 * G (a + b - 2) * K (c - 1) +
          x ^ 2 * (G (a + b) * K (c - 1) + G (a + b - 4) * K c) +
          x * (G (a + b - 2) * K c - G (a + b + 2) * K (c - 1)) -
          G (a + b) * K c) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, mul_zero,
      add_zero]
    rw [gf_sub4 hG (a + b), gf_sub2 hG (a + b), gf_add2 hG (a + b), gf_add4 hG (a + b),
      gf_sub1 hK c]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show a + b + 2 * ((n + 1 : ℕ) : ℤ) - 2 = a + b + 2 * (n : ℤ) by omega,
      show a + b + 2 * ((n + 1 : ℕ) : ℤ) + 2 = (a + b + 2 * (n : ℤ)) + 4 by omega,
      show a + b + 2 * ((n + 1 : ℕ) : ℤ) + 4 = (a + b + 2 * (n : ℤ)) + 6 by omega,
      show a + b + 2 * ((n + 1 : ℕ) : ℤ) = (a + b + 2 * (n : ℤ)) + 2 by omega,
      show c + ((n + 1 : ℕ) : ℤ) + 1 = (c + n) + 2 by omega,
      show c + ((n + 1 : ℕ) : ℤ) = (c + n) + 1 by omega]
    rw [gf_sub2 hG, gf_add2 hG, gf_add4 hG, gf_add6 hG, gf_add2 hK]
    ring

/-- Weighted mixed-stride quadratic sum `G (a + b + 2 * k) * K (c + k)` over any field where
`(1 - 4 * x - x ^ 2) * (1 + x - x ^ 2)` is nonzero. -/
theorem sum_weighted_genFib_two_mul_mul {F : Type*} [Field F]
    {G K : ℤ → F} (hG : IsGenFib G) (hK : IsGenFib K)
    (a b c : ℤ) {x : F} (hden : (1 - 4 * x - x ^ 2) * (1 + x - x ^ 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (a + b + 2 * (k : ℤ)) * K (c + k) =
      1 / ((1 - 4 * x - x ^ 2) * (1 + x - x ^ 2)) *
        (x ^ (n + 1) * (x ^ 3 * G (a + b + 2 * (n : ℤ)) * K (c + n) +
            x ^ 2 * (G (a + b + 2 * (n : ℤ) + 2) * K (c + n) +
              G (a + b + 2 * (n : ℤ) - 2) * K (c + n + 1)) +
            x * (G (a + b + 2 * (n : ℤ)) * K (c + n + 1) -
              G (a + b + 2 * (n : ℤ) + 4) * K (c + n)) -
            G (a + b + 2 * (n : ℤ) + 2) * K (c + n + 1)) -
          (x ^ 3 * G (a + b - 2) * K (c - 1) +
            x ^ 2 * (G (a + b) * K (c - 1) + G (a + b - 4) * K c) +
            x * (G (a + b - 2) * K c - G (a + b + 2) * K (c - 1)) -
            G (a + b) * K c)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hden]
  exact (sum_weighted_genFib_two_mul_mul_ring hG hK a b c x n).symm

/-- Division-free weighted alternating linear generalized Fibonacci sum over any commutative
ring. -/
theorem sum_weighted_alt_genFib_ring {R : Type*} [CommRing R]
    {K : ℤ → R} (hK : IsGenFib K) (c : ℤ) (x : R) (n : ℕ) :
    (1 + x - x ^ 2) * ∑ k ∈ Finset.range (n + 1), x ^ k * (-1 : R) ^ k * K (c + k) =
      (-1 : R) ^ n * x ^ (n + 1) * (K (c + n + 1) - x * K (c + n)) + K c - x * K (c - 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, mul_one, Nat.cast_zero,
      add_zero]
    rw [gf_sub1 hK c]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show c + ((n + 1 : ℕ) : ℤ) + 1 = (c + n) + 2 by omega,
      show c + ((n + 1 : ℕ) : ℤ) = (c + n) + 1 by omega]
    rw [gf_add2 hK, pow_succ (-1 : R) n]
    ring

/-- Weighted alternating linear generalized Fibonacci sum over any field where `1 + x - x ^ 2` is
nonzero. -/
theorem sum_weighted_alt_genFib {F : Type*} [Field F]
    {K : ℤ → F} (hK : IsGenFib K) (c : ℤ) {x : F} (hden : 1 + x - x ^ 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * (-1 : F) ^ k * K (c + k) =
      1 / (1 + x - x ^ 2) *
        ((-1 : F) ^ n * x ^ (n + 1) * (K (c + n + 1) - x * K (c + n)) + K c - x * K (c - 1)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hden]
  exact (sum_weighted_alt_genFib_ring hK c x n).symm

/-- Division-free expanded-denominator form of the weighted alternating linear generalized
Fibonacci sum over any commutative ring. -/
theorem sum_weighted_alt_genFib_expanded_ring {R : Type*} [CommRing R]
    {K : ℤ → R} (hK : IsGenFib K) (c : ℤ) (x : R) (n : ℕ) :
    (1 - 4 * x - x ^ 2) * (1 + x - x ^ 2) *
        ∑ k ∈ Finset.range (n + 1), x ^ k * (-1 : R) ^ k * K (c + k) =
      (-1 : R) ^ n * x ^ (n + 1) * (x ^ 3 * K (c + n) +
          x ^ 2 * (K (c + n + 2) - K (c + n - 3)) -
          x * (K (c + n - 1) + K (c + n + 4)) + K (c + n + 1)) +
        x ^ 3 * K (c - 1) + x ^ 2 * (K (c + 1) - K (c - 4)) -
        x * (K (c - 2) + K (c + 3)) + K c := by
  have h := congrArg ((1 - 4 * x - x ^ 2) * ·) (sum_weighted_alt_genFib_ring hK c x n)
  rw [← mul_assoc] at h
  rw [h]
  rw [gf_sub3 hK (c + n), gf_sub1 hK (c + n), gf_add2 hK (c + n), gf_add4 hK (c + n),
    gf_sub4 hK c, gf_sub2 hK c, gf_sub1 hK c, gf_add3 hK c]
  ring

/-- Expanded-denominator form of the weighted alternating linear generalized Fibonacci sum over
any field where `(1 - 4 * x - x ^ 2) * (1 + x - x ^ 2)` is nonzero. -/
theorem sum_weighted_alt_genFib_expanded {F : Type*} [Field F]
    {K : ℤ → F} (hK : IsGenFib K) (c : ℤ)
    {x : F} (hden : (1 - 4 * x - x ^ 2) * (1 + x - x ^ 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * (-1 : F) ^ k * K (c + k) =
      1 / ((1 - 4 * x - x ^ 2) * (1 + x - x ^ 2)) *
        ((-1 : F) ^ n * x ^ (n + 1) * (x ^ 3 * K (c + n) +
            x ^ 2 * (K (c + n + 2) - K (c + n - 3)) -
            x * (K (c + n - 1) + K (c + n + 4)) + K (c + n + 1)) +
          x ^ 3 * K (c - 1) + x ^ 2 * (K (c + 1) - K (c - 4)) -
          x * (K (c - 2) + K (c + 3)) + K c) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hden]
  exact (sum_weighted_alt_genFib_expanded_ring hK c x n).symm

/-! ### Section 7: Cubic and Quartic Fibonacci and Lucas Summation Identities -/

/-- Sum of Fibonacci cubes in symmetric trilinear form over a characteristic-zero field. -/
theorem sum_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.fib k : F) ^ 3 =
      1 / 2 * ((Int.fib ((n : ℤ) - 1) : F) * (Int.fib n : F) ^ 2 +
        (Int.fib n : F) * (Int.fib ((n : ℤ) + 1) : F) ^ 2 -
        (Int.fib ((n : ℤ) + 1) : F) * (Int.fib ((n : ℤ) - 1) : F) ^ 2 + 1) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, Int.fib_zero, Int.cast_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub, zero_mul,
      add_zero]
    rw [show (-1 : ℤ) = 0 - 1 by rfl, gf_sub1 hF 0]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_sub1 hF (n : ℤ), gf_add2 hF (n : ℤ)]; ring

/-- Cassini-simplified sum of Fibonacci cubes over a characteristic-zero field. -/
theorem sum_fib_pow_three_cassini {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.fib k : F) ^ 3 =
      1 / 2 * ((Int.fib n : F) * (Int.fib ((n : ℤ) + 1) : F) ^ 2 -
        (-1 : F) ^ n * (Int.fib ((n : ℤ) - 1) : F) + 1) := by
  have h1 := sum_fib_pow_three (F := F) n
  have hc := isGenFib_int_fib.cassini (K := F) (n : ℤ)
  simp only [Int.fib_zero, Int.cast_zero, Int.fib_one, Int.cast_one, Int.fib_two, one_pow,
    sub_zero, mul_one, zpow_natCast] at hc
  linear_combination h1 - 1 / 2 * (Int.fib ((n : ℤ) - 1) : F) * hc

/-- Sum of triple-step Fibonacci numbers `F_{3k}` over a characteristic-zero field. -/
theorem sum_fib_three_mul {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.fib (3 * (k : ℤ)) : F) =
      1 / 2 * ((Int.fib (3 * (n : ℤ) + 2) : F) - 1) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show 3 * ((n + 1 : ℕ) : ℤ) + 2 = 3 * (n : ℤ) + 5 by omega,
      show 3 * ((n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 3 by omega]
    rw [gf_add2 hF, gf_add3 hF, gf_add5 hF]; ring

/-- Alternating sum of Fibonacci numbers `∑ (-1)^k F_k` over any commutative ring. -/
theorem sum_alt_fib {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Int.fib k : R) =
      (-1 : R) ^ n * (Int.fib ((n : ℤ) - 1) : R) - 1 := by
  have hF := isGenFib_int_fib (R := R)
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.cast_zero, Int.fib_zero,
      Int.cast_zero, mul_zero, one_mul, zero_sub]
    rw [show (-1 : ℤ) = 0 - 1 by rfl, gf_sub1 hF 0]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, pow_succ (-1 : R) n, gf_sub1 hF (n : ℤ)]
    ring

/-- Sum of Fibonacci cubes in `F_{3n+2}` form over a characteristic-zero field. -/
theorem sum_fib_pow_three_eq_fib_three_mul {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.fib k : F) ^ 3 =
      1 / 10 * ((Int.fib (3 * (n : ℤ) + 2) : F) -
        6 * (-1 : F) ^ n * (Int.fib ((n : ℤ) - 1) : F) + 5) := by
  have hterm : ∀ k : ℕ, (Int.fib k : F) ^ 3 =
      1 / 5 * ((Int.fib (3 * (k : ℤ)) : F) - 3 * (-1 : F) ^ k * (Int.fib k : F)) := fun k ↦ by
    simpa [zpow_natCast] using fib_pow_three (K := F) (k : ℤ)
  have hsum : ∑ k ∈ Finset.range (n + 1), (Int.fib k : F) ^ 3 =
      1 / 5 * (∑ k ∈ Finset.range (n + 1), (Int.fib (3 * (k : ℤ)) : F) -
        3 * ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * (Int.fib k : F)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hterm k]; ring
  have h3 := sum_fib_three_mul (F := F) n
  have ha := sum_alt_fib (R := F) n
  linear_combination hsum + 1 / 5 * h3 - 3 / 5 * ha

/-- Sum of even-index Fibonacci cubes `F_{2k}^3` over a characteristic-zero field. -/
theorem sum_fib_two_mul_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.fib (2 * (k : ℤ)) : F) ^ 3 =
      1 / 20 * ((Int.fib (6 * (n : ℤ) + 3) : F) - 12 * (Int.fib (2 * (n : ℤ) + 1) : F) + 10) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (20 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    have hf3 : Int.fib 3 = 2 := by decide
    simp [hf3]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := five_mul_fib_two_mul_pow_three (R := F) ((n + 1 : ℕ) : ℤ)
    rw [show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega,
      show 6 * ((n + 1 : ℕ) : ℤ) = 6 * (n : ℤ) + 6 by omega] at hpow
    rw [show 6 * ((n + 1 : ℕ) : ℤ) + 3 = 6 * (n : ℤ) + 9 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) + 3 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega]
    rw [gf_add2 hF (2 * (n : ℤ)), gf_add6 hF (6 * (n : ℤ))] at hpow
    rw [gf_add2 hF (2 * (n : ℤ)), gf_add3 hF (2 * (n : ℤ)),
      gf_add3 hF (6 * (n : ℤ)), gf_add9 hF (6 * (n : ℤ))]
    linear_combination 4 * hpow

/-- Sum of Fibonacci fourth powers `F_k^4` over a characteristic-zero field. -/
theorem sum_fib_pow_four {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.fib k : F) ^ 4 =
      1 / 125 * ((Int.lucas (4 * (n : ℤ) + 4) : F) - (Int.lucas (4 * (n : ℤ)) : F) -
        4 * (-1 : F) ^ n * ((Int.lucas (2 * (n : ℤ)) : F) + (Int.lucas (2 * (n : ℤ) + 2) : F)) +
        30 * (n : F) + 15) := by
  have hL := isGenFib_int_lucas (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (125 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, Int.fib_zero, Int.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, pow_zero, mul_one,
      Int.lucas_zero, Int.cast_ofNat, Int.lucas_two, add_zero]
    rw [show (4 : ℤ) = 0 + 4 by rfl, gf_add4 hL 0]; simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := twentyfive_mul_fib_pow_four (R := F) ((n + 1 : ℕ) : ℤ)
    rw [negOnePow_natCast_cast, pow_succ (-1 : F) n,
      show 4 * ((n + 1 : ℕ) : ℤ) = 4 * (n : ℤ) + 4 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega] at hpow
    rw [pow_succ (-1 : F) n,
      show 4 * ((n + 1 : ℕ) : ℤ) + 4 = 4 * (n : ℤ) + 8 by omega,
      show 4 * ((n + 1 : ℕ) : ℤ) = 4 * (n : ℤ) + 4 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) + 2 = 2 * (n : ℤ) + 4 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_add4 hL (4 * (n : ℤ)), gf_add2 hL (2 * (n : ℤ))] at hpow
    rw [gf_add2 hL (2 * (n : ℤ)), gf_add4 hL (2 * (n : ℤ)),
      gf_add4 hL (4 * (n : ℤ)), gf_add8 hL (4 * (n : ℤ))]
    push_cast; linear_combination 5 * hpow

/-- Sum of Lucas cubes in symmetric trilinear form over a characteristic-zero field. -/
theorem sum_lucas_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.lucas k : F) ^ 3 =
      1 / 2 * ((Int.lucas ((n : ℤ) - 1) : F) * (Int.lucas n : F) ^ 2 +
        (Int.lucas n : F) * (Int.lucas ((n : ℤ) + 1) : F) ^ 2 -
        (Int.lucas ((n : ℤ) + 1) : F) * (Int.lucas ((n : ℤ) - 1) : F) ^ 2 + 19) := by
  have hL := isGenFib_int_lucas (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, Int.lucas_zero, Int.cast_ofNat,
      zero_sub]
    rw [show (-1 : ℤ) = 0 - 1 by rfl, gf_sub1 hL 0]; simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_sub1 hL (n : ℤ), gf_add2 hL (n : ℤ)]; ring

/-- Cassini-simplified sum of Lucas cubes over a characteristic-zero field. -/
theorem sum_lucas_pow_three_cassini {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.lucas k : F) ^ 3 =
      1 / 2 * ((Int.lucas n : F) * (Int.lucas ((n : ℤ) + 1) : F) ^ 2 +
        5 * (-1 : F) ^ n * (Int.lucas ((n : ℤ) - 1) : F) + 19) := by
  have h1 := sum_lucas_pow_three (F := F) n
  have hc := lucas_cassini (K := F) (n : ℤ)
  rw [zpow_add_one₀ (by norm_num), zpow_natCast] at hc
  linear_combination h1 - 1 / 2 * (Int.lucas ((n : ℤ) - 1) : F) * hc

/-- Sum of triple-step Lucas numbers `L_{3k}` over a characteristic-zero field. -/
theorem sum_lucas_three_mul {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.lucas (3 * (k : ℤ)) : F) =
      1 / 2 * ((Int.lucas (3 * (n : ℤ) + 2) : F) + 1) := by
  have hL := isGenFib_int_lucas (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show 3 * ((n + 1 : ℕ) : ℤ) + 2 = 3 * (n : ℤ) + 5 by omega,
      show 3 * ((n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 3 by omega]
    rw [gf_add2 hL, gf_add3 hL, gf_add5 hL]; ring

/-- Alternating sum of Lucas numbers `∑ (-1)^k L_k` over any commutative ring. -/
theorem sum_alt_lucas {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (Int.lucas k : R) =
      (-1 : R) ^ n * (Int.lucas ((n : ℤ) - 1) : R) + 3 := by
  have hL := isGenFib_int_lucas (R := R)
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, Int.lucas_zero,
      Int.cast_ofNat, zero_sub]
    rw [show (-1 : ℤ) = 0 - 1 by rfl, gf_sub1 hL 0]; simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, pow_succ (-1 : R) n, gf_sub1 hL (n : ℤ)]
    ring

/-- Sum of Lucas cubes in `L_{3n+2}` form over a characteristic-zero field. -/
theorem sum_lucas_pow_three_eq_lucas_three_mul {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.lucas k : F) ^ 3 =
      1 / 2 * ((Int.lucas (3 * (n : ℤ) + 2) : F) +
        6 * (-1 : F) ^ n * (Int.lucas ((n : ℤ) - 1) : F) + 19) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), (Int.lucas k : F) ^ 3 =
      ∑ k ∈ Finset.range (n + 1), (Int.lucas (3 * (k : ℤ)) : F) +
        3 * ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * (Int.lucas k : F) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [zpow_natCast, mul_assoc] using lucas_pow_three (K := F) (k : ℤ)
  have h3 := sum_lucas_three_mul (F := F) n
  have ha := sum_alt_lucas (R := F) n
  linear_combination hsum + h3 + 3 * ha

/-- Sum of Lucas fourth powers `L_k^4` over a characteristic-zero field. -/
theorem sum_lucas_pow_four {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Int.lucas k : F) ^ 4 =
      1 / 5 * ((Int.lucas (4 * (n : ℤ) + 4) : F) - (Int.lucas (4 * (n : ℤ)) : F) +
        4 * (-1 : F) ^ n * ((Int.lucas (2 * (n : ℤ)) : F) + (Int.lucas (2 * (n : ℤ) + 2) : F)) +
        30 * (n : F) + 55) := by
  have hL := isGenFib_int_lucas (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (5 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    have hl4 : (Int.lucas 4 : F) = 7 := by
      rw [show (4 : ℤ) = 0 + 4 by rfl, gf_add4 hL 0]; simp; norm_num
    simp [hl4]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := lucas_pow_four_ring (R := F) ((n + 1 : ℕ) : ℤ)
    rw [negOnePow_natCast_cast, pow_succ (-1 : F) n,
      show 4 * ((n + 1 : ℕ) : ℤ) = 4 * (n : ℤ) + 4 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega] at hpow
    rw [pow_succ (-1 : F) n,
      show 4 * ((n + 1 : ℕ) : ℤ) + 4 = 4 * (n : ℤ) + 8 by omega,
      show 4 * ((n + 1 : ℕ) : ℤ) = 4 * (n : ℤ) + 4 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) + 2 = 2 * (n : ℤ) + 4 by omega,
      show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_add4 hL (4 * (n : ℤ)), gf_add2 hL (2 * (n : ℤ))] at hpow
    rw [gf_add2 hL (2 * (n : ℤ)), gf_add4 hL (2 * (n : ℤ)),
      gf_add4 hL (4 * (n : ℤ)), gf_add8 hL (4 * (n : ℤ))]
    push_cast; linear_combination 5 * hpow

/-! ### Section 11: Generalized Cubic Examples and Weighted Cubic Sums -/

/-- Unweighted cubic generalized Fibonacci sum `G (p + k) * H (q + k) * K (r + k)` over a
characteristic-zero field. -/
theorem sum_cubic_add_add_add {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + k) * H (q + k) * K (r + k) =
      1 / 2 * (G (p + n - 1) * H (q + n) * K (r + n) +
        G (p + n) * H (q + n + 1) * K (r + n + 1) -
        G (p + n + 1) * H (q + n - 1) * K (r + n - 1) -
        G (p - 2) * H (q - 1) * K (r - 1) -
        G (p - 1) * H q * K r +
        G p * H (q - 2) * K (r - 2)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero]
    rw [gf_sub2 hG p, gf_sub2 hH q, gf_sub2 hK r, gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + ((n + 1 : ℕ) : ℤ) - 1 = p + n by omega,
      show q + ((n + 1 : ℕ) : ℤ) - 1 = q + n by omega,
      show r + ((n + 1 : ℕ) : ℤ) - 1 = r + n by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 1 = (q + n) + 2 by omega,
      show r + ((n + 1 : ℕ) : ℤ) + 1 = (r + n) + 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q + ((n + 1 : ℕ) : ℤ) = (q + n) + 1 by omega,
      show r + ((n + 1 : ℕ) : ℤ) = (r + n) + 1 by omega]
    rw [gf_sub1 hG, gf_sub1 hH, gf_sub1 hK, gf_add2 hG, gf_add2 hH, gf_add2 hK]
    ring

/-- Alternating cubic generalized Fibonacci sum `(-1)^k * G (p + k) * H (q + k) * K (r + k)` over
a characteristic-zero field. -/
theorem sum_alt_cubic_add_add_add {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * G (p + k) * H (q + k) * K (r + k) =
      1 / 2 * ((-1 : F) ^ n * (G (p + n + 1) * H (q + n) * K (r + n) +
          G (p + n) * H (q + n + 2) * K (r + n + 2) -
          G (p + n + 2) * H (q + n + 1) * K (r + n + 1)) +
        G p * H (q - 1) * K (r - 1) + G (p - 1) * H (q + 1) * K (r + 1) -
        G (p + 1) * H q * K r) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, add_zero]
    rw [gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r, gf_add2 hG p, gf_add2 hH q, gf_add2 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-1 : F) n]
    rw [show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 1 = (q + n) + 2 by omega,
      show r + ((n + 1 : ℕ) : ℤ) + 1 = (r + n) + 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 2 = (p + n) + 3 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 2 = (q + n) + 3 by omega,
      show r + ((n + 1 : ℕ) : ℤ) + 2 = (r + n) + 3 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q + ((n + 1 : ℕ) : ℤ) = (q + n) + 1 by omega,
      show r + ((n + 1 : ℕ) : ℤ) = (r + n) + 1 by omega]
    rw [gf_add2 hG, gf_add2 hH, gf_add2 hK, gf_add3 hG, gf_add3 hH, gf_add3 hK]
    ring

/-- Mixed cubic generalized Fibonacci sum `G (p + k) * H (q + k) * K (r - k)` over a
characteristic-zero field. -/
theorem sum_cubic_add_add_sub {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + k) * H (q + k) * K (r - k) =
      1 / 2 * (G (p + n + 2) * H (q + n + 2) * K (r - n) -
        G (p + n) * H (q + n) * K (r - n - 1) -
        G (p + n + 1) * H (q + n + 1) * K (r - n - 2) -
        G (p + 1) * H (q + 1) * K (r + 1) +
        G (p - 1) * H (q - 1) * K r +
        G p * H q * K (r - 1)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero, sub_zero]
    rw [gf_sub2 hK r, gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r, gf_add2 hG p, gf_add2 hH q]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 1 = (q + n) + 2 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 1 = (r - n) - 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 2 = (p + n) + 3 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 2 = (q + n) + 3 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 2 = (r - n) - 3 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q + ((n + 1 : ℕ) : ℤ) = (q + n) + 1 by omega,
      show r - ((n + 1 : ℕ) : ℤ) = (r - n) - 1 by omega]
    rw [gf_add2 hG, gf_add2 hH, gf_add3 hG, gf_add3 hH, gf_sub1 hK, gf_sub2 hK, gf_sub3 hK]
    ring

/-- Alternating mixed cubic generalized Fibonacci sum
`(-1)^k * G (p + k) * H (q + k) * K (r - k)` over a characteristic-zero field, with the repaired
final factor `K (r + 2)`. -/
theorem sum_alt_cubic_add_add_sub {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * G (p + k) * H (q + k) * K (r - k) =
      1 / 2 * ((-1 : F) ^ n * (G (p + n + 1) * H (q + n + 1) * K (r - n) +
          G (p + n - 1) * H (q + n - 1) * K (r - n - 1) -
          G (p + n) * H (q + n) * K (r - n + 1)) +
        G p * H q * K (r + 1) + G (p - 2) * H (q - 2) * K r -
        G (p - 1) * H (q - 1) * K (r + 2)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, add_zero,
      sub_zero]
    rw [gf_sub2 hG p, gf_sub2 hH q, gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r, gf_add2 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-1 : F) n]
    rw [show p + ((n + 1 : ℕ) : ℤ) - 1 = p + n by omega,
      show q + ((n + 1 : ℕ) : ℤ) - 1 = q + n by omega,
      show r - ((n + 1 : ℕ) : ℤ) + 1 = r - n by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show q + ((n + 1 : ℕ) : ℤ) + 1 = (q + n) + 2 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 1 = (r - n) - 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q + ((n + 1 : ℕ) : ℤ) = (q + n) + 1 by omega,
      show r - ((n + 1 : ℕ) : ℤ) = (r - n) - 1 by omega]
    rw [gf_sub1 hG, gf_sub1 hH, gf_add2 hG, gf_add2 hH, gf_sub1 hK, gf_sub2 hK]
    ring

/-- Counterexample over `ℚ` refuting the printed final factor `- G (p - 1) * H (q - 1) * G (r + 2)`
for `G = Int.fib`, `H = Int.fib`, `K = Int.lucas` at `p = 2`, `q = 2`, `r = 0`, `n = 0`. -/
theorem sum_alt_cubic_add_add_sub_printed_counterexample :
    let G : ℤ → ℚ := fun m ↦ (Int.fib m : ℚ)
    let H : ℤ → ℚ := fun m ↦ (Int.fib m : ℚ)
    let K : ℤ → ℚ := fun m ↦ (Int.lucas m : ℚ)
    let p : ℤ := 2
    let q : ℤ := 2
    let r : ℤ := 0
    let n : ℕ := 0
    IsGenFib G ∧ IsGenFib H ∧ IsGenFib K ∧
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * G (p + k) * H (q + k) * K (r - k) ≠
        1 / 2 * ((-1 : ℚ) ^ n *
          (G (p + n + 1) * H (q + n + 1) * K (r - n) +
            G (p + n - 1) * H (q + n - 1) * K (r - n - 1) -
            G (p + n) * H (q + n) * K (r - n + 1)) +
          G p * H q * K (r + 1) + G (p - 2) * H (q - 2) * K r -
          G (p - 1) * H (q - 1) * G (r + 2)) := by
  refine ⟨isGenFib_int_fib, isGenFib_int_fib, isGenFib_int_lucas, ?_⟩
  have hf3 : Int.fib 3 = 2 := by decide
  simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, add_zero, sub_zero,
    zero_add, zero_sub]
  rw [show (2 : ℤ) + 1 = 3 by rfl, show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) - 2 = 0 by rfl]
  simp only [hf3, Int.lucas_neg_one, Int.fib_zero, Int.fib_one, Int.fib_two, Int.lucas_zero,
    Int.lucas_one]
  norm_num

/-- Cubic generalized Fibonacci sum `G (p + k) * H (q - k) * K (r - k)` over a
characteristic-zero field. -/
theorem sum_cubic_add_sub_sub {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + k) * H (q - k) * K (r - k) =
      1 / 2 * (G (p + n + 2) * H (q - n) * K (r - n) +
        G (p + n - 2) * H (q - n + 1) * K (r - n + 1) -
        G (p + n) * H (q - n + 2) * K (r - n + 2) -
        G (p + 1) * H (q + 1) * K (r + 1) -
        G (p - 3) * H (q + 2) * K (r + 2) +
        G (p - 1) * H (q + 3) * K (r + 3)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero, sub_zero]
    rw [gf_sub3 hG p, gf_sub2 hG p, gf_sub1 hG p, gf_add2 hG p,
      gf_add2 hH q, gf_add3 hH q, gf_add2 hK r, gf_add3 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + ((n + 1 : ℕ) : ℤ) - 2 = (p + n) - 1 by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 2 = (p + n) + 3 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q - ((n + 1 : ℕ) : ℤ) + 1 = q - n by omega,
      show r - ((n + 1 : ℕ) : ℤ) + 1 = r - n by omega,
      show q - ((n + 1 : ℕ) : ℤ) + 2 = (q - n) + 1 by omega,
      show r - ((n + 1 : ℕ) : ℤ) + 2 = (r - n) + 1 by omega,
      show q - ((n + 1 : ℕ) : ℤ) = (q - n) - 1 by omega,
      show r - ((n + 1 : ℕ) : ℤ) = (r - n) - 1 by omega]
    rw [gf_sub2 hG (p + n), gf_sub1 hG (p + n), gf_add2 hG (p + n), gf_add3 hG (p + n),
      gf_sub1 hH (q - n), gf_add2 hH (q - n), gf_sub1 hK (r - n), gf_add2 hK (r - n)]
    ring

/-- Alternating cubic generalized Fibonacci sum `(-1)^k * G (p + k) * H (q - k) * K (r - k)` over
a characteristic-zero field. -/
theorem sum_alt_cubic_add_sub_sub {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * G (p + k) * H (q - k) * K (r - k) =
      1 / 2 * ((-1 : F) ^ n * (G (p + n + 1) * H (q - n) * K (r - n) +
          G (p + n) * H (q - n - 2) * K (r - n - 2) -
          G (p + n + 2) * H (q - n - 1) * K (r - n - 1)) +
        G p * H (q + 1) * K (r + 1) + G (p - 1) * H (q - 1) * K (r - 1) -
        G (p + 1) * H q * K r) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, add_zero,
      sub_zero]
    rw [gf_sub1 hG p, gf_add2 hG p, gf_sub2 hH q, gf_sub1 hH q, gf_sub2 hK r, gf_sub1 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-1 : F) n]
    rw [show p + ((n + 1 : ℕ) : ℤ) + 1 = (p + n) + 2 by omega,
      show p + ((n + 1 : ℕ) : ℤ) + 2 = (p + n) + 3 by omega,
      show p + ((n + 1 : ℕ) : ℤ) = (p + n) + 1 by omega,
      show q - ((n + 1 : ℕ) : ℤ) - 1 = (q - n) - 2 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 1 = (r - n) - 2 by omega,
      show q - ((n + 1 : ℕ) : ℤ) - 2 = (q - n) - 3 by omega,
      show r - ((n + 1 : ℕ) : ℤ) - 2 = (r - n) - 3 by omega,
      show q - ((n + 1 : ℕ) : ℤ) = (q - n) - 1 by omega,
      show r - ((n + 1 : ℕ) : ℤ) = (r - n) - 1 by omega]
    rw [gf_add2 hG, gf_add3 hG, gf_sub1 hH, gf_sub2 hH, gf_sub3 hH, gf_sub1 hK, gf_sub2 hK,
      gf_sub3 hK]
    ring

/-- Double-step cubic generalized Fibonacci sum `G (p + 2 * k) * H (q + 2 * k) * K (r + 2 * k)`
over a characteristic-zero field. -/
theorem sum_cubic_two_mul {F : Type*} [Field F] [CharZero F]
    {G H K : ℤ → F} (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) * K (r + 2 * (k : ℤ)) =
      1 / 4 * (G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ) + 2) * K (r + 2 * (n : ℤ) + 2) -
        3 * G (p + 2 * (n : ℤ) + 1) * H (q + 2 * (n : ℤ) + 1) * K (r + 2 * (n : ℤ) + 1) -
        G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) * K (r + 2 * (n : ℤ)) -
        G p * H q * K r + 3 * G (p - 1) * H (q - 1) * K (r - 1) +
        G (p - 2) * H (q - 2) * K (r - 2)) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (4 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, mul_zero, add_zero]
    rw [gf_sub2 hG p, gf_sub2 hH q, gf_sub2 hK r, gf_sub1 hG p, gf_sub1 hH q, gf_sub1 hK r,
      gf_add2 hG p, gf_add2 hH q, gf_add2 hK r]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show p + 2 * ((n + 1 : ℕ) : ℤ) + 1 = (p + 2 * (n : ℤ)) + 3 by omega,
      show q + 2 * ((n + 1 : ℕ) : ℤ) + 1 = (q + 2 * (n : ℤ)) + 3 by omega,
      show r + 2 * ((n + 1 : ℕ) : ℤ) + 1 = (r + 2 * (n : ℤ)) + 3 by omega,
      show p + 2 * ((n + 1 : ℕ) : ℤ) + 2 = (p + 2 * (n : ℤ)) + 4 by omega,
      show q + 2 * ((n + 1 : ℕ) : ℤ) + 2 = (q + 2 * (n : ℤ)) + 4 by omega,
      show r + 2 * ((n + 1 : ℕ) : ℤ) + 2 = (r + 2 * (n : ℤ)) + 4 by omega,
      show p + 2 * ((n + 1 : ℕ) : ℤ) = (p + 2 * (n : ℤ)) + 2 by omega,
      show q + 2 * ((n + 1 : ℕ) : ℤ) = (q + 2 * (n : ℤ)) + 2 by omega,
      show r + 2 * ((n + 1 : ℕ) : ℤ) = (r + 2 * (n : ℤ)) + 2 by omega]
    rw [gf_add2 hG, gf_add2 hH, gf_add2 hK, gf_add3 hG, gf_add3 hH, gf_add3 hK,
      gf_add4 hG, gf_add4 hH, gf_add4 hK]
    ring

/-- Linear-weighted sum of Fibonacci cubes `k * F_k^3` over a characteristic-zero field. -/
theorem sum_mul_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : F) * (Int.fib k : F) ^ 3 =
      1 / 20 * (2 * (n : F) * (Int.fib (3 * (n : ℤ) + 2) : F) - (Int.fib (3 * (n : ℤ) + 1) : F) -
        12 * (-1 : F) ^ n * ((n : F) * (Int.fib ((n : ℤ) - 1) : F) +
          (Int.fib ((n : ℤ) - 3) : F)) + 25) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (20 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    have hf3 : Int.fib (-3) = 2 := by decide
    simp [hf3]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := five_mul_fib_succ_pow_three (R := F) n
    rw [pow_succ (-1 : F) n, gf_succ_three_add_two hF n, gf_succ_three_add_one hF n,
      gf_succ_sub_three hF n, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, gf_add2 hF (3 * (n : ℤ)),
      gf_sub3 hF (n : ℤ), gf_sub1 hF (n : ℤ)]
    push_cast; linear_combination 4 * ((n : F) + 1) * hpow

/-- Quadratic-weighted sum of Fibonacci cubes `k^2 * F_k^3` over a characteristic-zero field. -/
theorem sum_sq_mul_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : F) ^ 2 * (Int.fib k : F) ^ 3 =
      1 / 20 * (2 * (n : F) ^ 2 * (Int.fib (3 * (n : ℤ) + 2) : F) -
        2 * (n : F) * (Int.fib (3 * (n : ℤ) + 1) : F) + (Int.fib (3 * (n : ℤ) + 2) : F) -
        12 * (-1 : F) ^ n * ((n : F) ^ 2 * (Int.fib ((n : ℤ) - 1) : F) +
          2 * (n : F) * (Int.fib ((n : ℤ) - 3) : F) - (Int.fib ((n : ℤ) - 6) : F)) + 95) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (20 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    have hf6 : Int.fib (-6) = -8 := by decide
    simp [hf6]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := five_mul_fib_succ_pow_three (R := F) n
    rw [pow_succ (-1 : F) n, gf_succ_three_add_two hF n, gf_succ_three_add_one hF n,
      gf_succ_sub_three hF n, gf_succ_sub_six hF n,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, gf_add2 hF (3 * (n : ℤ)),
      gf_sub6 hF (n : ℤ), gf_sub3 hF (n : ℤ), gf_sub1 hF (n : ℤ)]
    push_cast; linear_combination 4 * ((n : F) + 1) ^ 2 * hpow

/-- Exponentially weighted sum of Fibonacci cubes `2^{-k} * F_k^3` over a characteristic-zero
field. -/
theorem sum_inv_two_pow_mul_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 : F) ^ (-(k : ℤ)) * (Int.fib k : F) ^ 3 =
      1 / 25 * ((2 : F) ^ (-(n : ℤ)) *
        ((Int.fib (3 * (n : ℤ) + 2) : F) + (Int.fib (3 * (n : ℤ) + 4) : F) -
          3 * (-1 : F) ^ n * ((Int.fib ((n : ℤ) - 1) : F) + (Int.fib ((n : ℤ) + 1) : F))) +
        2) := by
  have hF := isGenFib_int_fib (R := F)
  induction n with
  | zero =>
    have hf4 : Int.fib 4 = 3 := by decide
    simp [hf4]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow := five_mul_fib_succ_pow_three (R := F) n
    have ht : (2 : F) ^ (-(n : ℤ)) = 2 * (2 : F) ^ (-((n : ℤ) + 1)) := by
      rw [neg_add, zpow_add₀ (by norm_num : (2 : F) ≠ 0), zpow_neg_one, mul_comm _ (2⁻¹ : F),
        ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : F) ≠ 0), one_mul]
    rw [pow_succ (-1 : F) n,
      show 3 * ((n + 1 : ℕ) : ℤ) + 2 = 3 * (n : ℤ) + 5 by omega,
      show 3 * ((n + 1 : ℕ) : ℤ) + 4 = 3 * (n : ℤ) + 7 by omega,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_add2 hF (3 * (n : ℤ)), gf_add4 hF (3 * (n : ℤ)), gf_add5 hF (3 * (n : ℤ)),
      gf_add7 hF (3 * (n : ℤ)), gf_add2 hF (n : ℤ), gf_sub1 hF (n : ℤ)]
    rw [ht]
    linear_combination (1 / 5 * (2 : F) ^ (-((n : ℤ) + 1))) * hpow

/-- Exponentially weighted sum of Fibonacci cubes `3^{-k} * F_k^3` over a characteristic-zero
field. -/
theorem sum_inv_three_pow_mul_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (3 : F) ^ (-(k : ℤ)) * (Int.fib k : F) ^ 3 =
      1 / 110 * ((3 : F) ^ (-(n : ℤ)) *
        (11 * (Int.fib (3 * (n : ℤ) + 4) : F) -
          6 * (-1 : F) ^ n * (3 * (Int.fib ((n : ℤ) + 1) : F) - (Int.fib n : F))) - 15) := by
  have hF := isGenFib_int_fib (R := F)
  induction n with
  | zero =>
    have hf4 : Int.fib 4 = 3 := by decide
    simp [hf4]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow := five_mul_fib_succ_pow_three (R := F) n
    have ht : (3 : F) ^ (-(n : ℤ)) = 3 * (3 : F) ^ (-((n : ℤ) + 1)) := by
      rw [neg_add, zpow_add₀ (by norm_num : (3 : F) ≠ 0), zpow_neg_one, mul_comm _ (3⁻¹ : F),
        ← mul_assoc, mul_inv_cancel₀ (by norm_num : (3 : F) ≠ 0), one_mul]
    rw [pow_succ (-1 : F) n,
      show 3 * ((n + 1 : ℕ) : ℤ) + 4 = 3 * (n : ℤ) + 7 by omega,
      show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_add4 hF (3 * (n : ℤ)), gf_add7 hF (3 * (n : ℤ)), gf_add2 hF (n : ℤ)]
    rw [ht]
    linear_combination (1 / 5 * (3 : F) ^ (-((n : ℤ) + 1))) * hpow

/-- Alternating sum of Fibonacci cubes in product form over a characteristic-zero field. -/
theorem sum_alt_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * (Int.fib k : F) ^ 3 =
      1 / 2 * ((-1 : F) ^ n * (Int.fib n : F) ^ 2 * (Int.fib ((n : ℤ) + 1) : F) -
        (Int.fib ((n : ℤ) + 2) : F) + 1) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : F) ≠ 0), eq_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hc := isGenFib_int_fib.cassini_ring (R := F) ((n + 1 : ℕ) : ℤ)
    rw [negOnePow_natCast_cast, pow_succ (-1 : F) n] at hc
    simp only [Int.fib_zero, Int.cast_zero, Int.fib_one, Int.cast_one, Int.fib_two, one_pow,
      sub_zero, mul_one] at hc
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega] at hc
    rw [pow_succ (-1 : F) n,
      show ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 by omega,
      show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_add2 hF (n : ℤ)] at hc
    rw [gf_add2 hF (n : ℤ), gf_add3 hF (n : ℤ)]
    have hsq : (-1 : F) ^ n * (-1 : F) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination (Int.fib ((n : ℤ) + 1) : F) * ((-1 : F) ^ n * hc) -
      (Int.fib ((n : ℤ) + 1) : F) * hsq

/-- Alternating sum of Fibonacci cubes in `F_{3n+1}` form over a characteristic-zero field. -/
theorem sum_alt_fib_pow_three_eq_fib_three_mul {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * (Int.fib k : F) ^ 3 =
      1 / 10 * ((-1 : F) ^ n * (Int.fib (3 * (n : ℤ) + 1) : F) -
        6 * (Int.fib ((n : ℤ) + 2) : F) + 5) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (10 : F) ≠ 0), eq_comm]
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := five_mul_fib_succ_pow_three (R := F) n
    rw [pow_succ (-1 : F) n,
      show 3 * ((n + 1 : ℕ) : ℤ) + 1 = 3 * (n : ℤ) + 4 by omega,
      show ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_add4 hF (3 * (n : ℤ)), gf_add2 hF (n : ℤ), gf_add3 hF (n : ℤ)]
    have hsq : (-1 : F) ^ n * (-1 : F) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination -2 * ((-1 : F) ^ n * hpow) -
      6 * (Int.fib ((n : ℤ) + 1) : F) * hsq

/-- Alternating linear-weighted sum of Fibonacci cubes `(-1)^k * k * F_k^3` over a
characteristic-zero field. -/
theorem sum_alt_mul_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * (k : F) * (Int.fib k : F) ^ 3 =
      1 / 20 * ((-1 : F) ^ n * (2 * (n : F) * (Int.fib (3 * (n : ℤ) + 1) : F) +
          (Int.fib (3 * (n : ℤ) - 1) : F)) -
        12 * ((n : F) * (Int.fib ((n : ℤ) + 2) : F) - (Int.fib ((n : ℤ) + 3) : F)) - 25) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (20 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    have hf3 : Int.fib 3 = 2 := by decide
    simp [hf3]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := five_mul_fib_succ_pow_three (R := F) n
    rw [pow_succ (-1 : F) n,
      show 3 * ((n + 1 : ℕ) : ℤ) + 1 = 3 * (n : ℤ) + 4 by omega,
      show 3 * ((n + 1 : ℕ) : ℤ) - 1 = 3 * (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 by omega,
      show ((n + 1 : ℕ) : ℤ) + 3 = (n : ℤ) + 4 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_sub1 hF (3 * (n : ℤ)), gf_add2 hF (3 * (n : ℤ)), gf_add4 hF (3 * (n : ℤ)),
      gf_add2 hF (n : ℤ), gf_add3 hF (n : ℤ), gf_add4 hF (n : ℤ)]
    push_cast
    have hsq : (-1 : F) ^ n * (-1 : F) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination -4 * ((n : F) + 1) * ((-1 : F) ^ n * hpow) -
      12 * ((n : F) + 1) * (Int.fib ((n : ℤ) + 1) : F) * hsq

/-- Alternating quadratic-weighted sum of Fibonacci cubes `(-1)^k * k^2 * F_k^3` over a
characteristic-zero field. -/
theorem sum_alt_sq_mul_fib_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : F) ^ k * (k : F) ^ 2 * (Int.fib k : F) ^ 3 =
      1 / 20 * ((-1 : F) ^ n * (2 * (n : F) ^ 2 * (Int.fib (3 * (n : ℤ) + 1) : F) +
          2 * (n : F) * (Int.fib (3 * (n : ℤ) - 1) : F) - (Int.fib (3 * (n : ℤ) - 2) : F)) -
        12 * ((n : F) ^ 2 * (Int.fib ((n : ℤ) + 2) : F) -
          2 * (n : F) * (Int.fib ((n : ℤ) + 3) : F) + (Int.fib ((n : ℤ) + 6) : F)) + 95) := by
  have hF := isGenFib_int_fib (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (20 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    have hf6 : Int.fib 6 = 8 := by decide
    have hfm2 : Int.fib (-2) = -1 := by decide
    simp [hf6, hfm2]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := five_mul_fib_succ_pow_three (R := F) n
    rw [pow_succ (-1 : F) n,
      show 3 * ((n + 1 : ℕ) : ℤ) + 1 = 3 * (n : ℤ) + 4 by omega,
      show 3 * ((n + 1 : ℕ) : ℤ) - 1 = 3 * (n : ℤ) + 2 by omega,
      show 3 * ((n + 1 : ℕ) : ℤ) - 2 = 3 * (n : ℤ) + 1 by omega,
      show ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 by omega,
      show ((n + 1 : ℕ) : ℤ) + 3 = (n : ℤ) + 4 by omega,
      show ((n + 1 : ℕ) : ℤ) + 6 = (n : ℤ) + 7 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
    rw [gf_sub2 hF (3 * (n : ℤ)), gf_sub1 hF (3 * (n : ℤ)), gf_add2 hF (3 * (n : ℤ)),
      gf_add4 hF (3 * (n : ℤ)), gf_add2 hF (n : ℤ), gf_add3 hF (n : ℤ), gf_add4 hF (n : ℤ),
      gf_add6 hF (n : ℤ), gf_add7 hF (n : ℤ)]
    push_cast
    have hsq : (-1 : F) ^ n * (-1 : F) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination -4 * ((n : F) + 1) ^ 2 * ((-1 : F) ^ n * hpow) -
      12 * ((n : F) + 1) ^ 2 * (Int.fib ((n : ℤ) + 1) : F) * hsq

/-- Linear-weighted sum of Lucas cubes `k * L_k^3` over a characteristic-zero field. -/
theorem sum_mul_lucas_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : F) * (Int.lucas k : F) ^ 3 =
      1 / 4 * (2 * (n : F) * (Int.lucas (3 * (n : ℤ) + 2) : F) - (Int.lucas (3 * (n : ℤ) + 1) : F) +
        12 * (-1 : F) ^ n * ((n : F) * (Int.lucas ((n : ℤ) - 1) : F) +
          (Int.lucas ((n : ℤ) - 3) : F)) + 49) := by
  have hL := isGenFib_int_lucas (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (4 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero,
      Int.lucas_one, Int.cast_one, pow_zero, zero_sub]
    rw [show (-3 : ℤ) = 0 - 3 by rfl, gf_sub3 hL 0]; simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := lucas_succ_pow_three (R := F) n
    rw [pow_succ (-1 : F) n, gf_succ_three_add_two hL n, gf_succ_three_add_one hL n,
      gf_succ_sub_three hL n, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, gf_add2 hL (3 * (n : ℤ)),
      gf_sub3 hL (n : ℤ), gf_sub1 hL (n : ℤ)]
    push_cast; linear_combination 4 * ((n : F) + 1) * hpow

/-- Quadratic-weighted sum of Lucas cubes `k^2 * L_k^3` over a characteristic-zero field. -/
theorem sum_sq_mul_lucas_pow_three {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : F) ^ 2 * (Int.lucas k : F) ^ 3 =
      1 / 4 * (2 * (n : F) ^ 2 * (Int.lucas (3 * (n : ℤ) + 2) : F) -
        2 * (n : F) * (Int.lucas (3 * (n : ℤ) + 1) : F) + (Int.lucas (3 * (n : ℤ) + 2) : F) +
        12 * (-1 : F) ^ n * ((n : F) ^ 2 * (Int.lucas ((n : ℤ) - 1) : F) +
          2 * (n : F) * (Int.lucas ((n : ℤ) - 3) : F) - (Int.lucas ((n : ℤ) - 6) : F)) + 213) := by
  have hL := isGenFib_int_lucas (R := F)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (4 : F) ≠ 0), eq_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, Int.lucas_two, Int.cast_ofNat,
      pow_zero, zero_sub]
    rw [show (-6 : ℤ) = 0 - 6 by rfl, gf_sub6 hL 0]; simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow := lucas_succ_pow_three (R := F) n
    rw [pow_succ (-1 : F) n, gf_succ_three_add_two hL n, gf_succ_three_add_one hL n,
      gf_succ_sub_three hL n, gf_succ_sub_six hL n,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, gf_add2 hL (3 * (n : ℤ)),
      gf_sub6 hL (n : ℤ), gf_sub3 hL (n : ℤ), gf_sub1 hL (n : ℤ)]
    push_cast; linear_combination 4 * ((n : F) + 1) ^ 2 * hpow

end Papers.arxiv_2106_11838

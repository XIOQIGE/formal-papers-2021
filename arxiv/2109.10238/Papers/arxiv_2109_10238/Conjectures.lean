/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat,
"Distribution of Square-Prime Numbers", arXiv:2109.10238v4,
https://arxiv.org/abs/2109.10238 (Missouri J. Math. Sci. 34(1): 121-126, 2022,
DOI: 10.35834/2022/3401121). Original paper copyright (c) 2021 Raghavendra N. Bhat,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties per Section 5 (https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2109_10238.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Conjectures on Additive Decompositions and Square Intervals for Square-Prime Numbers

This module formalizes the three open problems on Square-Prime (SP) numbers formulated by
Raghavendra N. Bhat in Section 5 of *Distribution of Square-Prime Numbers* (`arXiv:2109.10238v4`),
together with unconditional proofs of all concrete decompositions, threshold sharpness results,
implications between the conjectures, small-square coverage, and infinite-family specializations:

1. **Sums of two square-prime numbers (`SquarePrime.IsSumOfTwoSP`)**: every natural number at
   least `3931` (and hence eventually every natural number) is conjectured to be a sum of two
   square-prime numbers (`SquarePrime.SumOfTwoSPFrom3931`, `SquarePrime.SumOfTwoSPEventually`),
   with concrete decompositions for `3931`, `4041`, and `10216` and sharpness at `3930`
   (`SquarePrime.not_isSumOfTwoSP_3930`).
2. **Square-prime numbers as sums of two square-prime numbers (`SquarePrime.SPSumOfTwoSPGt27`)**:
   every square-prime number strictly greater than `27` is conjectured to be a sum of two
   square-prime numbers, with sharpness at `27` (`SquarePrime.not_isSumOfTwoSP_27`), the concrete
   example `153 = 28 + 125`, and an unconditional proof that `SquarePrime.SumOfTwoSPFrom3931`
   implies `SquarePrime.SPSumOfTwoSPGt27` (`SquarePrime.spSumOfTwoSPGt27_of_sumOfTwoSPFrom3931`).
3. **Square-prime numbers between consecutive squares
   (`SquarePrime.SPBetweenConsecutiveSquaresGt500`)**: every interval `(k^2, (k + 1)^2)` with
   `k^2 > 500` is conjectured to contain a square-prime number. Because every `2 ≤ k ≤ 22` already
   satisfies this property (`SquarePrime.exists_sp_between_squares_of_le_22`) while `k = 1` fails
   (`SquarePrime.not_exists_sp_between_one_four`), the conjecture is equivalent to the statement
   for all `k ≥ 2` (`SquarePrime.spBetweenConsecutiveSquaresGt500_iff_two_le`), and holds
   unconditionally for infinitely many `k` (`SquarePrime.infinite_squares_with_sp_between`).

## Main declarations

- **Sums of two square-prime numbers**:
  `SquarePrime.IsSumOfTwoSP`, `SquarePrime.isSumOfTwoSP_def`,
  `SquarePrime.isSumOfTwoSP_comm_witness`, `SquarePrime.isSumOfTwoSP_iff_exists_mem_Icc`,
  `SquarePrime.instDecidablePredIsSumOfTwoSP`, `SquarePrime.IsSumOfTwoSP.sixteen_le`,
  `SquarePrime.not_isSumOfTwoSP_of_lt_16`, `SquarePrime.isSumOfTwoSP_16`.
- **Eventual and explicit-threshold binary Goldbach-type conjectures for square-primes**:
  `SquarePrime.SumOfTwoSPEventually`, `SquarePrime.sumOfTwoSPEventually_def`,
  `SquarePrime.sumOfTwoSPEventually_iff`, `SquarePrime.SumOfTwoSPFrom3931`,
  `SquarePrime.sumOfTwoSPFrom3931_def`, `SquarePrime.SumOfTwoSPFrom3931.sumOfTwoSPEventually`,
  `SquarePrime.isSumOfTwoSP_3931`, `SquarePrime.isSumOfTwoSP_4041`,
  `SquarePrime.isSumOfTwoSP_10216`, `SquarePrime.not_isSumOfTwoSP_3930`.
- **Additive decompositions of square-prime numbers above `27`**:
  `SquarePrime.SPSumOfTwoSPGt27`, `SquarePrime.spSumOfTwoSPGt27_def`,
  `SquarePrime.isSquarePrime_153`, `SquarePrime.isSumOfTwoSP_153`,
  `SquarePrime.not_isSumOfTwoSP_27`, `SquarePrime.spSumOfTwoSPGt27_of_sumOfTwoSPFrom3931`.
- **Square-prime numbers between consecutive squares**:
  `SquarePrime.SPBetweenConsecutiveSquaresGt500`,
  `SquarePrime.spBetweenConsecutiveSquaresGt500_def`, `SquarePrime.isSquarePrime_637`,
  `SquarePrime.exists_sp_between_625_676`, `SquarePrime.not_exists_sp_between_one_four`,
  `SquarePrime.exists_sp_between_squares_of_le_22`,
  `SquarePrime.spBetweenConsecutiveSquaresGt500_iff_two_le`,
  `SquarePrime.infinite_squares_with_sp_between`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.10238v4`):
- Section 5, Conjecture 5.1 and remarks (lines 201–203):
  `SquarePrime.IsSumOfTwoSP`, `SquarePrime.SumOfTwoSPEventually`,
  `SquarePrime.SumOfTwoSPFrom3931`, `SquarePrime.SumOfTwoSPFrom3931.sumOfTwoSPEventually`,
  `SquarePrime.isSumOfTwoSP_3931`, `SquarePrime.isSumOfTwoSP_4041`,
  `SquarePrime.isSumOfTwoSP_10216`, `SquarePrime.not_isSumOfTwoSP_3930`.
- Section 5, Conjecture 5.2 and remarks (lines 205–207):
  `SquarePrime.SPSumOfTwoSPGt27`, `SquarePrime.isSquarePrime_153`,
  `SquarePrime.isSumOfTwoSP_153`, `SquarePrime.not_isSumOfTwoSP_27`,
  `SquarePrime.spSumOfTwoSPGt27_of_sumOfTwoSPFrom3931`.
- Section 5, Conjecture 5.3 and remarks (lines 209–211):
  `SquarePrime.SPBetweenConsecutiveSquaresGt500`, `SquarePrime.isSquarePrime_637`,
  `SquarePrime.exists_sp_between_625_676`, `SquarePrime.not_exists_sp_between_one_four`,
  `SquarePrime.exists_sp_between_squares_of_le_22`,
  `SquarePrime.spBetweenConsecutiveSquaresGt500_iff_two_le`,
  `SquarePrime.infinite_squares_with_sp_between`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10238

namespace SquarePrime

/-! ### Sums of two square-prime numbers -/

/-- A natural number `n` is a sum of two square-prime numbers if `n = a + b` for some square-prime
numbers `a` and `b`. -/
def IsSumOfTwoSP (n : ℕ) : Prop :=
  ∃ a b : ℕ, IsSquarePrime a ∧ IsSquarePrime b ∧ a + b = n

lemma isSumOfTwoSP_def (n : ℕ) :
    IsSumOfTwoSP n ↔ ∃ a b : ℕ, IsSquarePrime a ∧ IsSquarePrime b ∧ a + b = n :=
  Iff.rfl

/-- Constructor for `IsSumOfTwoSP n` from explicit square-prime summands `a` and `b` satisfying
`a + b = n`. -/
theorem isSumOfTwoSP_comm_witness {a b n : ℕ} (ha : IsSquarePrime a) (hb : IsSquarePrime b)
    (h : a + b = n) : IsSumOfTwoSP n :=
  ⟨a, b, ha, hb, h⟩

/-- Bounded witness characterization of `IsSumOfTwoSP`: `n` is a sum of two square-prime numbers if
and only if some `a ∈ [8, n / 2]` has both `a` and `n - a` square-prime. -/
theorem isSumOfTwoSP_iff_exists_mem_Icc (n : ℕ) :
    IsSumOfTwoSP n ↔ ∃ a ∈ Finset.Icc 8 (n / 2), IsSquarePrime a ∧ IsSquarePrime (n - a) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases le_total a b with hab | hba
    · refine ⟨a, Finset.mem_Icc.mpr ⟨ha.eight_le, by omega⟩, ha, ?_⟩
      simpa using hb
    · refine ⟨b, Finset.mem_Icc.mpr ⟨hb.eight_le, by omega⟩, hb, ?_⟩
      simpa using ha
  · rintro ⟨a, ha_mem, ha, hna⟩
    have ha_le : a ≤ n / 2 := (Finset.mem_Icc.mp ha_mem).2
    exact ⟨a, n - a, ha, hna, by omega⟩

/-- Computable decidability of `IsSumOfTwoSP` by searching `a ∈ [8, n / 2]`. -/
instance instDecidablePredIsSumOfTwoSP : DecidablePred IsSumOfTwoSP :=
  fun n ↦ decidable_of_iff
    (∃ a ∈ Finset.Icc 8 (n / 2), IsSquarePrime a ∧ IsSquarePrime (n - a))
    (isSumOfTwoSP_iff_exists_mem_Icc n).symm

/-- Every sum of two square-prime numbers is at least `16 = 8 + 8`. -/
theorem IsSumOfTwoSP.sixteen_le {n : ℕ} (h : IsSumOfTwoSP n) : 16 ≤ n := by
  rcases h with ⟨a, b, ha, hb, rfl⟩
  have ha8 := ha.eight_le
  have hb8 := hb.eight_le
  omega

/-- Natural numbers strictly less than `16` cannot be written as a sum of two square-prime
numbers. -/
theorem not_isSumOfTwoSP_of_lt_16 {n : ℕ} (hn : n < 16) : ¬ IsSumOfTwoSP n :=
  fun h ↦ (not_le_of_gt hn) h.sixteen_le

/-- `16 = 8 + 8` is the smallest natural number expressible as a sum of two square-prime
numbers. -/
theorem isSumOfTwoSP_16 : IsSumOfTwoSP 16 :=
  ⟨8, 8, isSquarePrime_8, isSquarePrime_8, rfl⟩

/-! ### Bounded trial square-divisor helper for `[0, 4000]` -/

private def primesLe31 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma filter_prime_Icc_2_31 :
    (Finset.Icc 2 31).filter Nat.Prime = primesLe31.toFinset := by
  decide

private lemma primesLe31_prime : ∀ p ∈ primesLe31, p.Prime := by
  decide

private def isPrimeBelow1024 (q : ℕ) : Bool :=
  (1 < q) && (q < 1024) && primesLe31.all fun p ↦ (q == p) || (q % p != 0)

private lemma prime_of_isPrimeBelow1024 {q : ℕ} (h : isPrimeBelow1024 q = true) : q.Prime := by
  simp only [isPrimeBelow1024, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨hq1, hq1024⟩, hall⟩ := h
  by_contra hnp
  have hmin_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_le : q.minFac ≤ 31 := by nlinarith
  have hmem : q.minFac ∈ primesLe31 := by
    rw [← List.mem_toFinset, ← filter_prime_Icc_2_31, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hmin_prime.two_le, hmin_le⟩, hmin_prime⟩
  rcases hall q.minFac hmem with heq | hmod
  · exact hnp (heq ▸ hmin_prime)
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))

private lemma isPrimeBelow1024_of_prime {q : ℕ} (hq1024 : q < 1024) (hq : q.Prime) :
    isPrimeBelow1024 q = true := by
  simp only [isPrimeBelow1024, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨hq.one_lt, hq1024⟩, fun p hp_mem ↦ ?_⟩
  have hp : p.Prime := primesLe31_prime p hp_mem
  by_cases hmod : q % p = 0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero hmod)).symm
  · exact Or.inr hmod

/-- Fast boolean test checking whether `n` has a square divisor `a ^ 2` with `2 ≤ a ≤ 44` and
prime quotient `n / a ^ 2 < 1024` (exact for all `n ≤ 4000`, since `2 * 45 ^ 2 = 4050 > 4000`). -/
private def isSPBelow4000 (n : ℕ) : Bool :=
  (List.range' 2 43).any fun a ↦ (n % (a * a) == 0) && isPrimeBelow1024 (n / (a * a))

private lemma isSquarePrime_of_isSPBelow4000 {n : ℕ} (h : isSPBelow4000 n = true) :
    IsSquarePrime n := by
  obtain ⟨a, ha_mem, ha_ok⟩ := List.any_eq_true.mp h
  have ha2 : 2 ≤ a := by
    obtain ⟨i, _, rfl⟩ := List.mem_range'.mp ha_mem
    omega
  rw [Bool.and_eq_true, beq_iff_eq] at ha_ok
  have hq_prime : (n / a ^ 2).Prime := by
    rw [sq]
    exact prime_of_isPrimeBelow1024 ha_ok.2
  have hdvd : a ^ 2 ∣ n := by
    rw [sq]
    exact Nat.dvd_of_mod_eq_zero ha_ok.1
  rw [← Nat.div_mul_cancel hdvd]
  exact isSquarePrime_mul_sq hq_prime ha2

private lemma isSPBelow4000_of_isSquarePrime {n : ℕ} (hn : n ≤ 4000) (h : IsSquarePrime n) :
    isSPBelow4000 n = true := by
  rcases (isSquarePrime_def n).mp h with ⟨p, a, hp, ha2, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have ha44 : a ≤ 44 := by nlinarith
  have hp1024 : p < 1024 := by nlinarith
  refine List.any_eq_true.mpr ⟨a, List.mem_range'.mpr ⟨a - 2, by omega, by omega⟩, ?_⟩
  rw [Bool.and_eq_true, beq_iff_eq, ← sq]
  refine ⟨Nat.mul_mod_left p (a ^ 2), ?_⟩
  have ha_pos : 0 < a ^ 2 := by nlinarith
  rw [Nat.mul_div_cancel p ha_pos]
  exact isPrimeBelow1024_of_prime hp1024 hp

/-! ### Eventual and explicit-threshold binary Goldbach-type conjectures for square-primes -/

/-- Conjecture that every sufficiently large natural number is a sum of two square-prime numbers. -/
def SumOfTwoSPEventually : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, IsSumOfTwoSP n

lemma sumOfTwoSPEventually_def :
    SumOfTwoSPEventually ↔ ∀ᶠ n : ℕ in Filter.atTop, IsSumOfTwoSP n :=
  Iff.rfl

/-- Explicit quantifier characterization of `SumOfTwoSPEventually`: there exists a threshold `N`
such that every `n ≥ N` is a sum of two square-prime numbers. -/
theorem sumOfTwoSPEventually_iff :
    SumOfTwoSPEventually ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfTwoSP n := by
  rw [sumOfTwoSPEventually_def, Filter.eventually_atTop]

/-- Quantitative refinement stating that every natural number `n ≥ 3931` is a sum of two
square-prime numbers. -/
def SumOfTwoSPFrom3931 : Prop :=
  ∀ n : ℕ, 3931 ≤ n → IsSumOfTwoSP n

lemma sumOfTwoSPFrom3931_def :
    SumOfTwoSPFrom3931 ↔ ∀ n : ℕ, 3931 ≤ n → IsSumOfTwoSP n :=
  Iff.rfl

/-- The explicit threshold assertion `SumOfTwoSPFrom3931` implies the eventual statement
`SumOfTwoSPEventually`. -/
theorem SumOfTwoSPFrom3931.sumOfTwoSPEventually (h : SumOfTwoSPFrom3931) :
    SumOfTwoSPEventually :=
  sumOfTwoSPEventually_iff.mpr ⟨3931, h⟩

/-- `3931 = 27 + 3904 = 3 * 3 ^ 2 + 61 * 8 ^ 2` is a sum of two square-prime numbers. -/
theorem isSumOfTwoSP_3931 : IsSumOfTwoSP 3931 :=
  ⟨27, 61 * 8 ^ 2, isSquarePrime_27,
    isSquarePrime_mul_sq (by norm_num) (by decide), by norm_num⟩

/-- `4041 = 116 + 3925 = 29 * 2 ^ 2 + 157 * 5 ^ 2` is a sum of two square-prime numbers. -/
theorem isSumOfTwoSP_4041 : IsSumOfTwoSP 4041 :=
  ⟨29 * 2 ^ 2, 157 * 5 ^ 2,
    isSquarePrime_mul_sq (by norm_num) (by decide),
    isSquarePrime_mul_sq (by norm_num) (by decide), by norm_num⟩

/-- `10216 = 12 + 10204 = 3 * 2 ^ 2 + 2551 * 2 ^ 2` is a sum of two square-prime numbers. -/
theorem isSumOfTwoSP_10216 : IsSumOfTwoSP 10216 :=
  ⟨3 * 2 ^ 2, 2551 * 2 ^ 2,
    isSquarePrime_mul_sq (by norm_num) (by decide),
    isSquarePrime_mul_sq (by norm_num) (by decide), by norm_num⟩

/-- Any square-prime number congruent to `2` modulo `4` has the form `2 * (2 * k + 1) ^ 2` with
`k ≥ 1`. -/
private lemma eq_two_mul_odd_sq_of_mod_four_eq_two {u : ℕ} (hu : IsSquarePrime u)
    (hmod : u % 4 = 2) : ∃ k : ℕ, 1 ≤ k ∧ u = 2 * (2 * k + 1) ^ 2 := by
  rcases (isSquarePrime_def u).mp hu with ⟨p, x, hp, hx2, rfl⟩
  have hx_odd : x % 2 = 1 := by
    by_contra hx_even
    have hx0 : x % 2 = 0 := by omega
    obtain ⟨m, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx0
    have hdiv4 : (p * (2 * m) ^ 2) % 4 = 0 := by
      rw [show p * (2 * m) ^ 2 = 4 * (p * m ^ 2) by ring]
      exact Nat.mul_mod_right 4 _
    omega
  have hp_even : 2 ∣ p * x ^ 2 := by omega
  rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hp_even with hp2 | hx2_even
  · have hp_eq : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hp2).symm
    set k := x / 2
    have hx_eq : x = 2 * k + 1 := by omega
    exact ⟨k, by omega, by rw [hp_eq, hx_eq]⟩
  · have hx_div2 : 2 ∣ x := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hx2_even
    omega

private lemma no_3930_even_decomp :
    ∀ k ∈ Finset.Icc 1 21, isSPBelow4000 (3930 - 2 * (2 * k + 1) ^ 2) = false := by
  decide

private def checkNo3930OddChunk (L len : ℕ) : Bool :=
  (List.range' L len).all fun k ↦
    !(isSPBelow4000 (2 * k + 1) && isSPBelow4000 (3930 - (2 * k + 1)))

private lemma lift_no3930_odd_chunk {L len : ℕ} (hc : checkNo3930OddChunk L len = true) :
    ∀ k : ℕ, L ≤ k → k < L + len →
      ¬ (IsSquarePrime (2 * k + 1) ∧ IsSquarePrime (3930 - (2 * k + 1))) := by
  intro k hL hR ⟨h1, h2⟩
  have hk_max : 2 * k + 1 ≤ 3930 := by
    have h2_pos : 8 ≤ 3930 - (2 * k + 1) := h2.eight_le
    omega
  have hmem : k ∈ List.range' L len := List.mem_range'.mpr ⟨k - L, by omega, by omega⟩
  have hall := List.all_eq_true.mp hc k hmem
  have hb1 : isSPBelow4000 (2 * k + 1) = true :=
    isSPBelow4000_of_isSquarePrime (by omega) h1
  have hb2 : isSPBelow4000 (3930 - (2 * k + 1)) = true :=
    isSPBelow4000_of_isSquarePrime (by omega) h2
  rw [hb1, hb2] at hall
  exact Bool.noConfusion hall

private lemma glue_no3930_odd {A B C : ℕ}
    (h1 : ∀ k, A ≤ k → k < B →
      ¬ (IsSquarePrime (2 * k + 1) ∧ IsSquarePrime (3930 - (2 * k + 1))))
    (h2 : ∀ k, B ≤ k → k < C →
      ¬ (IsSquarePrime (2 * k + 1) ∧ IsSquarePrime (3930 - (2 * k + 1)))) :
    ∀ k, A ≤ k → k < C →
      ¬ (IsSquarePrime (2 * k + 1) ∧ IsSquarePrime (3930 - (2 * k + 1))) :=
  fun k hA hC ↦ if hB : k < B then h1 k hA hB else h2 k (by omega) hC

private lemma no3930_odd_chunk_1 : checkNo3930OddChunk 13 195 = true := by decide
private lemma no3930_odd_chunk_2 : checkNo3930OddChunk 208 195 = true := by decide
private lemma no3930_odd_chunk_3 : checkNo3930OddChunk 403 195 = true := by decide
private lemma no3930_odd_chunk_4 : checkNo3930OddChunk 598 195 = true := by decide
private lemma no3930_odd_chunk_5 : checkNo3930OddChunk 793 190 = true := by decide

private lemma no_3930_odd_decomp :
    ∀ k : ℕ, 13 ≤ k → k < 983 →
      ¬ (IsSquarePrime (2 * k + 1) ∧ IsSquarePrime (3930 - (2 * k + 1))) :=
  glue_no3930_odd (lift_no3930_odd_chunk no3930_odd_chunk_1) <|
  glue_no3930_odd (lift_no3930_odd_chunk no3930_odd_chunk_2) <|
  glue_no3930_odd (lift_no3930_odd_chunk no3930_odd_chunk_3) <|
  glue_no3930_odd (lift_no3930_odd_chunk no3930_odd_chunk_4)
    (lift_no3930_odd_chunk no3930_odd_chunk_5)

/-- Sharpness of the threshold `3931`: `3930` cannot be written as a sum of two square-prime
numbers. -/
theorem not_isSumOfTwoSP_3930 : ¬ IsSumOfTwoSP 3930 := by
  intro h
  obtain ⟨a, ha_mem, ha, hba⟩ := (isSumOfTwoSP_iff_exists_mem_Icc 3930).mp h
  obtain ⟨ha8, ha1965⟩ := Finset.mem_Icc.mp ha_mem
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · have hmod4 : (2 * k) % 4 = 2 ∨ (3930 - 2 * k) % 4 = 2 := by omega
    suffices h_even_contra : ∀ u v : ℕ, u + v = 3930 → IsSquarePrime u → IsSquarePrime v →
        u % 4 = 2 → False by
      rcases hmod4 with hm1 | hm2
      · exact h_even_contra (2 * k) (3930 - 2 * k) (by omega) ha hba hm1
      · exact h_even_contra (3930 - 2 * k) (2 * k) (by omega) hba ha hm2
    intro u v huv hu hv humod
    obtain ⟨j, hj1, rfl⟩ := eq_two_mul_odd_sq_of_mod_four_eq_two hu humod
    have hj21 : j ≤ 21 := by nlinarith
    have hv_eq : v = 3930 - 2 * (2 * j + 1) ^ 2 := by omega
    subst hv_eq
    have htrue : isSPBelow4000 (3930 - 2 * (2 * j + 1) ^ 2) = true :=
      isSPBelow4000_of_isSquarePrime (by omega) hv
    have hfalse := no_3930_even_decomp j (Finset.mem_Icc.mpr ⟨hj1, hj21⟩)
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · have ha27 : 27 ≤ 2 * k + 1 := by
      rcases (isSquarePrime_def (2 * k + 1)).mp ha with ⟨p, x, hp, hx2, heq⟩
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        rcases eq_or_lt_of_le hp2 with rfl | hgt
        · omega
        · omega
      have hx3 : 3 ≤ x := by
        rcases eq_or_lt_of_le hx2 with rfl | hgt
        · omega
        · omega
      nlinarith
    exact no_3930_odd_decomp k (by omega) (by omega) ⟨ha, hba⟩

/-! ### Square-prime numbers greater than `27` as sums of two square-prime numbers -/

/-- Conjecture that every square-prime number strictly greater than `27` can be written as a sum of
two square-prime numbers. -/
def SPSumOfTwoSPGt27 : Prop :=
  ∀ n : ℕ, IsSquarePrime n → 27 < n → IsSumOfTwoSP n

lemma spSumOfTwoSPGt27_def :
    SPSumOfTwoSPGt27 ↔ ∀ n : ℕ, IsSquarePrime n → 27 < n → IsSumOfTwoSP n :=
  Iff.rfl

/-- `153 = 17 * 3 ^ 2` is square-prime. -/
theorem isSquarePrime_153 : IsSquarePrime 153 := by
  rw [show (153 : ℕ) = 17 * 3 ^ 2 by norm_num]
  exact isSquarePrime_mul_sq (by norm_num) (by decide)

/-- `153 = 28 + 125 = 7 * 2 ^ 2 + 5 * 5 ^ 2` is a sum of two square-prime numbers. -/
theorem isSumOfTwoSP_153 : IsSumOfTwoSP 153 :=
  ⟨28, 5 * 5 ^ 2, isSquarePrime_28,
    isSquarePrime_mul_sq (by norm_num) (by decide), by norm_num⟩

/-- Sharpness of `27 < n` in `SPSumOfTwoSPGt27`: the square-prime number `27` is not a sum of two
square-prime numbers. -/
theorem not_isSumOfTwoSP_27 : ¬ IsSumOfTwoSP 27 := by
  decide

/-- Seventeen square-prime summands ordered by coverage frequency that decompose every square-prime
number in `[28, 3930]`. -/
private def smallSPWitnesses : List ℕ :=
  [288, 180, 72, 300, 32, 98, 48, 117, 28, 75, 245, 243, 18, 20, 333, 423, 275]

private lemma smallSPWitnesses_all_sp :
    smallSPWitnesses.all isSPBelow4000 = true := by
  decide

private def hasSmallSPDecomp (n : ℕ) : Bool :=
  smallSPWitnesses.any fun a ↦ (a < n) && isSPBelow4000 (n - a)

private lemma isSumOfTwoSP_of_hasSmallSPDecomp {n : ℕ} (h : hasSmallSPDecomp n = true) :
    IsSumOfTwoSP n := by
  obtain ⟨a, ha_mem, ha_ok⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, decide_eq_true_eq] at ha_ok
  have ha_sp : IsSquarePrime a :=
    isSquarePrime_of_isSPBelow4000 (List.all_eq_true.mp smallSPWitnesses_all_sp a ha_mem)
  have hna_sp : IsSquarePrime (n - a) := isSquarePrime_of_isSPBelow4000 ha_ok.2
  exact ⟨a, n - a, ha_sp, hna_sp, by omega⟩

private def checkSPDecompChunk (L len : ℕ) : Bool :=
  (List.range' L len).all fun n ↦ !isSPBelow4000 n || hasSmallSPDecomp n

private lemma lift_sp_decomp_chunk {L len : ℕ} (hc : checkSPDecompChunk L len = true)
    (hmax : L + len ≤ 4001) :
    ∀ n : ℕ, L ≤ n → n < L + len → IsSquarePrime n → IsSumOfTwoSP n := by
  intro n hL hR hsp
  have hmem : n ∈ List.range' L len := List.mem_range'.mpr ⟨n - L, by omega, by omega⟩
  have hall := List.all_eq_true.mp hc n hmem
  have htrue : isSPBelow4000 n = true := isSPBelow4000_of_isSquarePrime (by omega) hsp
  rw [htrue] at hall
  exact isSumOfTwoSP_of_hasSmallSPDecomp (by simpa using hall)

private lemma glue_sp_decomp {A B C : ℕ}
    (h1 : ∀ n, A ≤ n → n < B → IsSquarePrime n → IsSumOfTwoSP n)
    (h2 : ∀ n, B ≤ n → n < C → IsSquarePrime n → IsSumOfTwoSP n) :
    ∀ n, A ≤ n → n < C → IsSquarePrime n → IsSumOfTwoSP n :=
  fun n hA hC hsp ↦ if hB : n < B then h1 n hA hB hsp else h2 n (by omega) hC hsp

private lemma sp_decomp_chunk_01 : checkSPDecompChunk 28 196 = true := by decide
private lemma sp_decomp_chunk_02 : checkSPDecompChunk 224 196 = true := by decide
private lemma sp_decomp_chunk_03 : checkSPDecompChunk 420 196 = true := by decide
private lemma sp_decomp_chunk_04 : checkSPDecompChunk 616 196 = true := by decide
private lemma sp_decomp_chunk_05 : checkSPDecompChunk 812 196 = true := by decide
private lemma sp_decomp_chunk_06 : checkSPDecompChunk 1008 196 = true := by decide
private lemma sp_decomp_chunk_07 : checkSPDecompChunk 1204 196 = true := by decide
private lemma sp_decomp_chunk_08 : checkSPDecompChunk 1400 196 = true := by decide
private lemma sp_decomp_chunk_09 : checkSPDecompChunk 1596 196 = true := by decide
private lemma sp_decomp_chunk_10 : checkSPDecompChunk 1792 196 = true := by decide
private lemma sp_decomp_chunk_11 : checkSPDecompChunk 1988 196 = true := by decide
private lemma sp_decomp_chunk_12 : checkSPDecompChunk 2184 196 = true := by decide
private lemma sp_decomp_chunk_13a : checkSPDecompChunk 2380 98 = true := by decide
private lemma sp_decomp_chunk_13b : checkSPDecompChunk 2478 98 = true := by decide
private lemma sp_decomp_chunk_14 : checkSPDecompChunk 2576 196 = true := by decide
private lemma sp_decomp_chunk_15 : checkSPDecompChunk 2772 196 = true := by decide
private lemma sp_decomp_chunk_16 : checkSPDecompChunk 2968 196 = true := by decide
private lemma sp_decomp_chunk_17 : checkSPDecompChunk 3164 196 = true := by decide
private lemma sp_decomp_chunk_18 : checkSPDecompChunk 3360 196 = true := by decide
private lemma sp_decomp_chunk_19a : checkSPDecompChunk 3556 98 = true := by decide
private lemma sp_decomp_chunk_19b : checkSPDecompChunk 3654 98 = true := by decide
private lemma sp_decomp_chunk_20 : checkSPDecompChunk 3752 179 = true := by decide

private lemma isSumOfTwoSP_of_sp_Icc_28_3930 :
    ∀ n : ℕ, 28 ≤ n → n < 3931 → IsSquarePrime n → IsSumOfTwoSP n :=
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_01 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_02 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_03 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_04 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_05 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_06 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_07 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_08 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_09 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_10 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_11 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_12 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_13a (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_13b (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_14 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_15 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_16 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_17 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_18 (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_19a (by decide)) <|
  glue_sp_decomp (lift_sp_decomp_chunk sp_decomp_chunk_19b (by decide))
    (lift_sp_decomp_chunk sp_decomp_chunk_20 (by decide))

/-- Every square-prime number in `[28, 3930]` is unconditionally a sum of two square-prime numbers,
so `SumOfTwoSPFrom3931` implies `SPSumOfTwoSPGt27`. -/
theorem spSumOfTwoSPGt27_of_sumOfTwoSPFrom3931 (h : SumOfTwoSPFrom3931) : SPSumOfTwoSPGt27 := by
  intro n hsp hn27
  rcases lt_or_ge n 3931 with hlt | hge
  · exact isSumOfTwoSP_of_sp_Icc_28_3930 n (by omega) hlt hsp
  · exact h n hge

/-! ### Square-prime numbers between consecutive squares -/

/-- Conjecture that for every `k : ℕ` with `500 < k ^ 2`, there exists at least one square-prime
number strictly between `k ^ 2` and `(k + 1) ^ 2`. -/
def SPBetweenConsecutiveSquaresGt500 : Prop :=
  ∀ k : ℕ, 500 < k ^ 2 → ∃ m : ℕ, k ^ 2 < m ∧ m < (k + 1) ^ 2 ∧ IsSquarePrime m

lemma spBetweenConsecutiveSquaresGt500_def :
    SPBetweenConsecutiveSquaresGt500 ↔
      ∀ k : ℕ, 500 < k ^ 2 → ∃ m : ℕ, k ^ 2 < m ∧ m < (k + 1) ^ 2 ∧ IsSquarePrime m :=
  Iff.rfl

/-- `637 = 13 * 7 ^ 2` is square-prime. -/
theorem isSquarePrime_637 : IsSquarePrime 637 := by
  rw [show (637 : ℕ) = 13 * 7 ^ 2 by norm_num]
  exact isSquarePrime_mul_sq (by norm_num) (by decide)

/-- Between `25 ^ 2 = 625` and `26 ^ 2 = 676` lies the square-prime number `637 = 13 * 7 ^ 2`. -/
theorem exists_sp_between_625_676 :
    ∃ m : ℕ, 25 ^ 2 < m ∧ m < 26 ^ 2 ∧ IsSquarePrime m :=
  ⟨637, by norm_num, by norm_num, isSquarePrime_637⟩

/-- No square-prime number lies strictly between `1 ^ 2 = 1` and `2 ^ 2 = 4`, since every
square-prime number is at least `8`. -/
theorem not_exists_sp_between_one_four :
    ¬ ∃ m : ℕ, 1 ^ 2 < m ∧ m < 2 ^ 2 ∧ IsSquarePrime m := by
  rintro ⟨m, _, hm4, hsp⟩
  exact not_isSquarePrime_of_lt_eight (by omega) hsp

private def hasSPBetweenSq (k : ℕ) : Bool :=
  (List.range' (k * k + 1) (2 * k)).any isSPBelow4000

private lemma hasSPBetweenSq_2_22 :
    (List.range' 2 21).all hasSPBetweenSq = true := by
  decide

/-- Every integer `k` with `2 ≤ k ≤ 22` (`k ^ 2 ≤ 484 ≤ 500`) unconditionally admits a square-prime
number strictly between `k ^ 2` and `(k + 1) ^ 2`. -/
theorem exists_sp_between_squares_of_le_22 {k : ℕ} (hk2 : 2 ≤ k) (hk22 : k ≤ 22) :
    ∃ m : ℕ, k ^ 2 < m ∧ m < (k + 1) ^ 2 ∧ IsSquarePrime m := by
  have hk_mem : k ∈ List.range' 2 21 := List.mem_range'.mpr ⟨k - 2, by omega, by omega⟩
  have hok : hasSPBetweenSq k = true := List.all_eq_true.mp hasSPBetweenSq_2_22 k hk_mem
  obtain ⟨m, hm_mem, hm_sp⟩ := List.any_eq_true.mp hok
  have hm_bounds : k ^ 2 < m ∧ m < (k + 1) ^ 2 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hm_mem
    constructor <;> nlinarith
  exact ⟨m, hm_bounds.1, hm_bounds.2, isSquarePrime_of_isSPBelow4000 hm_sp⟩

/-- Because every `2 ≤ k ≤ 22` already admits a square-prime number in `(k ^ 2, (k + 1) ^ 2)`,
`SPBetweenConsecutiveSquaresGt500` is equivalent to the corresponding existence assertion for all
`k ≥ 2`. -/
theorem spBetweenConsecutiveSquaresGt500_iff_two_le :
    SPBetweenConsecutiveSquaresGt500 ↔
      ∀ k : ℕ, 2 ≤ k → ∃ m : ℕ, k ^ 2 < m ∧ m < (k + 1) ^ 2 ∧ IsSquarePrime m := by
  rw [spBetweenConsecutiveSquaresGt500_def]
  constructor
  · intro h k hk2
    rcases le_or_gt k 22 with hk22 | hk23
    · exact exists_sp_between_squares_of_le_22 hk2 hk22
    · exact h k (by nlinarith)
  · intro h k hk500
    exact h k (by nlinarith)

/-- Infinitely many `k : ℕ` with `500 < k ^ 2` admit a square-prime number strictly between `k ^ 2`
and `(k + 1) ^ 2`, witnessed unconditionally by `m = 2 * (b + 17) ^ 2` and `k = m.sqrt`. -/
theorem infinite_squares_with_sp_between :
    {k : ℕ | 500 < k ^ 2 ∧ ∃ m : ℕ, k ^ 2 < m ∧ m < (k + 1) ^ 2 ∧ IsSquarePrime m}.Infinite := by
  refine (Set.infinite_range_of_injective
    (f := fun b : ℕ ↦ (2 * (b + 17) ^ 2).sqrt) ?_).mono ?_
  · intro b₁ b₂ hsqrt
    dsimp only at hsqrt
    wlog hle : b₁ ≤ b₂ generalizing b₁ b₂
    · exact (this hsqrt.symm (by omega)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    exfalso
    set x₁ := b₁ + 17
    set x₂ := b₂ + 17
    set k := (2 * x₁ ^ 2).sqrt
    have hx1_pos : 1 ≤ x₁ := by omega
    have hx12 : x₁ + 1 ≤ x₂ := by omega
    have hk_le : k ^ 2 ≤ 2 * x₁ ^ 2 := by
      rw [sq]
      exact Nat.sqrt_le (2 * x₁ ^ 2)
    have hk_lt_2x : k < 2 * x₁ := by nlinarith
    have hx_step : 2 * (x₁ + 1) ^ 2 ≤ 2 * x₂ ^ 2 := by nlinarith
    have hx2_lt : 2 * x₂ ^ 2 < (k + 1) ^ 2 := by
      have hsucc := Nat.lt_succ_sqrt (2 * x₂ ^ 2)
      have hk_eq : (2 * x₂ ^ 2).sqrt = k := hsqrt.symm
      rw [hk_eq] at hsucc
      nlinarith
    nlinarith
  · rintro _ ⟨b, rfl⟩
    set m := 2 * (b + 17) ^ 2
    have hm_sp : IsSquarePrime m := isSquarePrime_mul_sq Nat.prime_two (by omega)
    have hb17 : 17 ≤ b + 17 := by omega
    have hm576 : 24 * 24 ≤ m := by
      change 24 * 24 ≤ 2 * (b + 17) ^ 2
      nlinarith
    have h24 : 24 ≤ m.sqrt := Nat.le_sqrt.mpr hm576
    have hle : m.sqrt ^ 2 ≤ m := by
      rw [sq]
      exact Nat.sqrt_le m
    have hne : m.sqrt ^ 2 ≠ m := fun heq ↦ hm_sp.not_isSquare ⟨m.sqrt, by rw [← sq]; exact heq.symm⟩
    have hlt_succ : m < (m.sqrt + 1) ^ 2 := by
      have hsucc := Nat.lt_succ_sqrt m
      nlinarith
    exact ⟨by nlinarith, m, lt_of_le_of_ne hle hne, hlt_succ, hm_sp⟩

end SquarePrime

end Papers.arxiv_2109_10238

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.SigmaReal

import Papers.arxiv_2110_00237.LargeExponentIE1
import Papers.arxiv_2110_00237.SmallExponent

/-!
# Concrete Comparison Examples and Numerical Witnesses

This module formalizes the concrete comparison examples for $30n + 1$ vs. $30n$, $2n + 5$ vs.
$6n + 17$, and $5n + 4$ vs. $6n + 7$ from Prapanpong Pongsriiam, *"Sums of divisors on arithmetic
progressions"*, `arXiv:2110.00237v1` (`main.tex`, 2021-10-01):
* Section 1 (line 91) and Example 2.7 (`main.tex` lines 223–233): elementary proofs via
  finite prime-support abundancy bounds that $\sigma_1(30n + 1) < \sigma_1(30n)$ and
  $\sigma_{-1}(30n + 1) < \sigma_{-1}(30n)$ for all $1 \le n \le 10^7$, infinitely many
  simultaneous sign reversals $\sigma_s(30m + 1) > \sigma_s(30m)$ for $s \in \{-1, 0, 1/2, 1\}$,
  the explicit reversal witness $m = 2338703$ at $s = 1/2$, and counterexamples at $s = 0$
  ($n = 829$, $n = 12379$) refuting the $n \le 10^6$ inequality claim at $s = 0$.
* Example 2.14 (`main.tex` lines 361–367): elementary proof via finite prime-support
  abundancy bounds that $\sigma_1(2n + 5) < \sigma_1(6n + 17)$ for all $1 \le n \le 10^6$,
  sign-switching witness at $n = 5$ for $\sigma_{1/2}(2n + 5)$ vs. $\sigma_{1/2}(6n + 17)$,
  infinitely many simultaneous same-sign witnesses for $s \in \{1/2, 1\}$, and uniform domination
  for all $s \ge 3$ and $n \ge 1$.

## Main declarations

* `Papers.arxiv_2110_00237.sigmaReal_neg_one_thirty_add_one_lt_thirty_le_1e7`,
  `Papers.arxiv_2110_00237.sigmaReal_one_thirty_add_one_lt_thirty_le_1e7`:
  $\sigma_{-1}(30n + 1) < \sigma_{-1}(30n)$ and $\sigma_1(30n + 1) < \sigma_1(30n)$ for all
  $1 \le n \le 10^7$.
* `Papers.arxiv_2110_00237.infinite_sigmaReal_thirty_add_one_gt_thirty`: infinitely many
  $m \ge 1$ with $\sigma_s(30m + 1) > \sigma_s(30m)$ for all $s \in \{-1, 0, 1/2, 1\}$.
* `Papers.arxiv_2110_00237.sigmaReal_half_thirty_mul_2338703_gt`:
  $\sigma_{1/2}(30 \cdot 2338703 + 1) > \sigma_{1/2}(30 \cdot 2338703)$.
* `Papers.arxiv_2110_00237.sigmaReal_zero_thirty_mul_829_eq`,
  `Papers.arxiv_2110_00237.sigmaReal_zero_thirty_mul_12379_gt`,
  `Papers.arxiv_2110_00237.not_forall_Icc_1e6_sigmaReal_thirty_add_one_lt`,
  `Papers.arxiv_2110_00237.not_forall_Icc_1e6_sigmaReal_thirty_add_one_le`:
  $s = 0$ counterexamples refuting the $n \le 10^6$ claim in Example 2.7.
* `Papers.arxiv_2110_00237.sigmaReal_one_two_add_five_lt_six_add_seventeen_le_1e6`,
  `Papers.arxiv_2110_00237.sigmaReal_half_two_add_five_switch`,
  `Papers.arxiv_2110_00237.infinite_sigmaReal_two_add_five_same_sign`,
  `Papers.arxiv_2110_00237.sigmaReal_ex39_ge_three`: formalization of Example 2.14.

## Source correspondence

`main.tex` (`arXiv:2110.00237v1`, 2021-10-01):
* Section 1 display (line 91) and Example 2.7 (lines 223–233):
  `Papers.arxiv_2110_00237.sigmaReal_neg_one_thirty_add_one_lt_thirty_le_1e7`,
  `Papers.arxiv_2110_00237.sigmaReal_one_thirty_add_one_lt_thirty_le_1e7`,
  `Papers.arxiv_2110_00237.infinite_sigmaReal_thirty_add_one_gt_thirty`,
  `Papers.arxiv_2110_00237.sigmaReal_half_thirty_mul_2338703_gt`,
  `Papers.arxiv_2110_00237.sigmaReal_zero_thirty_mul_829_eq`,
  `Papers.arxiv_2110_00237.sigmaReal_zero_thirty_mul_12379_gt`,
  `Papers.arxiv_2110_00237.not_forall_Icc_1e6_sigmaReal_thirty_add_one_lt`,
  `Papers.arxiv_2110_00237.not_forall_Icc_1e6_sigmaReal_thirty_add_one_le`.
* Example 2.14 (lines 361–367):
  `Papers.arxiv_2110_00237.sigmaReal_one_two_add_five_lt_six_add_seventeen_le_1e6`,
  `Papers.arxiv_2110_00237.sigmaReal_half_two_add_five_switch`,
  `Papers.arxiv_2110_00237.infinite_sigmaReal_two_add_five_same_sign`,
  `Papers.arxiv_2110_00237.sigmaReal_ex39_ge_three`.

## Formalization notes

In Example 2.7 (`main.tex`, line 226), the inequality
$\sigma_s(30n + 1) < \sigma_s(30n)$ for all $s \in \{-1, 0, 1/2, 1\}$ and $n \le 10^6$ fails at
$s = 0$: $\sigma_0(30 \cdot 829 + 1) = \sigma_0(24871) = 16 = \sigma_0(24870)$ and
$\sigma_0(30 \cdot 12379 + 1) = \sigma_0(371371) = 24 > 16 = \sigma_0(371370)$.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### Primality and Square-Root Helpers -/

section Helpers

private lemma prime_of_not_dvd_Icc {p M : ℕ} (hp2 : 2 ≤ p) (hM : p < (M + 1) ^ 2)
    (hdvd : ∀ d ∈ Finset.Icc 2 M, ¬ d ∣ p) : p.Prime := by
  by_contra hnp
  have hmin_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmin_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_le : p.minFac ≤ M := by
    have hsq : p.minFac ^ 2 ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    by_contra! hgt
    have hge_sq : (M + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left hgt 2
    omega
  exact hdvd p.minFac (Finset.mem_Icc.mpr ⟨hmin_ge, hmin_le⟩) hmin_dvd

private lemma not_dvd_Icc_of_two_chunks {n a b c : ℕ}
    (h1 : ∀ d ∈ Finset.Icc a b, ¬ d ∣ n)
    (h2 : ∀ d ∈ Finset.Icc (b + 1) c, ¬ d ∣ n) :
    ∀ d ∈ Finset.Icc a c, ¬ d ∣ n := by
  intro d hd
  rw [Finset.mem_Icc] at hd
  rcases le_or_gt d b with hdb | hdb
  · exact h1 d (Finset.mem_Icc.mpr ⟨hd.1, hdb⟩)
  · exact h2 d (Finset.mem_Icc.mpr ⟨hdb, hd.2⟩)

private lemma prime_2338703 : (2338703 : ℕ).Prime := by
  refine prime_of_not_dvd_Icc (M := 1529) (by decide) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 100) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 200) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 300) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 400) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 500) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 600) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 700) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 800) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 900) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 1000) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 1100) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 1200) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 1300) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 1400) (by decide) ?_
  refine not_dvd_Icc_of_two_chunks (b := 1500) (by decide) (by decide)

private lemma prime_829 : (829 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 28) (by decide) (by decide) (by decide)

private lemma prime_12379 : (12379 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 111) (by decide) (by decide) (by decide)

private lemma rpow_half_eq_sqrt (n : ℕ) : ((n : ℝ) ^ (1 / 2 : ℝ)) = √(n : ℝ) :=
  (Real.sqrt_eq_rpow (n : ℝ)).symm

private lemma sigmaReal_half_prime (p : ℕ) (hp : p.Prime) :
    sigmaReal (1 / 2) p = 1 + √(p : ℝ) := by
  rw [sigmaReal_prime (1 / 2) hp, rpow_half_eq_sqrt]

private lemma sigmaReal_half_prime_sq (p : ℕ) (hp : p.Prime) :
    sigmaReal (1 / 2) (p ^ 2) = 1 + √(p : ℝ) + (p : ℝ) := by
  rw [sigmaReal_prime_pow_eq_geom_sum (1 / 2) hp 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    rpow_half_eq_sqrt]
  rw [Real.sq_sqrt (Nat.cast_nonneg p), add_assoc]

private lemma lt_sqrt_of_sq_lt {q : ℚ} {n : ℕ} (h : q ^ 2 < n) :
    (q : ℝ) < √(n : ℝ) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  exact_mod_cast h

private lemma sqrt_lt_of_lt_sq {q : ℚ} (hq : 0 ≤ q) {n : ℕ} (h : (n : ℚ) < q ^ 2) :
    √(n : ℝ) < (q : ℝ) := by
  have hq_pos : 0 < q := by
    rcases eq_or_lt_of_le hq with rfl | hpos
    · exfalso
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      linarith
    · exact hpos
  refine (Real.sqrt_lt' (by exact_mod_cast hq_pos)).mpr ?_
  exact_mod_cast h

private lemma sigmaReal_neg_one_eq_sigma_one_div {m : ℕ} (hm : m ≠ 0) :
    sigmaReal (-1) m = (σ 1 m : ℝ) / (m : ℝ) := by
  rw [sigmaReal_neg 1 hm, Real.rpow_one, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    sigmaReal_natCast]

private lemma sigmaReal_neg_one_thirty_add_one_lt_two {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ 10000000) :
    sigmaReal (-1) (30 * n + 1) < 2 := by
  let T : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}
  have hT_spec : ∀ p ∈ T, p.Prime ∧ p < 31 := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide⟩
  have hsmall_class : ∀ p ∈ Finset.Icc 2 30,
      p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∈ T := by decide
  have hm_small : ∀ p ∈ (30 * n + 1).primeFactors, p < 31 → p ∈ T := by
    intro p hp hp_lt
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 30 * n + 1 := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have hp3 : p ≠ 3 := by
      rintro rfl
      omega
    have hp5 : p ≠ 5 := by
      rintro rfl
      omega
    exact hsmall_class p (Finset.mem_Icc.mpr ⟨hp_pr.two_le, by omega⟩) hp_pr hp2 hp3 hp5
  have hprod_eq : (∏ p ∈ T, p) * 31 = 6685349671 := by decide
  have hm_lt : 30 * n + 1 < (∏ p ∈ T, p) * 31 := by
    rw [hprod_eq]
    omega
  have hlt := sigma_one_div_lt_prod_of_small_primes (T := T) (P₀ := 31) (m := 30 * n + 1)
    (by decide) hT_spec (by omega) hm_small hm_lt
  have hprod_lt : ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) < 2 := by
    norm_num [T]
  rw [sigmaReal_neg_one_eq_sigma_one_div (by omega)]
  exact hlt.trans hprod_lt

private lemma twelve_div_five_le_sigmaReal_neg_one_thirty_mul {n : ℕ} (hn : 1 ≤ n) :
    (12 : ℝ) / 5 ≤ sigmaReal (-1) (30 * n) := by
  have h30 : sigmaReal (-1) 30 = 12 / 5 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by decide,
      sigmaReal_mul_of_coprime (-1) (by decide),
      sigmaReal_mul_of_coprime (-1) (by decide),
      sigmaReal_prime (-1) (by decide),
      sigmaReal_prime (-1) (by decide),
      sigmaReal_prime (-1) (by decide),
      Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  have hsub : (30 : ℕ).divisors ⊆ (30 * n).divisors :=
    Nat.divisors_subset_of_dvd (by omega) (dvd_mul_right 30 n)
  rw [← h30, sigmaReal_def, sigmaReal_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

end Helpers

/-! ### Example 2.7: 30m + 1 vs 30m -/

section Example37

/-- For every integer `1 ≤ n ≤ 10^7`, `sigmaReal (-1) (30 * n + 1) < sigmaReal (-1) (30 * n)`. -/
theorem sigmaReal_neg_one_thirty_add_one_lt_thirty_le_1e7 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 10000000 →
      sigmaReal (-1) (30 * n + 1) < sigmaReal (-1) (30 * n) := by
  intro n hn1 hn2
  have h1 := sigmaReal_neg_one_thirty_add_one_lt_two hn1 hn2
  have h2 := twelve_div_five_le_sigmaReal_neg_one_thirty_mul hn1
  linarith

/-- For every integer `1 ≤ n ≤ 10^7`, `sigmaReal 1 (30 * n + 1) < sigmaReal 1 (30 * n)`. -/
theorem sigmaReal_one_thirty_add_one_lt_thirty_le_1e7 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 10000000 →
      sigmaReal 1 (30 * n + 1) < sigmaReal 1 (30 * n) := by
  intro n hn1 hn2
  have h1 := sigmaReal_neg_one_thirty_add_one_lt_two hn1 hn2
  have h2 := twelve_div_five_le_sigmaReal_neg_one_thirty_mul hn1
  rw [sigmaReal_neg 1 (by omega), Real.rpow_one] at h1
  rw [sigmaReal_neg 1 (by omega), Real.rpow_one] at h2
  have hm_pos : (0 : ℝ) < ((30 * n + 1 : ℕ) : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < ((30 * n : ℕ) : ℝ) := by positivity
  have hsig1 : sigmaReal 1 (30 * n + 1) < 2 * ((30 * n + 1 : ℕ) : ℝ) :=
    (div_lt_iff₀ hm_pos).mp h1
  have hsig2 : (12 : ℝ) / 5 * ((30 * n : ℕ) : ℝ) ≤ sigmaReal 1 (30 * n) :=
    (le_div_iff₀ hk_pos).mp h2
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  push_cast at hsig1 hsig2
  linarith

/-- There are infinitely many positive integers `m ≥ 1` such that
`sigmaReal s (30 * m + 1) > sigmaReal s (30 * m)` simultaneously for all
`s ∈ {-1, 0, 1 / 2, 1}`. -/
theorem infinite_sigmaReal_thirty_add_one_gt_thirty :
    {m : ℕ | 1 ≤ m ∧ ∀ s ∈ ({-1, 0, 1 / 2, 1} : Finset ℝ),
      sigmaReal s (30 * m + 1) > sigmaReal s (30 * m)}.Infinite := by
  have hS : ∀ s ∈ ({-1, 0, 1 / 2, 1} : Finset ℝ), s ∈ Set.Icc (-1 : ℝ) 1 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  exact (infinite_simultaneous_sign_changes_Icc_neg_one_one
    30 1 30 0 (by decide) (by decide) (by decide) {-1, 0, 1 / 2, 1} hS).2

/-- At `s = 1 / 2` and `m = 2338703`, exact evaluations of
`sigmaReal (1 / 2) (30 * 2338703 + 1)` and `sigmaReal (1 / 2) (30 * 2338703)` together with the
strict reversal `sigmaReal (1 / 2) (30 * 2338703) < sigmaReal (1 / 2) (30 * 2338703 + 1)`. -/
theorem sigmaReal_half_thirty_mul_2338703_gt :
    sigmaReal (1 / 2) (30 * 2338703 + 1) =
        (1 + √7 + 7) * (1 + √11) * (1 + √13) * (1 + √17) * (1 + √19) * (1 + √31) ∧
      sigmaReal (1 / 2) (30 * 2338703) =
        (1 + √2) * (1 + √3) * (1 + √5) * (1 + √2338703) ∧
      sigmaReal (1 / 2) (30 * 2338703) < sigmaReal (1 / 2) (30 * 2338703 + 1) := by
  have hA_eq : 30 * 2338703 + 1 = 7 ^ 2 * 11 * 13 * 17 * 19 * 31 := by decide
  have hB_eq : 30 * 2338703 = 2 * 3 * 5 * 2338703 := by decide
  have hσA : sigmaReal (1 / 2) (30 * 2338703 + 1) =
      (1 + √7 + 7) * (1 + √11) * (1 + √13) * (1 + √17) * (1 + √19) * (1 + √31) := by
    rw [hA_eq,
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_half_prime_sq 7 (by decide),
      sigmaReal_half_prime 11 (by decide),
      sigmaReal_half_prime 13 (by decide),
      sigmaReal_half_prime 17 (by decide),
      sigmaReal_half_prime 19 (by decide),
      sigmaReal_half_prime 31 (by decide)]
    norm_num
  have hσB : sigmaReal (1 / 2) (30 * 2338703) =
      (1 + √2) * (1 + √3) * (1 + √5) * (1 + √2338703) := by
    rw [hB_eq,
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_half_prime 2 (by decide),
      sigmaReal_half_prime 3 (by decide),
      sigmaReal_half_prime 5 (by decide),
      sigmaReal_half_prime 2338703 prime_2338703]
    norm_num
  have h7 : (26 / 10 : ℝ) < √7 := by
    simpa using lt_sqrt_of_sq_lt (q := 26 / 10) (n := 7) (by norm_num)
  have h11 : (33 / 10 : ℝ) < √11 := by
    simpa using lt_sqrt_of_sq_lt (q := 33 / 10) (n := 11) (by norm_num)
  have h13 : (36 / 10 : ℝ) < √13 := by
    simpa using lt_sqrt_of_sq_lt (q := 36 / 10) (n := 13) (by norm_num)
  have h17 : (41 / 10 : ℝ) < √17 := by
    simpa using lt_sqrt_of_sq_lt (q := 41 / 10) (n := 17) (by norm_num)
  have h19 : (43 / 10 : ℝ) < √19 := by
    simpa using lt_sqrt_of_sq_lt (q := 43 / 10) (n := 19) (by norm_num)
  have h31 : (55 / 10 : ℝ) < √31 := by
    simpa using lt_sqrt_of_sq_lt (q := 55 / 10) (n := 31) (by norm_num)
  have h2 : √2 < (15 / 10 : ℝ) := by
    simpa using sqrt_lt_of_lt_sq (q := 15 / 10) (by norm_num) (n := 2) (by norm_num)
  have h3 : √3 < (18 / 10 : ℝ) := by
    simpa using sqrt_lt_of_lt_sq (q := 18 / 10) (by norm_num) (n := 3) (by norm_num)
  have h5 : √5 < (23 / 10 : ℝ) := by
    simpa using sqrt_lt_of_lt_sq (q := 23 / 10) (by norm_num) (n := 5) (by norm_num)
  have hP : √2338703 < (1530 : ℝ) := by
    simpa using sqrt_lt_of_lt_sq (q := 1530) (by norm_num) (n := 2338703) (by norm_num)
  have hA_low :
      ((1 + 26 / 10 + 7) * (1 + 33 / 10) * (1 + 36 / 10) * (1 + 41 / 10) *
        (1 + 43 / 10) * (1 + 55 / 10) : ℝ) < sigmaReal (1 / 2) (30 * 2338703 + 1) := by
    rw [hσA]
    gcongr
  have hB_high :
      sigmaReal (1 / 2) (30 * 2338703) <
        ((1 + 15 / 10) * (1 + 18 / 10) * (1 + 23 / 10) * (1 + 1530) : ℝ) := by
    rw [hσB]
    gcongr
  exact ⟨hσA, hσB, by linarith⟩

/-- Equality witness at `s = 0` and `n = 829`:
`sigmaReal 0 (30 * 829 + 1) = 16` and `sigmaReal 0 (30 * 829) = 16`. -/
theorem sigmaReal_zero_thirty_mul_829_eq :
    sigmaReal 0 (30 * 829 + 1) = 16 ∧ sigmaReal 0 (30 * 829) = 16 := by
  have hA_eq : 30 * 829 + 1 = 7 * 11 * 17 * 19 := by decide
  have hB_eq : 30 * 829 = 2 * 3 * 5 * 829 := by decide
  have hA : sigmaReal 0 (30 * 829 + 1) = 16 := by
    rw [hA_eq,
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide)]
    norm_num
  have hB : sigmaReal 0 (30 * 829) = 16 := by
    rw [hB_eq,
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 prime_829]
    norm_num
  exact ⟨hA, hB⟩

/-- Strict reversal witness at `s = 0` and `n = 12379`:
`sigmaReal 0 (30 * 12379 + 1) = 24`, `sigmaReal 0 (30 * 12379) = 16`, and
`sigmaReal 0 (30 * 12379) < sigmaReal 0 (30 * 12379 + 1)`. -/
theorem sigmaReal_zero_thirty_mul_12379_gt :
    sigmaReal 0 (30 * 12379 + 1) = 24 ∧ sigmaReal 0 (30 * 12379) = 16 ∧
      sigmaReal 0 (30 * 12379) < sigmaReal 0 (30 * 12379 + 1) := by
  have hA_eq : 30 * 12379 + 1 = 7 ^ 2 * 11 * 13 * 53 := by decide
  have hB_eq : 30 * 12379 = 2 * 3 * 5 * 12379 := by decide
  have hA : sigmaReal 0 (30 * 12379 + 1) = 24 := by
    rw [hA_eq,
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_prime_pow_eq_geom_sum 0 (by decide) 2,
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide)]
    norm_num [Finset.sum_range_succ]
  have hB : sigmaReal 0 (30 * 12379) = 16 := by
    rw [hB_eq,
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_mul_of_coprime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 (by decide),
      sigmaReal_prime 0 prime_12379]
    norm_num
  exact ⟨hA, hB, by linarith⟩

/-- Disproof of `∀ s ∈ {-1, 0, 1 / 2, 1}, ∀ n ∈ [1, 10^6], σ_s(30n + 1) < σ_s(30n)` via `s = 0`
and `n = 829`. -/
theorem not_forall_Icc_1e6_sigmaReal_thirty_add_one_lt :
    ¬ (∀ s ∈ ({-1, 0, 1 / 2, 1} : Finset ℝ), ∀ n ∈ Finset.Icc 1 1000000,
      sigmaReal s (30 * n + 1) < sigmaReal s (30 * n)) := by
  intro h
  have h0 := h 0 (by norm_num) 829 (Finset.mem_Icc.mpr (by omega))
  obtain ⟨hA, hB⟩ := sigmaReal_zero_thirty_mul_829_eq
  linarith

/-- Disproof of `∀ s ∈ {-1, 0, 1 / 2, 1}, ∀ n ∈ [1, 10^6], σ_s(30n + 1) ≤ σ_s(30n)` via `s = 0`
and `n = 12379`. -/
theorem not_forall_Icc_1e6_sigmaReal_thirty_add_one_le :
    ¬ (∀ s ∈ ({-1, 0, 1 / 2, 1} : Finset ℝ), ∀ n ∈ Finset.Icc 1 1000000,
      sigmaReal s (30 * n + 1) ≤ sigmaReal s (30 * n)) := by
  intro h
  have h0 := h 0 (by norm_num) 12379 (Finset.mem_Icc.mpr (by omega))
  obtain ⟨_, _, hgt⟩ := sigmaReal_zero_thirty_mul_12379_gt
  linarith

end Example37

/-! ### Example 2.14: 2n + 5 vs 6n + 17 and 5n + 4 vs 6n + 7 -/

section Example39

/-- For every integer `1 ≤ n ≤ 10^6`, `sigmaReal 1 (2 * n + 5) < sigmaReal 1 (6 * n + 17)`. -/
theorem sigmaReal_one_two_add_five_lt_six_add_seventeen_le_1e6 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 1000000 →
      sigmaReal 1 (2 * n + 5) < sigmaReal 1 (6 * n + 17) := by
  intro n hn1 hn2
  let T : Finset ℕ := {3, 5, 7, 11, 13, 17}
  have hT_spec : ∀ p ∈ T, p.Prime ∧ p < 19 := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide⟩
  have hsmall_class : ∀ p ∈ Finset.Icc 2 18, p.Prime → p ≠ 2 → p ∈ T := by decide
  have hm_small : ∀ p ∈ (2 * n + 5).primeFactors, p < 19 → p ∈ T := by
    intro p hp hp_lt
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 2 * n + 5 := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    exact hsmall_class p (Finset.mem_Icc.mpr ⟨hp_pr.two_le, by omega⟩) hp_pr hp2
  have hprod_eq : (∏ p ∈ T, p) * 19 = 4849845 := by decide
  have hm_lt : 2 * n + 5 < (∏ p ∈ T, p) * 19 := by
    rw [hprod_eq]
    omega
  have hlt := sigma_one_div_lt_prod_of_small_primes (T := T) (P₀ := 19) (m := 2 * n + 5)
    (by decide) hT_spec (by omega) hm_small hm_lt
  have hprod_lt : ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) < 3 := by
    norm_num [T]
  have hdiv_lt : sigmaReal 1 (2 * n + 5) / ((2 * n + 5 : ℕ) : ℝ) < 3 := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, sigmaReal_natCast]
    exact hlt.trans hprod_lt
  have hm_pos : (0 : ℝ) < ((2 * n + 5 : ℕ) : ℝ) := by positivity
  have hsig_lhs : sigmaReal 1 (2 * n + 5) < 3 * ((2 * n + 5 : ℕ) : ℝ) :=
    (div_lt_iff₀ hm_pos).mp hdiv_lt
  have hk_pos : (0 : ℝ) < ((6 * n + 17 : ℕ) : ℝ) := by positivity
  have hsig_rhs : ((6 * n + 17 : ℕ) : ℝ) < sigmaReal 1 (6 * n + 17) := by
    have h := one_lt_sigmaReal_div_rpow 1 (n := 6 * n + 17) (by omega)
    rw [Real.rpow_one] at h
    exact (one_lt_div hk_pos).mp h
  push_cast at hsig_lhs hsig_rhs
  linarith

/-- Sign switch at `s = 1 / 2` for `2 * n + 5` versus `6 * n + 17`:
`sigmaReal (1 / 2) (2 * n + 5) < sigmaReal (1 / 2) (6 * n + 17)` for `n ∈ {1, 2, 3, 4}` and
`sigmaReal (1 / 2) (2 * 5 + 5) > sigmaReal (1 / 2) (6 * 5 + 17)`. -/
theorem sigmaReal_half_two_add_five_switch :
    (∀ n ∈ ({1, 2, 3, 4} : Finset ℕ),
      sigmaReal (1 / 2) (2 * n + 5) < sigmaReal (1 / 2) (6 * n + 17)) ∧
      sigmaReal (1 / 2) (2 * 5 + 5) > sigmaReal (1 / 2) (6 * 5 + 17) := by
  have h1 : sigmaReal (1 / 2) (2 * 1 + 5) < sigmaReal (1 / 2) (6 * 1 + 17) := by
    rw [show 2 * 1 + 5 = 7 by decide, show 6 * 1 + 17 = 23 by decide,
      sigmaReal_half_prime 7 (by decide), sigmaReal_half_prime 23 (by decide)]
    norm_num
  have h2 : sigmaReal (1 / 2) (2 * 2 + 5) < sigmaReal (1 / 2) (6 * 2 + 17) := by
    rw [show 2 * 2 + 5 = 3 ^ 2 by decide, show 6 * 2 + 17 = 29 by decide,
      sigmaReal_half_prime_sq 3 (by decide), sigmaReal_half_prime 29 (by decide)]
    norm_num
    have h3 : √(3 : ℝ) < (18 / 10 : ℝ) := by
      simpa using sqrt_lt_of_lt_sq (q := 18 / 10) (by norm_num) (n := 3) (by norm_num)
    have h29 : (53 / 10 : ℝ) < √(29 : ℝ) := by
      simpa using lt_sqrt_of_sq_lt (q := 53 / 10) (n := 29) (by norm_num)
    linarith
  have h3 : sigmaReal (1 / 2) (2 * 3 + 5) < sigmaReal (1 / 2) (6 * 3 + 17) := by
    rw [show 2 * 3 + 5 = 11 by decide, show 6 * 3 + 17 = 5 * 7 by decide,
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_half_prime 11 (by decide), sigmaReal_half_prime 5 (by decide),
      sigmaReal_half_prime 7 (by decide)]
    norm_num
    have h11 : √(11 : ℝ) < (34 / 10 : ℝ) := by
      simpa using sqrt_lt_of_lt_sq (q := 34 / 10) (by norm_num) (n := 11) (by norm_num)
    have h5 : (22 / 10 : ℝ) < √(5 : ℝ) := by
      simpa using lt_sqrt_of_sq_lt (q := 22 / 10) (n := 5) (by norm_num)
    have h7 : (26 / 10 : ℝ) < √(7 : ℝ) := by
      simpa using lt_sqrt_of_sq_lt (q := 26 / 10) (n := 7) (by norm_num)
    nlinarith
  have h4 : sigmaReal (1 / 2) (2 * 4 + 5) < sigmaReal (1 / 2) (6 * 4 + 17) := by
    rw [show 2 * 4 + 5 = 13 by decide, show 6 * 4 + 17 = 41 by decide,
      sigmaReal_half_prime 13 (by decide), sigmaReal_half_prime 41 (by decide)]
    norm_num
  have h5 : sigmaReal (1 / 2) (2 * 5 + 5) > sigmaReal (1 / 2) (6 * 5 + 17) := by
    rw [show 2 * 5 + 5 = 3 * 5 by decide, show 6 * 5 + 17 = 47 by decide,
      sigmaReal_mul_of_coprime (1 / 2) (by decide),
      sigmaReal_half_prime 3 (by decide), sigmaReal_half_prime 5 (by decide),
      sigmaReal_half_prime 47 (by decide)]
    norm_num
    have h3 : (17 / 10 : ℝ) < √(3 : ℝ) := by
      simpa using lt_sqrt_of_sq_lt (q := 17 / 10) (n := 3) (by norm_num)
    have h5' : (22 / 10 : ℝ) < √(5 : ℝ) := by
      simpa using lt_sqrt_of_sq_lt (q := 22 / 10) (n := 5) (by norm_num)
    have h47 : √(47 : ℝ) < (69 / 10 : ℝ) := by
      simpa using sqrt_lt_of_lt_sq (q := 69 / 10) (by norm_num) (n := 47) (by norm_num)
    nlinarith
  refine ⟨fun n hn ↦ ?_, h5⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Infinitely many positive integers `n ≥ 1` where `sigmaReal s (2 * n + 5)` and
`sigmaReal s (6 * n + 17)` satisfy the same strict inequality (`<` or `>`) simultaneously for
`s ∈ {1 / 2, 1}`. -/
theorem infinite_sigmaReal_two_add_five_same_sign :
    {n : ℕ | 1 ≤ n ∧ ∀ s ∈ ({1 / 2, 1} : Finset ℝ),
      sigmaReal s (2 * n + 5) < sigmaReal s (6 * n + 17)}.Infinite ∧
    {n : ℕ | 1 ≤ n ∧ ∀ s ∈ ({1 / 2, 1} : Finset ℝ),
      sigmaReal s (2 * n + 5) > sigmaReal s (6 * n + 17)}.Infinite := by
  have hS : ∀ s ∈ ({1 / 2, 1} : Finset ℝ), s ∈ Set.Icc (-1 : ℝ) 1 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> constructor <;> norm_num
  exact infinite_simultaneous_sign_changes_Icc_neg_one_one
    2 5 6 17 (by decide) (by decide) (by decide) {1 / 2, 1} hS

/-- For every `s ≥ 3` and every `n ≥ 1`, both `sigmaReal s (2 * n + 5) < sigmaReal s (6 * n + 17)`
and `sigmaReal s (5 * n + 4) < sigmaReal s (6 * n + 7)` hold. -/
theorem sigmaReal_ex39_ge_three :
    ∀ s : ℝ, 3 ≤ s → ∀ n : ℕ, 1 ≤ n →
      sigmaReal s (2 * n + 5) < sigmaReal s (6 * n + 17) ∧
        sigmaReal s (5 * n + 4) < sigmaReal s (6 * n + 7) := by
  have hζ3_le : (riemannZeta ((3 : ℝ) : ℂ)).re ≤ 5 / 4 := by
    have h := Real.re_riemannZeta_le_one_add_two_rpow_add (s := 3) (by norm_num)
    have hval : (1 : ℝ) + (2 : ℝ) ^ (-(3 : ℝ)) + (2 : ℝ) ^ (1 - (3 : ℝ)) / (3 - 1) = 5 / 4 := by
      rw [show -(3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        show (1 - (3 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    linarith
  have hcrit₁ : (1 ≤ (2 : ℕ) ∧ ((2 : ℕ) : ℝ) < ((6 : ℕ) : ℝ) * (1 - 1 / (3 : ℝ))) := by
    norm_num
  have hcrit₂ :
      ((5 : ℕ) : ℝ) ^ (3 : ℝ) * (riemannZeta ((3 : ℝ) : ℂ)).re < ((6 : ℕ) : ℝ) ^ (3 : ℝ) := by
    have h5 : ((5 : ℕ) : ℝ) ^ (3 : ℝ) = 125 := by norm_num
    have h6 : ((6 : ℕ) : ℝ) ^ (3 : ℝ) = 216 := by norm_num
    rw [h5, h6]
    nlinarith
  intro s hs n hn
  refine ⟨forall_sigmaReal_lt_of_ad_gt_bc (s₀ := 3) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (Or.inr hcrit₁) n hn s hs,
    forall_sigmaReal_lt_of_ad_gt_bc (s₀ := 3) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (Or.inl hcrit₂) n hn s hs⟩

end Example39

end Papers.arxiv_2110_00237

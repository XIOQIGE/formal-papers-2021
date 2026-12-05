module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PeriodicSequenceComplexity
public import Papers.arxiv_2105_08003.Defs
public import Papers.arxiv_2105_08003.PatternLowerBound

public import Papers.arxiv_2105_08003.HeuristicTables

import Papers.arxiv_2105_08003.SignPatterns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Linear Complexity and $2$-Adic Complexity of Consecutive Primitive-Root Parity Sequences

This module formalizes Section 3 (`` and Section 3.2) of Winterhof and Xiao's
paper on the binary sequence `primRootDiffSeq p` derived from parities of differences of
consecutive primitive roots modulo `p`:

1. **Lemma 1 (``)**: Lower bounds `linearComplexity_ge_of_odd_periodic` and
   `linearComplexity_ge_of_prime_factorization` for any non-constant binary sequence of odd period
   `T ≥ 3`.
2. **Lemma 2 and Section 3.1 Remark**: Oddness and lower bound `T ≥ 3` for `p ≥ 11`
   (`odd_and_three_le_primRootPeriod_of_eleven_le`, `odd_of_mem_primeFactors_primRootPeriod`),
   the period-sum evaluation `S(1) = 1` for `p ≡ 1 (mod 4)`
   (`periodSum_primRootDiffSeq_eq_one_of_mod_four_eq_one`), and witnesses `p = 11`, `p = 19` for
   both `S(1) = 0` and `S(1) = 1` when `p ≡ 3 (mod 4)`
   (`exists_periodSum_zero_and_one_of_mod_four_eq_three`).
3. **Proposition 1 (``, ``)**: Unconditional asymptotic linear-complexity
   lower bounds for `primRootDiffSeq p` in prime-factor, explicit-factorization, and
   prime-period forms (`eventually_primRootDiffSeq_linearComplexity_ge`,
   `eventually_primRootDiffSeq_linearComplexity_of_prime_factorization`,
   `eventually_primRootDiffSeq_linearComplexity_of_prime_period`).
4. **Lemma 3**: General `2`-adic complexity lower bounds
   `twoAdicComplexity_ge_of_nonconstant_minFac`, `floor_logb_minFac_le_twoAdicComplexity`,
   `twoAdicComplexity_ge_of_isSmallestPrimeDivisor`, and
   `floor_logb_le_twoAdicComplexity_of_isSmallestPrimeDivisor` for any non-constant `T`-periodic
   binary sequence.
5. **Proposition 2**: Unconditional asymptotic `2`-adic complexity lower bounds and Mersenne-prime
   equality for `primRootDiffSeq p` (`eventually_primRootDiffSeq_twoAdicComplexity_ge` and
   `eventually_primRootDiffSeq_twoAdicComplexity_floor_logb_ge`).
6. **Non-vacuity checks**: Joint instantiations at `p = 13` (`T = 3`) and `p = 31` (`T = 7`)
   reusing `HeuristicTables`.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.linearComplexity_ge_of_odd_periodic`,
  `Papers.arxiv_2105_08003.linearComplexity_ge_of_prime_factorization`.
* `Papers.arxiv_2105_08003.odd_of_mem_primeFactors_primRootPeriod`,
  `Papers.arxiv_2105_08003.odd_and_three_le_primRootPeriod_of_eleven_le`,
  `Papers.arxiv_2105_08003.periodSum_primRootDiffSeq_eq_one_of_mod_four_eq_one`,
  `Papers.arxiv_2105_08003.exists_periodSum_zero_and_one_of_mod_four_eq_three`.
* `Papers.arxiv_2105_08003.eventually_primRootDiffSeq_linearComplexity_ge`,
  `Papers.arxiv_2105_08003.eventually_primRootDiffSeq_linearComplexity_of_prime_factorization`,
  `Papers.arxiv_2105_08003.eventually_primRootDiffSeq_linearComplexity_of_prime_period`.
* `Papers.arxiv_2105_08003.twoAdicComplexity_ge_of_nonconstant_minFac`,
  `Papers.arxiv_2105_08003.floor_logb_minFac_le_twoAdicComplexity`,
  `Papers.arxiv_2105_08003.twoAdicComplexity_ge_of_isSmallestPrimeDivisor`,
  `Papers.arxiv_2105_08003.floor_logb_le_twoAdicComplexity_of_isSmallestPrimeDivisor`.
* `Papers.arxiv_2105_08003.eventually_primRootDiffSeq_twoAdicComplexity_ge`,
  `Papers.arxiv_2105_08003.eventually_primRootDiffSeq_twoAdicComplexity_floor_logb_ge`.
* `Papers.arxiv_2105_08003.nonVacuity_complexities_thirteen`,
  `Papers.arxiv_2105_08003.nonVacuity_complexities_thirtyOne`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §3.1 (``,
  lines 255–316) and §3.2 (lines 318–346).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

open scoped Papers.arxiv_2105_08003

/-! ### 1. Lemma 1: Odd-period linear complexity lower bound -/

/-- Lemma 1 (`main.tex:277-283`, ``), prime-factor form: for any non-constant
binary sequence `s` of odd period `T ≥ 3`,
`min_{q ∣ T, q prime} ord_q(2) + val(∑_{n < T} s_n) ≤ L(s)`. -/
theorem linearComplexity_ge_of_odd_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 3 ≤ T) (hOdd : Odd T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    T.primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by omega))
        (fun q ↦ orderOf (2 : ZMod q)) + (∑ n ∈ Finset.range T, s n).val ≤
      Coding.linearComplexity s :=
  Coding.le_linearComplexity_of_odd_periodic hT hOdd hs hnc

/-- Lemma 1 (`main.tex:277-283`, ``), explicit prime-factorization form:
if `T = ∏ i ∈ I, q i ^ e i` with `I.Nonempty`, `(q i).Prime`, `1 ≤ e i`, `Odd T`, and `3 ≤ T`,
then `min_{i ∈ I} ord_{q i}(2) + val(∑_{n < T} s_n) ≤ L(s)` for any non-constant `T`-periodic
binary sequence `s`. -/
theorem linearComplexity_ge_of_prime_factorization {ι : Type*} {s : ℕ → ZMod 2} {T : ℕ}
    (I : Finset ι) (hI : I.Nonempty) (q e : ι → ℕ)
    (hfac : T = ∏ i ∈ I, q i ^ e i) (hq : ∀ i ∈ I, (q i).Prime ∧ 1 ≤ e i)
    (hT : 3 ≤ T) (hOdd : Odd T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    I.inf' hI (fun i ↦ orderOf (2 : ZMod (q i))) + (∑ n ∈ Finset.range T, s n).val ≤
      Coding.linearComplexity s := by
  have hge := Coding.le_linearComplexity_of_odd_periodic hT hOdd hs hnc
  have hinf : I.inf' hI (fun i ↦ orderOf (2 : ZMod (q i))) ≤
      T.primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by omega))
        (fun r ↦ orderOf (2 : ZMod r)) := by
    refine Finset.le_inf' _ _ fun r hr ↦ ?_
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ∏ i ∈ I, q i ^ e i := hfac ▸ Nat.dvd_of_mem_primeFactors hr
    obtain ⟨i, hi, hri⟩ := hr_prime.prime.exists_mem_finset_dvd hr_dvd
    have hr_dvd_qi : r ∣ q i := hr_prime.dvd_of_dvd_pow hri
    have hr_eq : r = q i := (Nat.prime_dvd_prime_iff_eq hr_prime (hq i hi).1).mp hr_dvd_qi
    rw [hr_eq]
    exact Finset.inf'_le (fun j ↦ orderOf (2 : ZMod (q j))) hi
  exact (Nat.add_le_add_right hinf _).trans hge

/-! ### 2. Lemma 2 and Section 3.1 Remark -/

/-- Every prime factor of `primRootPeriod p` for `p ≥ 5` is odd. -/
theorem odd_of_mem_primeFactors_primRootPeriod {p q : ℕ} (hp5 : 5 ≤ p)
    (hq : q ∈ (primRootPeriod p).primeFactors) : Odd q :=
  (odd_primRootPeriod_of_five_le hp5).of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)

/-- For any prime `p ≥ 11`, `primRootPeriod p` is odd and at least `3`. -/
theorem odd_and_three_le_primRootPeriod_of_eleven_le {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    Odd (primRootPeriod p) ∧ 3 ≤ primRootPeriod p :=
  ⟨odd_primRootPeriod_of_five_le (by omega), three_le_primRootPeriod_of_eleven_le hp11⟩

/-- Lemma 2 (`main.tex:294-297`): for any prime `p ≡ 1 (mod 4)`, the period sum
`S(1) = ∑_{n=0}^{T-1} s_n` in `ZMod 2` equals `1`. -/
theorem periodSum_primRootDiffSeq_eq_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    ∑ n ∈ Finset.range (primRootPeriod p), primRootDiffSeq p n = 1 :=
  sum_primRootDiffSeq_eq_one_of_mod_four_eq_one hp4

/-- Section 3.1 Remark (`main.tex:308-310`): for primes `p ≡ 3 (mod 4)`, both `S(1) = 0`
(attained at `p = 11`) and `S(1) = 1` (attained at `p = 19`) occur. -/
theorem exists_periodSum_zero_and_one_of_mod_four_eq_three :
    (∃ p : Nat.Primes, (p : ℕ) % 4 = 3 ∧
      ∑ n ∈ Finset.range (primRootPeriod (p : ℕ)), primRootDiffSeq (p : ℕ) n = 0) ∧
    (∃ p : Nat.Primes, (p : ℕ) % 4 = 3 ∧
      ∑ n ∈ Finset.range (primRootPeriod (p : ℕ)), primRootDiffSeq (p : ℕ) n = 1) := by
  refine ⟨⟨⟨11, by norm_num⟩, by norm_num, ?_⟩, ⟨⟨19, by norm_num⟩, by norm_num, ?_⟩⟩
  · exact sum_primRootDiffSeq_eleven
  · exact sum_primRootDiffSeq_nineteen

/-! ### 3. Proposition 1: Linear complexity lower bounds for `primRootDiffSeq p` -/

private lemma eventually_primes_ge (N : ℕ) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, N ≤ (p : ℕ) := by
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes N
  exact Filter.eventually_atTop.mpr
    ⟨⟨p₀, hp₀_prime⟩, fun p hp ↦ hp₀_ge.trans (show p₀ ≤ (p : ℕ) from hp)⟩

private lemma val_sum_primRootDiffSeq_eq_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    (∑ n ∈ Finset.range (primRootPeriod p), primRootDiffSeq p n).val = 1 := by
  rw [sum_primRootDiffSeq_eq_one_of_mod_four_eq_one hp4]
  decide

/-- Proposition 1 (`main.tex:263-273`, ``, ``), prime-factor form:
for every sufficiently large prime `p`,
`min_{q ∣ T, q prime} ord_q(2) + ε ≤ L(primRootDiffSeq p)`, where `ε = 1` if `p ≡ 1 (mod 4)`
and `ε = 0` otherwise. -/
theorem eventually_primRootDiffSeq_linearComplexity_ge :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      ∃ hT : (primRootPeriod (p : ℕ)).primeFactors.Nonempty,
        (primRootPeriod (p : ℕ)).primeFactors.inf' hT (fun q ↦ orderOf (2 : ZMod q)) +
            (if (p : ℕ) % 4 = 1 then 1 else 0) ≤
          Coding.linearComplexity (primRootDiffSeq (p : ℕ)) := by
  filter_upwards [eventually_primRootDiffSeq_nonconstant_of_lower, eventually_primes_ge 11] with
    p hnc hp11
  obtain ⟨hOdd, hT3⟩ := odd_and_three_le_primRootPeriod_of_eleven_le hp11
  have hT_ne : (primRootPeriod (p : ℕ)).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  have hge := linearComplexity_ge_of_odd_periodic hT3 hOdd (primRootDiffSeq_periodic (p : ℕ)) hnc
  refine ⟨hT_ne, ?_⟩
  by_cases hp4 : (p : ℕ) % 4 = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp4 h]
    rwa [val_sum_primRootDiffSeq_eq_one_of_mod_four_eq_one hp4] at hge
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp4, add_zero]
    exact (Nat.le_add_right _ _).trans hge

/-- Proposition 1 (`main.tex:263-273`, ``, ``), explicit
prime-factorization form: for every sufficiently large prime `p` and any factorization
`primRootPeriod p = ∏ i ∈ I, q i ^ e i` (`I.Nonempty`, `(q i).Prime`, `1 ≤ e i`),
`min_{i ∈ I} ord_{q i}(2) + ε ≤ L(primRootDiffSeq p)`. -/
theorem eventually_primRootDiffSeq_linearComplexity_of_prime_factorization {ι : Type*} :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      ∀ (I : Finset ι) (hI : I.Nonempty) (q e : ι → ℕ),
        primRootPeriod (p : ℕ) = ∏ i ∈ I, q i ^ e i →
        (∀ i ∈ I, (q i).Prime ∧ 1 ≤ e i) →
        I.inf' hI (fun i ↦ orderOf (2 : ZMod (q i))) +
            (if (p : ℕ) % 4 = 1 then 1 else 0) ≤
          Coding.linearComplexity (primRootDiffSeq (p : ℕ)) := by
  filter_upwards [eventually_primRootDiffSeq_nonconstant_of_lower, eventually_primes_ge 11] with
    p hnc hp11 I hI q e hfac hq
  obtain ⟨hOdd, hT3⟩ := odd_and_three_le_primRootPeriod_of_eleven_le hp11
  have hge := linearComplexity_ge_of_prime_factorization I hI q e hfac hq hT3 hOdd
    (primRootDiffSeq_periodic (p : ℕ)) hnc
  by_cases hp4 : (p : ℕ) % 4 = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp4 h]
    rwa [val_sum_primRootDiffSeq_eq_one_of_mod_four_eq_one hp4] at hge
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp4, add_zero]
    exact (Nat.le_add_right _ _).trans hge

/-- Proposition 1 (`main.tex:270-272`), prime-period specialization: for sufficiently large
primes `p`, if `T = primRootPeriod p` is prime and `2` is a primitive root modulo `T`, then
`L(primRootDiffSeq p) = T` when `p ≡ 1 (mod 4)` and `L(primRootDiffSeq p) ≥ T - 1` when
`p ≡ 3 (mod 4)`. -/
theorem eventually_primRootDiffSeq_linearComplexity_of_prime_period :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      (primRootPeriod (p : ℕ)).Prime →
      IsPrimitiveRoot (2 : ZMod (primRootPeriod (p : ℕ))) (primRootPeriod (p : ℕ) - 1) →
      ((p : ℕ) % 4 = 1 →
        Coding.linearComplexity (primRootDiffSeq (p : ℕ)) = primRootPeriod (p : ℕ)) ∧
      ((p : ℕ) % 4 = 3 →
        primRootPeriod (p : ℕ) - 1 ≤ Coding.linearComplexity (primRootDiffSeq (p : ℕ))) := by
  filter_upwards [eventually_primRootDiffSeq_nonconstant_of_lower, eventually_primes_ge 11] with
    p hnc hp11 hT_prime hprim
  have hOdd : Odd (primRootPeriod (p : ℕ)) := odd_primRootPeriod_of_five_le (by omega)
  have hper := primRootDiffSeq_periodic (p : ℕ)
  refine ⟨fun hp4 ↦ ?_, fun _ ↦ ?_⟩
  · exact Coding.linearComplexity_eq_of_prime_periodic_sum_eq_one hT_prime hOdd hprim hper hnc
      (sum_primRootDiffSeq_eq_one_of_mod_four_eq_one hp4)
  · exact Coding.sub_one_le_linearComplexity_of_prime_periodic hT_prime hOdd hprim hper hnc

/-! ### 4. Lemma 3: General `2`-adic complexity lower bound -/

private lemma eq_minFac_of_isSmallestPrimeDivisor {n q : ℕ} (hq_prime : q.Prime) (hq_dvd : q ∣ n)
    (hq_min : ∀ r : ℕ, r.Prime → r ∣ n → q ≤ r) :
    q = n.minFac := by
  have hn_ne1 : n ≠ 1 := by
    intro h1
    rw [h1, Nat.dvd_one] at hq_dvd
    have := hq_prime.two_le
    omega
  exact le_antisymm (hq_min _ (Nat.minFac_prime hn_ne1) (Nat.minFac_dvd n))
    (Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd)

/-- Lemma 3 (`main.tex:331-335`), `Nat.log 2` minFac form: for any non-constant `T`-periodic
binary sequence `s` (`0 < T`), `⌊log₂(minFac(2^T - 1))⌋ ≤ C(s)`. -/
theorem twoAdicComplexity_ge_of_nonconstant_minFac {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    Nat.log 2 (2 ^ T - 1).minFac ≤ Coding.twoAdicComplexity s :=
  Coding.le_twoAdicComplexity_of_periodic hT hs hnc

/-- Lemma 3 (`main.tex:331-335`), `Int.floor (Real.logb 2 _)` minFac form: for any non-constant
`T`-periodic binary sequence `s` (`0 < T`), `⌊log₂(minFac(2^T - 1))⌋ ≤ C(s)`. -/
theorem floor_logb_minFac_le_twoAdicComplexity {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n) :
    ⌊Real.logb 2 ((2 ^ T - 1).minFac : ℝ)⌋ ≤ (Coding.twoAdicComplexity s : ℤ) :=
  Coding.floor_logb_minFac_le_twoAdicComplexity_of_periodic hT hs hnc

/-- Lemma 3 (`main.tex:331-335`), explicit smallest prime divisor form: if `q` is the smallest
prime divisor of `2^T - 1`, then `⌊log₂(q)⌋ ≤ C(s)` for any non-constant `T`-periodic binary
sequence `s` (`0 < T`). -/
theorem twoAdicComplexity_ge_of_isSmallestPrimeDivisor {s : ℕ → ZMod 2} {T q : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n)
    (hq_prime : q.Prime) (hq_dvd : q ∣ 2 ^ T - 1)
    (hq_min : ∀ r : ℕ, r.Prime → r ∣ 2 ^ T - 1 → q ≤ r) :
    Nat.log 2 q ≤ Coding.twoAdicComplexity s := by
  rw [eq_minFac_of_isSmallestPrimeDivisor hq_prime hq_dvd hq_min]
  exact twoAdicComplexity_ge_of_nonconstant_minFac hT hs hnc

/-- Lemma 3 (`main.tex:331-335`), real `Int.floor (Real.logb 2 _)` explicit smallest prime
divisor form. -/
theorem floor_logb_le_twoAdicComplexity_of_isSmallestPrimeDivisor {s : ℕ → ZMod 2} {T q : ℕ}
    (hT : 0 < T) (hs : Function.Periodic s T) (hnc : ∃ m n, s m ≠ s n)
    (hq_prime : q.Prime) (hq_dvd : q ∣ 2 ^ T - 1)
    (hq_min : ∀ r : ℕ, r.Prime → r ∣ 2 ^ T - 1 → q ≤ r) :
    ⌊Real.logb 2 (q : ℝ)⌋ ≤ (Coding.twoAdicComplexity s : ℤ) := by
  rw [eq_minFac_of_isSmallestPrimeDivisor hq_prime hq_dvd hq_min]
  exact floor_logb_minFac_le_twoAdicComplexity hT hs hnc

/-! ### 5. Proposition 2: `2`-adic complexity lower bound for `primRootDiffSeq p` -/

private lemma natLog_two_eq_floor_logb_two_pow_sub_one {T : ℕ} (hT : 0 < T) :
    (Nat.log 2 (2 ^ T - 1) : ℤ) = ⌊Real.logb 2 ((2 : ℝ) ^ T - 1)⌋ := by
  have h1 : 1 ≤ 2 ^ T - 1 := Nat.le_sub_one_of_lt (Nat.one_lt_two_pow hT.ne')
  have hlog_nonneg : 0 ≤ Real.logb 2 ((2 ^ T - 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast h1)
  have hnat : Nat.log 2 (2 ^ T - 1) = ⌊Real.logb 2 ((2 ^ T - 1 : ℕ) : ℝ)⌋₊ := by
    simpa using (Real.natFloor_logb_natCast 2 (2 ^ T - 1)).symm
  rw [hnat, Int.natCast_floor_eq_floor hlog_nonneg,
    Nat.cast_sub (Nat.one_le_two_pow (n := T)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Proposition 2 (`main.tex:321-326`), `Nat.log 2` form: for every sufficiently large prime `p`,
the `2`-adic complexity of `primRootDiffSeq p` is bounded below by `⌊log₂(q)⌋` for the smallest
prime divisor `q` of `2^T - 1`, and equals `⌊log₂(2^T - 1)⌋` when `2^T - 1` is a Mersenne prime.
-/
theorem eventually_primRootDiffSeq_twoAdicComplexity_ge :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      Nat.log 2 (2 ^ primRootPeriod (p : ℕ) - 1).minFac ≤
        Coding.twoAdicComplexity (primRootDiffSeq (p : ℕ)) ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 ^ primRootPeriod (p : ℕ) - 1 →
        (∀ r : ℕ, r.Prime → r ∣ 2 ^ primRootPeriod (p : ℕ) - 1 → q ≤ r) →
        Nat.log 2 q ≤ Coding.twoAdicComplexity (primRootDiffSeq (p : ℕ))) ∧
      ((2 ^ primRootPeriod (p : ℕ) - 1).Prime →
        Coding.twoAdicComplexity (primRootDiffSeq (p : ℕ)) =
          Nat.log 2 (2 ^ primRootPeriod (p : ℕ) - 1)) := by
  filter_upwards [eventually_primRootDiffSeq_nonconstant_of_lower, eventually_primes_ge 5] with
    p hnc hp5
  have hT_pos : 0 < primRootPeriod (p : ℕ) := primRootPeriod_pos_of_five_le hp5
  have hper := primRootDiffSeq_periodic (p : ℕ)
  refine ⟨twoAdicComplexity_ge_of_nonconstant_minFac hT_pos hper hnc,
    fun q hqp hqdvd hqmin ↦ twoAdicComplexity_ge_of_isSmallestPrimeDivisor hT_pos hper hnc
      hqp hqdvd hqmin,
    fun hM ↦ Coding.twoAdicComplexity_eq_of_mersennePrime hT_pos hper hnc hM⟩

/-- Proposition 2 (`main.tex:321-326`), real `Int.floor (Real.logb 2 _)` form. -/
theorem eventually_primRootDiffSeq_twoAdicComplexity_floor_logb_ge :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      ⌊Real.logb 2 ((2 ^ primRootPeriod (p : ℕ) - 1).minFac : ℝ)⌋ ≤
        (Coding.twoAdicComplexity (primRootDiffSeq (p : ℕ)) : ℤ) ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 ^ primRootPeriod (p : ℕ) - 1 →
        (∀ r : ℕ, r.Prime → r ∣ 2 ^ primRootPeriod (p : ℕ) - 1 → q ≤ r) →
        ⌊Real.logb 2 (q : ℝ)⌋ ≤ (Coding.twoAdicComplexity (primRootDiffSeq (p : ℕ)) : ℤ)) ∧
      ((2 ^ primRootPeriod (p : ℕ) - 1).Prime →
        (Coding.twoAdicComplexity (primRootDiffSeq (p : ℕ)) : ℤ) =
          ⌊Real.logb 2 ((2 : ℝ) ^ primRootPeriod (p : ℕ) - 1)⌋) := by
  filter_upwards [eventually_primRootDiffSeq_nonconstant_of_lower, eventually_primes_ge 5] with
    p hnc hp5
  have hT_pos : 0 < primRootPeriod (p : ℕ) := primRootPeriod_pos_of_five_le hp5
  have hper := primRootDiffSeq_periodic (p : ℕ)
  refine ⟨floor_logb_minFac_le_twoAdicComplexity hT_pos hper hnc,
    fun q hqp hqdvd hqmin ↦ floor_logb_le_twoAdicComplexity_of_isSmallestPrimeDivisor
      hT_pos hper hnc hqp hqdvd hqmin,
    fun hM ↦ ?_⟩
  rw [Coding.twoAdicComplexity_eq_of_mersennePrime hT_pos hper hnc hM]
  exact natLog_two_eq_floor_logb_two_pow_sub_one hT_pos

/-! ### 6. Concrete non-vacuity instantiations at `p = 13` and `p = 31` -/

/-- Joint non-vacuity check at `p = 13`: `T = primRootPeriod 13 = 3` is prime, `2` is a primitive
root modulo `3`, `13 ≡ 1 (mod 4)`, `2^3 - 1 = 7` is a Mersenne prime, `primRootDiffSeq 13` is
non-constant, `L(s) = 3 = T`, and `C(s) = 2 = ⌊log₂ 7⌋`. -/
theorem nonVacuity_complexities_thirteen :
    Nat.Prime 13 ∧
    primRootPeriod 13 = 3 ∧
    (primRootPeriod 13).Prime ∧
    IsPrimitiveRoot (2 : ZMod (primRootPeriod 13)) (primRootPeriod 13 - 1) ∧
    13 % 4 = 1 ∧
    (2 ^ primRootPeriod 13 - 1).Prime ∧
    (∃ m n, primRootDiffSeq 13 m ≠ primRootDiffSeq 13 n) ∧
    Coding.linearComplexity (primRootDiffSeq 13) = primRootPeriod 13 ∧
    Coding.twoAdicComplexity (primRootDiffSeq 13) = Nat.log 2 (2 ^ primRootPeriod 13 - 1) ∧
    (Coding.twoAdicComplexity (primRootDiffSeq 13) : ℤ) =
      ⌊Real.logb 2 ((2 : ℝ) ^ primRootPeriod 13 - 1)⌋ := by
  have hT : primRootPeriod 13 = 3 := by
    rw [primRootPeriod_def]
    decide
  have hprim : IsPrimitiveRoot (2 : ZMod 3) 2 := by
    refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 3) (by decide) (by decide) fun l hl0 hl2 ↦ ?_
    have hl1 : l = 1 := by omega
    subst hl1
    decide
  obtain ⟨hL, hC⟩ := complexities_primRootDiffSeq_thirteen
  have hlog : Nat.log 2 (2 ^ 3 - 1) = 2 := by
    rw [show 2 ^ 3 - 1 = 7 by norm_num]
    have h1 : 2 ≤ Nat.log 2 7 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have h2 : Nat.log 2 7 < 3 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
    omega
  refine ⟨by norm_num, hT, by rw [hT]; norm_num, ?_, by norm_num,
    by rw [hT]; norm_num, exists_primRootDiffSeq_ne_thirteen, by rw [hL, hT], ?_, ?_⟩
  · rw [hT]
    exact hprim
  · rw [hC, hT, hlog]
  · rw [hC, hT, ← natLog_two_eq_floor_logb_two_pow_sub_one (T := 3) (by omega), hlog]

/-- Joint non-vacuity check at `p = 31`: `T = primRootPeriod 31 = 7` is prime, `31 ≡ 3 (mod 4)`,
`ord_7(2) = 3`, `2^7 - 1 = 127` is a Mersenne prime, `primRootDiffSeq 31` is non-constant,
`3 ≤ L(s)`, and `C(s) = 6 = ⌊log₂ 127⌋`. -/
theorem nonVacuity_complexities_thirtyOne :
    Nat.Prime 31 ∧
    primRootPeriod 31 = 7 ∧
    (primRootPeriod 31).Prime ∧
    31 % 4 = 3 ∧
    orderOf (2 : ZMod (primRootPeriod 31)) = 3 ∧
    (2 ^ primRootPeriod 31 - 1).Prime ∧
    (∃ m n, primRootDiffSeq 31 m ≠ primRootDiffSeq 31 n) ∧
    orderOf (2 : ZMod (primRootPeriod 31)) + (if 31 % 4 = 1 then 1 else 0) ≤
      Coding.linearComplexity (primRootDiffSeq 31) ∧
    Coding.twoAdicComplexity (primRootDiffSeq 31) = Nat.log 2 (2 ^ primRootPeriod 31 - 1) ∧
    (Coding.twoAdicComplexity (primRootDiffSeq 31) : ℤ) =
      ⌊Real.logb 2 ((2 : ℝ) ^ primRootPeriod 31 - 1)⌋ := by
  have hT : primRootPeriod 31 = 7 := by
    rw [primRootPeriod_def]
    decide
  have hord : orderOf (2 : ZMod 7) = 3 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hqdvd ↦ ?_
    have hq3 : q = 3 := by
      have hle := Nat.le_of_dvd (by omega) hqdvd
      have := hq.two_le
      rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl
      · omega
      · rfl
    subst hq3
    decide
  obtain ⟨hL, hC⟩ := complexities_primRootDiffSeq_thirtyOne
  have hlog : Nat.log 2 (2 ^ 7 - 1) = 6 := by
    rw [show 2 ^ 7 - 1 = 127 by norm_num]
    have h1 : 6 ≤ Nat.log 2 127 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have h2 : Nat.log 2 127 < 7 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
    omega
  refine ⟨by norm_num, hT, by rw [hT]; norm_num, by norm_num, by rw [hT, hord],
    by rw [hT]; norm_num, exists_primRootDiffSeq_ne_thirtyOne, ?_, ?_, ?_⟩
  · rw [hT, hord]
    simpa using hL
  · rw [hC, hT, hlog]
  · rw [hC, hT, ← natLog_two_eq_floor_logb_two_pow_sub_one (T := 7) (by omega), hlog]

end Papers.arxiv_2105_08003

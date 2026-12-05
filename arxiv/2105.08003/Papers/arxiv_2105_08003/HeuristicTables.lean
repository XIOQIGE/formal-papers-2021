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

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Support Sequences, Mersenne-Period Counterexample, and Heuristic Table Bounds

This module formalizes the mathematical claims, concrete complexity evaluations, sharp repaired
bounds, and density thresholds from the remarks and heuristic section of Winterhof and Xiao's
study of binary sequences derived from consecutive primitive roots:

1. **Single-nonzero-entry periodic binary sequences**:
   Any `T`-periodic binary sequence (`T ≥ 2`) with a single non-zero entry per period achieves
   full linear complexity `T` and maximal `2`-adic complexity `⌊log₂(2^T - 1)⌋`, specializing
   in particular to `Coding.impulseSeq T`.
2. **Concrete counterexample at `T = 5, p = 19`**:
   Although `p = 19` is the largest prime with `primRootPeriod p = 5` and `2^5 - 1 = 31` is a
   Mersenne prime, the primitive roots modulo `19` are `{2, 3, 10, 13, 14, 15}`, which strictly
   alternate in parity. Consequently `primRootDiffSeq 19` is identically `1`, with linear
   complexity `1 < 4 = ord₅(2)` and `2`-adic complexity `0 < 4 = ⌊log₂(2^5 - 1)⌋`.
3. **Sharp non-constant Mersenne-period and prime-period bounds and concrete witnesses**:
   Adding the explicit non-constancy hypothesis restores both complexity bounds for prime periods
   and Mersenne-prime periods, verified concretely for `(T, p) = (3, 13)`, `(7, 31)`, `(19, 67)`,
   and `(31, 103)`.
4. **Exact primitive-root density evaluations and asymptotic imbalance thresholds**:
   Exact rational formulas and tight decimal enclosures for `primRootDensity` at `p = 6619`,
   `331`, and `751`, together with the `60%`, `36%`, and `16%` asymptotic frequency bounds when
   `1 / 3 ≤ η < 1 / 2`.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.linearComplexity_eq_of_card_support_eq_one`,
  `Papers.arxiv_2105_08003.twoAdicComplexity_eq_of_card_support_eq_one`,
  `Papers.arxiv_2105_08003.card_filter_impulseSeq_ne_zero`,
  `Papers.arxiv_2105_08003.linearComplexity_impulseSeq_eq`,
  `Papers.arxiv_2105_08003.twoAdicComplexity_impulseSeq_eq`.
* `Papers.arxiv_2105_08003.primRootPeriod_nineteen`,
  `Papers.arxiv_2105_08003.le_nineteen_of_prime_primRootPeriod_eq_five`,
  `Papers.arxiv_2105_08003.primRootVals_nineteen`,
  `Papers.arxiv_2105_08003.primRootDiffSeq_nineteen_eq_one`,
  `Papers.arxiv_2105_08003.linearComplexity_primRootDiffSeq_nineteen`,
  `Papers.arxiv_2105_08003.counterexample_table1_row2_linearComplexity`,
  `Papers.arxiv_2105_08003.twoAdicComplexity_primRootDiffSeq_nineteen`,
  `Papers.arxiv_2105_08003.counterexample_table1_row2_twoAdicComplexity`.
* `Papers.arxiv_2105_08003.prime_period_bounds_of_nonconstant`,
  `Papers.arxiv_2105_08003.mersenne_period_bounds_of_nonconstant`,
  `Papers.arxiv_2105_08003.mersenne_period_eps_bounds_of_nonconstant`,
  `Papers.arxiv_2105_08003.exists_primRootDiffSeq_ne_thirteen`,
  `Papers.arxiv_2105_08003.complexities_primRootDiffSeq_thirteen`,
  `Papers.arxiv_2105_08003.exists_primRootDiffSeq_ne_thirtyOne`,
  `Papers.arxiv_2105_08003.complexities_primRootDiffSeq_thirtyOne`,
  `Papers.arxiv_2105_08003.exists_primRootDiffSeq_ne_sixtySeven`,
  `Papers.arxiv_2105_08003.complexities_primRootDiffSeq_sixtySeven`,
  `Papers.arxiv_2105_08003.exists_primRootDiffSeq_ne_oneHundredThree`,
  `Papers.arxiv_2105_08003.complexities_primRootDiffSeq_oneHundredThree`.
* `Papers.arxiv_2105_08003.primRootDensity_6619`,
  `Papers.arxiv_2105_08003.primRootDensity_6619_bounds`,
  `Papers.arxiv_2105_08003.primRootDensity_331`,
  `Papers.arxiv_2105_08003.primRootDensity_331_bounds`,
  `Papers.arxiv_2105_08003.primRootDensity_751`,
  `Papers.arxiv_2105_08003.primRootDensity_751_bounds`,
  `Papers.arxiv_2105_08003.undesirable_density_threshold_bounds`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §3.2 (closing Remark,
  lines 343–345) and §4 (``, lines 349–402).

## Formalization Notes

* In `main.tex` (`arXiv:2105.08003`), §4, lines 358–365, the
  prose preceding the first table states that for the listed primes `T` with `2^T - 1` a Mersenne
  prime and the largest prime `p` with `T = φ(p - 1) - 1`, one has `L(s_n) ≥ ord_T(2) + S(1)` and
  maximal `2`-adic complexity `C(s_n)`. Row 2 lists `(T, p) = (5, 19)` with `ord_5(2) = 4`.
  However, the primitive roots modulo `19` in `{0, …, 18}` are `{2, 3, 10, 13, 14, 15}`, which
  strictly alternate in parity, so `(s_n)` is the constant all-ones sequence with `L(s_n) = 1 < 4`
  and `C(s_n) = 0 < 4` (`counterexample_table1_row2_linearComplexity`,
  `counterexample_table1_row2_twoAdicComplexity`). Adding the explicit non-constancy hypothesis
  from Lemmas 1 and 3 yields the sharp repaired theorem `mersenne_period_bounds_of_nonconstant`.
-/

public section

namespace Papers.arxiv_2105_08003

open Finset Polynomial

/-! ### 1. Periodic binary sequences with a single non-zero entry per period -/

private lemma exists_unique_support_of_card_eq_one {s : ℕ → ZMod 2} {T : ℕ}
    (hcard : ((Finset.range T).filter (fun n ↦ s n ≠ 0)).card = 1) :
    ∃ r < T, s r = 1 ∧ ∀ n < T, n ≠ r → s n = 0 := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hrmem : r ∈ (Finset.range T).filter (fun n ↦ s n ≠ 0) := by
    rw [hr]
    exact Finset.mem_singleton_self r
  rw [Finset.mem_filter, Finset.mem_range] at hrmem
  have hsr : s r = 1 := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact (hcases (s r)).resolve_left hrmem.2
  refine ⟨r, hrmem.1, hsr, fun n hn hnr ↦ ?_⟩
  by_contra hne0
  have hnmem : n ∈ (Finset.range T).filter (fun k ↦ s k ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hne0⟩
  rw [hr, Finset.mem_singleton] at hnmem
  exact hnr hnmem

private lemma periodPoly_eq_X_pow_of_unique_support {s : ℕ → ZMod 2} {T r : ℕ}
    (hr : r < T) (hsr : s r = 1) (hzero : ∀ n < T, n ≠ r → s n = 0) :
    Coding.periodPoly s T = X ^ r := by
  ext n
  rw [Coding.coeff_periodPoly, coeff_X_pow]
  by_cases hnr : n = r
  · subst hnr
    simp [hr, hsr]
  · by_cases hnt : n < T
    · simp [hnt, hnr, hzero n hnt hnr]
    · simp [hnt, hnr]

private lemma periodNatEval_eq_two_pow_of_unique_support {s : ℕ → ZMod 2} {T r : ℕ}
    (hr : r < T) (hsr : s r = 1) (hzero : ∀ n < T, n ≠ r → s n = 0) :
    Coding.periodNatEval s T = 2 ^ r := by
  rw [Coding.periodNatEval_def, Finset.sum_eq_single r]
  · rw [hsr]
    change 1 * 2 ^ r = 2 ^ r
    exact one_mul _
  · intro n hn hnr
    rw [hzero n (Finset.mem_range.mp hn) hnr]
    simp
  · intro hnot
    exact absurd (Finset.mem_range.mpr hr) hnot

/-- Any `T`-periodic binary sequence (`T ≥ 2`) having exactly one non-zero entry in `{0, …, T - 1}`
attains the maximal linear complexity `T`. -/
theorem linearComplexity_eq_of_card_support_eq_one {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hcard : ((Finset.range T).filter (fun n ↦ s n ≠ 0)).card = 1) :
    Coding.linearComplexity s = T := by
  have hTpos : 0 < T := by omega
  obtain ⟨r, hr, hsr, hzero⟩ := exists_unique_support_of_card_eq_one hcard
  have hpoly : Coding.periodPoly s T = X ^ r :=
    periodPoly_eq_X_pow_of_unique_support hr hsr hzero
  rw [Coding.linearComplexity_eq_sub_natDegree_gcd hTpos hs, hpoly]
  set d : (ZMod 2)[X] := GCDMonoid.gcd (X ^ T - 1) (X ^ r)
  have hd_sub : d ∣ (X ^ T : (ZMod 2)[X]) ^ r - 1 := by
    have hd1 : d ∣ X ^ T - 1 := GCDMonoid.gcd_dvd_left _ _
    refine hd1.trans ⟨∑ i ∈ Finset.range r, (X ^ T) ^ i, ?_⟩
    rw [mul_comm, geom_sum_mul]
  have hd_pow : d ∣ (X ^ T : (ZMod 2)[X]) ^ r := by
    have hd2 : d ∣ X ^ r := GCDMonoid.gcd_dvd_right _ _
    refine hd2.trans ⟨X ^ ((T - 1) * r), ?_⟩
    rw [← pow_mul, ← pow_add, show r + (T - 1) * r = T * r by
      have : 1 + (T - 1) = T := by omega
      calc r + (T - 1) * r = (1 + (T - 1)) * r := by ring
        _ = T * r := by rw [this]]
  have hd_one : d ∣ 1 := by
    have hdiff := dvd_sub hd_pow hd_sub
    simpa using hdiff
  rw [natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd_one), Nat.sub_zero]

/-- Any `T`-periodic binary sequence (`T ≥ 2`) having exactly one non-zero entry in `{0, …, T - 1}`
attains the maximal `2`-adic complexity `⌊log₂(2^T - 1)⌋`. -/
theorem twoAdicComplexity_eq_of_card_support_eq_one {s : ℕ → ZMod 2} {T : ℕ}
    (hT : 2 ≤ T) (hs : Function.Periodic s T)
    (hcard : ((Finset.range T).filter (fun n ↦ s n ≠ 0)).card = 1) :
    Coding.twoAdicComplexity s = Nat.log 2 (2 ^ T - 1) := by
  have hTpos : 0 < T := by omega
  obtain ⟨r, hr, hsr, hzero⟩ := exists_unique_support_of_card_eq_one hcard
  have heval : Coding.periodNatEval s T = 2 ^ r :=
    periodNatEval_eq_two_pow_of_unique_support hr hsr hzero
  have hodd : Odd (2 ^ T - 1) := by
    refine ⟨2 ^ (T - 1) - 1, ?_⟩
    have hpow : 2 ^ T = 2 * 2 ^ (T - 1) := by
      conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ']
    have hge : 1 ≤ 2 ^ (T - 1) := Nat.one_le_two_pow
    omega
  have hcop : Nat.Coprime (2 ^ T - 1) (2 ^ r) :=
    (Nat.coprime_two_right.mpr hodd).pow_right r
  rw [Coding.twoAdicComplexity_eq_natLog hTpos hs, heval, hcop.gcd_eq_one, Nat.div_one]

/-- For every positive period `T`, the impulse sequence `Coding.impulseSeq T` has exactly one
non-zero entry in `{0, …, T - 1}`. -/
theorem card_filter_impulseSeq_ne_zero {T : ℕ} (hT : 0 < T) :
    ((Finset.range T).filter (fun n ↦ Coding.impulseSeq T n ≠ 0)).card = 1 := by
  have hset : (Finset.range T).filter (fun n ↦ Coding.impulseSeq T n ≠ 0) = {0} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Coding.impulseSeq_apply,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hne⟩
      rw [Nat.mod_eq_of_lt hlt] at hne
      by_contra hn0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)] at hne
      exact hne rfl
    · rintro rfl
      simp [hT]
  rw [hset, Finset.card_singleton]

/-- Specialization of `linearComplexity_eq_of_card_support_eq_one` to `Coding.impulseSeq T`. -/
theorem linearComplexity_impulseSeq_eq {T : ℕ} (hT : 2 ≤ T) :
    Coding.linearComplexity (Coding.impulseSeq T) = T :=
  linearComplexity_eq_of_card_support_eq_one hT (Coding.periodic_impulseSeq T)
    (card_filter_impulseSeq_ne_zero (by omega))

/-- Specialization of `twoAdicComplexity_eq_of_card_support_eq_one` to `Coding.impulseSeq T`. -/
theorem twoAdicComplexity_impulseSeq_eq {T : ℕ} (hT : 2 ≤ T) :
    Coding.twoAdicComplexity (Coding.impulseSeq T) = Nat.log 2 (2 ^ T - 1) :=
  twoAdicComplexity_eq_of_card_support_eq_one hT (Coding.periodic_impulseSeq T)
    (card_filter_impulseSeq_ne_zero (by omega))

/-! ### 2. Concrete counterexample at `T = 5, p = 19` -/

/-- The primitive-root period for `p = 19` equals `5`. -/
theorem primRootPeriod_nineteen : primRootPeriod 19 = 5 := by
  rw [primRootPeriod_def]
  decide

/-- The period `primRootPeriod 19 = 5` is prime. -/
theorem prime_primRootPeriod_nineteen : (primRootPeriod 19).Prime := by
  rw [primRootPeriod_nineteen]
  norm_num

/-- The Mersenne number `2 ^ 5 - 1 = 31` is prime. -/
theorem mersennePrime_five : (2 ^ 5 - 1).Prime := by
  norm_num

/-- The Mersenne number `2 ^ primRootPeriod 19 - 1 = 31` is prime. -/
theorem mersennePrime_primRootPeriod_nineteen : (2 ^ primRootPeriod 19 - 1).Prime := by
  rw [primRootPeriod_nineteen]
  exact mersennePrime_five

/-- The multiplicative order of `2` modulo `5` equals `4`. -/
theorem orderOf_two_zmod_five : orderOf (2 : ZMod 5) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hqdvd ↦ ?_
  have hq2 : q = 2 := by
    have hle : q ≤ 4 := Nat.le_of_dvd (by omega) hqdvd
    have h2 := hq.two_le
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl
    · rfl
    · omega
    · exact absurd hq (by decide)
  subst hq2
  decide

/-- The primitive-root density modulo `19` equals `6 / 19`. -/
theorem primRootDensity_nineteen : primRootDensity 19 = 6 / 19 := by
  rw [primRootDensity_def]
  have htot : Nat.totient 18 = 6 := by decide
  norm_num [htot]

private lemma exists_pow_two_three_seven {m : ℕ} (hm : 0 < m)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = 3 ∨ q = 7) :
    ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 7 ^ c := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hgt1
    · exact ⟨0, 0, 0, by norm_num⟩
    · set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hqm : q ∣ m := Nat.minFac_dvd m
      obtain ⟨k, hm_eq⟩ := hqm
      have hk_pos : 0 < k := by
        by_contra hk0
        simp [show k = 0 by omega] at hm_eq
        omega
      have hk_lt : k < m := by
        have := hq_prime.two_le
        nlinarith
      have hk_div : ∀ r : ℕ, r.Prime → r ∣ k → r = 2 ∨ r = 3 ∨ r = 7 :=
        fun r hr hrk ↦ hdiv r hr (hrk.trans ⟨q, by rw [hm_eq, mul_comm]⟩)
      obtain ⟨a, b, c, hk_eq⟩ := ih k hk_lt hk_pos hk_div
      rcases hdiv q hq_prime (Nat.minFac_dvd m) with h2 | h3 | h7
      · exact ⟨a + 1, b, c, by rw [hm_eq, h2, hk_eq]; ring⟩
      · exact ⟨a, b + 1, c, by rw [hm_eq, h3, hk_eq]; ring⟩
      · exact ⟨a, b, c + 1, by rw [hm_eq, h7, hk_eq]; ring⟩

/-- `19` is the largest prime `p` satisfying `primRootPeriod p = 5`. -/
theorem le_nineteen_of_prime_primRootPeriod_eq_five (p : ℕ) (hp : p.Prime)
    (hT : primRootPeriod p = 5) : p ≤ 19 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 0 < Nat.totient (p - 1) := Nat.totient_pos.mpr (by omega)
  have htot : Nat.totient (p - 1) = 6 := by
    rw [primRootPeriod_def] at hT
    omega
  set n := p - 1
  have hdiv : ∀ q : ℕ, q.Prime → q ∣ n → q = 2 ∨ q = 3 ∨ q = 7 := by
    intro q hq hqn
    have hdvd : q - 1 ∣ 6 := by
      rw [← Nat.totient_prime hq, ← htot]
      exact Nat.totient_dvd_of_dvd hqn
    have hq_le : q ≤ 7 := by
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hq_ge : 2 ≤ q := hq.two_le
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hq (by decide)
    · exfalso; norm_num at hdvd
    · exact absurd hq (by decide)
    · exact Or.inr (Or.inr rfl)
  obtain ⟨a, b, c, hn_eq⟩ := exists_pow_two_three_seven (by omega : 0 < n) hdiv
  have ha : a ≤ 2 := by
    by_contra! hgt
    obtain ⟨d, rfl⟩ : ∃ d, a = d + 3 := ⟨a - 3, by omega⟩
    have hdvd8 : 8 ∣ n := ⟨2 ^ d * 3 ^ b * 7 ^ c, by rw [hn_eq, pow_add]; ring⟩
    have h4 : Nat.totient 8 ∣ 6 := htot ▸ Nat.totient_dvd_of_dvd hdvd8
    have htot8 : Nat.totient 8 = 4 := by decide
    rw [htot8] at h4
    norm_num at h4
  have hb : b ≤ 2 := by
    by_contra! hgt
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 3 := ⟨b - 3, by omega⟩
    have hdvd27 : 27 ∣ n := ⟨2 ^ a * 3 ^ d * 7 ^ c, by rw [hn_eq, pow_add]; ring⟩
    have h18 : Nat.totient 27 ∣ 6 := htot ▸ Nat.totient_dvd_of_dvd hdvd27
    have htot27 : Nat.totient 27 = 18 := by decide
    rw [htot27] at h18
    norm_num at h18
  have hc : c ≤ 1 := by
    by_contra! hgt
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
    have hdvd49 : 49 ∣ n := ⟨2 ^ a * 3 ^ b * 7 ^ d, by rw [hn_eq, pow_add]; ring⟩
    have h42 : Nat.totient 49 ∣ 6 := htot ▸ Nat.totient_dvd_of_dvd hdvd49
    have htot49 : Nat.totient 49 = 42 := by decide
    rw [htot49] at h42
    norm_num at h42
  have hn_le : n ≤ 36 := by
    rcases eq_or_ne c 0 with rfl | hc_ne
    · rw [hn_eq, pow_zero, mul_one]
      have h2le : 2 ^ a ≤ 4 := (Nat.pow_le_pow_right (by omega) ha).trans (by norm_num)
      have h3le : 3 ^ b ≤ 9 := (Nat.pow_le_pow_right (by omega) hb).trans (by norm_num)
      exact (Nat.mul_le_mul h2le h3le).trans (by norm_num)
    · have hc1 : c = 1 := by omega
      have hb0 : b = 0 := by
        by_contra hb_ne
        obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
        have hdvd21 : 21 ∣ n := ⟨2 ^ a * 3 ^ d, by rw [hn_eq, hc1, pow_add]; ring⟩
        have h12 : Nat.totient 21 ∣ 6 := htot ▸ Nat.totient_dvd_of_dvd hdvd21
        have htot21 : Nat.totient 21 = 12 := by decide
        rw [htot21] at h12
        norm_num at h12
      rw [hn_eq, hb0, hc1, pow_zero, mul_one, pow_one]
      have h2le : 2 ^ a ≤ 4 := (Nat.pow_le_pow_right (by omega) ha).trans (by norm_num)
      omega
  have hp_lt : p < 38 := by omega
  have hsmall : ∀ m < 38, m.Prime → Nat.totient (m - 1) = 6 → m ≤ 19 := by decide
  exact hsmall p hp_lt hp htot

private lemma mem_primRootVals_of_prime_divisors {p g : ℕ} [Fact p.Prime]
    (hgp : g < p) (hg0 : (g : ZMod p) ≠ 0)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (g : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    g ∈ primRootVals p := by
  rw [mem_primRootVals_iff]
  refine ⟨hgp, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  exact orderOf_eq_of_pow_and_pow_div_prime (ZMod.pow_card_sub_one_eq_one hg0) hdiv

private lemma notMem_primRootVals_of_pow_eq_one {p g k : ℕ} [Fact p.Prime]
    (hk0 : 0 < k) (hkp : k < p - 1) (hpow : (g : ZMod p) ^ k = 1) :
    g ∉ primRootVals p := by
  intro hg
  have hprim := (mem_primRootVals_iff.mp hg).2
  have hle := Nat.le_of_dvd hk0 (hprim.dvd_of_pow_eq_one k hpow)
  omega

private lemma mem_primRootVals_19_iff_pow {g : ℕ} (hgp : g < 19) (hg0 : (g : ZMod 19) ≠ 0)
    (h9 : (g : ZMod 19) ^ 9 ≠ 1) (h6 : (g : ZMod 19) ^ 6 ≠ 1) :
    g ∈ primRootVals 19 := by
  refine mem_primRootVals_of_prime_divisors hgp hg0 fun q hq hqdvd ↦ ?_
  have hq23 : q = 2 ∨ q = 3 := by
    have hle : q ≤ 18 := Nat.le_of_dvd (by omega) hqdvd
    have hcheck : ∀ r < 19, r.Prime → r ∣ 18 → r = 2 ∨ r = 3 := by decide
    exact hcheck q (by omega) hq hqdvd
  rcases hq23 with rfl | rfl
  · exact h9
  · exact h6

/-- The primitive roots modulo `19` in `{0, …, 18}` are `{2, 3, 10, 13, 14, 15}`. -/
theorem primRootVals_nineteen : primRootVals 19 = {2, 3, 10, 13, 14, 15} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_primRootVals_19_iff_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_19_iff_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_19_iff_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_19_iff_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_19_iff_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_19_iff_pow (by norm_num) (by decide) (by decide) (by decide)
  · rw [card_primRootVals]
    decide

private lemma orderedPrimRoot_nineteen_eq :
    ∀ i : Fin (Nat.totient 18),
      orderedPrimRoot 19 i = (![2, 3, 10, 13, 14, 15] : Fin 6 → ℕ) ⟨i.1, by
        have htot : Nat.totient 18 = 6 := by decide
        omega⟩ := by
  have htot : Nat.totient 18 = 6 := by decide
  let f : Fin (Nat.totient 18) → ℕ := fun i ↦
    (![2, 3, 10, 13, 14, 15] : Fin 6 → ℕ) ⟨i.1, by omega⟩
  have hfs : ∀ i, f i ∈ primRootVals 19 := by
    intro i
    rw [primRootVals_nineteen]
    rcases i with ⟨v, hv⟩
    rw [htot] at hv
    have hv6 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
    rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f]
  have hmono : StrictMono f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [htot] at ha hb
    change (![2, 3, 10, 13, 14, 15] : Fin 6 → ℕ) ⟨a, ha⟩ <
      (![2, 3, 10, 13, 14, 15] : Fin 6 → ℕ) ⟨b, hb⟩
    have hlt : a < b := hab
    have hcheck : ∀ x : Fin 6, ∀ y : Fin 6, x < y →
        (![2, 3, 10, 13, 14, 15] : Fin 6 → ℕ) x <
          (![2, 3, 10, 13, 14, 15] : Fin 6 → ℕ) y := by decide
    exact hcheck ⟨a, ha⟩ ⟨b, hb⟩ hlt
  have heq := Finset.orderEmbOfFin_unique (card_primRootVals 19) hfs hmono
  intro i
  rw [orderedPrimRoot_def, ← heq]

/-- Every term of `primRootDiffSeq 19` equals `1` in `ZMod 2`. -/
theorem primRootDiffSeq_nineteen_eq_one (n : ℕ) : primRootDiffSeq 19 n = 1 := by
  suffices h : ∀ m < primRootPeriod 19, primRootDiffSeq 19 m = 1 by
    rw [← (primRootDiffSeq_periodic 19).map_mod_nat n]
    exact h _ (Nat.mod_lt n (by rw [primRootPeriod_nineteen]; omega))
  intro m hlt
  have hm5 : m < 5 := by rwa [primRootPeriod_nineteen] at hlt
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with
    rfl | rfl | rfl | rfl | rfl <;>
    (clear hlt hm5
     rw [primRootDiffSeq_apply_of_lt (by rw [primRootPeriod_nineteen]; omega),
       orderedPrimRoot_nineteen_eq, orderedPrimRoot_nineteen_eq]
     decide)

/-- The sequence `primRootDiffSeq 19` has linear complexity `1`. -/
theorem linearComplexity_primRootDiffSeq_nineteen :
    Coding.linearComplexity (primRootDiffSeq 19) = 1 := by
  let f : (ZMod 2)[X] := X + C 1
  have hmon : f.Monic := monic_X_add_C 1
  have hdeg : f.natDegree = 1 := natDegree_X_add_C 1
  have hgen : Coding.GeneratesLFSR f (primRootDiffSeq 19) := by
    rw [Coding.generatesLFSR_iff]
    refine ⟨hmon, fun n ↦ ?_⟩
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one, primRootDiffSeq_nineteen_eq_one,
      primRootDiffSeq_nineteen_eq_one]
    simp only [f, coeff_add, coeff_X, coeff_C, mul_one]
    decide
  have hle : Coding.linearComplexity (primRootDiffSeq 19) ≤ 1 := by
    have h := Coding.linearComplexity_le_of_generatesLFSR hgen
    rwa [hdeg] at h
  have hne0 : Coding.linearComplexity (primRootDiffSeq 19) ≠ 0 := by
    intro h0
    have hadm : Coding.AdmitsLFSR (primRootDiffSeq 19) :=
      Coding.admitsLFSR_of_periodic (by rw [primRootPeriod_nineteen]; omega)
        (primRootDiffSeq_periodic 19)
    have hall := (Coding.linearComplexity_eq_zero_iff hadm).mp h0 0
    rw [primRootDiffSeq_nineteen_eq_one 0] at hall
    exact one_ne_zero hall
  omega

/-- Concrete linear-complexity counterexample at `(T, p) = (5, 19)`:
`Coding.linearComplexity (primRootDiffSeq 19) < orderOf (2 : ZMod 5)`. -/
theorem counterexample_table1_row2_linearComplexity :
    Coding.linearComplexity (primRootDiffSeq 19) < orderOf (2 : ZMod 5) := by
  rw [linearComplexity_primRootDiffSeq_nineteen, orderOf_two_zmod_five]
  norm_num

/-- The sequence `primRootDiffSeq 19` has `2`-adic complexity `0`. -/
theorem twoAdicComplexity_primRootDiffSeq_nineteen :
    Coding.twoAdicComplexity (primRootDiffSeq 19) = 0 := by
  have hper : Function.Periodic (primRootDiffSeq 19) 5 := by
    simpa [primRootPeriod_nineteen] using primRootDiffSeq_periodic 19
  rw [Coding.twoAdicComplexity_eq_natLog (by omega : 0 < 5) hper]
  have heval : Coding.periodNatEval (primRootDiffSeq 19) 5 = 2 ^ 5 - 1 :=
    (Coding.periodNatEval_eq_two_pow_sub_one_iff _ 5).mpr
      fun n _ ↦ primRootDiffSeq_nineteen_eq_one n
  rw [heval, Nat.gcd_self, Nat.div_self (by norm_num)]
  norm_num

/-- Concrete `2`-adic-complexity counterexample at `(T, p) = (5, 19)`:
`Coding.twoAdicComplexity (primRootDiffSeq 19) < Nat.log 2 (2 ^ 5 - 1)`. -/
theorem counterexample_table1_row2_twoAdicComplexity :
    Coding.twoAdicComplexity (primRootDiffSeq 19) < Nat.log 2 (2 ^ 5 - 1) := by
  rw [twoAdicComplexity_primRootDiffSeq_nineteen]
  have hlog : 4 ≤ Nat.log 2 (2 ^ 5 - 1) :=
    Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  omega

/-! ### 3. Sharp non-constant Mersenne-period bounds and concrete witnesses -/

/-- For any prime `p ≥ 5` whose period `T = primRootPeriod p` is prime and whose difference-parity
sequence `primRootDiffSeq p` is non-constant, the linear complexity is at least
`ord_T(2) + val(∑_{n < T} s_n)` and the `2`-adic complexity is at least `⌊log₂(minFac(2^T - 1))⌋`.
-/
theorem prime_period_bounds_of_nonconstant {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hT_prime : (primRootPeriod p).Prime)
    (hnc : ∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) :
    orderOf (2 : ZMod (primRootPeriod p)) +
        (∑ n ∈ Finset.range (primRootPeriod p), primRootDiffSeq p n).val ≤
      Coding.linearComplexity (primRootDiffSeq p) ∧
    Nat.log 2 (2 ^ primRootPeriod p - 1).minFac ≤
      Coding.twoAdicComplexity (primRootDiffSeq p) := by
  set T := primRootPeriod p
  have hOdd : Odd T := odd_primRootPeriod_of_five_le hp5
  have hT2 : 2 ≤ T := hT_prime.two_le
  have hT3 : 3 ≤ T := by
    obtain ⟨k, hk⟩ := hOdd
    omega
  have hper : Function.Periodic (primRootDiffSeq p) T := primRootDiffSeq_periodic p
  refine ⟨?_, Coding.le_twoAdicComplexity_of_periodic (by omega) hper hnc⟩
  have hge := Coding.le_linearComplexity_of_odd_periodic hT3 hOdd hper hnc
  have hpf : T.primeFactors = {T} := Nat.Prime.primeFactors hT_prime
  have hinf : T.primeFactors.inf' (Nat.nonempty_primeFactors.mpr (by omega))
      (fun q ↦ orderOf (2 : ZMod q)) = orderOf (2 : ZMod T) := by
    simp [hpf]
  rwa [hinf] at hge

/-- Sharp Mersenne-period complexity theorem: for any prime `p ≥ 5` such that `T = primRootPeriod p`
is prime, `2^T - 1` is a Mersenne prime, and `primRootDiffSeq p` is non-constant,
`L(s) ≥ ord_T(2) + val(∑_{n < T} s_n)` and `C(s) = ⌊log₂(2^T - 1)⌋`. -/
theorem mersenne_period_bounds_of_nonconstant {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hT_prime : (primRootPeriod p).Prime)
    (hM_prime : (2 ^ primRootPeriod p - 1).Prime)
    (hnc : ∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) :
    orderOf (2 : ZMod (primRootPeriod p)) +
        (∑ n ∈ Finset.range (primRootPeriod p), primRootDiffSeq p n).val ≤
      Coding.linearComplexity (primRootDiffSeq p) ∧
    Coding.twoAdicComplexity (primRootDiffSeq p) =
      Nat.log 2 (2 ^ primRootPeriod p - 1) := by
  refine ⟨(prime_period_bounds_of_nonconstant hp5 hT_prime hnc).1, ?_⟩
  exact Coding.twoAdicComplexity_eq_of_mersennePrime (primRootPeriod_pos_of_five_le hp5)
    (primRootDiffSeq_periodic p) hnc hM_prime

/-- Congruence-modulo-`4` specialization of `mersenne_period_bounds_of_nonconstant` replacing the
period sum by `if p % 4 = 1 then 1 else 0`. -/
theorem mersenne_period_eps_bounds_of_nonconstant {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hT_prime : (primRootPeriod p).Prime)
    (hM_prime : (2 ^ primRootPeriod p - 1).Prime)
    (hnc : ∃ m n, primRootDiffSeq p m ≠ primRootDiffSeq p n) :
    orderOf (2 : ZMod (primRootPeriod p)) + (if p % 4 = 1 then 1 else 0) ≤
      Coding.linearComplexity (primRootDiffSeq p) ∧
    Coding.twoAdicComplexity (primRootDiffSeq p) =
      Nat.log 2 (2 ^ primRootPeriod p - 1) := by
  obtain ⟨hL, hC⟩ := mersenne_period_bounds_of_nonconstant hp5 hT_prime hM_prime hnc
  refine ⟨?_, hC⟩
  by_cases hp4 : p % 4 = 1
  · simp only [hp4, ↓reduceIte]
    rwa [sum_primRootDiffSeq_eq_one_of_mod_four_eq_one hp4] at hL
  · simp only [hp4, ↓reduceIte, add_zero]
    exact (Nat.le_add_right _ _).trans hL

private lemma exists_primRootDiffSeq_eq_of_consecutive {p a b : ℕ} [Fact p.Prime]
    (hab : a < b) (ha : a ∈ primRootVals p) (hb : b ∈ primRootVals p)
    (hmid : ∀ x, a < x → x < b → x ∉ primRootVals p) :
    ∃ n < primRootPeriod p, primRootDiffSeq p n = ((a + b : ℕ) : ZMod 2) := by
  obtain ⟨i, hi⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp ha
  obtain ⟨j, hj⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp hb
  have hij : i < j := (orderedPrimRoot p).lt_iff_lt.mp (by rw [hi, hj]; exact hab)
  have hij_val : i.1 < j.1 := hij
  have hj_eq : j.1 = i.1 + 1 := by
    by_contra hne
    have hlt_mid : i.1 + 1 < j.1 := by omega
    let k : Fin (Nat.totient (p - 1)) := ⟨i.1 + 1, Nat.lt_trans hlt_mid j.2⟩
    have hak : a < orderedPrimRoot p k := by
      rw [← hi]
      exact (orderedPrimRoot p).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hkb : orderedPrimRoot p k < b := by
      rw [← hj]
      exact (orderedPrimRoot p).strictMono (Fin.mk_lt_mk.mpr hlt_mid)
    exact hmid (orderedPrimRoot p k) hak hkb (orderedPrimRoot_mem_primRootVals p k)
  have hiT : i.1 < primRootPeriod p := by
    have := j.2
    rw [primRootPeriod_def]
    omega
  refine ⟨i.1, hiT, ?_⟩
  rw [primRootDiffSeq_apply_of_lt hiT]
  have hi_fin : (⟨i.1, by rw [primRootPeriod_def] at hiT; omega⟩ :
      Fin (Nat.totient (p - 1))) = i := Fin.ext rfl
  have hj_fin : (⟨i.1 + 1, by rw [primRootPeriod_def] at hiT; omega⟩ :
      Fin (Nat.totient (p - 1))) = j := Fin.ext hj_eq.symm
  rw [hi_fin, hj_fin, hi, hj]

scoped instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

scoped instance instFactPrimeThirtyOne : Fact (Nat.Prime 31) := ⟨by norm_num⟩

scoped instance instFactPrimeSixtySeven : Fact (Nat.Prime 67) := ⟨by norm_num⟩

scoped instance instFactPrimeOneHundredThree : Fact (Nat.Prime 103) := ⟨by norm_num⟩

private lemma mem_primRootVals_13_of_pow {g : ℕ} (hgp : g < 13) (hg0 : (g : ZMod 13) ≠ 0)
    (h6 : (g : ZMod 13) ^ 6 ≠ 1) (h4 : (g : ZMod 13) ^ 4 ≠ 1) :
    g ∈ primRootVals 13 := by
  refine mem_primRootVals_of_prime_divisors hgp hg0 fun q hq hqdvd ↦ ?_
  have hcheck : ∀ r < 13, r.Prime → r ∣ 12 → r = 2 ∨ r = 3 := by decide
  rcases hcheck q (by have := Nat.le_of_dvd (by omega) hqdvd; omega) hq hqdvd with rfl | rfl
  · exact h6
  · exact h4

/-- The primitive roots modulo `13` in `{0, …, 12}` are `{2, 6, 7, 11}`. -/
theorem primRootVals_thirteen : primRootVals 13 = {2, 6, 7, 11} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact mem_primRootVals_13_of_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_13_of_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_13_of_pow (by norm_num) (by decide) (by decide) (by decide)
    · exact mem_primRootVals_13_of_pow (by norm_num) (by decide) (by decide) (by decide)
  · rw [card_primRootVals]
    decide

/-- The sequence `primRootDiffSeq 13` (`T = 3`) is non-constant. -/
theorem exists_primRootDiffSeq_ne_thirteen :
    ∃ m n, primRootDiffSeq 13 m ≠ primRootDiffSeq 13 n := by
  obtain ⟨m, _, hm⟩ := exists_primRootDiffSeq_eq_of_consecutive (p := 13) (a := 2) (b := 6)
    (by omega) (by rw [primRootVals_thirteen]; simp) (by rw [primRootVals_thirteen]; simp)
    (fun x hax hxb ↦ by
      rw [primRootVals_thirteen]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega)
  obtain ⟨n, _, hn⟩ := exists_primRootDiffSeq_eq_of_consecutive (p := 13) (a := 6) (b := 7)
    (by omega) (by rw [primRootVals_thirteen]; simp) (by rw [primRootVals_thirteen]; simp)
    (fun _ hax hxb ↦ by omega)
  exact ⟨m, n, by rw [hm, hn]; decide⟩

/-- Exact linear and `2`-adic complexities of `primRootDiffSeq 13` (`T = 3`):
`L(s) = 3` and `C(s) = 2`. -/
theorem complexities_primRootDiffSeq_thirteen :
    Coding.linearComplexity (primRootDiffSeq 13) = 3 ∧
      Coding.twoAdicComplexity (primRootDiffSeq 13) = 2 := by
  have hT : primRootPeriod 13 = 3 := by rw [primRootPeriod_def]; decide
  have hord : orderOf (2 : ZMod 3) = 2 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hqdvd ↦ ?_
    have hq2 : q = 2 := by
      have hle := Nat.le_of_dvd (by omega) hqdvd
      have := hq.two_le
      omega
    subst hq2
    decide
  obtain ⟨hL_ge, hC⟩ := mersenne_period_eps_bounds_of_nonconstant (p := 13) (by norm_num)
    (by rw [hT]; norm_num) (by rw [hT]; norm_num) exists_primRootDiffSeq_ne_thirteen
  have hL_le : Coding.linearComplexity (primRootDiffSeq 13) ≤ 3 := by
    simpa [hT] using Coding.linearComplexity_le_of_periodic (by rw [hT]; omega)
      (primRootDiffSeq_periodic 13)
  rw [hT, hord] at hL_ge
  rw [hT] at hC
  norm_num at hC
  have hmod : 13 % 4 = 1 := by norm_num
  simp only [hmod, ↓reduceIte] at hL_ge
  refine ⟨by omega, ?_⟩
  rw [hC]
  have h1 : 2 ≤ Nat.log 2 7 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  have h2 : Nat.log 2 7 < 3 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  omega

private lemma mem_primRootVals_31_of_pow {g : ℕ} (hgp : g < 31) (hg0 : (g : ZMod 31) ≠ 0)
    (h15 : (g : ZMod 31) ^ 15 ≠ 1) (h10 : (g : ZMod 31) ^ 10 ≠ 1)
    (h6 : (g : ZMod 31) ^ 6 ≠ 1) :
    g ∈ primRootVals 31 := by
  refine mem_primRootVals_of_prime_divisors hgp hg0 fun q hq hqdvd ↦ ?_
  have hcheck : ∀ r < 31, r.Prime → r ∣ 30 → r = 2 ∨ r = 3 ∨ r = 5 := by decide
  rcases hcheck q (by have := Nat.le_of_dvd (by omega) hqdvd; omega) hq hqdvd with
    rfl | rfl | rfl
  · exact h15
  · exact h10
  · exact h6

/-- The sequence `primRootDiffSeq 31` (`T = 7`) is non-constant. -/
theorem exists_primRootDiffSeq_ne_thirtyOne :
    ∃ m n, primRootDiffSeq 31 m ≠ primRootDiffSeq 31 n := by
  have h11 : 11 ∈ primRootVals 31 :=
    mem_primRootVals_31_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h12 : 12 ∈ primRootVals 31 :=
    mem_primRootVals_31_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h22 : 22 ∈ primRootVals 31 :=
    mem_primRootVals_31_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h24 : 24 ∈ primRootVals 31 :=
    mem_primRootVals_31_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h23 : 23 ∉ primRootVals 31 :=
    notMem_primRootVals_of_pow_eq_one (k := 10) (by omega) (by omega) (by decide)
  obtain ⟨m, _, hm⟩ := exists_primRootDiffSeq_eq_of_consecutive (by omega) h11 h12
    (fun _ h1 h2 ↦ by omega)
  obtain ⟨n, _, hn⟩ := exists_primRootDiffSeq_eq_of_consecutive (by omega) h22 h24
    (fun x h1 h2 ↦ by rw [show x = 23 by omega]; exact h23)
  exact ⟨m, n, by rw [hm, hn]; decide⟩

/-- Verified complexity bounds for `primRootDiffSeq 31` (`T = 7`):
`3 ≤ L(s)` and `C(s) = 6`. -/
theorem complexities_primRootDiffSeq_thirtyOne :
    3 ≤ Coding.linearComplexity (primRootDiffSeq 31) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 31) = 6 := by
  have hT : primRootPeriod 31 = 7 := by rw [primRootPeriod_def]; decide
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
  obtain ⟨hL, hC⟩ := mersenne_period_bounds_of_nonconstant (p := 31) (by norm_num)
    (by rw [hT]; norm_num) (by rw [hT]; norm_num) exists_primRootDiffSeq_ne_thirtyOne
  rw [hT, hord] at hL
  rw [hT] at hC
  norm_num at hC
  refine ⟨by omega, ?_⟩
  rw [hC]
  have h1 : 6 ≤ Nat.log 2 127 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  have h2 : Nat.log 2 127 < 7 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  omega

private lemma mem_primRootVals_67_of_pow {g : ℕ} (hgp : g < 67) (hg0 : (g : ZMod 67) ≠ 0)
    (h33 : (g : ZMod 67) ^ 33 ≠ 1) (h22 : (g : ZMod 67) ^ 22 ≠ 1)
    (h6 : (g : ZMod 67) ^ 6 ≠ 1) :
    g ∈ primRootVals 67 := by
  refine mem_primRootVals_of_prime_divisors hgp hg0 fun q hq hqdvd ↦ ?_
  have hcheck : ∀ r < 67, r.Prime → r ∣ 66 → r = 2 ∨ r = 3 ∨ r = 11 := by decide
  rcases hcheck q (by have := Nat.le_of_dvd (by omega) hqdvd; omega) hq hqdvd with
    rfl | rfl | rfl
  · exact h33
  · exact h22
  · exact h6

/-- The sequence `primRootDiffSeq 67` (`T = 19`) is non-constant. -/
theorem exists_primRootDiffSeq_ne_sixtySeven :
    ∃ m n, primRootDiffSeq 67 m ≠ primRootDiffSeq 67 n := by
  have h2 : 2 ∈ primRootVals 67 :=
    mem_primRootVals_67_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ primRootVals 67 :=
    mem_primRootVals_67_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ primRootVals 67 :=
    mem_primRootVals_67_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h3 : 3 ∉ primRootVals 67 :=
    notMem_primRootVals_of_pow_eq_one (k := 22) (by omega) (by omega) (by decide)
  have h4 : 4 ∉ primRootVals 67 :=
    notMem_primRootVals_of_pow_eq_one (k := 33) (by omega) (by omega) (by decide)
  have h5 : 5 ∉ primRootVals 67 :=
    notMem_primRootVals_of_pow_eq_one (k := 22) (by omega) (by omega) (by decide)
  have h6 : 6 ∉ primRootVals 67 :=
    notMem_primRootVals_of_pow_eq_one (k := 33) (by omega) (by omega) (by decide)
  have h8 : 8 ∉ primRootVals 67 :=
    notMem_primRootVals_of_pow_eq_one (k := 22) (by omega) (by omega) (by decide)
  have h9 : 9 ∉ primRootVals 67 :=
    notMem_primRootVals_of_pow_eq_one (k := 33) (by omega) (by omega) (by decide)
  have h10 : 10 ∉ primRootVals 67 :=
    notMem_primRootVals_of_pow_eq_one (k := 33) (by omega) (by omega) (by decide)
  obtain ⟨m, _, hm⟩ := exists_primRootDiffSeq_eq_of_consecutive (by omega) h2 h7
    (fun x hax hxb ↦ by
      rcases (by omega : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) with rfl | rfl | rfl | rfl
      · exact h3
      · exact h4
      · exact h5
      · exact h6)
  obtain ⟨n, _, hn⟩ := exists_primRootDiffSeq_eq_of_consecutive (by omega) h7 h11
    (fun x hax hxb ↦ by
      rcases (by omega : x = 8 ∨ x = 9 ∨ x = 10) with rfl | rfl | rfl
      · exact h8
      · exact h9
      · exact h10)
  exact ⟨m, n, by rw [hm, hn]; decide⟩

/-- Verified complexity bounds for `primRootDiffSeq 67` (`T = 19`):
`18 ≤ L(s)` and `C(s) = 18`. -/
theorem complexities_primRootDiffSeq_sixtySeven :
    18 ≤ Coding.linearComplexity (primRootDiffSeq 67) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 67) = 18 := by
  have hT : primRootPeriod 67 = 19 := by
    rw [primRootPeriod_def]
    have hfac : (67 - 1 : ℕ) = 2 * (3 * 11) := by norm_num
    rw [hfac, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  have hord : orderOf (2 : ZMod 19) = 18 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hqdvd ↦ ?_
    have hcheck : ∀ r < 19, r.Prime → r ∣ 18 → r = 2 ∨ r = 3 := by decide
    rcases hcheck q (by have := Nat.le_of_dvd (by omega) hqdvd; omega) hq hqdvd with rfl | rfl <;>
      decide
  obtain ⟨hL, hC⟩ := mersenne_period_bounds_of_nonconstant (p := 67) (by norm_num)
    (by rw [hT]; norm_num) (by rw [hT]; norm_num) exists_primRootDiffSeq_ne_sixtySeven
  rw [hT, hord] at hL
  rw [hT] at hC
  norm_num at hC
  refine ⟨by omega, ?_⟩
  rw [hC]
  have h1 : 18 ≤ Nat.log 2 524287 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  have h2 : Nat.log 2 524287 < 19 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  omega

private lemma mem_primRootVals_103_of_pow {g : ℕ} (hgp : g < 103) (hg0 : (g : ZMod 103) ≠ 0)
    (h51 : (g : ZMod 103) ^ 51 ≠ 1) (h34 : (g : ZMod 103) ^ 34 ≠ 1)
    (h6 : (g : ZMod 103) ^ 6 ≠ 1) :
    g ∈ primRootVals 103 := by
  refine mem_primRootVals_of_prime_divisors hgp hg0 fun q hq hqdvd ↦ ?_
  have hcheck : ∀ r < 103, r.Prime → r ∣ 102 → r = 2 ∨ r = 3 ∨ r = 17 := by decide
  rcases hcheck q (by have := Nat.le_of_dvd (by omega) hqdvd; omega) hq hqdvd with
    rfl | rfl | rfl
  · exact h51
  · exact h34
  · exact h6

/-- The sequence `primRootDiffSeq 103` (`T = 31`) is non-constant. -/
theorem exists_primRootDiffSeq_ne_oneHundredThree :
    ∃ m n, primRootDiffSeq 103 m ≠ primRootDiffSeq 103 n := by
  have h5 : 5 ∈ primRootVals 103 :=
    mem_primRootVals_103_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h6 : 6 ∈ primRootVals 103 :=
    mem_primRootVals_103_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h12 : 12 ∈ primRootVals 103 :=
    mem_primRootVals_103_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h20 : 20 ∈ primRootVals 103 :=
    mem_primRootVals_103_of_pow (by norm_num) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m, _, hm⟩ := exists_primRootDiffSeq_eq_of_consecutive (by omega) h5 h6
    (fun _ h1 h2 ↦ by omega)
  obtain ⟨n, _, hn⟩ := exists_primRootDiffSeq_eq_of_consecutive (by omega) h12 h20
    (fun x hax hxb ↦ by
      rcases (by omega : x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact notMem_primRootVals_of_pow_eq_one (k := 51) (by omega) (by omega) (by decide))
  exact ⟨m, n, by rw [hm, hn]; decide⟩

/-- Verified complexity bounds for `primRootDiffSeq 103` (`T = 31`):
`5 ≤ L(s)` and `C(s) = 30`. -/
theorem complexities_primRootDiffSeq_oneHundredThree :
    5 ≤ Coding.linearComplexity (primRootDiffSeq 103) ∧
      Coding.twoAdicComplexity (primRootDiffSeq 103) = 30 := by
  have hT : primRootPeriod 103 = 31 := by
    rw [primRootPeriod_def]
    have hfac : (103 - 1 : ℕ) = 2 * (3 * 17) := by norm_num
    rw [hfac, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  have hord : orderOf (2 : ZMod 31) = 5 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hqdvd ↦ ?_
    have hq5 : q = 5 := by
      have hle := Nat.le_of_dvd (by omega) hqdvd
      have := hq.two_le
      rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact absurd hq (by decide)
      · rfl
    subst hq5
    decide
  have hM31 : (2 ^ 31 - 1).Prime := lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)
  obtain ⟨hL, hC⟩ := mersenne_period_bounds_of_nonconstant (p := 103) (by norm_num)
    (by rw [hT]; norm_num) (by rwa [hT]) exists_primRootDiffSeq_ne_oneHundredThree
  rw [hT, hord] at hL
  rw [hT] at hC
  norm_num at hC
  refine ⟨by omega, ?_⟩
  rw [hC]
  have h1 : 30 ≤ Nat.log 2 2147483647 := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  have h2 : Nat.log 2 2147483647 < 31 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  omega

/-! ### 4. Exact primitive-root density evaluations and undesirable-density thresholds -/

/-- Exact evaluation `primRootDensity 6619 = 2204 / 6619`. -/
theorem primRootDensity_6619 : primRootDensity 6619 = 2204 / 6619 := by
  rw [primRootDensity_def]
  have hfac : (6619 - 1 : ℕ) = 2 * (3 * 1103) := by norm_num
  have htot : Nat.totient (6619 - 1) = 2204 := by
    rw [hfac, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  rw [htot]
  norm_num

/-- Tight decimal enclosure `0.332 < primRootDensity 6619 < 0.334`. -/
theorem primRootDensity_6619_bounds :
    (0.332 : ℝ) < primRootDensity 6619 ∧ primRootDensity 6619 < 0.334 := by
  rw [primRootDensity_6619]
  norm_num

/-- Exact evaluation `primRootDensity 331 = 80 / 331`. -/
theorem primRootDensity_331 : primRootDensity 331 = 80 / 331 := by
  rw [primRootDensity_def]
  have hfac : (331 - 1 : ℕ) = 2 * (3 * (5 * 11)) := by norm_num
  have htot : Nat.totient (331 - 1) = 80 := by
    rw [hfac, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  rw [htot]
  norm_num

/-- Tight decimal enclosure `0.241 < primRootDensity 331 < 0.242`. -/
theorem primRootDensity_331_bounds :
    (0.241 : ℝ) < primRootDensity 331 ∧ primRootDensity 331 < 0.242 := by
  rw [primRootDensity_331]
  norm_num

/-- Exact evaluation `primRootDensity 751 = 200 / 751`. -/
theorem primRootDensity_751 : primRootDensity 751 = 200 / 751 := by
  rw [primRootDensity_def]
  have hfac : (751 - 1 : ℕ) = 2 * (3 * 5 ^ 3) := by norm_num
  have htot : Nat.totient (751 - 1) = 200 := by
    rw [hfac, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by omega)]
    norm_num
  rw [htot]
  norm_num

/-- Tight decimal enclosure `0.266 < primRootDensity 751 < 0.267`. -/
theorem primRootDensity_751_bounds :
    (0.266 : ℝ) < primRootDensity 751 ∧ primRootDensity 751 < 0.267 := by
  rw [primRootDensity_751]
  norm_num

/-- When `1 / 3 ≤ η < 1 / 2`, the asymptotic density `1 / (2 - η)` of `1`s is at least `3 / 5`. -/
theorem three_fifths_le_inv_two_sub {η : ℝ} (h1 : 1 / 3 ≤ η) (h2 : η < 1 / 2) :
    (3 / 5 : ℝ) ≤ 1 / (2 - η) := by
  have hden : 0 < 2 - η := by linarith
  rw [div_le_div_iff₀ (by norm_num) hden]
  linarith

/-- When `1 / 3 ≤ η < 1 / 2`, the asymptotic density `(1 / (2 - η)) ^ 2` of the pair `11` is at
least `9 / 25`. -/
theorem nine_twentyfifths_le_sq_inv_two_sub {η : ℝ} (h1 : 1 / 3 ≤ η) (h2 : η < 1 / 2) :
    (9 / 25 : ℝ) ≤ (1 / (2 - η)) ^ 2 := by
  have h := three_fifths_le_inv_two_sub h1 h2
  nlinarith

/-- When `1 / 3 ≤ η < 1 / 2`, the asymptotic density `((1 - η) / (2 - η)) ^ 2` of the pair `00`
is at most `4 / 25`. -/
theorem sq_one_sub_div_two_sub_le_four_twentyfifths {η : ℝ} (h1 : 1 / 3 ≤ η) (h2 : η < 1 / 2) :
    ((1 - η) / (2 - η)) ^ 2 ≤ 4 / 25 := by
  have hden : 0 < 2 - η := by linarith
  have hnonneg : 0 ≤ (1 - η) / (2 - η) := div_nonneg (by linarith) hden.le
  have hle : (1 - η) / (2 - η) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  nlinarith

/-- Combined asymptotic imbalance bounds for primitive-root density `η ∈ [1 / 3, 1 / 2)`:
at least `60%` ones, at least `36%` `11` pairs, and at most `16%` `00` pairs. -/
theorem undesirable_density_threshold_bounds {η : ℝ} (h1 : 1 / 3 ≤ η) (h2 : η < 1 / 2) :
    (3 / 5 : ℝ) ≤ 1 / (2 - η) ∧
      (9 / 25 : ℝ) ≤ (1 / (2 - η)) ^ 2 ∧
      ((1 - η) / (2 - η)) ^ 2 ≤ 4 / 25 :=
  ⟨three_fifths_le_inv_two_sub h1 h2,
   nine_twentyfifths_le_sq_inv_two_sub h1 h2,
   sq_one_sub_div_two_sub_le_four_twentyfifths h1 h2⟩

end Papers.arxiv_2105_08003

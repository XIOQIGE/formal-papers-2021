module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Diab, "Development of sieve of
   Eratosthenes and sieve of Sundaram's proof", arXiv:2102.06653,
   https://arxiv.org/abs/2102.06653. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Sieve of Eratosthenes Rules and Odd / Wheel-6 Index Bijections

This module formalizes the foundational Sieve of Eratosthenes elimination bounds, the
set-theoretic and executable array-based Sieve of Eratosthenes up to a bound `N`, and the two
index parameterizations used to eliminate multiples of `2` and of `2` and `3` in advance.

## Main declarations

- `soeFirstMultiple`, `exists_prime_lt_of_dvd_lt_sq`, `not_exists_prime_lt_dvd_sq`:
  the first multiple `R ^ 2` of a prime `R` not shared with any smaller prime.
- `soeLastBound`, `soeLastBound_eq_natFloor_sqrt`, `exists_prime_dvd_le_sqrt_of_not_prime`:
  the sieve cutoff `⌊√N⌋` for prime divisors of composite numbers at most `N`.
- `soeSetPrimes`, `soeSetPrimes_eq_primesLE`, `soeArray`, `soeArrayPrimes`,
  `soeArrayPrimes_eq_primesLE`: correctness of the set-theoretic and array-based Sieve of
  Eratosthenes against `Nat.primesLE N`.
- `oddVal`, `oddIdx`, `oddIdx_eq_intFloor`, `oddVal_prime_iff`:
  the odd-integer bijection `n ↦ 2 * n + 1` and its inverse `p ↦ (p - 1) / 2`.
- `d2Val`, `d2Idx`, `d2IdxNat`, `d2Idx_eq_fdiv`, `d2Val_d2IdxNat_of_coprime_six`,
  `d2Val_prime_iff`: the wheel-6 parameterization `n ↦ 2 * ⌊(3 * n + 1) / 2⌋ + 1`
  and its ceiling inverse `p ↦ ⌈(p - 2) / 3⌉ = ⌊p / 3⌋`.

## Source correspondence

- Section 1 (`\section{Introduction}`):
  - Eq. (1.1) (`N_f = R^2`): `soeFirstMultiple`, `exists_prime_lt_of_dvd_lt_sq`,
    `not_exists_prime_lt_dvd_sq`.
  - Eq. (1.2) (`R_l = \lfloor \sqrt{N} \rfloor`): `soeLastBound`,
    `soeLastBound_eq_natFloor_sqrt`, `exists_prime_dvd_le_sqrt_of_not_prime`,
    `soeSetPrimes_eq_primesLE`, `soeArrayPrimes_eq_primesLE`.
  - Eq. (1.3) (`2n + 1 = p`): `oddVal`, `oddIdx`, `oddVal_prime_iff`.
  - Eq. (1.4) (`2\lfloor(3n_1+1)/2\rfloor + 1 = p`): `d2Val`, `d2Val_eq_intFloor`,
    `d2Val_prime_iff`.
- Section 4 (`Second development of SOE algorithm (D2SOE)`):
  - Eq. (4.1) (`n_1 = \lceil (p - 2)/3 \rceil`): `d2Idx`, `d2IdxNat`, `d2Idx_eq_fdiv`,
    `d2IdxNat_eq_d2Idx`, `d2IdxNat_d2Val`, `d2Val_d2IdxNat_of_coprime_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_06653

/-! ### Classical Sieve of Eratosthenes Rules -/

/-- The first multiple `R ^ 2` of `R` not divisible by any prime smaller than `R`. -/
@[expose]
def soeFirstMultiple (R : ℕ) : ℕ := R ^ 2

lemma soeFirstMultiple_def (R : ℕ) : soeFirstMultiple R = R ^ 2 := rfl

@[simp]
theorem soeFirstMultiple_zero : soeFirstMultiple 0 = 0 := rfl

@[simp]
theorem soeFirstMultiple_one : soeFirstMultiple 1 = 1 := rfl

/-- Any integer `R > 1` is strictly smaller than `soeFirstMultiple R`. -/
theorem lt_soeFirstMultiple {R : ℕ} (hR : 1 < R) : R < soeFirstMultiple R := by
  rw [soeFirstMultiple_def, sq]
  exact Nat.lt_mul_self_iff.mpr hR

/-- Every proper multiple `m` of a prime `R` strictly below `R ^ 2` is already divisible by
some prime `q < R`. -/
theorem exists_prime_lt_of_dvd_lt_sq {R m : ℕ} (hR : R.Prime) (hm : R < m)
    (hlt : m < soeFirstMultiple R) (hdvd : R ∣ m) :
    ∃ q < R, q.Prime ∧ q ∣ m := by
  rw [soeFirstMultiple_def] at hlt
  obtain ⟨k, rfl⟩ := hdvd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hm
    · simp at hm
    · omega
  have hkR : k < R := by
    rw [sq] at hlt
    exact (Nat.mul_lt_mul_left hR.pos).mp hlt
  refine ⟨k.minFac, lt_of_le_of_lt (Nat.minFac_le (by omega)) hkR,
    Nat.minFac_prime (by omega), dvd_mul_of_dvd_right (Nat.minFac_dvd k) R⟩

/-- Every composite multiple `m ≥ 2` of a prime `R` below `R ^ 2` is divisible by some prime
`q < R`. -/
theorem exists_prime_lt_of_composite_dvd_lt_sq {R m : ℕ} (hR : R.Prime) (hm : 2 ≤ m)
    (hnp : ¬ m.Prime) (hlt : m < soeFirstMultiple R) (hdvd : R ∣ m) :
    ∃ q < R, q.Prime ∧ q ∣ m := by
  have hne : m ≠ R := fun h ↦ hnp (h ▸ hR)
  have hle : R ≤ m := Nat.le_of_dvd (by omega) hdvd
  exact exists_prime_lt_of_dvd_lt_sq hR (lt_of_le_of_ne hle hne.symm) hlt hdvd

/-- No prime strictly smaller than `R` divides `soeFirstMultiple R = R ^ 2`. -/
theorem not_exists_prime_lt_dvd_sq {R : ℕ} (hR : R.Prime) :
    ¬ ∃ q < R, q.Prime ∧ q ∣ soeFirstMultiple R := by
  rw [soeFirstMultiple_def]
  rintro ⟨q, hqR, hq, hdvd⟩
  rcases hR.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd) with rfl | rfl
  · exact Nat.not_prime_one hq
  · exact hqR.false

/-- The upper bound `Nat.sqrt N` on prime factors to sieve up to `N`. -/
@[expose]
def soeLastBound (N : ℕ) : ℕ := Nat.sqrt N

lemma soeLastBound_def (N : ℕ) : soeLastBound N = Nat.sqrt N := rfl

@[simp]
theorem soeLastBound_zero : soeLastBound 0 = 0 := rfl

@[simp]
theorem soeLastBound_one : soeLastBound 1 = 1 := rfl

/-- The square of `soeLastBound N` is at most `N`. -/
theorem soeLastBound_sq_le (N : ℕ) : soeLastBound N ^ 2 ≤ N :=
  Nat.sqrt_le' N

/-- `N` is strictly less than `(soeLastBound N + 1) ^ 2`. -/
theorem lt_succ_soeLastBound_sq (N : ℕ) : N < (soeLastBound N + 1) ^ 2 :=
  Nat.lt_succ_sqrt' N

/-- `soeLastBound N` is at most `N`. -/
theorem soeLastBound_le_self (N : ℕ) : soeLastBound N ≤ N :=
  Nat.sqrt_le_self N

/-- `soeLastBound N` agrees with the real floor `⌊√N⌋`. -/
theorem soeLastBound_eq_natFloor_sqrt (N : ℕ) :
    soeLastBound N = Nat.floor (Real.sqrt (N : ℝ)) := by
  rw [eq_comm, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · calc
      ((soeLastBound N : ℕ) : ℝ) = Real.sqrt (((soeLastBound N : ℕ) : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (N : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast soeLastBound_sq_le N
  · calc
      Real.sqrt (N : ℝ) < Real.sqrt ((((soeLastBound N + 1 : ℕ) : ℝ)) ^ 2) := by
        apply Real.sqrt_lt_sqrt (Nat.cast_nonneg N)
        exact_mod_cast lt_succ_soeLastBound_sq N
      _ = ((soeLastBound N + 1 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      _ = (soeLastBound N : ℝ) + 1 := by push_cast; ring

/-- Every composite integer `c` with `2 ≤ c ≤ N` has a prime divisor `p ≤ soeLastBound N`. -/
theorem exists_prime_dvd_le_sqrt_of_not_prime {c N : ℕ} (hc : 2 ≤ c) (hcN : c ≤ N)
    (hnp : ¬ c.Prime) :
    ∃ p ≤ soeLastBound N, p.Prime ∧ p ∣ c := by
  refine ⟨c.minFac, ?_, Nat.minFac_prime (by omega), Nat.minFac_dvd c⟩
  rw [soeLastBound_def, Nat.le_sqrt']
  exact (Nat.minFac_sq_le_self (by omega) hnp).trans hcN

/-! ### Set-Theoretic and Array-Based Sieve of Eratosthenes -/

private lemma not_prime_sq_add_mul {p t : ℕ} (hp : p.Prime) : ¬ (p ^ 2 + t * p).Prime := by
  have heq : p ^ 2 + t * p = p * (p + t) := by ring
  rw [heq]
  have hp1 : p ≠ 1 := hp.ne_one
  have hpt1 : p + t ≠ 1 := by
    have := hp.two_le
    omega
  exact Nat.not_prime_mul hp1 hpt1

private lemma composite_factorization_le_sqrt {m N : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    (hnp : ¬ m.Prime) :
    ∃ p ≤ soeLastBound N, p.Prime ∧ ∃ t ≤ N, m = p ^ 2 + t * p := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_le : p ≤ soeLastBound N := by
    rw [soeLastBound_def, Nat.le_sqrt']
    exact (Nat.minFac_sq_le_self (by omega) hnp).trans hmN
  have hp_div : p ≤ m / p := Nat.minFac_le_div (by omega) hnp
  let t := m / p - p
  have htN : t ≤ N := (Nat.sub_le _ _).trans ((Nat.div_le_self m p).trans hmN)
  have hm_eq : m = p ^ 2 + t * p := by
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hsum : p + t = m / p := Nat.add_sub_of_le hp_div
    calc
      m = p * (p + t) := by rw [hsum, hmul]
      _ = p ^ 2 + t * p := by ring
  exact ⟨p, hp_le, hp, t, htN, hm_eq⟩

/-- The set-theoretic Sieve of Eratosthenes on `[2, N]`, removing all multiples of the form
`p ^ 2 + t * p` for primes `p ≤ soeLastBound N`. -/
@[expose]
def soeSetPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun m ↦
    ¬ ∃ p ≤ soeLastBound N, p.Prime ∧ ∃ t ≤ N, m = p ^ 2 + t * p

lemma soeSetPrimes_def (N : ℕ) :
    soeSetPrimes N =
      (Finset.Icc 2 N).filter fun m ↦
        ¬ ∃ p ≤ soeLastBound N, p.Prime ∧ ∃ t ≤ N, m = p ^ 2 + t * p := rfl

@[simp]
theorem mem_soeSetPrimes {N m : ℕ} :
    m ∈ soeSetPrimes N ↔
      2 ≤ m ∧ m ≤ N ∧ ¬ ∃ p ≤ soeLastBound N, p.Prime ∧ ∃ t ≤ N, m = p ^ 2 + t * p := by
  simp [soeSetPrimes_def, and_assoc]

/-- The set-theoretic Sieve of Eratosthenes equals `Nat.primesLE N`. -/
theorem soeSetPrimes_eq_primesLE (N : ℕ) : soeSetPrimes N = Nat.primesLE N := by
  ext m
  rw [mem_soeSetPrimes, Nat.mem_primesLE]
  constructor
  · rintro ⟨hm2, hmN, hnot⟩
    refine ⟨hmN, ?_⟩
    by_contra hnp
    exact hnot (composite_factorization_le_sqrt hm2 hmN hnp)
  · rintro ⟨hmN, hmp⟩
    refine ⟨hmp.two_le, hmN, ?_⟩
    rintro ⟨p, _, hp, t, _, rfl⟩
    exact not_prime_sq_add_mul hp hmp

private def soeInit (N : ℕ) : Array Bool :=
  ((Array.replicate (N + 1) false).setIfInBounds 0 true).setIfInBounds 1 true

private def soeStep (N : ℕ) (a : Array Bool) (p : ℕ) : Array Bool :=
  if 2 ≤ p ∧ !a.getD p true then
    (List.range ((N - p ^ 2) / p + 1)).foldl
      (fun b t ↦ b.setIfInBounds (p ^ 2 + t * p) true) a
  else a

private def soePrefix (N k : ℕ) : Array Bool :=
  (List.range k).foldl (soeStep N) (soeInit N)

private lemma size_foldl_setIfInBounds {α : Type*} (xs : List α) (f : α → ℕ)
    (arr : Array Bool) :
    (xs.foldl (fun a x ↦ a.setIfInBounds (f x) true) arr).size = arr.size := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Array.size_setIfInBounds]

private lemma getElem_foldl_setIfInBounds {α : Type*} (xs : List α) (f : α → ℕ)
    (arr : Array Bool) (j : ℕ) (hj : j < arr.size) :
    (xs.foldl (fun a x ↦ a.setIfInBounds (f x) true) arr)[j]'(by
        rw [size_foldl_setIfInBounds]; exact hj) =
      (arr[j] || decide (∃ x ∈ xs, f x = j)) := by
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih =>
    have hj' : j < (arr.setIfInBounds (f x) true).size := by
      rw [Array.size_setIfInBounds]; exact hj
    simp only [List.foldl_cons, ih (arr.setIfInBounds (f x) true) hj',
      Array.getElem_setIfInBounds hj, List.mem_cons, exists_eq_or_imp]
    by_cases hfx : f x = j <;> by_cases hex : ∃ y ∈ xs, f y = j <;> simp [hfx, hex]

private lemma size_soeInit (N : ℕ) : (soeInit N).size = N + 1 := by
  simp [soeInit]

private lemma getElem_soeInit (N j : ℕ) (hj : j < N + 1) :
    (soeInit N)[j]'(by rw [size_soeInit]; exact hj) = decide (j < 2) := by
  have hj0 : j < (Array.replicate (N + 1) false).size := by simp [hj]
  have hj1 : j < ((Array.replicate (N + 1) false).setIfInBounds 0 true).size := by
    simp [hj]
  simp only [soeInit, Array.getElem_setIfInBounds hj1, Array.getElem_setIfInBounds hj0,
    Array.getElem_replicate]
  by_cases h1 : 1 = j
  · subst h1; simp
  · by_cases h0 : 0 = j
    · subst h0; simp
    · simp only [h1, h0, ↓reduceIte]
      exact (decide_eq_false (by omega)).symm

private lemma size_soeStep (N : ℕ) (a : Array Bool) (p : ℕ) :
    (soeStep N a p).size = a.size := by
  by_cases h : 2 ≤ p ∧ !a.getD p true
  · have hstep : soeStep N a p =
        (List.range ((N - p ^ 2) / p + 1)).foldl
          (fun b t ↦ b.setIfInBounds (p ^ 2 + t * p) true) a := by
      rw [soeStep]; split_ifs; rfl
    rw [hstep]
    exact size_foldl_setIfInBounds _ _ a
  · have hstep : soeStep N a p = a := by rw [soeStep]; split_ifs; rfl
    rw [hstep]

private lemma getElem_soeStep (N : ℕ) (a : Array Bool) (p j : ℕ) (hj : j < a.size) :
    (soeStep N a p)[j]'(by rw [size_soeStep]; exact hj) =
      if 2 ≤ p ∧ !a.getD p true then
        (a[j] || decide (∃ t < (N - p ^ 2) / p + 1, p ^ 2 + t * p = j))
      else a[j] := by
  by_cases h : 2 ≤ p ∧ !a.getD p true
  · have hstep : soeStep N a p =
        (List.range ((N - p ^ 2) / p + 1)).foldl
          (fun b t ↦ b.setIfInBounds (p ^ 2 + t * p) true) a := by
      rw [soeStep]; split_ifs; rfl
    have hrhs :
        (if 2 ≤ p ∧ !a.getD p true then
          (a[j] || decide (∃ t < (N - p ^ 2) / p + 1, p ^ 2 + t * p = j))
        else a[j]) =
          (a[j] || decide (∃ t < (N - p ^ 2) / p + 1, p ^ 2 + t * p = j)) := by
      split_ifs; rfl
    rw [hrhs]
    simp only [hstep]
    rw [getElem_foldl_setIfInBounds _ _ a j hj]
    simp only [List.mem_range]
  · have hstep : soeStep N a p = a := by rw [soeStep]; split_ifs; rfl
    have hrhs :
        (if 2 ≤ p ∧ !a.getD p true then
          (a[j] || decide (∃ t < (N - p ^ 2) / p + 1, p ^ 2 + t * p = j))
        else a[j]) = a[j] := by
      split_ifs; rfl
    rw [hrhs]
    simp only [hstep]

private lemma size_soePrefix (N k : ℕ) : (soePrefix N k).size = N + 1 := by
  induction k with
  | zero => simp [soePrefix, size_soeInit]
  | succ k ih =>
    simp only [soePrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [size_soeStep]
    exact ih

private lemma getElem_soePrefix_iff (N k : ℕ) (hk : k ≤ soeLastBound N + 1) :
    ∀ (j : ℕ) (hj : j ≤ N),
      (soePrefix N k)[j]'(by rw [size_soePrefix]; omega) = true ↔
        j < 2 ∨ ∃ p < k, p.Prime ∧ ∃ t, j = p ^ 2 + t * p := by
  induction k with
  | zero =>
    intro j hj
    have hj' : j < N + 1 := by omega
    simp only [soePrefix, List.range_zero, List.foldl_nil, getElem_soeInit N j hj',
      decide_eq_true_eq, Nat.not_lt_zero, false_and, exists_false, or_false]
  | succ k ih =>
    have hk_le : k ≤ soeLastBound N := by omega
    have hk_le' : k ≤ soeLastBound N + 1 := Nat.le_succ_of_le hk_le
    have hkN : k ≤ N := hk_le.trans (soeLastBound_le_self N)
    have hk_size : k < (soePrefix N k).size := by rw [size_soePrefix]; omega
    have hgetD : (soePrefix N k).getD k true = (soePrefix N k)[k]'hk_size :=
      (Array.getElem_eq_getD true).symm
    have hcond : (2 ≤ k ∧ !(soePrefix N k).getD k true) ↔ k.Prime := by
      rw [hgetD]
      constructor
      · rintro ⟨hk2, hfalse⟩
        by_contra hnp
        obtain ⟨p, hp_le, hp, t, _, hkeq⟩ :=
          composite_factorization_le_sqrt hk2 (le_refl k) hnp
        have hp_lt : p < k := by
          have hp2 : p ^ 2 ≤ k := by
            rw [soeLastBound_def, Nat.le_sqrt'] at hp_le
            exact hp_le
          have hp_lt_sq : p < p ^ 2 := by
            rw [sq]
            exact Nat.lt_mul_self_iff.mpr hp.one_lt
          exact lt_of_lt_of_le hp_lt_sq hp2
        have htrue : (soePrefix N k)[k]'hk_size = true :=
          (ih hk_le' k hkN).mpr (Or.inr ⟨p, hp_lt, hp, t, hkeq⟩)
        rw [htrue] at hfalse
        contradiction
      · intro hkp
        refine ⟨hkp.two_le, ?_⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro htrue
        rcases (ih hk_le' k hkN).mp htrue with hk2 | ⟨p, _, hp, t, hkeq⟩
        · have := hkp.two_le; omega
        · rw [hkeq] at hkp
          exact not_prime_sq_add_mul hp hkp
    intro j hj
    have hj_size : j < (soePrefix N k).size := by rw [size_soePrefix]; omega
    have hstep_eq :
        (soePrefix N (k + 1))[j]'(by rw [size_soePrefix]; omega) =
          (soeStep N (soePrefix N k) k)[j]'(by rw [size_soeStep]; exact hj_size) := by
      simp only [soePrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep_eq, getElem_soeStep N (soePrefix N k) k j hj_size]
    by_cases hkp : k.Prime
    · have hcond_true : 2 ≤ k ∧ !(soePrefix N k).getD k true := hcond.mpr hkp
      simp only [hcond_true, and_self, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      rw [ih hk_le' j hj]
      have hk_sq : k ^ 2 ≤ N := (Nat.pow_le_pow_left hk_le 2).trans (soeLastBound_sq_le N)
      have hk_pos : 0 < k := hkp.pos
      have hrange_iff :
          (∃ t < (N - k ^ 2) / k + 1, k ^ 2 + t * k = j) ↔ ∃ t, j = k ^ 2 + t * k := by
        constructor
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩
          refine ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk_pos).mpr ?_), rfl⟩
          omega
      rw [hrange_iff]
      constructor
      · rintro ((hj2 | ⟨p, hpk, hp, t, rfl⟩) | ⟨t, rfl⟩)
        · exact Or.inl hj2
        · exact Or.inr ⟨p, Nat.lt_succ_of_lt hpk, hp, t, rfl⟩
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hkp, t, rfl⟩
      · rintro (hj2 | ⟨p, hpk, hp, t, rfl⟩)
        · exact Or.inl (Or.inl hj2)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hpk with hlt | rfl
          · exact Or.inl (Or.inr ⟨p, hlt, hp, t, rfl⟩)
          · exact Or.inr ⟨t, rfl⟩
    · have hcond_false : ¬ (2 ≤ k ∧ !(soePrefix N k).getD k true) := mt hcond.mp hkp
      simp only [hcond_false, ↓reduceIte]
      rw [ih hk_le' j hj]
      constructor
      · rintro (hj2 | ⟨p, hpk, hp, t, rfl⟩)
        · exact Or.inl hj2
        · exact Or.inr ⟨p, Nat.lt_succ_of_lt hpk, hp, t, rfl⟩
      · rintro (hj2 | ⟨p, hpk, hp, t, rfl⟩)
        · exact Or.inl hj2
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hpk with hlt | rfl
          · exact Or.inr ⟨p, hlt, hp, t, rfl⟩
          · exact absurd hp hkp

/-- Executable boolean array for the Sieve of Eratosthenes on `{0, ..., N}`, where `false`
indicates a prime and `true` indicates `0`, `1`, or a composite number. -/
@[expose]
def soeArray (N : ℕ) : Array Bool :=
  let init := ((Array.replicate (N + 1) false).setIfInBounds 0 true).setIfInBounds 1 true
  (List.range (soeLastBound N + 1)).foldl
    (fun a p ↦
      if 2 ≤ p ∧ !a.getD p true then
        (List.range ((N - p ^ 2) / p + 1)).foldl
          (fun b t ↦ b.setIfInBounds (p ^ 2 + t * p) true) a
      else a)
    init

lemma soeArray_def (N : ℕ) :
    soeArray N =
      let init := ((Array.replicate (N + 1) false).setIfInBounds 0 true).setIfInBounds 1 true
      (List.range (soeLastBound N + 1)).foldl
        (fun a p ↦
          if 2 ≤ p ∧ !a.getD p true then
            (List.range ((N - p ^ 2) / p + 1)).foldl
              (fun b t ↦ b.setIfInBounds (p ^ 2 + t * p) true) a
          else a)
        init := rfl

private lemma soeArray_eq_soePrefix (N : ℕ) :
    soeArray N = soePrefix N (soeLastBound N + 1) := rfl

@[simp]
theorem soeArray_size (N : ℕ) : (soeArray N).size = N + 1 := by
  rw [soeArray_eq_soePrefix, size_soePrefix]

/-- For every `m ≤ N`, entry `m` of `soeArray N` is `false` if and only if `m` is prime. -/
theorem getElem_soeArray_eq_false_iff {N m : ℕ} (hm : m ≤ N) :
    (soeArray N)[m]'(by rw [soeArray_size]; omega) = false ↔ m.Prime := by
  have hprefix := getElem_soePrefix_iff N (soeLastBound N + 1) (le_refl _) m hm
  have hiff :
      (soeArray N)[m]'(by rw [soeArray_size]; omega) = true ↔
        m < 2 ∨ ∃ p ≤ soeLastBound N, p.Prime ∧ ∃ t, m = p ^ 2 + t * p := by
    simpa only [soeArray_eq_soePrefix, Nat.lt_succ_iff] using hprefix
  constructor
  · intro hfalse
    by_contra hnp
    have htrue : (soeArray N)[m]'(by rw [soeArray_size]; omega) = true := by
      rw [hiff]
      by_cases hm2 : m < 2
      · exact Or.inl hm2
      · obtain ⟨p, hp_le, hp, t, _, hmeq⟩ :=
          composite_factorization_le_sqrt (by omega) hm hnp
        exact Or.inr ⟨p, hp_le, hp, t, hmeq⟩
    rw [htrue] at hfalse
    contradiction
  · intro hmp
    rw [Bool.eq_false_iff]
    intro htrue
    rcases hiff.mp htrue with hm2 | ⟨p, _, hp, t, hmeq⟩
    · have := hmp.two_le; omega
    · rw [hmeq] at hmp
      exact not_prime_sq_add_mul hp hmp

/-- The finset of primes up to `N` extracted from `soeArray N`. -/
@[expose]
def soeArrayPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun m ↦ !(soeArray N).getD m true

lemma soeArrayPrimes_def (N : ℕ) :
    soeArrayPrimes N = (Finset.Icc 2 N).filter fun m ↦ !(soeArray N).getD m true := rfl

@[simp]
theorem mem_soeArrayPrimes {N m : ℕ} :
    m ∈ soeArrayPrimes N ↔ 2 ≤ m ∧ m ≤ N ∧ (soeArray N).getD m true = false := by
  simp [soeArrayPrimes_def, and_assoc]

/-- The executable array-based Sieve of Eratosthenes equals `Nat.primesLE N`. -/
theorem soeArrayPrimes_eq_primesLE (N : ℕ) : soeArrayPrimes N = Nat.primesLE N := by
  ext m
  rw [mem_soeArrayPrimes, Nat.mem_primesLE]
  constructor
  · rintro ⟨hm2, hmN, hgetD⟩
    have hm_size : m < (soeArray N).size := by rw [soeArray_size]; omega
    have hfalse : (soeArray N)[m]'hm_size = false := by
      rwa [Array.getElem_eq_getD true]
    exact ⟨hmN, (getElem_soeArray_eq_false_iff hmN).mp hfalse⟩
  · rintro ⟨hmN, hmp⟩
    have hm_size : m < (soeArray N).size := by rw [soeArray_size]; omega
    have hfalse : (soeArray N)[m]'hm_size = false :=
      (getElem_soeArray_eq_false_iff hmN).mpr hmp
    refine ⟨hmp.two_le, hmN, ?_⟩
    rwa [← Array.getElem_eq_getD true]

/-! ### Odd-Integer Parameterization -/

/-- The odd-integer parameterization `n ↦ 2 * n + 1`. -/
@[expose]
def oddVal (n : ℕ) : ℕ := 2 * n + 1

lemma oddVal_def (n : ℕ) : oddVal n = 2 * n + 1 := rfl

@[simp]
theorem oddVal_zero : oddVal 0 = 1 := rfl

/-- `oddVal` is strictly monotone. -/
theorem oddVal_strictMono : StrictMono oddVal := by
  intro a b hab
  simp only [oddVal_def]
  omega

/-- `oddVal` is injective. -/
theorem oddVal_injective : Function.Injective oddVal :=
  oddVal_strictMono.injective

@[simp]
theorem oddVal_inj {m n : ℕ} : oddVal m = oddVal n ↔ m = n :=
  oddVal_injective.eq_iff

/-- Every value of `oddVal` is odd. -/
theorem oddVal_odd (n : ℕ) : Odd (oddVal n) :=
  ⟨n, rfl⟩

/-- For `n > 0`, `oddVal n ≥ 3`. -/
theorem oddVal_ge_three_of_pos {n : ℕ} (hn : 0 < n) : 3 ≤ oddVal n := by
  simp only [oddVal_def]
  omega

/-- Product identity `oddVal i * oddVal j = oddVal (i + j + 2 * i * j)`. -/
theorem oddVal_mul_oddVal (i j : ℕ) : oddVal i * oddVal j = oddVal (i + j + 2 * i * j) := by
  simp only [oddVal_def]
  ring

/-- The inverse index map `p ↦ (p - 1) / 2` for odd integers. -/
@[expose]
def oddIdx (p : ℕ) : ℕ := (p - 1) / 2

lemma oddIdx_def (p : ℕ) : oddIdx p = (p - 1) / 2 := rfl

@[simp]
theorem oddIdx_zero : oddIdx 0 = 0 := rfl

@[simp]
theorem oddIdx_one : oddIdx 1 = 0 := rfl

@[simp]
theorem oddIdx_oddVal (n : ℕ) : oddIdx (oddVal n) = n := by
  simp only [oddIdx_def, oddVal_def]
  omega

/-- `oddVal` is a left inverse to `oddIdx` on odd natural numbers. -/
theorem oddVal_oddIdx_of_odd {p : ℕ} (hp : Odd p) : oddVal (oddIdx p) = p := by
  obtain ⟨k, rfl⟩ := hp
  simp only [oddVal_def, oddIdx_def]
  omega

/-- For every `p ≥ 1`, `(oddIdx p : ℤ)` equals the real floor `⌊(p - 1) / 2⌋`. -/
theorem oddIdx_eq_intFloor {p : ℕ} (hp : 1 ≤ p) :
    (oddIdx p : ℤ) = Int.floor (((p : ℝ) - 1) / 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  have hreal : (((q + 1 : ℕ) : ℝ) - 1) / 2 = (q : ℝ) / ((2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hreal, Int.floor_div_natCast, Int.floor_natCast]
  simp only [oddIdx_def, Nat.add_sub_cancel]
  norm_cast

/-- Odd primes are precisely the prime values `oddVal n` with `1 ≤ n`. -/
theorem oddVal_prime_iff {p : ℕ} :
    p.Prime ∧ p ≠ 2 ↔ ∃ n, 1 ≤ n ∧ p = oddVal n ∧ (oddVal n).Prime := by
  constructor
  · rintro ⟨hp, hne⟩
    have hodd : Odd p := hp.odd_of_ne_two hne
    have hinv : oddVal (oddIdx p) = p := oddVal_oddIdx_of_odd hodd
    have hn1 : 1 ≤ oddIdx p := by
      by_contra h0
      have h0' : oddIdx p = 0 := by omega
      rw [h0', oddVal_zero] at hinv
      exact hp.ne_one hinv.symm
    exact ⟨oddIdx p, hn1, hinv.symm, hinv.symm ▸ hp⟩
  · rintro ⟨n, hn, rfl, hp⟩
    exact ⟨hp, by have := oddVal_ge_three_of_pos hn; omega⟩

/-! ### Wheel-6 Parameterization and Inverse -/

/-- The wheel-6 parameterization `n ↦ 2 * ((3 * n + 1) / 2) + 1` enumerating positive integers
coprime to `6`. -/
@[expose]
def d2Val (n : ℕ) : ℕ := 2 * ((3 * n + 1) / 2) + 1

lemma d2Val_def (n : ℕ) : d2Val n = 2 * ((3 * n + 1) / 2) + 1 := rfl

@[simp]
theorem d2Val_zero : d2Val 0 = 1 := rfl

/-- Evaluation of `d2Val` at even indices `2 * k`. -/
theorem d2Val_even (k : ℕ) : d2Val (2 * k) = 6 * k + 1 := by
  simp only [d2Val_def]
  omega

/-- Evaluation of `d2Val` at odd indices `2 * k + 1`. -/
theorem d2Val_odd (k : ℕ) : d2Val (2 * k + 1) = 6 * k + 5 := by
  simp only [d2Val_def]
  omega

/-- `(d2Val n : ℤ)` equals `2 * ⌊(3 * n + 1) / 2⌋ + 1`. -/
theorem d2Val_eq_intFloor (n : ℕ) :
    (d2Val n : ℤ) = 2 * Int.floor (((3 : ℝ) * n + 1) / 2) + 1 := by
  have hreal : ((3 : ℝ) * n + 1) / 2 = ((3 * n + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hreal, Int.floor_div_natCast, Int.floor_natCast]
  simp only [d2Val_def]
  norm_cast

/-- `d2Val` is strictly monotone. -/
theorem d2Val_strictMono : StrictMono d2Val := by
  intro a b hab
  simp only [d2Val_def]
  omega

/-- `d2Val` is injective. -/
theorem d2Val_injective : Function.Injective d2Val :=
  d2Val_strictMono.injective

@[simp]
theorem d2Val_inj {m n : ℕ} : d2Val m = d2Val n ↔ m = n :=
  d2Val_injective.eq_iff

/-- No value of `d2Val` is divisible by `2`. -/
theorem d2Val_not_dvd_two (n : ℕ) : ¬ 2 ∣ d2Val n := by
  simp only [d2Val_def]
  omega

/-- No value of `d2Val` is divisible by `3`. -/
theorem d2Val_not_dvd_three (n : ℕ) : ¬ 3 ∣ d2Val n := by
  simp only [d2Val_def]
  omega

/-- For `n > 0`, `d2Val n ≥ 5`. -/
theorem d2Val_ge_five_of_pos {n : ℕ} (hn : 0 < n) : 5 ≤ d2Val n := by
  simp only [d2Val_def]
  omega

/-- Every value of `d2Val` is congruent to `1` or `5` modulo `6`. -/
theorem d2Val_mod_six (n : ℕ) : d2Val n % 6 = 1 ∨ d2Val n % 6 = 5 := by
  simp only [d2Val_def]
  omega

/-- The integer wheel-6 index map `p ↦ ⌈(p - 2) / 3⌉`. -/
@[expose]
noncomputable def d2Idx (p : ℤ) : ℤ := Int.ceil (((p : ℝ) - 2) / 3)

lemma d2Idx_def (p : ℤ) : d2Idx p = Int.ceil (((p : ℝ) - 2) / 3) := rfl

/-- The natural-number wheel-6 index map `p ↦ p / 3`. -/
@[expose]
def d2IdxNat (p : ℕ) : ℕ := p / 3

lemma d2IdxNat_def (p : ℕ) : d2IdxNat p = p / 3 := rfl

@[simp]
theorem d2IdxNat_zero : d2IdxNat 0 = 0 := rfl

@[simp]
theorem d2IdxNat_one : d2IdxNat 1 = 0 := rfl

/-- `d2Idx p` equals Euclidean integer division `p / 3` for all `p : ℤ`. -/
theorem d2Idx_eq_ediv (p : ℤ) : d2Idx p = p / 3 := by
  rw [d2Idx_def, Int.ceil_eq_iff]
  have hdiv : 3 * (p / 3) + p % 3 = p := Int.mul_ediv_add_emod p 3
  have hmod_nonneg : 0 ≤ p % 3 := Int.emod_nonneg p (by norm_num)
  have hmod_lt : p % 3 < 3 := Int.emod_lt_of_pos p (by norm_num)
  have hlo : (3 : ℝ) * ((p / 3 : ℤ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (by omega : 3 * (p / 3) ≤ p)
  have hhi : (p : ℝ) ≤ 3 * ((p / 3 : ℤ) : ℝ) + 2 := by
    exact_mod_cast (by omega : p ≤ 3 * (p / 3) + 2)
  constructor <;> linarith

/-- `d2Idx p` equals floor division `Int.fdiv p 3` for all `p : ℤ`. -/
theorem d2Idx_eq_fdiv (p : ℤ) : d2Idx p = Int.fdiv p 3 := by
  rw [d2Idx_eq_ediv, Int.fdiv_eq_ediv_of_nonneg p (by norm_num)]

@[simp]
theorem d2Idx_zero : d2Idx 0 = 0 := by
  rw [d2Idx_eq_ediv]
  norm_num

@[simp]
theorem d2Idx_one : d2Idx 1 = 0 := by
  rw [d2Idx_eq_ediv]
  norm_num

/-- Lower bound characterization `z ≤ d2Idx p ↔ 3 * z ≤ p`. -/
theorem le_d2Idx_iff {p z : ℤ} : z ≤ d2Idx p ↔ 3 * z ≤ p := by
  rw [d2Idx_eq_ediv, Int.le_ediv_iff_mul_le (by norm_num), mul_comm]

/-- Upper bound characterization `d2Idx p ≤ z ↔ p ≤ 3 * z + 2`. -/
theorem d2Idx_le_iff {p z : ℤ} : d2Idx p ≤ z ↔ p ≤ 3 * z + 2 := by
  rw [d2Idx_eq_ediv]
  omega

/-- `d2IdxNat p` agrees with `d2Idx (p : ℤ)` for all `p : ℕ`. -/
theorem d2IdxNat_eq_d2Idx (p : ℕ) : (d2IdxNat p : ℤ) = d2Idx (p : ℤ) := by
  rw [d2IdxNat_def, d2Idx_eq_ediv]
  norm_cast

@[simp]
theorem d2IdxNat_d2Val (n : ℕ) : d2IdxNat (d2Val n) = n := by
  simp only [d2IdxNat_def, d2Val_def]
  omega

@[simp]
theorem d2Idx_d2Val (n : ℕ) : d2Idx (d2Val n : ℤ) = n := by
  rw [← d2IdxNat_eq_d2Idx, d2IdxNat_d2Val]

/-- A natural number is coprime to `6` if and only if neither `2` nor `3` divides it. -/
theorem coprime_six_iff_not_dvd {p : ℕ} : p.Coprime 6 ↔ ¬ 2 ∣ p ∧ ¬ 3 ∣ p := by
  constructor
  · intro hp
    refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
    · have hc2 : p.Coprime 2 := hp.coprime_dvd_right (by decide : 2 ∣ 6)
      have hdvd : 2 ∣ Nat.gcd p 2 := Nat.dvd_gcd h2 (dvd_refl 2)
      rw [hc2.gcd_eq_one] at hdvd
      omega
    · have hc3 : p.Coprime 3 := hp.coprime_dvd_right (by decide : 3 ∣ 6)
      have hdvd : 3 ∣ Nat.gcd p 3 := Nat.dvd_gcd h3 (dvd_refl 3)
      rw [hc3.gcd_eq_one] at hdvd
      omega
  · rintro ⟨h2, h3⟩
    rw [Nat.coprime_comm]
    refine Nat.coprime_of_dvd fun q hq hq6 hqp ↦ ?_
    have hq_le : q ≤ 6 := Nat.le_of_dvd (by decide) hq6
    interval_cases q <;>
      first | exact absurd hq (by decide) | exact absurd hq6 (by decide) | simp_all

/-- Every value of `d2Val` is coprime to `6`. -/
theorem d2Val_coprime_six (n : ℕ) : (d2Val n).Coprime 6 :=
  coprime_six_iff_not_dvd.mpr ⟨d2Val_not_dvd_two n, d2Val_not_dvd_three n⟩

/-- `d2Val` is a left inverse to `d2IdxNat` on natural numbers not divisible by `2` or `3`. -/
theorem d2Val_d2IdxNat_of_not_dvd {p : ℕ} (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) :
    d2Val (d2IdxNat p) = p := by
  simp only [d2Val_def, d2IdxNat_def]
  omega

/-- `d2Val` is a left inverse to `d2IdxNat` on natural numbers coprime to `6`. -/
theorem d2Val_d2IdxNat_of_coprime_six {p : ℕ} (hp : p.Coprime 6) :
    d2Val (d2IdxNat p) = p := by
  obtain ⟨h2, h3⟩ := coprime_six_iff_not_dvd.mp hp
  exact d2Val_d2IdxNat_of_not_dvd h2 h3

/-- Primes greater than `3` are precisely the prime values `d2Val n` with `1 ≤ n`. -/
theorem d2Val_prime_iff {p : ℕ} :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ↔ ∃ n, 1 ≤ n ∧ p = d2Val n ∧ (d2Val n).Prime := by
  constructor
  · rintro ⟨hp, hne2, hne3⟩
    have h2 : ¬ 2 ∣ p := fun h ↦ by
      rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h2
      · omega
      · exact hne2 h2.symm
    have h3 : ¬ 3 ∣ p := fun h ↦ by
      rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h3
      · omega
      · exact hne3 h3.symm
    have hinv : d2Val (d2IdxNat p) = p := d2Val_d2IdxNat_of_not_dvd h2 h3
    have hn1 : 1 ≤ d2IdxNat p := by
      by_contra h0
      have h0' : d2IdxNat p = 0 := by omega
      rw [h0', d2Val_zero] at hinv
      exact hp.ne_one hinv.symm
    exact ⟨d2IdxNat p, hn1, hinv.symm, hinv.symm ▸ hp⟩
  · rintro ⟨n, hn, rfl, hp⟩
    have hge5 : 5 ≤ d2Val n := d2Val_ge_five_of_pos hn
    exact ⟨hp, by omega, by omega⟩

end Papers.arxiv_2102_06653

end

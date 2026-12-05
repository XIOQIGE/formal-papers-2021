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

public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Square-Prime Numbers: Definitions, Elementary Properties, and Counting Identities

This module develops the foundational predicates, decidability instances, unique-factorization
properties, consecutive-element and gap predicates, explicit small-range enumeration, and exact
prime-counting identities for Square-Prime (SP) numbers (OEIS A228056) studied by Raghavendra N.
Bhat in *Distribution of Square-Prime Numbers* (`arXiv:2109.10238v4`).

A natural number $n$ is *square-prime* (`SquarePrime.IsSquarePrime`) if $n = p a^2$ for a prime
$p$ and an integer $a \ge 2$. Every square-prime number determines its prime factor $p$ and square
root $a$ uniquely (`SquarePrime.mul_sq_inj_of_prime`), yielding exact combinatorial decompositions
of the cumulative counting function `SquarePrime.spCount` and the decimal last-digit counting
functions `SquarePrime.spCountMod10` in terms of `Nat.primeCounting` and
`SquarePrime.primeCountMod10`.

## Main declarations

- **Square-prime predicate and elementary bounds**:
  `SquarePrime.IsSquarePrime`, `SquarePrime.isSquarePrime_def`,
  `SquarePrime.isSquarePrime_iff_exists_mem_Icc_sqrt`,
  `SquarePrime.isSquarePrime_iff_exists_mem_Icc_div`,
  `SquarePrime.instDecidablePredIsSquarePrime`, `SquarePrime.isSquarePrime_mul_sq`,
  `SquarePrime.isSquarePrime_sq_mul`, `SquarePrime.IsSquarePrime.eight_le`,
  `SquarePrime.IsSquarePrime.pos`, `SquarePrime.IsSquarePrime.ne_zero`,
  `SquarePrime.not_isSquarePrime_of_lt_eight`, `SquarePrime.IsSquarePrime.not_prime`,
  `SquarePrime.IsSquarePrime.not_isSquare`, `SquarePrime.isSquarePrime_75`,
  `SquarePrime.isSquarePrime_108`, `SquarePrime.isSquarePrime_45`,
  `SquarePrime.isSquarePrime_8`, `SquarePrime.isSquarePrime_27`,
  `SquarePrime.isSquarePrime_28`.
- **Unique representation and multiplicative non-closure**:
  `SquarePrime.mul_sq_inj_of_prime`, `SquarePrime.not_isSquarePrime_mul`.
- **Infinitude, consecutive square-primes, gaps, and twins**:
  `SquarePrime.infinite_setOf_isSquarePrime`, `SquarePrime.AreConsecutiveSP`,
  `SquarePrime.areConsecutiveSP_def`, `SquarePrime.areConsecutiveSP_iff_Ioo`,
  `SquarePrime.instDecidableRelAreConsecutiveSP`, `SquarePrime.IsSPGap`,
  `SquarePrime.isSPGap_def`, `SquarePrime.isSPGap_iff_exists_add`, `SquarePrime.IsSPGap.pos`,
  `SquarePrime.IsSPGap.exists_prime_mul_sq_add`, `SquarePrime.IsSPTwin`,
  `SquarePrime.isSPTwin_def`, `SquarePrime.instDecidablePredIsSPTwin`,
  `SquarePrime.areConsecutiveSP_succ_iff`, `SquarePrime.IsSPTwin.areConsecutiveSP`,
  `SquarePrime.isSPTwin_27`, `SquarePrime.areConsecutiveSP_27_28`, `SquarePrime.isSPGap_one`.
- **Enumeration of the first 100 square-prime numbers**:
  `SquarePrime.first100SP`, `SquarePrime.first100SP_length`,
  `SquarePrime.first100SP_pairwise_lt`, `SquarePrime.filter_isSquarePrime_Icc_549`,
  `SquarePrime.mem_first100SP_iff`, `SquarePrime.card_isSquarePrime_Icc_549`.
- **Counting functions and exact prime-counting decompositions**:
  `SquarePrime.spCount`, `SquarePrime.spCountLt`, `SquarePrime.spCountLt_succ`,
  `SquarePrime.spCountLt_le_spCount`, `SquarePrime.spCount_le_spCountLt_add_one`,
  `SquarePrime.spCount_mono`, `SquarePrime.spCountLt_mono`, `SquarePrime.spCount_549`,
  `SquarePrime.spCount_eq_sum_Icc_sqrt_primeCounting`,
  `SquarePrime.spCount_eq_sum_primeCounting`, `SquarePrime.spCountMod10`,
  `SquarePrime.spCountMod10Lt`, `SquarePrime.primeCountMod10`,
  `SquarePrime.spCountMod10Lt_succ`, `SquarePrime.spCountMod10_le_spCount`,
  `SquarePrime.spCountMod10_eq_sum_Icc_sqrt`,
  `SquarePrime.spCountMod10_eq_sum_primeCountMod10`,
  `SquarePrime.spCountMod10_eq_sum_four_residues`,
  `SquarePrime.sum_range_ten_spCountMod10`,
  `SquarePrime.sum_coprime_ten_primeCountMod10`,
  `SquarePrime.sum_coprime_ten_spCountMod10`,
  `SquarePrime.sum_coprime_ten_spCountMod10_eq_sum`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.10238v4`):
- Abstract (lines 63–65): definition `SquarePrime.IsSquarePrime` and examples `75`, `108`, `45`.
- Section 2, Item 1 (line 86): `SquarePrime.infinite_setOf_isSquarePrime`.
- Section 2, Item 2 (line 87): `SquarePrime.isSquarePrime_27`, `SquarePrime.isSquarePrime_28`,
  `SquarePrime.isSPTwin_27`, `SquarePrime.areConsecutiveSP_27_28`.
- Section 2, Item 3 (line 88): `SquarePrime.mul_sq_inj_of_prime`,
  `SquarePrime.not_isSquarePrime_mul`.
- Section 2, Item 4 (line 89): `SquarePrime.AreConsecutiveSP`, `SquarePrime.IsSPGap`.
- Section 2, Item 5 (lines 90–91): `SquarePrime.IsSPTwin`, `SquarePrime.areConsecutiveSP_succ_iff`,
  `SquarePrime.isSPGap_one`.
- Section 3 (lines 114–122): `SquarePrime.first100SP`, `SquarePrime.first100SP_length`,
  `SquarePrime.first100SP_pairwise_lt`, `SquarePrime.filter_isSquarePrime_Icc_549`,
  `SquarePrime.card_isSquarePrime_Icc_549`.
- Section 4 (lines 137–138): `SquarePrime.spCount`, `SquarePrime.spCountLt`,
  `SquarePrime.spCount_eq_sum_primeCounting`,
  `SquarePrime.spCount_eq_sum_Icc_sqrt_primeCounting`.
- Section 6 (lines 218–236): `SquarePrime.spCountMod10`, `SquarePrime.spCountMod10Lt`,
  `SquarePrime.primeCountMod10`, `SquarePrime.spCountMod10_eq_sum_primeCountMod10`,
  `SquarePrime.sum_coprime_ten_spCountMod10_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_10238

namespace SquarePrime

/-! ### Square-prime predicate, decidability, and elementary properties -/

/-- A natural number `n` is *square-prime* (OEIS A228056) if `n = p * a ^ 2` for some prime `p`
and natural number `a ≥ 2`. -/
def IsSquarePrime (n : ℕ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ n = p * a ^ 2

lemma isSquarePrime_def (n : ℕ) :
    IsSquarePrime n ↔ ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ n = p * a ^ 2 :=
  Iff.rfl

/-- Bounded witness characterization of `IsSquarePrime`: `n` is square-prime if and only if some
`a ∈ [2, ⌊√n⌋]` has `a ^ 2 ∣ n` with quotient `n / a ^ 2` prime. -/
theorem isSquarePrime_iff_exists_mem_Icc_sqrt (n : ℕ) :
    IsSquarePrime n ↔ ∃ a ∈ Finset.Icc 2 n.sqrt, a ^ 2 ∣ n ∧ (n / a ^ 2).Prime := by
  constructor
  · rintro ⟨p, a, hp, ha, rfl⟩
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt.mpr ?_⟩, dvd_mul_left (a ^ 2) p, ?_⟩
    · have hp1 : 1 ≤ p := hp.one_le
      nlinarith
    · rw [Nat.mul_div_cancel _ (by positivity)]
      exact hp
  · rintro ⟨a, ha, hdvd, hp⟩
    exact ⟨n / a ^ 2, a, hp, (Finset.mem_Icc.mp ha).1, (Nat.div_mul_cancel hdvd).symm⟩

/-- Arithmetic witness bound for `IsSquarePrime`: since `32 * a ≤ 2 * a ^ 2 + 128` for all
`a : ℕ`, any square-prime `n = p * a ^ 2` has `a ∈ [2, n / 32 + 4]`. -/
theorem isSquarePrime_iff_exists_mem_Icc_div (n : ℕ) :
    IsSquarePrime n ↔ ∃ a ∈ Finset.Icc 2 (n / 32 + 4), a ^ 2 ∣ n ∧ (n / a ^ 2).Prime := by
  constructor
  · rintro ⟨p, a, hp, ha, rfl⟩
    have hp2 : 2 * a ^ 2 ≤ p * a ^ 2 := Nat.mul_le_mul_right (a ^ 2) hp.two_le
    have ha_lin : 32 * a ≤ 2 * a ^ 2 + 128 := by
      rcases le_or_gt a 8 with ha8 | ha8
      · obtain ⟨k, hk⟩ : ∃ k, a + k = 8 := ⟨8 - a, by omega⟩
        nlinarith
      · obtain ⟨k, rfl⟩ : ∃ k, a = 8 + k := ⟨a - 8, by omega⟩
        nlinarith
    have hlin : 32 * a ≤ p * a ^ 2 + 128 := le_trans ha_lin (Nat.add_le_add_right hp2 128)
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, dvd_mul_left (a ^ 2) p, ?_⟩
    rw [Nat.mul_div_cancel _ (by positivity)]
    exact hp
  · rintro ⟨a, ha, hdvd, hp⟩
    exact ⟨n / a ^ 2, a, hp, (Finset.mem_Icc.mp ha).1, (Nat.div_mul_cancel hdvd).symm⟩

/-- Computable decidability of `IsSquarePrime` via bounded trial square divisors. -/
instance instDecidablePredIsSquarePrime : DecidablePred IsSquarePrime :=
  fun n ↦ decidable_of_iff
    (∃ a ∈ Finset.Icc 2 (n / 32 + 4), a ^ 2 ∣ n ∧ (n / a ^ 2).Prime)
    (isSquarePrime_iff_exists_mem_Icc_div n).symm

/-- For any prime `p` and `a ≥ 2`, the product `p * a ^ 2` is square-prime. -/
theorem isSquarePrime_mul_sq {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    IsSquarePrime (p * a ^ 2) :=
  ⟨p, a, hp, ha, rfl⟩

/-- Commuted constructor: for `a ≥ 2` and `p` prime, `a ^ 2 * p` is square-prime. -/
theorem isSquarePrime_sq_mul {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) :
    IsSquarePrime (a ^ 2 * p) :=
  mul_comm p (a ^ 2) ▸ isSquarePrime_mul_sq hp ha

/-- Every square-prime number is at least `8 = 2 * 2 ^ 2`. -/
theorem IsSquarePrime.eight_le {n : ℕ} (h : IsSquarePrime n) : 8 ≤ n := by
  rcases h with ⟨p, a, hp, ha, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- Every square-prime number is strictly positive. -/
theorem IsSquarePrime.pos {n : ℕ} (h : IsSquarePrime n) : 0 < n :=
  Nat.lt_of_lt_of_le (by decide : 0 < 8) h.eight_le

/-- Every square-prime number is nonzero. -/
theorem IsSquarePrime.ne_zero {n : ℕ} (h : IsSquarePrime n) : n ≠ 0 :=
  h.pos.ne'

/-- Natural numbers strictly less than `8` are not square-prime. -/
theorem not_isSquarePrime_of_lt_eight {n : ℕ} (hn : n < 8) : ¬ IsSquarePrime n :=
  fun h ↦ (not_le_of_gt hn) h.eight_le

@[simp]
theorem not_isSquarePrime_zero : ¬ IsSquarePrime 0 :=
  not_isSquarePrime_of_lt_eight (by decide)

@[simp]
theorem not_isSquarePrime_one : ¬ IsSquarePrime 1 :=
  not_isSquarePrime_of_lt_eight (by decide)

/-- No square-prime number is prime. -/
theorem IsSquarePrime.not_prime {n : ℕ} (h : IsSquarePrime n) : ¬ n.Prime := by
  rcases h with ⟨p, a, hp, ha, rfl⟩
  exact Nat.not_prime_mul hp.ne_one (by nlinarith)

private lemma factorization_mul_sq_mod_two {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (r : ℕ) :
    (p * a ^ 2).factorization r % 2 = if r = p then 1 else 0 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [Nat.factorization_mul hp.ne_zero ha2, Nat.factorization_pow, hp.factorization]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · omega
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · omega

/-- No square-prime number is a perfect square. -/
theorem IsSquarePrime.not_isSquare {n : ℕ} (h : IsSquarePrime n) : ¬ IsSquare n := by
  rcases h with ⟨p, a, hp, ha, rfl⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hp0 : 0 < p * a ^ 2 := Nat.mul_pos hp.pos (by positivity)
    omega
  have hmod : (p * a ^ 2).factorization p % 2 = (r * r).factorization p % 2 :=
    congr_arg (fun m ↦ m.factorization p % 2) hr
  rw [factorization_mul_sq_mod_two hp (by omega) p, ← sq, Nat.factorization_pow] at hmod
  simp only [↓reduceIte, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.mul_mod_right] at hmod
  omega

/-- `75 = 3 * 5 ^ 2` is square-prime. -/
theorem isSquarePrime_75 : IsSquarePrime 75 := by decide

/-- `108 = 3 * 6 ^ 2` is square-prime. -/
theorem isSquarePrime_108 : IsSquarePrime 108 := by decide

/-- `45 = 5 * 3 ^ 2` is square-prime. -/
theorem isSquarePrime_45 : IsSquarePrime 45 := by decide

/-- `8 = 2 * 2 ^ 2` is the smallest square-prime number. -/
theorem isSquarePrime_8 : IsSquarePrime 8 := by decide

/-- `27 = 3 * 3 ^ 2` is square-prime. -/
theorem isSquarePrime_27 : IsSquarePrime 27 := by decide

/-- `28 = 7 * 2 ^ 2` is square-prime. -/
theorem isSquarePrime_28 : IsSquarePrime 28 := by decide

/-! ### Unique representation and non-closure under multiplication -/

/-- Unique representation of `p * a ^ 2` with `p` prime and `a ≥ 1`: if
`p₁ * a₁ ^ 2 = p₂ * a₂ ^ 2`, then `p₁ = p₂` and `a₁ = a₂`. -/
theorem mul_sq_inj_of_prime {p₁ a₁ p₂ a₂ : ℕ} (hp₁ : p₁.Prime) (ha₁ : 1 ≤ a₁)
    (hp₂ : p₂.Prime) (ha₂ : 1 ≤ a₂) (h : p₁ * a₁ ^ 2 = p₂ * a₂ ^ 2) :
    p₁ = p₂ ∧ a₁ = a₂ := by
  have hp_eq : p₁ = p₂ := by
    have hmod : (p₁ * a₁ ^ 2).factorization p₁ % 2 = (p₂ * a₂ ^ 2).factorization p₁ % 2 :=
      congr_arg (fun m ↦ m.factorization p₁ % 2) h
    rw [factorization_mul_sq_mod_two hp₁ (by omega) p₁,
      factorization_mul_sq_mod_two hp₂ (by omega) p₁] at hmod
    simp only [↓reduceIte] at hmod
    split_ifs at hmod with hp12
    exact hp12
  subst hp_eq
  refine ⟨rfl, ?_⟩
  have hsq : a₁ ^ 2 = a₂ ^ 2 := Nat.eq_of_mul_eq_mul_left hp₁.pos h
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- The product of any two square-prime numbers is never square-prime. -/
theorem not_isSquarePrime_mul {m n : ℕ} (hm : IsSquarePrime m) (hn : IsSquarePrime n) :
    ¬ IsSquarePrime (m * n) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hn0 : n ≠ 0 := hn.ne_zero
  rcases hm with ⟨p₁, a₁, hp₁, ha₁, rfl⟩
  rcases hn with ⟨p₂, a₂, hp₂, ha₂, rfl⟩
  rintro ⟨q, c, hq, hc, heq⟩
  have hmod : ∀ r : ℕ,
      ((if r = p₁ then 1 else 0) + (if r = p₂ then 1 else 0)) % 2 = if r = q then 1 else 0 := by
    intro r
    have hr : (p₁ * a₁ ^ 2 * (p₂ * a₂ ^ 2)).factorization r % 2 =
        (q * c ^ 2).factorization r % 2 :=
      congr_arg (fun k ↦ k.factorization r % 2) heq
    rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, Nat.add_mod,
      factorization_mul_sq_mod_two hp₁ (by omega) r,
      factorization_mul_sq_mod_two hp₂ (by omega) r,
      factorization_mul_sq_mod_two hq (by omega) r] at hr
    exact hr
  have h1 := hmod p₁
  have h2 := hmod p₂
  have h3 := hmod q
  split_ifs at h1 h2 h3 <;> omega

/-! ### Infinitude, consecutive square-primes, gaps, and twins -/

/-- There are infinitely many square-prime numbers. -/
theorem infinite_setOf_isSquarePrime : {n : ℕ | IsSquarePrime n}.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ 2 * (k + 2) ^ 2) ?_).mono ?_
  · intro k₁ k₂ hk
    have hsq : (k₁ + 2) ^ 2 = (k₂ + 2) ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk
    have hadd : k₁ + 2 = k₂ + 2 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    omega
  · rintro _ ⟨k, rfl⟩
    exact isSquarePrime_mul_sq Nat.prime_two (by omega)

/-- Two natural numbers `m` and `n` are *consecutive square-prime numbers* if both are
square-prime, `m < n`, and no `k` strictly between `m` and `n` is square-prime. -/
def AreConsecutiveSP (m n : ℕ) : Prop :=
  IsSquarePrime m ∧ IsSquarePrime n ∧ m < n ∧ ∀ k : ℕ, m < k → k < n → ¬ IsSquarePrime k

lemma areConsecutiveSP_def (m n : ℕ) :
    AreConsecutiveSP m n ↔
      IsSquarePrime m ∧ IsSquarePrime n ∧ m < n ∧ ∀ k : ℕ, m < k → k < n → ¬ IsSquarePrime k :=
  Iff.rfl

/-- The first member of a consecutive square-prime pair is square-prime. -/
theorem AreConsecutiveSP.left {m n : ℕ} (h : AreConsecutiveSP m n) : IsSquarePrime m := h.1

/-- The second member of a consecutive square-prime pair is square-prime. -/
theorem AreConsecutiveSP.right {m n : ℕ} (h : AreConsecutiveSP m n) : IsSquarePrime n := h.2.1

/-- Consecutive square-prime pairs are strictly ordered (`m < n`). -/
theorem AreConsecutiveSP.lt {m n : ℕ} (h : AreConsecutiveSP m n) : m < n := h.2.2.1

/-- No integer strictly between consecutive square-prime numbers `m` and `n` is square-prime. -/
theorem AreConsecutiveSP.not_isSquarePrime_between {m n k : ℕ} (h : AreConsecutiveSP m n)
    (hmk : m < k) (hkn : k < n) : ¬ IsSquarePrime k :=
  h.2.2.2 k hmk hkn

/-- Characterization of `AreConsecutiveSP m n` over the finite open interval `Finset.Ioo m n`. -/
theorem areConsecutiveSP_iff_Ioo (m n : ℕ) :
    AreConsecutiveSP m n ↔
      IsSquarePrime m ∧ IsSquarePrime n ∧ m < n ∧ ∀ k ∈ Finset.Ioo m n, ¬ IsSquarePrime k := by
  simp only [AreConsecutiveSP, Finset.mem_Ioo, and_imp]

/-- Computable decidability of `AreConsecutiveSP`. -/
instance instDecidableRelAreConsecutiveSP : DecidableRel AreConsecutiveSP :=
  fun m n ↦ decidable_of_iff
    (IsSquarePrime m ∧ IsSquarePrime n ∧ m < n ∧ ∀ k ∈ Finset.Ioo m n, ¬ IsSquarePrime k)
    (areConsecutiveSP_iff_Ioo m n).symm

/-- A natural number `g` is a *square-prime gap* (`IsSPGap g`) if `g = n - m` for some pair of
consecutive square-prime numbers `m < n`. -/
def IsSPGap (g : ℕ) : Prop :=
  ∃ m n : ℕ, AreConsecutiveSP m n ∧ n - m = g

lemma isSPGap_def (g : ℕ) :
    IsSPGap g ↔ ∃ m n : ℕ, AreConsecutiveSP m n ∧ n - m = g :=
  Iff.rfl

/-- Additive characterization of `IsSPGap`: `g` is a square-prime gap if and only if `m` and
`m + g` are consecutive square-prime numbers for some `m`. -/
theorem isSPGap_iff_exists_add {g : ℕ} :
    IsSPGap g ↔ ∃ m : ℕ, AreConsecutiveSP m (m + g) := by
  constructor
  · rintro ⟨m, n, hmn, rfl⟩
    have hlt : m < n := hmn.lt
    exact ⟨m, by rwa [Nat.add_sub_of_le hlt.le]⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, m + g, hm, Nat.add_sub_cancel_left m g⟩

/-- Every square-prime gap is strictly positive. -/
theorem IsSPGap.pos {g : ℕ} (hg : IsSPGap g) : 0 < g := by
  rcases hg with ⟨m, n, hmn, rfl⟩
  have hlt : m < n := hmn.lt
  omega

/-- Unpacking a square-prime gap `g` into primes `p₁, p₂` and bases `a₁, a₂ ≥ 2` satisfying
`p₂ * a₂ ^ 2 + g = p₁ * a₁ ^ 2`. -/
theorem IsSPGap.exists_prime_mul_sq_add {g : ℕ} (hg : IsSPGap g) :
    ∃ p₁ a₁ p₂ a₂ : ℕ,
      p₁.Prime ∧ 2 ≤ a₁ ∧ p₂.Prime ∧ 2 ≤ a₂ ∧ p₂ * a₂ ^ 2 + g = p₁ * a₁ ^ 2 := by
  rcases isSPGap_iff_exists_add.mp hg with ⟨m, hm⟩
  rcases hm.left with ⟨p₂, a₂, hp₂, ha₂, rfl⟩
  rcases hm.right with ⟨p₁, a₁, hp₁, ha₁, heq⟩
  exact ⟨p₁, a₁, p₂, a₂, hp₁, ha₁, hp₂, ha₂, heq⟩

/-- A natural number `n` starts a *square-prime twin* pair (`n`, `n + 1`) if both `n` and `n + 1`
are square-prime. -/
def IsSPTwin (n : ℕ) : Prop :=
  IsSquarePrime n ∧ IsSquarePrime (n + 1)

lemma isSPTwin_def (n : ℕ) :
    IsSPTwin n ↔ IsSquarePrime n ∧ IsSquarePrime (n + 1) :=
  Iff.rfl

/-- If `IsSPTwin n`, then `n` is square-prime. -/
theorem IsSPTwin.left {n : ℕ} (h : IsSPTwin n) : IsSquarePrime n := h.1

/-- If `IsSPTwin n`, then `n + 1` is square-prime. -/
theorem IsSPTwin.right {n : ℕ} (h : IsSPTwin n) : IsSquarePrime (n + 1) := h.2

/-- Computable decidability of `IsSPTwin`. -/
instance instDecidablePredIsSPTwin : DecidablePred IsSPTwin :=
  fun n ↦ decidable_of_iff (IsSquarePrime n ∧ IsSquarePrime (n + 1)) (isSPTwin_def n).symm

/-- Adjacent natural numbers `n` and `n + 1` are consecutive square-prime numbers if and only if
`n` starts a square-prime twin pair. -/
theorem areConsecutiveSP_succ_iff {n : ℕ} :
    AreConsecutiveSP n (n + 1) ↔ IsSPTwin n := by
  rw [areConsecutiveSP_def, isSPTwin_def]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Nat.lt_succ_self n, ?_⟩⟩
  intro k hnk hksucc
  omega

/-- Every square-prime twin `(n, n + 1)` forms a consecutive square-prime pair. -/
theorem IsSPTwin.areConsecutiveSP {n : ℕ} (h : IsSPTwin n) : AreConsecutiveSP n (n + 1) :=
  areConsecutiveSP_succ_iff.mpr h

/-- `(27, 28)` is a square-prime twin pair (`27 = 3 * 3 ^ 2` and `28 = 7 * 2 ^ 2`). -/
theorem isSPTwin_27 : IsSPTwin 27 := by decide

/-- `27` and `28` are consecutive square-prime numbers. -/
theorem areConsecutiveSP_27_28 : AreConsecutiveSP 27 28 :=
  isSPTwin_27.areConsecutiveSP

/-- `1` occurs as a square-prime gap, witnessed by `(27, 28)`. -/
theorem isSPGap_one : IsSPGap 1 :=
  isSPGap_iff_exists_add.mpr ⟨27, areConsecutiveSP_27_28⟩

/-! ### Explicit enumeration of the first 100 square-prime numbers -/

/-- The ordered list of the first `100` square-prime numbers (`8` through `549`). -/
def first100SP : List ℕ :=
  [8, 12, 18, 20, 27, 28, 32, 44, 45, 48, 50, 52, 63, 68, 72, 75, 76, 80, 92, 98, 99, 108,
   112, 116, 117, 124, 125, 128, 147, 148, 153, 162, 164, 171, 172, 175, 176, 180,
   188, 192, 200, 207, 208, 212, 236, 242, 243, 244, 245, 252, 261, 268, 272, 275,
   279, 284, 288, 292, 300, 304, 316, 320, 325, 332, 333, 338, 343, 356, 363, 368,
   369, 387, 388, 392, 396, 404, 405, 412, 423, 425, 428, 432, 436, 448, 450, 452,
   464, 468, 475, 477, 496, 500, 507, 508, 512, 524, 531, 539, 548, 549]

private def first100SPChunk1 : List ℕ :=
  [8, 12, 18, 20, 27, 28, 32, 44, 45, 48, 50, 52, 63, 68, 72, 75, 76, 80, 92, 98, 99, 108,
   112, 116, 117, 124, 125, 128, 147, 148, 153, 162, 164, 171, 172, 175, 176, 180]

private def first100SPChunk2 : List ℕ :=
  [188, 192, 200, 207, 208, 212, 236, 242, 243, 244, 245, 252, 261, 268, 272, 275,
   279, 284, 288, 292, 300, 304, 316, 320, 325, 332, 333, 338, 343, 356, 363, 368,
   369]

private def first100SPChunk3 : List ℕ :=
  [387, 388, 392, 396, 404, 405, 412, 423, 425, 428, 432, 436, 448, 450, 452,
   464, 468, 475, 477, 496, 500, 507, 508, 512, 524, 531, 539, 548, 549]

private lemma first100SP_eq_append :
    first100SP = first100SPChunk1 ++ first100SPChunk2 ++ first100SPChunk3 :=
  rfl

private lemma filter_isSquarePrime_Icc_1_185 :
    (Finset.Icc 1 185).filter IsSquarePrime = first100SPChunk1.toFinset := by
  decide

private lemma filter_isSquarePrime_Icc_186_370 :
    (Finset.Icc 186 370).filter IsSquarePrime = first100SPChunk2.toFinset := by
  decide

private lemma filter_isSquarePrime_Icc_371_549 :
    (Finset.Icc 371 549).filter IsSquarePrime = first100SPChunk3.toFinset := by
  decide

/-- The list `first100SP` contains exactly `100` entries. -/
theorem first100SP_length : first100SP.length = 100 :=
  rfl

/-- The list `first100SP` is strictly increasing. -/
theorem first100SP_pairwise_lt : first100SP.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp (by decide)

/-- The square-prime numbers in `[1, 549]` are precisely the entries of `first100SP`. -/
theorem filter_isSquarePrime_Icc_549 :
    (Finset.Icc 1 549).filter IsSquarePrime = first100SP.toFinset := by
  have hIcc : Finset.Icc 1 549 =
      Finset.Icc 1 185 ∪ Finset.Icc 186 370 ∪ Finset.Icc 371 549 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hIcc, Finset.filter_union, Finset.filter_union,
    filter_isSquarePrime_Icc_1_185, filter_isSquarePrime_Icc_186_370,
    filter_isSquarePrime_Icc_371_549, first100SP_eq_append,
    List.toFinset_append, List.toFinset_append]

/-- Membership in `first100SP` is equivalent to being a square-prime number at most `549`. -/
theorem mem_first100SP_iff {n : ℕ} :
    n ∈ first100SP ↔ n ≤ 549 ∧ IsSquarePrime n := by
  rw [← List.mem_toFinset, ← filter_isSquarePrime_Icc_549, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hn⟩, hsp⟩ ↦ ⟨hn, hsp⟩, fun ⟨hn, hsp⟩ ↦ ⟨⟨hsp.pos, hn⟩, hsp⟩⟩

/-- There are exactly `100` square-prime numbers in `[1, 549]`. -/
theorem card_isSquarePrime_Icc_549 :
    ((Finset.Icc 1 549).filter IsSquarePrime).card = 100 := by
  rw [filter_isSquarePrime_Icc_549,
    List.toFinset_card_of_nodup (first100SP_pairwise_lt.imp ne_of_lt),
    first100SP_length]

/-! ### Counting functions and exact prime-counting decompositions -/

/-- Cumulative count of square-prime numbers `m ≤ n`. -/
def spCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter IsSquarePrime).card

/-- Strict count of square-prime numbers `m < n`. -/
def spCountLt (n : ℕ) : ℕ :=
  ((Finset.range n).filter IsSquarePrime).card

lemma spCount_def (n : ℕ) :
    spCount n = ((Finset.Icc 1 n).filter IsSquarePrime).card :=
  rfl

lemma spCountLt_def (n : ℕ) :
    spCountLt n = ((Finset.range n).filter IsSquarePrime).card :=
  rfl

@[simp]
theorem spCount_zero : spCount 0 = 0 :=
  rfl

@[simp]
theorem spCountLt_zero : spCountLt 0 = 0 :=
  rfl

/-- Filtering `Finset.range (n + 1)` by a predicate implying `IsSquarePrime` agrees with filtering
`Finset.Icc 1 n`, since `0` is not square-prime. -/
private lemma filter_range_succ_eq_filter_Icc (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ m, P m → IsSquarePrime m) (n : ℕ) :
    (Finset.range (n + 1)).filter P = (Finset.Icc 1 n).filter P := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  refine ⟨fun ⟨hm, hp⟩ ↦ ⟨⟨(hP m hp).pos, by omega⟩, hp⟩, fun ⟨⟨_, hm⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩

/-- The count of square-prime numbers strictly below `n + 1` equals `spCount n`. -/
theorem spCountLt_succ (n : ℕ) : spCountLt (n + 1) = spCount n := by
  simp only [spCountLt, spCount, filter_range_succ_eq_filter_Icc IsSquarePrime (fun _ h ↦ h)]

/-- `spCount` is monotone on `ℕ`. -/
theorem spCount_mono : Monotone spCount := by
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

/-- `spCountLt` is monotone on `ℕ`. -/
theorem spCountLt_mono : Monotone spCountLt := by
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- The strict count `spCountLt n` is at most the inclusive count `spCount n`. -/
theorem spCountLt_le_spCount (n : ℕ) : spCountLt n ≤ spCount n := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.2.pos, hm.1.le⟩, hm.2⟩

/-- The inclusive count `spCount n` exceeds the strict count `spCountLt n` by at most `1`. -/
theorem spCount_le_spCountLt_add_one (n : ℕ) : spCount n ≤ spCountLt n + 1 := by
  rw [← spCountLt_succ, spCountLt, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hn
  · exact le_of_eq (Finset.card_insert_of_notMem (by simp))
  · exact Nat.le_add_right _ 1

/-- For `n < 8`, there are `0` square-prime numbers at most `n`. -/
theorem spCount_eq_zero_of_lt_eight {n : ℕ} (hn : n < 8) : spCount n = 0 := by
  rw [spCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  exact not_isSquarePrime_of_lt_eight (lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hn)

/-- There are `100` square-prime numbers at most `549`. -/
theorem spCount_549 : spCount 549 = 100 :=
  card_isSquarePrime_Icc_549

/-- General unique-factorization fiber decomposition for square-prime numbers `m ≤ n` satisfying an
additional predicate `P`: filtering `m ∈ [1, n]` by `IsSquarePrime m ∧ P m` bijects with pairs
`(a, p)` where `a ∈ [2, ⌊√n⌋]` and `p ≤ n / a ^ 2` is prime with `P (p * a ^ 2)`. -/
private lemma card_filter_isSquarePrime_and (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun m ↦ IsSquarePrime m ∧ P m)).card =
      ∑ a ∈ Finset.Icc 2 n.sqrt,
        ((Finset.Icc 1 (n / a ^ 2)).filter (fun p ↦ p.Prime ∧ P (p * a ^ 2))).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun ap _ ↦ ap.2 * ap.1 ^ 2) ?_ ?_ ?_
  · rintro ⟨a, p⟩ hap
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hap
    rcases hap with ⟨⟨ha2, _⟩, ⟨hp1, hp_le⟩, hp_prime, hP⟩
    have ha_pos : 0 < a ^ 2 := by positivity
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le ha_pos).mp hp_le⟩,
      ⟨isSquarePrime_mul_sq hp_prime ha2, hP⟩⟩
  · rintro ⟨a₁, p₁⟩ hap₁ ⟨a₂, p₂⟩ hap₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hap₁ hap₂
    have heq' : p₁ * a₁ ^ 2 = p₂ * a₂ ^ 2 := heq
    have hinj := mul_sq_inj_of_prime hap₁.2.2.1 (by omega) hap₂.2.2.1 (by omega) heq'
    exact Sigma.ext hinj.2 (heq_of_eq hinj.1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨_, hmn⟩, ⟨⟨p, a, hp, ha2, rfl⟩, hPm⟩⟩
    have ha_pos : 0 < a ^ 2 := by positivity
    have hp1 : 1 ≤ p := hp.one_le
    refine ⟨⟨a, p⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨⟨ha2, Nat.le_sqrt.mpr (by nlinarith)⟩,
      ⟨hp1, (Nat.le_div_iff_mul_le ha_pos).mpr hmn⟩, hp, hPm⟩

/-- Exact prime-counting decomposition of `spCount n` over `a ∈ [2, ⌊√n⌋]`. -/
theorem spCount_eq_sum_Icc_sqrt_primeCounting (n : ℕ) :
    spCount n = ∑ a ∈ Finset.Icc 2 n.sqrt, Nat.primeCounting (n / a ^ 2) := by
  have htrue : (Finset.Icc 1 n).filter IsSquarePrime =
      (Finset.Icc 1 n).filter (fun m ↦ IsSquarePrime m ∧ True) := by
    simp only [and_true]
  rw [spCount, htrue, card_filter_isSquarePrime_and]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [and_true, ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

/-- Exact prime-counting decomposition of `spCount n` over `a ∈ [2, ⌊√(n / 2)⌋]`: terms with
`a > ⌊√(n / 2)⌋` satisfy `n / a ^ 2 ≤ 1`, where `Nat.primeCounting` vanishes. -/
theorem spCount_eq_sum_primeCounting (n : ℕ) :
    spCount n = ∑ a ∈ Finset.Icc 2 (n / 2).sqrt, Nat.primeCounting (n / a ^ 2) := by
  rw [spCount_eq_sum_Icc_sqrt_primeCounting]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sqrt_le_sqrt (Nat.div_le_self n 2)))
    fun a ha hnot ↦ ?_
  simp only [Finset.mem_Icc] at ha hnot
  have hgt : (n / 2).sqrt < a := by omega
  have hdiv_lt : n / 2 < a ^ 2 := by
    rw [sq]
    exact Nat.sqrt_lt.mp hgt
  have hn_lt : n < 2 * a ^ 2 := by omega
  have hq : n / a ^ 2 ≤ 1 := by
    have hlt2 : n / a ^ 2 < 2 :=
      Nat.div_lt_of_lt_mul (by linarith)
    omega
  exact Nat.primeCounting_eq_zero_iff.mpr hq

/-! ### Decimal last-digit counting functions and decompositions -/

/-- Count of square-prime numbers `m ≤ n` having `m % 10 = d`. -/
def spCountMod10 (d n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m ↦ IsSquarePrime m ∧ m % 10 = d)).card

/-- Strict count of square-prime numbers `m < n` having `m % 10 = d`. -/
def spCountMod10Lt (d n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun m ↦ IsSquarePrime m ∧ m % 10 = d)).card

/-- Count of prime numbers `p ≤ n` having `p % 10 = r`. -/
def primeCountMod10 (r n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p % 10 = r)).card

lemma spCountMod10_def (d n : ℕ) :
    spCountMod10 d n =
      ((Finset.Icc 1 n).filter (fun m ↦ IsSquarePrime m ∧ m % 10 = d)).card :=
  rfl

lemma spCountMod10Lt_def (d n : ℕ) :
    spCountMod10Lt d n =
      ((Finset.range n).filter (fun m ↦ IsSquarePrime m ∧ m % 10 = d)).card :=
  rfl

lemma primeCountMod10_def (r n : ℕ) :
    primeCountMod10 r n = ((Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p % 10 = r)).card :=
  rfl

@[simp]
theorem spCountMod10_zero (d : ℕ) : spCountMod10 d 0 = 0 :=
  rfl

@[simp]
theorem spCountMod10Lt_zero (d : ℕ) : spCountMod10Lt d 0 = 0 :=
  rfl

@[simp]
theorem primeCountMod10_zero (r : ℕ) : primeCountMod10 r 0 = 0 :=
  rfl

@[simp]
theorem primeCountMod10_one (r : ℕ) : primeCountMod10 r 1 = 0 := by
  rw [primeCountMod10, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hp1 : p = 1 := by
    have := Finset.mem_Icc.mp hp
    omega
  subst hp1
  exact fun h ↦ Nat.not_prime_one h.1

/-- The strict count `spCountMod10Lt d (n + 1)` equals `spCountMod10 d n`. -/
theorem spCountMod10Lt_succ (d n : ℕ) : spCountMod10Lt d (n + 1) = spCountMod10 d n := by
  simp only [spCountMod10Lt, spCountMod10,
    filter_range_succ_eq_filter_Icc (fun m ↦ IsSquarePrime m ∧ m % 10 = d) (fun _ h ↦ h.1)]

/-- `spCountMod10 d` is monotone on `ℕ`. -/
theorem spCountMod10_mono (d : ℕ) : Monotone (spCountMod10 d) := by
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

/-- `spCountMod10Lt d` is monotone on `ℕ`. -/
theorem spCountMod10Lt_mono (d : ℕ) : Monotone (spCountMod10Lt d) := by
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- `primeCountMod10 r` is monotone on `ℕ`. -/
theorem primeCountMod10_mono (r : ℕ) : Monotone (primeCountMod10 r) := by
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

/-- The strict count `spCountMod10Lt d n` is at most `spCountMod10 d n`. -/
theorem spCountMod10Lt_le_spCountMod10 (d n : ℕ) : spCountMod10Lt d n ≤ spCountMod10 d n := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.2.1.pos, hm.1.le⟩, hm.2⟩

/-- `spCountMod10 d n` exceeds `spCountMod10Lt d n` by at most `1`. -/
theorem spCountMod10_le_spCountMod10Lt_add_one (d n : ℕ) :
    spCountMod10 d n ≤ spCountMod10Lt d n + 1 := by
  rw [← spCountMod10Lt_succ, spCountMod10Lt, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact le_of_eq (Finset.card_insert_of_notMem (by simp))
  · exact Nat.le_add_right _ 1

/-- The residue-restricted count `spCountMod10 d n` is at most `spCount n`. -/
theorem spCountMod10_le_spCount (d n : ℕ) : spCountMod10 d n ≤ spCount n :=
  Finset.card_le_card fun _ hm ↦ by
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1⟩

/-- The residue-restricted prime count `primeCountMod10 r n` is at most `Nat.primeCounting n`. -/
theorem primeCountMod10_le_primeCounting (r n : ℕ) : primeCountMod10 r n ≤ Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one, primeCountMod10]
  exact Finset.card_le_card fun _ hp ↦ by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩

/-- Congruence reformulation of `primeCountMod10 r n` for `r < 10` using `Nat.ModEq`. -/
theorem primeCountMod10_eq_card_filter_modEq {r : ℕ} (hr : r < 10) (n : ℕ) :
    primeCountMod10 r n =
      ((Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ≡ r [MOD 10])).card := by
  simp only [primeCountMod10, Nat.ModEq, Nat.mod_eq_of_lt hr]

/-- General `(p, a)` fiber decomposition of `spCountMod10 d n` for arbitrary `d`. -/
theorem spCountMod10_eq_sum_Icc_sqrt (d n : ℕ) :
    spCountMod10 d n =
      ∑ a ∈ Finset.Icc 2 n.sqrt,
        ((Finset.Icc 1 (n / a ^ 2)).filter (fun p ↦ p.Prime ∧ (p * a ^ 2) % 10 = d)).card :=
  card_filter_isSquarePrime_and (fun m ↦ m % 10 = d) n

private lemma coprime_ten_iff_mod_ten {m : ℕ} :
    Nat.Coprime m 10 ↔ m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.coprime_mul_iff_right,
    Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two,
    Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_five,
    Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Exact decomposition of `spCountMod10 d n` for any last digit `d ∈ {1, 3, 7, 9}` (`d < 10`
coprime to `10`): square-prime numbers `p * a ^ 2 ≤ n` congruent to `d` modulo `10` split into
bases `a ≡ 1, 9 (mod 10)` (where `a ^ 2 ≡ 1 (mod 10)` and `p ≡ d (mod 10)`) and bases
`a ≡ 3, 7 (mod 10)` (where `a ^ 2 ≡ 9 (mod 10)` and `p ≡ 9 * d (mod 10)`). -/
theorem spCountMod10_eq_sum_primeCountMod10 {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10)
    (n : ℕ) :
    spCountMod10 d n =
      (∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 1 ∨ a % 10 = 9),
        primeCountMod10 d (n / a ^ 2)) +
      (∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 3 ∨ a % 10 = 7),
        primeCountMod10 ((9 * d) % 10) (n / a ^ 2)) := by
  rw [spCountMod10_eq_sum_Icc_sqrt]
  set s := Finset.Icc 2 n.sqrt
  set f : ℕ → ℕ := fun a ↦
    ((Finset.Icc 1 (n / a ^ 2)).filter (fun p ↦ p.Prime ∧ (p * a ^ 2) % 10 = d)).card
  have hd_cases : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
    have := coprime_ten_iff_mod_ten.mp hcop
    omega
  have hs_cop : ∑ a ∈ s, f a = ∑ a ∈ s.filter (fun a ↦ Nat.Coprime a 10), f a := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha_s ha_not ↦ ?_
    simp only [Finset.mem_filter] at ha_not
    have hncop : ¬ (a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 ∨ a % 10 = 9) := fun hc ↦
      ha_not ⟨ha_s, coprime_ten_iff_mod_ten.mpr hc⟩
    have ha25 : a % 2 = 0 ∨ a % 5 = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨_, hmod⟩
    rcases ha25 with ha2 | ha5
    · have hd2 : (p * a ^ 2) % 2 = 0 := by
        rw [Nat.mul_mod, Nat.pow_mod, ha2]
        simp
      omega
    · have hd5 : (p * a ^ 2) % 5 = 0 := by
        rw [Nat.mul_mod, Nat.pow_mod, ha5]
        simp
      omega
  have hfilter_split :
      s.filter (fun a ↦ Nat.Coprime a 10) =
        s.filter (fun a ↦ a % 10 = 1 ∨ a % 10 = 9) ∪
          s.filter (fun a ↦ a % 10 = 3 ∨ a % 10 = 7) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, coprime_ten_iff_mod_ten]
    tauto
  have hdisj : Disjoint
      (s.filter (fun a ↦ a % 10 = 1 ∨ a % 10 = 9))
      (s.filter (fun a ↦ a % 10 = 3 ∨ a % 10 = 7)) := by
    rw [Finset.disjoint_filter]
    intro a _ h19 h37
    omega
  rw [hs_cop, hfilter_split, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha19 : a % 10 = 1 ∨ a % 10 = 9 := (Finset.mem_filter.mp ha).2
    simp only [f, primeCountMod10]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [Nat.mul_mod, Nat.pow_mod]
    rcases ha19 with h | h <;> rw [h] <;> omega
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha37 : a % 10 = 3 ∨ a % 10 = 7 := (Finset.mem_filter.mp ha).2
    simp only [f, primeCountMod10]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [Nat.mul_mod, Nat.pow_mod]
    rcases ha37 with h | h <;> rw [h] <;> omega

/-- Four-residue refinement of `spCountMod10_eq_sum_primeCountMod10` splitting `a % 10` into the
four individual coprime residue classes `1`, `9`, `3`, and `7` modulo `10`. -/
theorem spCountMod10_eq_sum_four_residues {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10)
    (n : ℕ) :
    spCountMod10 d n =
      (∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 1), primeCountMod10 d (n / a ^ 2)) +
      (∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 9), primeCountMod10 d (n / a ^ 2)) +
      (∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 3),
        primeCountMod10 ((9 * d) % 10) (n / a ^ 2)) +
      (∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 7),
        primeCountMod10 ((9 * d) % 10) (n / a ^ 2)) := by
  rw [spCountMod10_eq_sum_primeCountMod10 hd10 hcop n]
  have h19 : Disjoint
      ((Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 1))
      ((Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 9)) := by
    rw [Finset.disjoint_filter]; omega
  have h37 : Disjoint
      ((Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 3))
      ((Finset.Icc 2 n.sqrt).filter (fun a ↦ a % 10 = 7)) := by
    rw [Finset.disjoint_filter]; omega
  rw [Finset.filter_or, Finset.sum_union h19, Finset.filter_or, Finset.sum_union h37]
  omega

/-- Partitioning square-prime numbers `m ≤ n` by their remainder `m % 10 ∈ {0, ..., 9}` recovers
`spCount n`. -/
theorem sum_range_ten_spCountMod10 (n : ℕ) :
    ∑ d ∈ Finset.range 10, spCountMod10 d n = spCount n := by
  simp only [spCountMod10, spCount]
  rw [← Finset.card_biUnion]
  · congr 1
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hm, hsp, _⟩ ↦ ⟨hm, hsp⟩,
      fun ⟨hm, hsp⟩ ↦ ⟨m % 10, Nat.mod_lt m (by decide), hm, hsp, rfl⟩⟩
  · intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_filter]
    intro m _ h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Summing `primeCountMod10 r n` over `r ∈ {1, 3, 7, 9}` counts all primes `p ≤ n` coprime to
`10` (equivalently `p ≠ 2` and `p ≠ 5`). -/
theorem sum_coprime_ten_primeCountMod10 (n : ℕ) :
    ∑ r ∈ ({1, 3, 7, 9} : Finset ℕ), primeCountMod10 r n =
      ((Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ≠ 2 ∧ p ≠ 5)).card := by
  simp only [primeCountMod10]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨r, hr, hp_mem, hp_prime, rfl⟩
      refine ⟨hp_mem, hp_prime, ?_, ?_⟩ <;> omega
    · rintro ⟨hp_mem, hp_prime, hp2, hp5⟩
      have hcop : Nat.Coprime p 10 := by
        rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.coprime_mul_iff_right,
          hp_prime.coprime_iff_not_dvd, hp_prime.coprime_iff_not_dvd]
        exact ⟨fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h),
          fun h ↦ hp5 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_five).mp h)⟩
      exact ⟨p % 10, coprime_ten_iff_mod_ten.mp hcop, hp_mem, hp_prime, rfl⟩
  · intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_filter]
    intro p _ h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Summing `spCountMod10 d n` over `d ∈ {1, 3, 7, 9}` counts all square-prime numbers `m ≤ n`
coprime to `10`. -/
theorem sum_coprime_ten_spCountMod10 (n : ℕ) :
    ∑ d ∈ ({1, 3, 7, 9} : Finset ℕ), spCountMod10 d n =
      ((Finset.Icc 1 n).filter (fun m ↦ IsSquarePrime m ∧ Nat.Coprime m 10)).card := by
  simp only [spCountMod10]
  rw [← Finset.card_biUnion]
  · congr 1
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      coprime_ten_iff_mod_ten]
    exact ⟨fun ⟨d, hd, hm, hsp, hmod⟩ ↦ ⟨hm, hsp, hmod ▸ hd⟩,
      fun ⟨hm, hsp, hd⟩ ↦ ⟨m % 10, hd, hm, hsp, rfl⟩⟩
  · intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_filter]
    intro m _ h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Unique `(p, a)` factorization decomposition of the total count of square-prime numbers `m ≤ n`
ending in `1`, `3`, `7`, or `9`: summing `spCountMod10 d n` over `d ∈ {1, 3, 7, 9}` sums
`primeCountMod10 r (n / a ^ 2)` over all `a ∈ [2, ⌊√n⌋]` coprime to `10` and `r ∈ {1, 3, 7, 9}`. -/
theorem sum_coprime_ten_spCountMod10_eq_sum (n : ℕ) :
    ∑ d ∈ ({1, 3, 7, 9} : Finset ℕ), spCountMod10 d n =
      ∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ Nat.Coprime a 10),
        ∑ r ∈ ({1, 3, 7, 9} : Finset ℕ), primeCountMod10 r (n / a ^ 2) := by
  rw [sum_coprime_ten_spCountMod10, card_filter_isSquarePrime_and]
  have hsub : ∑ a ∈ Finset.Icc 2 n.sqrt,
      ((Finset.Icc 1 (n / a ^ 2)).filter (fun p ↦ p.Prime ∧ Nat.Coprime (p * a ^ 2) 10)).card =
    ∑ a ∈ (Finset.Icc 2 n.sqrt).filter (fun a ↦ Nat.Coprime a 10),
      ((Finset.Icc 1 (n / a ^ 2)).filter (fun p ↦ p.Prime ∧ Nat.Coprime (p * a ^ 2) 10)).card := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha_not ↦ ?_
    simp only [Finset.mem_filter] at ha_not
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨_, hcop⟩
    rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2)] at hcop
    exact ha_not ⟨ha, hcop.2⟩
  rw [hsub]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hacop : Nat.Coprime a 10 := (Finset.mem_filter.mp ha).2
  rw [sum_coprime_ten_primeCountMod10]
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (by decide : 0 < 2)]
  refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
  rw [and_iff_left hacop, show (10 : ℕ) = 2 * 5 from rfl, Nat.coprime_mul_iff_right,
    hp.coprime_iff_not_dvd, hp.coprime_iff_not_dvd,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_two, Nat.prime_dvd_prime_iff_eq hp Nat.prime_five]

end SquarePrime

end Papers.arxiv_2109_10238

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "Some remarks on sum of
   Euler's totient function", arXiv:2101.02040v1 (submitted 2020-12-28; announced 2021),
   https://arxiv.org/abs/2101.02040. Original paper copyright (c) 2020 Es-said En-naoui, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Preliminaries on Euler's Totient Function and Iterated Floor Division

This module formalizes Section 1 and the floor-iteration preliminaries of Section 2 of
Es-said En-naoui, *"Some remarks on sum of Euler's totient function"*, `arXiv:2101.02040v1`
(`arxiv_five.tex`), under standard Lean axioms.

## Main declarations

- `totient_eq_card_Icc_coprime`: characterization of `n.totient` on positive integers as the
  cardinality of `{x ∈ [1, n] | Nat.Coprime x n}`.
- `totient_prime_mul`, `totient_prime_mul_of_coprime`, `totient_prime_mul_of_not_coprime`, and
  `totient_prime_mul_all`: multiplicativity formulas for `(p * m).totient` when `p` is prime,
  distinguishing the coprime case `(p - 1) * m.totient` and non-coprime case `p * m.totient`.
- `int_le_iff_le_floor`: the Galois connection `(m : ℝ) ≤ x ↔ m ≤ ⌊x⌋` for integers and reals.
- `floor_floor_div_natCast` and `natFloor_natFloor_div_natCast`: nested floor-division identities
  `⌊(⌊x⌋ : ℝ) / m⌋ = ⌊x / m⌋` and `⌊(⌊x⌋₊ : ℝ) / m⌋₊ = ⌊x / m⌋₊` for positive `m : ℕ`.
- `floorDivPrime`, `floorDivPrime_def`, `floorDivPrime_eq_div`, and `cast_floorDivPrime_eq_floor`:
  the one-step floor-division map `m ↦ ⌊(m : ℝ) / p⌋₊ = m / p`.
- `iterate_floorDivPrime`, `cast_iterate_floorDivPrime`, and `iterate_floorDivPrime_eq_div`:
  iterated floor-division identity
  `(floorDivPrime p)^[k] n = ⌊(n : ℝ) / (p ^ k : ℕ)⌋₊ = n / p ^ k`.

## Source correspondence

All references are to `arxiv_five.tex` (`arXiv:2101.02040v1`):

- Section 1, unnumbered display for `\phi(n)` on `\mathbb{N}^*`: `totient_eq_card_Icc_coprime`.
- Section 1, Proposition 1 (`\label{prop1}`): `totient_prime_mul` (with projections
  `totient_prime_mul_of_coprime`, `totient_prime_mul_of_not_coprime`, and unconstrained variant
  `totient_prime_mul_all`).
- Section 2, Corollary 2 (`\label{cor1}`): `int_le_iff_le_floor`.
- Section 2, Proposition 3 (`\label{prop2}`): `floor_floor_div_natCast` and
  `natFloor_natFloor_div_natCast`.
- Section 2, Proposition 4 (`\label{pro3}`, Equation `(1)`): `floorDivPrime` and
  `iterate_floorDivPrime` (with integer-cast and Euclidean-division forms
  `cast_iterate_floorDivPrime` and `iterate_floorDivPrime_eq_div`).
-/

public section

namespace Papers.arxiv_2101_02040

/-- For a positive natural number `n`, Euler's totient `n.totient` equals the number of
integers `x` in `1 ≤ x ≤ n` that are coprime to `n`. -/
theorem totient_eq_card_Icc_coprime {n : ℕ} (hn : 0 < n) :
    n.totient = ((Finset.Icc 1 n).filter (Nat.Coprime · n)).card := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn1
  · cases h1
    decide
  · simp only [Nat.totient]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.coprime_comm]
    constructor
    · rintro ⟨hx, hcop⟩
      refine ⟨⟨?_, hx.le⟩, hcop⟩
      by_contra! hx0
      have hx_eq : x = 0 := Nat.lt_one_iff.mp hx0
      rw [hx_eq, Nat.coprime_zero_right] at hcop
      omega
    · rintro ⟨⟨_, hxn⟩, hcop⟩
      refine ⟨lt_of_le_of_ne hxn ?_, hcop⟩
      rintro rfl
      rw [Nat.coprime_self] at hcop
      omega

/-- For a prime `p`, a positive natural number `m`, and `n = p * m`, we have
`n.totient = (p - 1) * m.totient` when `p` and `m` are coprime, and `n.totient = p * m.totient`
when `p` and `m` are not coprime. -/
theorem totient_prime_mul {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : n = p * m) :
    (Nat.Coprime p m → n.totient = (p - 1) * m.totient) ∧
      (¬ Nat.Coprime p m → n.totient = p * m.totient) := by
  subst hn
  refine ⟨fun hcop => ?_, fun hncop => ?_⟩
  · rw [Nat.totient_mul hcop, Nat.totient_prime hp]
  · obtain ⟨α, m', hndvd, hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    have hdvd : p ∣ m := hp.coprime_iff_not_dvd.not_left.mp hncop
    have hα : α ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at hm_eq
      exact hndvd (hm_eq ▸ hdvd)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα
    rw [Nat.succ_eq_add_one] at hm_eq
    have hcop' : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr hndvd
    have hcop1 : Nat.Coprime (p ^ (k + 1)) m' := hcop'.pow_left (k + 1)
    have hcop2 : Nat.Coprime (p ^ (k + 1 + 1)) m' := hcop'.pow_left (k + 1 + 1)
    have hmul : p * m = p ^ (k + 1 + 1) * m' := by
      rw [hm_eq]
      ring
    rw [hmul, Nat.totient_mul hcop2, Nat.totient_prime_pow_succ hp (k + 1),
      hm_eq, Nat.totient_mul hcop1, Nat.totient_prime_pow_succ hp k]
    ring

/-- Coprime case of prime-multiple totient multiplicativity for positive `m`. -/
theorem totient_prime_mul_of_coprime {p m n : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hn : n = p * m) (hcop : Nat.Coprime p m) : n.totient = (p - 1) * m.totient :=
  (totient_prime_mul hp hm hn).1 hcop

/-- Non-coprime case of prime-multiple totient multiplicativity for positive `m`. -/
theorem totient_prime_mul_of_not_coprime {p m n : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hn : n = p * m) (hncop : ¬ Nat.Coprime p m) : n.totient = p * m.totient :=
  (totient_prime_mul hp hm hn).2 hncop

/-- Unconstrained natural-number version of prime-multiple totient multiplicativity, valid for
all `m : ℕ` including `m = 0`. -/
theorem totient_prime_mul_all {p m n : ℕ} (hp : p.Prime) (hn : n = p * m) :
    (Nat.Coprime p m → n.totient = (p - 1) * m.totient) ∧
      (¬ Nat.Coprime p m → n.totient = p * m.totient) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · subst hn
    simp
  · exact totient_prime_mul hp hm hn

/-- An integer `m` satisfies `(m : ℝ) ≤ x` if and only if `m ≤ ⌊x⌋`. -/
theorem int_le_iff_le_floor (m : ℤ) (x : ℝ) : (m : ℝ) ≤ x ↔ m ≤ ⌊x⌋ := by
  constructor
  · exact Int.le_floor.mpr
  · exact fun h => le_trans (Int.cast_le.mpr h) (Int.floor_le x)

/-- Iterated real-to-integer floor after division by a positive natural number `m` collapses
to a single floor: `⌊(⌊x⌋ : ℝ) / m⌋ = ⌊x / m⌋`. -/
theorem floor_floor_div_natCast (x : ℝ) (m : ℕ) (hm : 0 < m) :
    ⌊(⌊x⌋ : ℝ) / m⌋ = ⌊x / m⌋ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hm_pos]
    have hmul : ((⌊x / m⌋ * m : ℤ) : ℝ) ≤ x := by
      push_cast
      exact (le_div_iff₀ hm_pos).mp (Int.floor_le (x / m))
    have hle : ⌊x / m⌋ * m ≤ ⌊x⌋ := (int_le_iff_le_floor (⌊x / m⌋ * m) x).mp hmul
    have hle' : ((⌊x / m⌋ * m : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hle
    push_cast at hle'
    exact hle'
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Int.floor_le x) hm_pos.le)
      (Int.lt_floor_add_one (x / m))

private theorem intCast_natFloor_eq_floor {x : ℝ} (hx : 0 ≤ x) :
    ((⌊x⌋₊ : ℕ) : ℤ) = ⌊x⌋ := by
  symm
  rw [Int.floor_eq_iff]
  exact ⟨by exact_mod_cast Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one x⟩

/-- Nonnegative real natural-floor analogue of nested floor division by a positive natural
number `m`: `⌊(⌊x⌋₊ : ℝ) / m⌋₊ = ⌊x / m⌋₊`. -/
theorem natFloor_natFloor_div_natCast (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : 0 < m) :
    ⌊(⌊x⌋₊ : ℝ) / m⌋₊ = ⌊x / m⌋₊ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx_floor : ((⌊x⌋₊ : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
    exact_mod_cast intCast_natFloor_eq_floor hx
  have h1 : 0 ≤ (⌊x⌋₊ : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have h2 : 0 ≤ x / m := div_nonneg hx hm_pos.le
  have h_eq : ((⌊(⌊x⌋₊ : ℝ) / m⌋₊ : ℕ) : ℤ) = ((⌊x / m⌋₊ : ℕ) : ℤ) := by
    rw [intCast_natFloor_eq_floor h1, intCast_natFloor_eq_floor h2,
      hx_floor, floor_floor_div_natCast x m hm]
  exact Int.natCast_inj.mp h_eq

/-- One-step real floor division of a natural number `m` by `p`: `⌊(m : ℝ) / p⌋₊`. -/
noncomputable def floorDivPrime (p m : ℕ) : ℕ := ⌊(m : ℝ) / p⌋₊

/-- Definitional unfolding of `floorDivPrime`. -/
theorem floorDivPrime_def (p m : ℕ) : floorDivPrime p m = ⌊(m : ℝ) / p⌋₊ := by rfl

/-- `floorDivPrime p m` coincides with Euclidean natural-number division `m / p`. -/
@[simp, grind =]
theorem floorDivPrime_eq_div (p m : ℕ) : floorDivPrime p m = m / p := by
  rw [floorDivPrime_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg m) hp_pos.le)]
    constructor
    · rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self m p
    · rw [div_lt_iff₀ hp_pos, mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ m hp

/-- Integer cast of `floorDivPrime p m` equals the integer floor `⌊(m : ℝ) / p⌋`. -/
theorem cast_floorDivPrime_eq_floor (p m : ℕ) :
    (floorDivPrime p m : ℤ) = ⌊(m : ℝ) / p⌋ := by
  rw [floorDivPrime_def]
  exact intCast_natFloor_eq_floor (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg p))

/-- Iterating `floorDivPrime p` `k ≥ 1` times on a positive integer `n` for prime `p` computes
the natural floor `⌊(n : ℝ) / (p ^ k : ℕ)⌋₊`. -/
theorem iterate_floorDivPrime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    ∀ k : ℕ, 0 < k → (floorDivPrime p)^[k] n = ⌊(n : ℝ) / (p ^ k : ℕ)⌋₊ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Function.iterate_one, pow_one, floorDivPrime_def]
  | succ k _ ih =>
    rw [Function.iterate_succ_apply', ih, floorDivPrime_def]
    have hx_nonneg : 0 ≤ (n : ℝ) / (p ^ k : ℕ) :=
      div_nonneg hn_pos.le (Nat.cast_nonneg _)
    rw [natFloor_natFloor_div_natCast _ hx_nonneg p hp.pos, div_div]
    congr 2
    push_cast
    rw [pow_succ]

/-- Euclidean division formula for the `k`-fold iterate of `floorDivPrime p` on `n`. -/
theorem iterate_floorDivPrime_eq_div (p n k : ℕ) :
    (floorDivPrime p)^[k] n = n / p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, floorDivPrime_eq_div, Nat.div_div_eq_div_mul, pow_succ]

/-- Integer cast of the `k`-fold iterate of `floorDivPrime p` on `n` equals the integer floor
`⌊(n : ℝ) / (p ^ k : ℕ)⌋`. -/
theorem cast_iterate_floorDivPrime (p n k : ℕ) :
    (((floorDivPrime p)^[k] n : ℕ) : ℤ) = ⌊(n : ℝ) / (p ^ k : ℕ)⌋ := by
  rw [iterate_floorDivPrime_eq_div, ← floorDivPrime_eq_div (p ^ k) n,
    cast_floorDivPrime_eq_floor]

end Papers.arxiv_2101_02040

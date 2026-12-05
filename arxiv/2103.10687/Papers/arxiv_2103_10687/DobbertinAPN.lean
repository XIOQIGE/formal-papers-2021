module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Ping Wang, WeiGuo Zhang, Zhengbang Zha,
   "Low differentially uniform permutations from Dobbertin APN function over
   $\mathbb{F}_{2^n}$", arXiv:2103.10687, https://arxiv.org/abs/2103.10687. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10687.Defs

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2103_10687.SpecialEquation

/-!
# Dobbertin's APN Theorem and Permutation Characterization

This module gives an unconditional proof under standard Lean axioms of Dobbertin's theorem
(H. Dobbertin, *Almost perfect nonlinear power functions on `GF(2^n)`: a new case for `n`
divisible by `5`*, Fq5 2001) cited throughout `arXiv:2103.10687`:

## Main results

- `gcd_dobbertinExp_pow_sub_one`: `Nat.gcd (dobbertinExp k) (2^(5k) - 1) = Nat.gcd 3 (2^k - 1)`.
- `dobbertin_bijective_iff`: `x ↦ x^(dobbertinExp k)` over `𝔽_{2^{5k}}` is a permutation iff
  `Odd k`.
- `dobbertin_isAPN`: for every `k ≥ 1`, the Dobbertin power function `x ↦ x^(dobbertinExp k)` is
  APN over `𝔽_{2^{5k}}`.
-/

public section

namespace Papers.arxiv_2103_10687

open Polynomial

/-! ### GCD and Permutation Criterion for the Dobbertin Exponent -/

/-- `2 ^ k % 3 = 1` when `Even k`, and `2` when `Odd k`. -/
theorem two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if Even k then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hne : ¬ Even (k + 1) := by
        rcases hk with ⟨m, rfl⟩; intro ⟨r, hr⟩; omega
      simp [hk, hne]
    · have hev : Even (k + 1) := by
        have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        rcases hodd with ⟨m, rfl⟩
        exact ⟨m + 1, by ring⟩
      simp [hk, hev]

/-- `Nat.Coprime 3 (2 ^ k - 1)` holds if and only if `Odd k`. -/
theorem coprime_three_two_pow_sub_one_iff (k : ℕ) :
    Nat.Coprime 3 (2 ^ k - 1) ↔ Odd k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmod := two_pow_mod_three k
  constructor
  · intro hcop
    by_contra hno
    have hev : Even k := Nat.not_odd_iff_even.mp hno
    have hm1 : 2 ^ k % 3 = 1 := by simpa [hev] using hmod
    have hdvd : 3 ∣ 2 ^ k - 1 := by omega
    have h3 : 3 ∣ Nat.gcd 3 (2 ^ k - 1) := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one] at h3
    omega
  · intro hodd
    have hnev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
    have hm2 : 2 ^ k % 3 = 2 := by simpa [hnev] using hmod
    have hndvd : ¬ (3 ∣ 2 ^ k - 1) := by omega
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr hndvd

/-- Exact GCD identity: `Nat.gcd (dobbertinExp k) (2^(5k) - 1) = Nat.gcd 3 (2^k - 1)`. -/
theorem gcd_dobbertinExp_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.gcd (dobbertinExp k) (2 ^ (5 * k) - 1) = Nat.gcd 3 (2 ^ k - 1) := by
  set d := dobbertinExp k
  set q := 2 ^ k
  have hq : 2 ≤ q := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hd1 := dobbertinExp_add_one k
  have hq2 : 2 ^ (2 * k) = q ^ 2 := by rw [mul_comm, pow_mul]
  have hq3 : 2 ^ (3 * k) = q ^ 3 := by rw [mul_comm, pow_mul]
  have hq4 : 2 ^ (4 * k) = q ^ 4 := by rw [mul_comm, pow_mul]
  have hq5 : 2 ^ (5 * k) = q ^ 5 := by rw [mul_comm, pow_mul]
  have hd_eq : d + 1 = q ^ 4 + q ^ 3 + q ^ 2 + q := by
    simpa [d, hq2, hq3, hq4] using hd1
  have hfac : q ^ 5 - 1 = (q - 1) * (d + 2) := by
    zify [show 1 ≤ q ^ 5 by nlinarith, show 1 ≤ q by omega]
    have hdz : (d : ℤ) + 1 = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q := by exact_mod_cast hd_eq
    nlinarith
  have hd_odd : Odd d := by
    have hq_even : Even q := Even.pow_of_ne_zero even_two (by omega)
    rcases hq_even with ⟨t, ht⟩
    have hsum_even : Even (d + 1) := by
      rw [hd_eq, ht]
      refine ⟨8 * t ^ 4 + 4 * t ^ 3 + 2 * t ^ 2 + t, ?_⟩
      ring
    rcases hsum_even with ⟨s, hs⟩
    refine ⟨s - 1, ?_⟩
    have hd_pos : 0 < d := dobbertinExp_pos hk
    omega
  have hcop_d2 : Nat.Coprime d (d + 2) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by rcases hd_odd with ⟨s, hs⟩; omega))
  have hstep1 : Nat.gcd d (q ^ 5 - 1) = Nat.gcd d (q - 1) := by
    rw [hfac, Nat.gcd_comm, hcop_d2.symm.gcd_mul_right_cancel, Nat.gcd_comm]
  have hdiv : d = (q - 1) * (q ^ 3 + 2 * q ^ 2 + 3 * q + 4) + 3 := by
    zify [show 1 ≤ q by omega]
    have hdz : (d : ℤ) + 1 = (q : ℤ) ^ 4 + q ^ 3 + q ^ 2 + q := by exact_mod_cast hd_eq
    linarith
  rw [hq5, hstep1, hdiv, Nat.gcd_comm, Nat.gcd_mul_left_add_right, Nat.gcd_comm]

/-- **Dobbertin Permutation Characterization**: Over `L ≃ 𝔽_{2^{5k}}` (`k ≥ 1`), the Dobbertin
power function `x ↦ x^d` is bijective if and only if `k` is odd. -/
theorem dobbertin_bijective_iff {L : Type*} [Field L] [Fintype L] {k : ℕ} (hk : 1 ≤ k)
    (hcardL : Fintype.card L = 2 ^ (5 * k)) :
    Function.Bijective (fun x : L ↦ x ^ dobbertinExp k) ↔ Odd k := by
  rw [bijective_pow_iff_coprime (dobbertinExp_pos hk), hcardL, Nat.Coprime,
    gcd_dobbertinExp_pow_sub_one hk, ← Nat.Coprime, coprime_three_two_pow_sub_one_iff k]

/-! ### Elementary Symmetric Polynomials and Algebraic Elimination for Dobbertin's APN Proof -/

private def relNorm5 {L : Type*} [CommRing L] (k : ℕ) (t : L) : L :=
  t * t ^ (2 ^ k) * (t ^ (2 ^ k)) ^ (2 ^ k) * ((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) *
    (((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)

private def sym1 {L : Type*} [CommRing L] (a0 a1 a2 a3 a4 : L) : L :=
  a0 + a1 + a2 + a3 + a4

private def sym2 {L : Type*} [CommRing L] (a0 a1 a2 a3 a4 : L) : L :=
  a0 * a1 + a0 * a2 + a0 * a3 + a0 * a4 + a1 * a2 +
    a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4

private def sym3 {L : Type*} [CommRing L] (a0 a1 a2 a3 a4 : L) : L :=
  a0 * a1 * a2 + a0 * a1 * a3 + a0 * a1 * a4 + a0 * a2 * a3 + a0 * a2 * a4 +
    a0 * a3 * a4 + a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4

private def sym4 {L : Type*} [CommRing L] (a0 a1 a2 a3 a4 : L) : L :=
  a0 * a1 * a2 * a3 + a0 * a1 * a2 * a4 + a0 * a1 * a3 * a4 +
    a0 * a2 * a3 * a4 + a1 * a2 * a3 * a4

private def sym5 {L : Type*} [CommRing L] (a0 a1 a2 a3 a4 : L) : L :=
  a0 * a1 * a2 * a3 * a4

private lemma prod_five_add {L : Type*} [CommRing L] (T a0 a1 a2 a3 a4 : L) :
    (T + a0) * (T + a1) * (T + a2) * (T + a3) * (T + a4) =
      T ^ 5 + sym1 a0 a1 a2 a3 a4 * T ^ 4 + sym2 a0 a1 a2 a3 a4 * T ^ 3 +
        sym3 a0 a1 a2 a3 a4 * T ^ 2 + sym4 a0 a1 a2 a3 a4 * T + sym5 a0 a1 a2 a3 a4 := by
  unfold sym1 sym2 sym3 sym4 sym5
  ring

private lemma prod_five_poly {L : Type*} [CommRing L] (a0 a1 a2 a3 a4 : L) :
    (X + C a0) * (X + C a1) * (X + C a2) * (X + C a3) * (X + C a4) =
      X ^ 5 + C (sym1 a0 a1 a2 a3 a4) * X ^ 4 + C (sym2 a0 a1 a2 a3 a4) * X ^ 3 +
        C (sym3 a0 a1 a2 a3 a4) * X ^ 2 + C (sym4 a0 a1 a2 a3 a4) * X +
        C (sym5 a0 a1 a2 a3 a4) := by
  unfold sym1 sym2 sym3 sym4 sym5
  simp only [map_add, map_mul]
  ring

private lemma prod_five_homog {L : Type*} [CommRing L] (U S a0 a1 a2 a3 a4 : L) :
    (U + S * a0) * (U + S * a1) * (U + S * a2) * (U + S * a3) * (U + S * a4) =
      U ^ 5 + sym1 a0 a1 a2 a3 a4 * S * U ^ 4 + sym2 a0 a1 a2 a3 a4 * S ^ 2 * U ^ 3 +
        sym3 a0 a1 a2 a3 a4 * S ^ 3 * U ^ 2 + sym4 a0 a1 a2 a3 a4 * S ^ 4 * U +
        sym5 a0 a1 a2 a3 a4 * S ^ 5 := by
  unfold sym1 sym2 sym3 sym4 sym5
  ring

private lemma prod_five_homog_poly {L : Type*} [CommRing L] (U S : L[X]) (a0 a1 a2 a3 a4 : L) :
    (U + S * C a0) * (U + S * C a1) * (U + S * C a2) * (U + S * C a3) * (U + S * C a4) =
      U ^ 5 + C (sym1 a0 a1 a2 a3 a4) * S * U ^ 4 + C (sym2 a0 a1 a2 a3 a4) * S ^ 2 * U ^ 3 +
        C (sym3 a0 a1 a2 a3 a4) * S ^ 3 * U ^ 2 + C (sym4 a0 a1 a2 a3 a4) * S ^ 4 * U +
        C (sym5 a0 a1 a2 a3 a4) * S ^ 5 := by
  unfold sym1 sym2 sym3 sym4 sym5
  simp only [map_add, map_mul]
  ring

private lemma relNorm5_pow_frob {L : Type*} [Field L] [Fintype L] {k : ℕ}
    (hcardL : Fintype.card L = 2 ^ (5 * k)) (t : L) :
    (relNorm5 k t) ^ (2 ^ k) = relNorm5 k t := by
  unfold relNorm5
  simp only [mul_pow, frob_five_pow hcardL t]
  ring

private lemma relNorm5_mul {L : Type*} [CommRing L] (k : ℕ) (a b : L) :
    relNorm5 k (a * b) = relNorm5 k a * relNorm5 k b := by
  unfold relNorm5
  simp only [mul_pow]
  ring

private lemma relNorm5_of_pow_eq {L : Type*} [CommRing L] {k : ℕ} {t : L}
    (ht : t ^ (2 ^ k) = t) : relNorm5 k t = t ^ 5 := by
  unfold relNorm5
  rw [ht, ht, ht, ht]
  ring

private lemma relNorm5_ne_zero {L : Type*} [Field L] (k : ℕ) {t : L} (ht : t ≠ 0) :
    relNorm5 k t ≠ 0 := by
  unfold relNorm5
  have h1 : t ^ (2 ^ k) ≠ 0 := pow_ne_zero _ ht
  have h2 : (t ^ (2 ^ k)) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ h1
  have h3 : ((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ h2
  have h4 : (((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ h3
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht h1) h2) h3) h4

private lemma pow_dobbertinExp_mul_sq {L : Type*} [Field L] {k : ℕ} (t : L) :
    t ^ dobbertinExp k * t ^ 2 = relNorm5 k t := by
  unfold relNorm5
  have hd := dobbertinExp_add_two k
  have h2k : (t ^ (2 ^ k)) ^ (2 ^ k) = t ^ (2 ^ (2 * k)) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have h3k : ((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = t ^ (2 ^ (3 * k)) := by
    rw [h2k, ← pow_mul, ← pow_add]; congr 1; ring
  have h4k : (((t ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = t ^ (2 ^ (4 * k)) := by
    rw [h3k, ← pow_mul, ← pow_add]; congr 1; ring
  rw [h4k, h3k, h2k, ← pow_add, hd]
  simp only [pow_add, pow_one]
  ring

private lemma pow_two_pow_sub_one_sq {L : Type*} [Field L] [Fintype L] {n : ℕ} (hn : 1 ≤ n)
    (hcardL : Fintype.card L = 2 ^ n) (a : L) :
    (a ^ (2 ^ (n - 1))) ^ 2 = a := by
  rw [← pow_mul]
  have hpow : 2 ^ (n - 1) * 2 = 2 ^ n := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hpow, ← hcardL]
  exact FiniteField.pow_card a

private lemma eq_of_sq_eq_charTwo {L : Type*} [Field L] [CharP L 2] {a b : L}
    (h : a ^ 2 = b ^ 2) : a = b := by
  have h2 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hsq : (a + b) ^ 2 = 0 := by
    calc
      (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
      _ = b ^ 2 + b ^ 2 := by rw [h]
      _ = 0 := add_self_eq_zero_charTwo _
  exact eq_of_add_eq_zero_charTwo (eq_zero_of_pow_eq_zero hsq)

private lemma dobbertin_id_s0_poly {L : Type*} [CommRing L] [CharP L 2] (a p1 p2 p3 : L) :
    let p5 := a ^ 2
    let p4 := 1 + p1 + p2 + p3
    (X ^ 5 + C p1 * X ^ 4 + C p2 * X ^ 3 + C p3 * X ^ 2 + C p4 * X + C p5) *
    ((X + 1) ^ 5 + C p1 * (X + 1) ^ 4 + C p2 * (X + 1) ^ 3 +
      C p3 * (X + 1) ^ 2 + C p4 * (X + 1) + C p5) =
    (X ^ 2 + X) ^ 5 + C (p1 ^ 2 + p1) * (X ^ 2 + X) ^ 4 +
      C (p1 * p2 + p2 ^ 2 + p2 + p3) * (X ^ 2 + X) ^ 3 +
      C (a ^ 2 + p1 ^ 2 + p1 * p2 + p1 + p2 * p3 + p3 ^ 2 + p3) * (X ^ 2 + X) ^ 2 +
      C (a ^ 2 * p2 + a ^ 2) * (X ^ 2 + X) + C (a ^ 4) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have h2P : (2 : L[X]) = 0 := by
    rw [← map_ofNat C 2, h20, map_zero]
  dsimp only
  simp only [map_add, map_mul, map_pow, map_one]
  grind

private lemma dobbertin_id_s0_C0 {L : Type*} [CommRing L] [CharP L 2] (a p1 p2 p3 : L) :
    let w1 := p1 ^ 2 + p1
    let w2 := p1 * p2 + p2 ^ 2 + p2 + p3
    let w3 := a ^ 2 + p1 ^ 2 + p1 * p2 + p1 + p2 * p3 + p3 ^ 2 + p3
    let w4 := a ^ 2 * p2 + a ^ 2
    a ^ 4 * w1 * w4 ^ 2 + a ^ 8 * w2 ^ 2 + a ^ 6 * w2 * w4 + a ^ 8 * w3 +
      w4 ^ 4 + a ^ 2 * w4 ^ 3 + a ^ 10 = 0 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

/-- The `s = 0` algebraic identity: if `x^2 + x = α * v` with `N(x) = N(x+1) = α^2` and
`α * d5 = 1`, then `C0 = 0`. -/
private lemma dobbertin_s_zero_C0_eq_zero {L : Type*} [Field L] [CharP L 2]
    {a p1 p2 p3 p4 p5 d1 d2 d3 d4 d5 : L}
    (ha : a ≠ 0) (had5 : a * d5 = 1) (hp5 : p5 = a ^ 2) (hp4 : p4 = 1 + p1 + p2 + p3)
    (hpoly :
      (X ^ 5 + C p1 * X ^ 4 + C p2 * X ^ 3 + C p3 * X ^ 2 + C p4 * X + C p5) *
      ((X + 1) ^ 5 + C p1 * (X + 1) ^ 4 + C p2 * (X + 1) ^ 3 +
        C p3 * (X + 1) ^ 2 + C p4 * (X + 1) + C p5) =
      (X ^ 2 + X) ^ 5 + C (d1 * a) * (X ^ 2 + X) ^ 4 + C (d2 * a ^ 2) * (X ^ 2 + X) ^ 3 +
        C (d3 * a ^ 3) * (X ^ 2 + X) ^ 2 + C (d4 * a ^ 4) * (X ^ 2 + X) + C (d5 * a ^ 5)) :
    d1 * d4 ^ 2 * d5 ^ 3 + d2 ^ 2 * d5 ^ 4 + d2 * d4 * d5 ^ 4 + d3 * d5 ^ 5 +
      d4 ^ 4 + d4 ^ 3 * d5 ^ 2 + d5 ^ 6 = 0 := by
  have hL := dobbertin_id_s0_poly a p1 p2 p3
  dsimp only at hL
  rw [hp5, hp4] at hpoly
  rw [hL] at hpoly
  have hX2 : ∀ (c4 c3 c2 c1 c0 : L),
      ((X ^ 2 + X) ^ 5 + C c4 * (X ^ 2 + X) ^ 4 + C c3 * (X ^ 2 + X) ^ 3 +
        C c2 * (X ^ 2 + X) ^ 2 + C c1 * (X ^ 2 + X) + C c0 : L[X]) =
      X ^ 10 + C 5 * X ^ 9 + C (10 + c4) * X ^ 8 + C (10 + 4 * c4) * X ^ 7 +
        C (5 + 6 * c4 + c3) * X ^ 6 + C (1 + 4 * c4 + 3 * c3) * X ^ 5 +
        C (c4 + 3 * c3 + c2) * X ^ 4 + C (c3 + 2 * c2) * X ^ 3 +
        C (c2 + c1) * X ^ 2 + C c1 * X + C c0 := by
    intro c4 c3 c2 c1 c0
    simp only [map_add, map_mul, map_ofNat, map_one]
    ring
  rw [hX2, hX2] at hpoly
  have hw1 : d1 * a = p1 ^ 2 + p1 := by
    have h := congrArg (fun P : L[X] ↦ P.coeff 8) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination -h
  have hw2 : d2 * a ^ 2 = p1 * p2 + p2 ^ 2 + p2 + p3 := by
    have h := congrArg (fun P : L[X] ↦ P.coeff 6) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination -h - 6 * hw1
  have hw3 : d3 * a ^ 3 = a ^ 2 + p1 ^ 2 + p1 * p2 + p1 + p2 * p3 + p3 ^ 2 + p3 := by
    have h := congrArg (fun P : L[X] ↦ P.coeff 4) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination -h - hw1 - 3 * hw2
  have hw4 : d4 * a ^ 4 = a ^ 2 * p2 + a ^ 2 := by
    have h := congrArg (fun P : L[X] ↦ P.coeff 1) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    exact h.symm
  have hscaled : a ^ 16 * (d1 * d4 ^ 2 * d5 ^ 3 + d2 ^ 2 * d5 ^ 4 + d2 * d4 * d5 ^ 4 +
      d3 * d5 ^ 5 + d4 ^ 4 + d4 ^ 3 * d5 ^ 2 + d5 ^ 6) =
      a ^ 4 * (d1 * a) * (d4 * a ^ 4) ^ 2 * (a * d5) ^ 3 +
        a ^ 8 * (d2 * a ^ 2) ^ 2 * (a * d5) ^ 4 +
        a ^ 6 * (d2 * a ^ 2) * (d4 * a ^ 4) * (a * d5) ^ 4 +
        a ^ 8 * (d3 * a ^ 3) * (a * d5) ^ 5 +
        (d4 * a ^ 4) ^ 4 +
        a ^ 2 * (d4 * a ^ 4) ^ 3 * (a * d5) ^ 2 +
        a ^ 10 * (a * d5) ^ 6 := by ring
  rw [had5, hw1, hw2, hw3, hw4] at hscaled
  simp only [one_pow, mul_one] at hscaled
  have h0 := dobbertin_id_s0_C0 a p1 p2 p3
  dsimp only at h0
  rw [h0] at hscaled
  exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 16 ha)

private lemma dobbertin_id_T9 {L : Type*} [CommRing L] [CharP L 2] (s t r1 r2 r3 : L) :
    let r4 := s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3
    let r5 := s ^ 2 * t + t + r1 * (t + t ^ 2) + r2 * t + r3 * t
    r1 * r5 + r4 * t + r5 = r1 * r5 + t ^ 2 * (1 + t + r1 + r2) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

private lemma dobbertin_id_T6_T8 {L : Type*} [CommRing L] [CharP L 2] (s t r1 r2 r3 : L) :
    let r4 := s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3
    let r5 := s ^ 2 * t + t + r1 * (t + t ^ 2) + r2 * t + r3 * t
    (r1 * r2 * t ^ 3 + r1 * t ^ 4 + r2 * r3 * t ^ 2 + r3 * r4 * t + r4 * r5) +
      (t + 1) * (r1 * r4 * t + r2 * r5 + r3 * t ^ 2) + r5 * (t ^ 2 + t + 1) =
    s ^ 2 * (r5 + t ^ 2 * r1) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

private lemma dobbertin_id_T8 {L : Type*} [CommRing L] [CharP L 2] (s t r1 r2 r3 : L) :
    let r4 := s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3
    let r5 := s ^ 2 * t + t + r1 * (t + t ^ 2) + r2 * t + r3 * t
    r1 * r4 * t + r2 * r5 + r3 * t ^ 2 + r5 * t =
      t * (s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r2 + t * r2 + t +
        r1 ^ 2 + r1 * r3 + r1 + r2 ^ 2 + r2 * r3 + r2) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

private lemma dobbertin_id_T7_T8 {L : Type*} [CommRing L] [CharP L 2] (s t r1 r2 r3 : L) :
    let r4 := s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3
    let r5 := s ^ 2 * t + t + r1 * (t + t ^ 2) + r2 * t + r3 * t
    (r1 * r3 * t ^ 2 + r2 * r4 * t + r2 * t ^ 3 + r3 * r5) +
      (r1 * r4 * t + r2 * r5 + r3 * t ^ 2) + r5 * t =
      t * (s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r3 + t * r2 ^ 2 + t +
        r1 ^ 2 + r1 * r2 + r1 + r2 * r3 + r3 ^ 2 + r3) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

private lemma dobbertin_id_eq3 {L : Type*} [CommRing L] [CharP L 2] (s t d1 d2 d4 d5 : L) :
    let M := s ^ 2 * d5 ^ 2
    let R1 := s * d5 * (s ^ 2 * d4 + 1)
    let R2 := s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) + M * (1 + t) + R1
    let R3 := s * d5 * t + M * (s ^ 2 + 1) + R1 + R2 + t * R1
    s ^ 2 * t * M ^ 2 + s ^ 2 * R1 * M + s ^ 2 * R2 * M + t * R2 * M + t * M ^ 2 +
      R1 ^ 2 + R1 * R3 + R1 * M + R2 ^ 2 + R2 * R3 + R2 * M + d2 * s * t * s ^ 4 * d5 ^ 3 =
    s ^ 2 * t * d5 * ((s ^ 3 * d4 * d5 ^ 2 + s ^ 2 * d5 ^ 3) * t +
      (s ^ 4 * d5 ^ 3 + s ^ 3 * d1 * d4 * d5 + s ^ 3 * d2 * d5 ^ 2 + s ^ 3 * d4 ^ 2 +
        s ^ 2 * d1 * d5 ^ 2 + s ^ 2 * d4 * d5 + s * d4 + s * d5 ^ 2 + d5)) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

private lemma dobbertin_id_eq2 {L : Type*} [CommRing L] [CharP L 2] (s t d1 d3 d4 d5 : L) :
    let M := s ^ 2 * d5 ^ 2
    let R1 := s * d5 * (s ^ 2 * d4 + 1)
    let R2 := s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) + M * (1 + t) + R1
    let R3 := s * d5 * t + M * (s ^ 2 + 1) + R1 + R2 + t * R1
    s ^ 2 * t * M ^ 2 + s ^ 2 * R1 * M + s ^ 2 * R3 * M + t * R2 ^ 2 + t * M ^ 2 +
      R1 ^ 2 + R1 * R2 + R1 * M + R2 * R3 + R3 ^ 2 + R3 * M + d3 * s ^ 2 * t * s ^ 4 * d5 ^ 3 =
    t * (s ^ 4 * d5 ^ 4 * t ^ 2 + (s ^ 6 * d4 ^ 2 * d5 ^ 2 + s ^ 5 * d4 * d5 ^ 3) * t +
      (s ^ 7 * d4 * d5 ^ 3 + s ^ 6 * d3 * d5 ^ 3 + s ^ 6 * d5 ^ 4 +
        s ^ 5 * d1 * d4 * d5 ^ 2 + s ^ 5 * d4 ^ 2 * d5 + s ^ 4 * d1 ^ 2 * d5 ^ 2 +
        s ^ 4 * d4 ^ 2 + s ^ 4 * d4 * d5 ^ 2 + s ^ 3 * d4 * d5 + s ^ 2 * d5 ^ 2 + 1)) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

private lemma dobbertin_id_elim_t {L : Type*} [CommRing L] [CharP L 2] (s d1 d2 d3 d4 d5 : L) :
    let A := s ^ 3 * d4 * d5 ^ 2 + s ^ 2 * d5 ^ 3
    let B := s ^ 4 * d5 ^ 3 + s ^ 3 * d1 * d4 * d5 + s ^ 3 * d2 * d5 ^ 2 + s ^ 3 * d4 ^ 2 +
      s ^ 2 * d1 * d5 ^ 2 + s ^ 2 * d4 * d5 + s * d4 + s * d5 ^ 2 + d5
    let c2 := s ^ 4 * d5 ^ 4
    let c1 := s ^ 6 * d4 ^ 2 * d5 ^ 2 + s ^ 5 * d4 * d5 ^ 3
    let c0 := s ^ 7 * d4 * d5 ^ 3 + s ^ 6 * d3 * d5 ^ 3 + s ^ 6 * d5 ^ 4 +
      s ^ 5 * d1 * d4 * d5 ^ 2 + s ^ 5 * d4 ^ 2 * d5 + s ^ 4 * d1 ^ 2 * d5 ^ 2 +
      s ^ 4 * d4 ^ 2 + s ^ 4 * d4 * d5 ^ 2 + s ^ 3 * d4 * d5 + s ^ 2 * d5 ^ 2 + 1
    c2 * B ^ 2 + c1 * A * B + c0 * A ^ 2 =
    s ^ 10 * d5 ^ 4 * (s ^ 2 * (d1 * d4 ^ 4 * d5 + d2 * d4 ^ 3 * d5 ^ 2 +
      d3 * d4 ^ 2 * d5 ^ 3 + d4 ^ 5 + d4 ^ 2 * d5 ^ 4 + d5 ^ 6) +
      (d1 * d4 ^ 2 * d5 ^ 3 + d2 ^ 2 * d5 ^ 4 + d2 * d4 * d5 ^ 4 + d3 * d5 ^ 5 +
        d4 ^ 4 + d4 ^ 3 * d5 ^ 2 + d5 ^ 6)) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  dsimp only
  grind

private lemma dobbertin_poly_lhs {L : Type*} [CommRing L] (t r1 r2 r3 r4 r5 : L) :
    (X ^ 5 + C r1 * X ^ 4 + C r2 * X ^ 3 + C r3 * X ^ 2 + C r4 * X + C r5) *
    (C r5 * X ^ 5 + C (r4 * t) * X ^ 4 + C (r3 * t ^ 2) * X ^ 3 +
      C (r2 * t ^ 3) * X ^ 2 + C (r1 * t ^ 4) * X + C (t ^ 5)) =
    C r5 * X ^ 10 + C (r1 * r5 + r4 * t) * X ^ 9 +
      C (r1 * r4 * t + r2 * r5 + r3 * t ^ 2) * X ^ 8 +
      C (r1 * r3 * t ^ 2 + r2 * r4 * t + r2 * t ^ 3 + r3 * r5) * X ^ 7 +
      C (r1 * r2 * t ^ 3 + r1 * t ^ 4 + r2 * r3 * t ^ 2 + r3 * r4 * t + r4 * r5) * X ^ 6 +
      C (r1 ^ 2 * t ^ 4 + r2 ^ 2 * t ^ 3 + r3 ^ 2 * t ^ 2 + r4 ^ 2 * t + r5 ^ 2 + t ^ 5) *
        X ^ 5 +
      C (t * (r1 * r2 * t ^ 3 + r1 * t ^ 4 + r2 * r3 * t ^ 2 + r3 * r4 * t + r4 * r5)) *
        X ^ 4 +
      C (t ^ 2 * (r1 * r3 * t ^ 2 + r2 * r4 * t + r2 * t ^ 3 + r3 * r5)) * X ^ 3 +
      C (t ^ 3 * (r1 * r4 * t + r2 * r5 + r3 * t ^ 2)) * X ^ 2 +
      C (t ^ 4 * (r1 * r5 + r4 * t)) * X + C (r5 * t ^ 5) := by
  simp only [map_add, map_mul, map_pow]
  ring

private lemma dobbertin_poly_rhs {L : Type*} [CommRing L] [CharP L 2]
    (s t r5 d1 d2 d3 d4 d5 : L) :
    C r5 * ((X ^ 2 + X + C t) ^ 5 + C (d1 * s) * X * (X ^ 2 + X + C t) ^ 4 +
      C (d2 * s ^ 2) * X ^ 2 * (X ^ 2 + X + C t) ^ 3 +
      C (d3 * s ^ 3) * X ^ 3 * (X ^ 2 + X + C t) ^ 2 +
      C (d4 * s ^ 4) * X ^ 4 * (X ^ 2 + X + C t) + C (d5 * s ^ 5) * X ^ 5) =
    C r5 * X ^ 10 + C (r5 * s * d1 + r5) * X ^ 9 +
      C (r5 * t + r5 * s ^ 2 * d2) * X ^ 8 +
      C (r5 * s ^ 3 * d3 + r5 * s ^ 2 * d2) * X ^ 7 +
      C (r5 * t * s ^ 2 * d2 + r5 * s ^ 4 * d4 + r5 * s ^ 2 * d2 + r5) * X ^ 6 +
      C (r5 * (s ^ 5 * d5 + s ^ 4 * d4 + s ^ 3 * d3 + s ^ 2 * d2 + s * d1 + 1)) * X ^ 5 +
      C (t * (r5 * t * s ^ 2 * d2 + r5 * s ^ 4 * d4 + r5 * s ^ 2 * d2 + r5)) * X ^ 4 +
      C (t ^ 2 * (r5 * s ^ 3 * d3 + r5 * s ^ 2 * d2)) * X ^ 3 +
      C (t ^ 3 * (r5 * t + r5 * s ^ 2 * d2)) * X ^ 2 +
      C (t ^ 4 * (r5 * s * d1 + r5)) * X + C (r5 * t ^ 5) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have h2P : (2 : L[X]) = 0 := by
    rw [← map_ofNat C 2, h20, map_zero]
  have hU2 : (X ^ 2 + X + C t) ^ 2 = X ^ 4 + X ^ 2 + C t ^ 2 := by
    linear_combination (X ^ 3 + X ^ 2 * C t + X * C t) * h2P
  have hU3 : (X ^ 2 + X + C t) ^ 3 = (X ^ 4 + X ^ 2 + C t ^ 2) * (X ^ 2 + X + C t) := by
    rw [pow_succ, hU2]
  have hU4 : (X ^ 2 + X + C t) ^ 4 = X ^ 8 + X ^ 4 + C t ^ 4 := by
    have : (X ^ 2 + X + C t) ^ 4 = ((X ^ 2 + X + C t) ^ 2) ^ 2 := by ring
    rw [this, hU2]
    linear_combination (X ^ 6 + X ^ 4 * C t ^ 2 + X ^ 2 * C t ^ 2) * h2P
  have hU5 : (X ^ 2 + X + C t) ^ 5 = (X ^ 8 + X ^ 4 + C t ^ 4) * (X ^ 2 + X + C t) := by
    rw [pow_succ, hU4]
  rw [hU5, hU4, hU3, hU2]
  simp only [map_add, map_mul, map_pow, map_one]
  ring

private lemma dobbertin_s_nonzero_coeffs {L : Type*} [CommRing L] [CharP L 2]
    {s t r1 r2 r3 r4 r5 d1 d2 d3 d4 d5 : L}
    (hpoly :
      (X ^ 5 + C r1 * X ^ 4 + C r2 * X ^ 3 + C r3 * X ^ 2 + C r4 * X + C r5) *
      (C r5 * X ^ 5 + C (r4 * t) * X ^ 4 + C (r3 * t ^ 2) * X ^ 3 +
        C (r2 * t ^ 3) * X ^ 2 + C (r1 * t ^ 4) * X + C (t ^ 5)) =
      C r5 * ((X ^ 2 + X + C t) ^ 5 + C (d1 * s) * X * (X ^ 2 + X + C t) ^ 4 +
        C (d2 * s ^ 2) * X ^ 2 * (X ^ 2 + X + C t) ^ 3 +
        C (d3 * s ^ 3) * X ^ 3 * (X ^ 2 + X + C t) ^ 2 +
        C (d4 * s ^ 4) * X ^ 4 * (X ^ 2 + X + C t) + C (d5 * s ^ 5) * X ^ 5)) :
    (r1 * r5 + r4 * t = r5 * s * d1 + r5) ∧
    (r1 * r4 * t + r2 * r5 + r3 * t ^ 2 = r5 * t + r5 * s ^ 2 * d2) ∧
    (r1 * r3 * t ^ 2 + r2 * r4 * t + r2 * t ^ 3 + r3 * r5 = r5 * s ^ 3 * d3 + r5 * s ^ 2 * d2) ∧
    (r1 * r2 * t ^ 3 + r1 * t ^ 4 + r2 * r3 * t ^ 2 + r3 * r4 * t + r4 * r5 =
      r5 * t * s ^ 2 * d2 + r5 * s ^ 4 * d4 + r5 * s ^ 2 * d2 + r5) := by
  rw [dobbertin_poly_lhs, dobbertin_poly_rhs] at hpoly
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun P : L[X] ↦ P.coeff 9) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa using h
  · have h := congrArg (fun P : L[X] ↦ P.coeff 8) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa using h
  · have h := congrArg (fun P : L[X] ↦ P.coeff 7) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa using h
  · have h := congrArg (fun P : L[X] ↦ P.coeff 6) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa using h

/-- The `s ≠ 0` algebraic elimination: from the coefficient identities and the two
norm relations `r4`, `r5`, deduce `eq3` (`A * t + B = 0`), `eq2`, and `s^2 * C2 + C0 = 0`,
together with explicit linear formulas for `r1, r2, r3, r4, r5`. -/
private lemma dobbertin_s_nonzero_elim {L : Type*} [Field L] [CharP L 2]
    {s t r1 r2 r3 r4 r5 d1 d2 d3 d4 d5 : L}
    (hs : s ≠ 0) (ht : t ≠ 0) (hd5 : d5 ≠ 0)
    (hr5_norm : r5 * s * d5 = t ^ 2)
    (hr4 : r4 = s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3)
    (hr5 : r5 = s ^ 2 * t + t + r1 * (t + t ^ 2) + r2 * t + r3 * t)
    (hT9 : r1 * r5 + r4 * t = r5 * s * d1 + r5)
    (hT8 : r1 * r4 * t + r2 * r5 + r3 * t ^ 2 = r5 * t + r5 * s ^ 2 * d2)
    (hT7 : r1 * r3 * t ^ 2 + r2 * r4 * t + r2 * t ^ 3 + r3 * r5 =
      r5 * s ^ 3 * d3 + r5 * s ^ 2 * d2)
    (hT6 : r1 * r2 * t ^ 3 + r1 * t ^ 4 + r2 * r3 * t ^ 2 + r3 * r4 * t + r4 * r5 =
      r5 * t * s ^ 2 * d2 + r5 * s ^ 4 * d4 + r5 * s ^ 2 * d2 + r5) :
    (r1 * s * d5 = s ^ 2 * d4 + 1) ∧
    (r2 * s ^ 2 * d5 ^ 2 = s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) +
      s ^ 2 * d5 ^ 2 * (1 + t) + s * d5 * (s ^ 2 * d4 + 1)) ∧
    (r3 * s ^ 2 * d5 ^ 2 = s * d5 * t + s ^ 2 * d5 ^ 2 * (s ^ 2 + 1) +
      r1 * s ^ 2 * d5 ^ 2 + r2 * s ^ 2 * d5 ^ 2 + t * r1 * s ^ 2 * d5 ^ 2) ∧
    ((s ^ 3 * d4 * d5 ^ 2 + s ^ 2 * d5 ^ 3) * t +
      (s ^ 4 * d5 ^ 3 + s ^ 3 * d1 * d4 * d5 + s ^ 3 * d2 * d5 ^ 2 + s ^ 3 * d4 ^ 2 +
        s ^ 2 * d1 * d5 ^ 2 + s ^ 2 * d4 * d5 + s * d4 + s * d5 ^ 2 + d5) = 0) ∧
    (s ^ 4 * d5 ^ 4 * t ^ 2 + (s ^ 6 * d4 ^ 2 * d5 ^ 2 + s ^ 5 * d4 * d5 ^ 3) * t +
      (s ^ 7 * d4 * d5 ^ 3 + s ^ 6 * d3 * d5 ^ 3 + s ^ 6 * d5 ^ 4 +
        s ^ 5 * d1 * d4 * d5 ^ 2 + s ^ 5 * d4 ^ 2 * d5 + s ^ 4 * d1 ^ 2 * d5 ^ 2 +
        s ^ 4 * d4 ^ 2 + s ^ 4 * d4 * d5 ^ 2 + s ^ 3 * d4 * d5 + s ^ 2 * d5 ^ 2 + 1) = 0) ∧
    (s ^ 2 * (d1 * d4 ^ 4 * d5 + d2 * d4 ^ 3 * d5 ^ 2 + d3 * d4 ^ 2 * d5 ^ 3 +
        d4 ^ 5 + d4 ^ 2 * d5 ^ 4 + d5 ^ 6) +
      (d1 * d4 ^ 2 * d5 ^ 3 + d2 ^ 2 * d5 ^ 4 + d2 * d4 * d5 ^ 4 + d3 * d5 ^ 5 +
        d4 ^ 4 + d4 ^ 3 * d5 ^ 2 + d5 ^ 6) = 0) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hr5_ne : r5 ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hr5_norm
    exact ht (eq_zero_of_pow_eq_zero hr5_norm.symm)
  -- Step 1: solve r1 from T6 + (t + 1) * T8.
  have hr1_eq : r1 * s * d5 = s ^ 2 * d4 + 1 := by
    have hid := dobbertin_id_T6_T8 s t r1 r2 r3
    dsimp only at hid
    rw [← hr4, ← hr5] at hid
    have hcomb : s ^ 2 * (r5 + t ^ 2 * r1) = r5 * s ^ 4 * d4 := by
      rw [← hid, hT6, hT8]
      linear_combination (r5 * t * s ^ 2 * d2 + r5 * s ^ 2 * d2 + r5 * t ^ 2 + r5 * t + r5) * h20
    have hstep : s ^ 2 * r5 * (s ^ 2 * d4 + 1 + r1 * s * d5) = 0 := by
      have h1 : s ^ 2 * r5 * s ^ 2 * d4 = s ^ 2 * r5 + s ^ 2 * t ^ 2 * r1 := by
        linear_combination -hcomb
      rw [← hr5_norm] at h1
      linear_combination h1 + s ^ 2 * r5 * (1 + r1 * s * d5) * h20
    have h0 := (mul_eq_zero.mp hstep).resolve_left (mul_ne_zero (pow_ne_zero 2 hs) hr5_ne)
    exact eq_of_add_eq_zero_charTwo (by linear_combination h0)
  -- Step 2: solve r2 from T9.
  have hr2_eq : r2 * s ^ 2 * d5 ^ 2 = s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) +
      s ^ 2 * d5 ^ 2 * (1 + t) + s * d5 * (s ^ 2 * d4 + 1) := by
    have hid := dobbertin_id_T9 s t r1 r2 r3
    dsimp only at hid
    rw [← hr4, ← hr5] at hid
    have hstep : r1 * r5 + t ^ 2 * (1 + t + r1 + r2) = r5 * s * d1 := by
      have h1 : r1 * r5 + r4 * t + r5 = r5 * s * d1 := by
        rw [hT9, add_assoc, add_self_eq_zero_charTwo, add_zero]
      rw [← hid, h1]
    rw [← hr5_norm] at hstep
    have hlin : r5 * (r1 + s * d5 * (1 + t + r1 + r2) + s * d1) = 0 := by
      linear_combination hstep + r5 * s * d1 * h20
    have hlin0 := (mul_eq_zero.mp hlin).resolve_left hr5_ne
    have hmul : s * d5 * (r1 + s * d5 * (1 + t + r1 + r2) + s * d1) = 0 := by
      rw [hlin0, mul_zero]
    have hsub : (r1 * s * d5) + s ^ 2 * d5 ^ 2 * (1 + t) + s * d5 * (r1 * s * d5) +
        r2 * s ^ 2 * d5 ^ 2 + s ^ 2 * d5 * d1 = 0 := by
      linear_combination hmul
    rw [hr1_eq] at hsub
    exact eq_of_add_eq_zero_charTwo (by linear_combination hsub)
  -- Step 3: solve r3 from hr5 and hr5_norm.
  have hr3_eq : r3 * s ^ 2 * d5 ^ 2 = s * d5 * t + s ^ 2 * d5 ^ 2 * (s ^ 2 + 1) +
      r1 * s ^ 2 * d5 ^ 2 + r2 * s ^ 2 * d5 ^ 2 + t * r1 * s ^ 2 * d5 ^ 2 := by
    have h1 : t * (s * d5 * (s ^ 2 + 1 + r1 + r2 + r3 + t * r1) + t) = 0 := by
      have h2 : r5 * s * d5 = t * (s * d5 * (s ^ 2 + 1 + r1 + r2 + r3 + t * r1)) := by
        rw [hr5]; ring
      rw [h2] at hr5_norm
      linear_combination hr5_norm + t ^ 2 * h20
    have h0 := (mul_eq_zero.mp h1).resolve_left ht
    have hmul : s * d5 * (s * d5 * (s ^ 2 + 1 + r1 + r2 + r3 + t * r1) + t) = 0 := by
      rw [h0, mul_zero]
    exact eq_of_add_eq_zero_charTwo (by linear_combination hmul)
  -- Step 4: derive eq3 from T8.
  have heq3 : (s ^ 3 * d4 * d5 ^ 2 + s ^ 2 * d5 ^ 3) * t +
      (s ^ 4 * d5 ^ 3 + s ^ 3 * d1 * d4 * d5 + s ^ 3 * d2 * d5 ^ 2 + s ^ 3 * d4 ^ 2 +
        s ^ 2 * d1 * d5 ^ 2 + s ^ 2 * d4 * d5 + s * d4 + s * d5 ^ 2 + d5) = 0 := by
    have hid := dobbertin_id_T8 s t r1 r2 r3
    dsimp only at hid
    rw [← hr4, ← hr5] at hid
    have hV3 : t * (s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r2 + t * r2 + t +
        r1 ^ 2 + r1 * r3 + r1 + r2 ^ 2 + r2 * r3 + r2) = r5 * s ^ 2 * d2 := by
      rw [← hid, hT8]
      linear_combination r5 * t * h20
    have hV3_d5 : t * ((s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r2 + t * r2 + t +
        r1 ^ 2 + r1 * r3 + r1 + r2 ^ 2 + r2 * r3 + r2) * d5 + d2 * s * t) = 0 := by
      have h1 : t * (s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r2 + t * r2 + t +
          r1 ^ 2 + r1 * r3 + r1 + r2 ^ 2 + r2 * r3 + r2) * d5 = r5 * s * d5 * (s * d2) := by
        linear_combination d5 * hV3
      rw [hr5_norm] at h1
      linear_combination h1 + d2 * s * t ^ 2 * h20
    have hV3_0 := (mul_eq_zero.mp hV3_d5).resolve_left ht
    set M := s ^ 2 * d5 ^ 2
    set R1 := s * d5 * (s ^ 2 * d4 + 1)
    set R2 := s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) + M * (1 + t) + R1
    set R3 := s * d5 * t + M * (s ^ 2 + 1) + R1 + R2 + t * R1
    have hR1 : r1 * M = R1 := by
      calc r1 * M = s * d5 * (r1 * s * d5) := by ring
        _ = R1 := by rw [hr1_eq]
    have hR2 : r2 * M = R2 := by
      have : r2 * M = r2 * s ^ 2 * d5 ^ 2 := by ring
      rw [this, hr2_eq]
    have hR3 : r3 * M = R3 := by
      linear_combination hr3_eq + (1 + t) * hR1 + hR2
    have hmul : s ^ 2 * t * M ^ 2 + s ^ 2 * R1 * M + s ^ 2 * R2 * M + t * R2 * M + t * M ^ 2 +
        R1 ^ 2 + R1 * R3 + R1 * M + R2 ^ 2 + R2 * R3 + R2 * M +
        d2 * s * t * s ^ 4 * d5 ^ 3 = 0 := by
      rw [← hR1, ← hR2, ← hR3]
      have hscaled : s ^ 4 * d5 ^ 3 * ((s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r2 + t * r2 + t +
          r1 ^ 2 + r1 * r3 + r1 + r2 ^ 2 + r2 * r3 + r2) * d5 + d2 * s * t) = 0 := by
        rw [hV3_0, mul_zero]
      linear_combination hscaled
    have hfac := dobbertin_id_eq3 s t d1 d2 d4 d5
    dsimp only at hfac
    rw [hfac] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs) ht) hd5)
  -- Step 5: derive eq2 from T7 + T8.
  have heq2 : s ^ 4 * d5 ^ 4 * t ^ 2 + (s ^ 6 * d4 ^ 2 * d5 ^ 2 + s ^ 5 * d4 * d5 ^ 3) * t +
      (s ^ 7 * d4 * d5 ^ 3 + s ^ 6 * d3 * d5 ^ 3 + s ^ 6 * d5 ^ 4 +
        s ^ 5 * d1 * d4 * d5 ^ 2 + s ^ 5 * d4 ^ 2 * d5 + s ^ 4 * d1 ^ 2 * d5 ^ 2 +
        s ^ 4 * d4 ^ 2 + s ^ 4 * d4 * d5 ^ 2 + s ^ 3 * d4 * d5 + s ^ 2 * d5 ^ 2 + 1) = 0 := by
    have hid := dobbertin_id_T7_T8 s t r1 r2 r3
    dsimp only at hid
    rw [← hr4, ← hr5] at hid
    have hV2 : t * (s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r3 + t * r2 ^ 2 + t +
        r1 ^ 2 + r1 * r2 + r1 + r2 * r3 + r3 ^ 2 + r3) = r5 * s ^ 3 * d3 := by
      rw [← hid, hT7, hT8]
      linear_combination (r5 * s ^ 2 * d2 + r5 * t) * h20
    have hV2_d5 : t * ((s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r3 + t * r2 ^ 2 + t +
        r1 ^ 2 + r1 * r2 + r1 + r2 * r3 + r3 ^ 2 + r3) * d5 + d3 * s ^ 2 * t) = 0 := by
      have h1 : t * (s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r3 + t * r2 ^ 2 + t +
          r1 ^ 2 + r1 * r2 + r1 + r2 * r3 + r3 ^ 2 + r3) * d5 = r5 * s * d5 * (s ^ 2 * d3) := by
        linear_combination d5 * hV2
      rw [hr5_norm] at h1
      linear_combination h1 + d3 * s ^ 2 * t ^ 2 * h20
    have hV2_0 := (mul_eq_zero.mp hV2_d5).resolve_left ht
    set M := s ^ 2 * d5 ^ 2
    set R1 := s * d5 * (s ^ 2 * d4 + 1)
    set R2 := s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) + M * (1 + t) + R1
    set R3 := s * d5 * t + M * (s ^ 2 + 1) + R1 + R2 + t * R1
    have hR1 : r1 * M = R1 := by
      calc r1 * M = s * d5 * (r1 * s * d5) := by ring
        _ = R1 := by rw [hr1_eq]
    have hR2 : r2 * M = R2 := by
      have : r2 * M = r2 * s ^ 2 * d5 ^ 2 := by ring
      rw [this, hr2_eq]
    have hR3 : r3 * M = R3 := by
      linear_combination hr3_eq + (1 + t) * hR1 + hR2
    have hmul : s ^ 2 * t * M ^ 2 + s ^ 2 * R1 * M + s ^ 2 * R3 * M + t * R2 ^ 2 + t * M ^ 2 +
        R1 ^ 2 + R1 * R2 + R1 * M + R2 * R3 + R3 ^ 2 + R3 * M + d3 * s ^ 2 * t * s ^ 4 * d5 ^ 3 =
        0 := by
      rw [← hR1, ← hR2, ← hR3]
      have hscaled : s ^ 4 * d5 ^ 3 * ((s ^ 2 * t + s ^ 2 * r1 + s ^ 2 * r3 + t * r2 ^ 2 + t +
          r1 ^ 2 + r1 * r2 + r1 + r2 * r3 + r3 ^ 2 + r3) * d5 + d3 * s ^ 2 * t) = 0 := by
        rw [hV2_0, mul_zero]
      linear_combination hscaled
    have hfac := dobbertin_id_eq2 s t d1 d3 d4 d5
    dsimp only at hfac
    rw [hfac] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left ht
  -- Step 6: eliminate t between eq3 and eq2 to obtain s^2 * C2 + C0 = 0.
  have hmain : s ^ 2 * (d1 * d4 ^ 4 * d5 + d2 * d4 ^ 3 * d5 ^ 2 + d3 * d4 ^ 2 * d5 ^ 3 +
        d4 ^ 5 + d4 ^ 2 * d5 ^ 4 + d5 ^ 6) +
      (d1 * d4 ^ 2 * d5 ^ 3 + d2 ^ 2 * d5 ^ 4 + d2 * d4 * d5 ^ 4 + d3 * d5 ^ 5 +
        d4 ^ 4 + d4 ^ 3 * d5 ^ 2 + d5 ^ 6) = 0 := by
    set A : L := s ^ 3 * d4 * d5 ^ 2 + s ^ 2 * d5 ^ 3
    set B : L := s ^ 4 * d5 ^ 3 + s ^ 3 * d1 * d4 * d5 + s ^ 3 * d2 * d5 ^ 2 + s ^ 3 * d4 ^ 2 +
      s ^ 2 * d1 * d5 ^ 2 + s ^ 2 * d4 * d5 + s * d4 + s * d5 ^ 2 + d5
    set c2 : L := s ^ 4 * d5 ^ 4
    set c1 : L := s ^ 6 * d4 ^ 2 * d5 ^ 2 + s ^ 5 * d4 * d5 ^ 3
    set c0 : L := s ^ 7 * d4 * d5 ^ 3 + s ^ 6 * d3 * d5 ^ 3 + s ^ 6 * d5 ^ 4 +
      s ^ 5 * d1 * d4 * d5 ^ 2 + s ^ 5 * d4 ^ 2 * d5 + s ^ 4 * d1 ^ 2 * d5 ^ 2 +
      s ^ 4 * d4 ^ 2 + s ^ 4 * d4 * d5 ^ 2 + s ^ 3 * d4 * d5 + s ^ 2 * d5 ^ 2 + 1
    have hAt : A * t = B := eq_of_add_eq_zero_charTwo heq3
    have helim : c2 * B ^ 2 + c1 * A * B + c0 * A ^ 2 = 0 := by
      have hmul := congrArg (fun z : L ↦ A ^ 2 * z) heq2
      rw [mul_zero] at hmul
      have hrew : A ^ 2 * (c2 * t ^ 2 + c1 * t + c0) =
          c2 * (A * t) ^ 2 + c1 * A * (A * t) + c0 * A ^ 2 := by ring
      rw [hrew, hAt] at hmul
      exact hmul
    have hfac := dobbertin_id_elim_t s d1 d2 d3 d4 d5
    dsimp only at hfac
    rw [hfac] at helim
    exact (mul_eq_zero.mp helim).resolve_left (mul_ne_zero (pow_ne_zero 10 hs) (pow_ne_zero 4 hd5))
  exact ⟨hr1_eq, hr2_eq, hr3_eq, heq3, heq2, hmain⟩

/-! ### Dobbertin's APN Theorem -/

/-- Auxiliary lemma: if `S` is a set in a field of characteristic `2` such that any two elements
satisfy `x^2 + x = y^2 + y`, then `Set.ncard S ≤ 2`. -/
private lemma ncard_le_two_of_quad_eq {L : Type*} [Field L] [Finite L] [CharP L 2]
    {S : Set L} (h : ∀ x ∈ S, ∀ y ∈ S, x ^ 2 + x = y ^ 2 + y) :
    Set.ncard S ≤ 2 := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hsub : S ⊆ ({x₀, x₀ + 1} : Set L) := by
      intro x hx
      have heq := h x hx x₀ hx₀
      have hfac : (x + x₀) * (x + x₀ + 1) = 0 := by
        have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
        grind
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl (eq_of_add_eq_zero_charTwo h0)
      · exact Or.inr (eq_of_add_eq_zero_charTwo (by linear_combination h1))
    calc
      Set.ncard S ≤ Set.ncard ({x₀, x₀ + 1} : Set L) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le 2

private def eq3Val {L : Type*} [CommRing L] (s t d1 d2 d4 d5 : L) : L :=
  (s ^ 3 * d4 * d5 ^ 2 + s ^ 2 * d5 ^ 3) * t +
    (s ^ 4 * d5 ^ 3 + s ^ 3 * d1 * d4 * d5 + s ^ 3 * d2 * d5 ^ 2 + s ^ 3 * d4 ^ 2 +
      s ^ 2 * d1 * d5 ^ 2 + s ^ 2 * d4 * d5 + s * d4 + s * d5 ^ 2 + d5)

private def eq2Val {L : Type*} [CommRing L] (s t d1 d3 d4 d5 : L) : L :=
  s ^ 4 * d5 ^ 4 * t ^ 2 + (s ^ 6 * d4 ^ 2 * d5 ^ 2 + s ^ 5 * d4 * d5 ^ 3) * t +
    (s ^ 7 * d4 * d5 ^ 3 + s ^ 6 * d3 * d5 ^ 3 + s ^ 6 * d5 ^ 4 +
      s ^ 5 * d1 * d4 * d5 ^ 2 + s ^ 5 * d4 ^ 2 * d5 + s ^ 4 * d1 ^ 2 * d5 ^ 2 +
      s ^ 4 * d4 ^ 2 + s ^ 4 * d4 * d5 ^ 2 + s ^ 3 * d4 * d5 + s ^ 2 * d5 ^ 2 + 1)

private def C2Val {L : Type*} [CommRing L] (d1 d2 d3 d4 d5 : L) : L :=
  d1 * d4 ^ 4 * d5 + d2 * d4 ^ 3 * d5 ^ 2 + d3 * d4 ^ 2 * d5 ^ 3 +
    d4 ^ 5 + d4 ^ 2 * d5 ^ 4 + d5 ^ 6

private def C0Val {L : Type*} [CommRing L] (d1 d2 d3 d4 d5 : L) : L :=
  d1 * d4 ^ 2 * d5 ^ 3 + d2 ^ 2 * d5 ^ 4 + d2 * d4 * d5 ^ 4 + d3 * d5 ^ 5 +
    d4 ^ 4 + d4 ^ 3 * d5 ^ 2 + d5 ^ 6

private lemma prod_five_pair_poly {L : Type*} [CommRing L] [CharP L 2]
    {α x0 x1 x2 x3 x4 v0 v1 v2 v3 v4 p1 p2 p3 p4 p5 d1 d2 d3 d4 d5 : L}
    (hp1 : p1 = sym1 x0 x1 x2 x3 x4) (hp2 : p2 = sym2 x0 x1 x2 x3 x4)
    (hp3 : p3 = sym3 x0 x1 x2 x3 x4) (hp4 : p4 = sym4 x0 x1 x2 x3 x4)
    (hp5 : p5 = sym5 x0 x1 x2 x3 x4)
    (hd1 : d1 = sym1 v0 v1 v2 v3 v4) (hd2 : d2 = sym2 v0 v1 v2 v3 v4)
    (hd3 : d3 = sym3 v0 v1 v2 v3 v4) (hd4 : d4 = sym4 v0 v1 v2 v3 v4)
    (hd5 : d5 = sym5 v0 v1 v2 v3 v4)
    (h0 : x0 ^ 2 + x0 = α * v0) (h1 : x1 ^ 2 + x1 = α * v1)
    (h2 : x2 ^ 2 + x2 = α * v2) (h3 : x3 ^ 2 + x3 = α * v3)
    (h4 : x4 ^ 2 + x4 = α * v4) :
    (X ^ 5 + C p1 * X ^ 4 + C p2 * X ^ 3 + C p3 * X ^ 2 + C p4 * X + C p5) *
    ((X + 1) ^ 5 + C p1 * (X + 1) ^ 4 + C p2 * (X + 1) ^ 3 +
      C p3 * (X + 1) ^ 2 + C p4 * (X + 1) + C p5) =
    (X ^ 2 + X) ^ 5 + C (d1 * α) * (X ^ 2 + X) ^ 4 + C (d2 * α ^ 2) * (X ^ 2 + X) ^ 3 +
      C (d3 * α ^ 3) * (X ^ 2 + X) ^ 2 + C (d4 * α ^ 4) * (X ^ 2 + X) +
      C (d5 * α ^ 5) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hP0 := prod_five_poly x0 x1 x2 x3 x4
  rw [← hp1, ← hp2, ← hp3, ← hp4, ← hp5] at hP0
  have hP1 : (X + 1 + C x0) * (X + 1 + C x1) * (X + 1 + C x2) * (X + 1 + C x3) *
      (X + 1 + C x4) =
      (X + 1) ^ 5 + C p1 * (X + 1) ^ 4 + C p2 * (X + 1) ^ 3 +
        C p3 * (X + 1) ^ 2 + C p4 * (X + 1) + C p5 := by
    rw [hp1, hp2, hp3, hp4, hp5]
    simpa only [one_mul, one_pow, mul_one] using
      prod_five_homog_poly (X + 1 : L[X]) 1 x0 x1 x2 x3 x4
  have hpair : ∀ (xi vi : L), xi ^ 2 + xi = α * vi →
      (X + C xi) * (X + 1 + C xi) = (X ^ 2 + X) + C α * C vi := by
    intro xi vi hxi
    have h2P : (2 : L[X]) = 0 := by rw [← map_ofNat C 2, h20, map_zero]
    have hcxi : C xi ^ 2 + C xi = C α * C vi := by rw [← map_pow, ← map_add, ← map_mul, hxi]
    linear_combination hcxi + X * C xi * h2P
  rw [← hP0, ← hP1]
  calc
    (X + C x0) * (X + C x1) * (X + C x2) * (X + C x3) * (X + C x4) *
        ((X + 1 + C x0) * (X + 1 + C x1) * (X + 1 + C x2) * (X + 1 + C x3) *
          (X + 1 + C x4))
        = ((X + C x0) * (X + 1 + C x0)) * ((X + C x1) * (X + 1 + C x1)) *
          ((X + C x2) * (X + 1 + C x2)) * ((X + C x3) * (X + 1 + C x3)) *
          ((X + C x4) * (X + 1 + C x4)) := by ring
    _ = ((X ^ 2 + X) + C α * C v0) * ((X ^ 2 + X) + C α * C v1) *
        ((X ^ 2 + X) + C α * C v2) * ((X ^ 2 + X) + C α * C v3) *
        ((X ^ 2 + X) + C α * C v4) := by
      rw [hpair x0 v0 h0, hpair x1 v1 h1, hpair x2 v2 h2, hpair x3 v3 h3, hpair x4 v4 h4]
    _ = (X ^ 2 + X) ^ 5 + C (d1 * α) * (X ^ 2 + X) ^ 4 +
        C (d2 * α ^ 2) * (X ^ 2 + X) ^ 3 + C (d3 * α ^ 3) * (X ^ 2 + X) ^ 2 +
        C (d4 * α ^ 4) * (X ^ 2 + X) + C (d5 * α ^ 5) := by
      rw [prod_five_homog_poly, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5]
      simp only [map_mul, map_pow]

private lemma prod_five_W_poly {L : Type*} [CommRing L] [CharP L 2]
    {s t W0 W1 W2 W3 W4 v0 v1 v2 v3 v4 r1 r2 r3 r4 r5 d1 d2 d3 d4 d5 : L}
    (hr1 : r1 = sym1 W0 W1 W2 W3 W4) (hr2 : r2 = sym2 W0 W1 W2 W3 W4)
    (hr3 : r3 = sym3 W0 W1 W2 W3 W4) (hr4 : r4 = sym4 W0 W1 W2 W3 W4)
    (hr5 : r5 = sym5 W0 W1 W2 W3 W4)
    (hd1 : d1 = sym1 v0 v1 v2 v3 v4) (hd2 : d2 = sym2 v0 v1 v2 v3 v4)
    (hd3 : d3 = sym3 v0 v1 v2 v3 v4) (hd4 : d4 = sym4 v0 v1 v2 v3 v4)
    (hd5 : d5 = sym5 v0 v1 v2 v3 v4)
    (h0 : W0 ^ 2 + (1 + s * v0) * W0 + t = 0) (h1 : W1 ^ 2 + (1 + s * v1) * W1 + t = 0)
    (h2 : W2 ^ 2 + (1 + s * v2) * W2 + t = 0) (h3 : W3 ^ 2 + (1 + s * v3) * W3 + t = 0)
    (h4 : W4 ^ 2 + (1 + s * v4) * W4 + t = 0) :
    (X ^ 5 + C r1 * X ^ 4 + C r2 * X ^ 3 + C r3 * X ^ 2 + C r4 * X + C r5) *
    (C r5 * X ^ 5 + C (r4 * t) * X ^ 4 + C (r3 * t ^ 2) * X ^ 3 +
      C (r2 * t ^ 3) * X ^ 2 + C (r1 * t ^ 4) * X + C (t ^ 5)) =
    C r5 * ((X ^ 2 + X + C t) ^ 5 + C (d1 * s) * X * (X ^ 2 + X + C t) ^ 4 +
      C (d2 * s ^ 2) * X ^ 2 * (X ^ 2 + X + C t) ^ 3 +
      C (d3 * s ^ 3) * X ^ 3 * (X ^ 2 + X + C t) ^ 2 +
      C (d4 * s ^ 4) * X ^ 4 * (X ^ 2 + X + C t) + C (d5 * s ^ 5) * X ^ 5) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hPR := prod_five_poly W0 W1 W2 W3 W4
  rw [← hr1, ← hr2, ← hr3, ← hr4, ← hr5] at hPR
  have hPRt : (C t + X * C W0) * (C t + X * C W1) * (C t + X * C W2) *
      (C t + X * C W3) * (C t + X * C W4) =
      C r5 * X ^ 5 + C (r4 * t) * X ^ 4 + C (r3 * t ^ 2) * X ^ 3 +
        C (r2 * t ^ 3) * X ^ 2 + C (r1 * t ^ 4) * X + C (t ^ 5) := by
    rw [prod_five_homog_poly (C t) X W0 W1 W2 W3 W4, ← hr1, ← hr2, ← hr3, ← hr4, ← hr5]
    simp only [map_mul, map_pow]
    ring
  have hfac_i : ∀ (Wi vi : L), Wi ^ 2 + (1 + s * vi) * Wi + t = 0 →
      (X + C Wi) * (C t + X * C Wi) = C Wi * ((X ^ 2 + X + C t) + (C s * X) * C vi) := by
    intro Wi vi hW
    have h2P : (2 : L[X]) = 0 := by rw [← map_ofNat C 2, h20, map_zero]
    have hWC : C Wi ^ 2 + (1 + C s * C vi) * C Wi + C t = 0 := by
      rw [← C.map_pow, ← C.map_mul, ← C.map_one, ← C.map_add, ← C.map_mul, ← C.map_add,
        ← C.map_add, hW, C.map_zero]
    linear_combination X * hWC - X * (1 + C s * C vi) * C Wi * h2P
  rw [← hPR, ← hPRt]
  calc
    (X + C W0) * (X + C W1) * (X + C W2) * (X + C W3) * (X + C W4) *
        ((C t + X * C W0) * (C t + X * C W1) * (C t + X * C W2) *
          (C t + X * C W3) * (C t + X * C W4))
        = ((X + C W0) * (C t + X * C W0)) * ((X + C W1) * (C t + X * C W1)) *
          ((X + C W2) * (C t + X * C W2)) * ((X + C W3) * (C t + X * C W3)) *
          ((X + C W4) * (C t + X * C W4)) := by ring
    _ = C (W0 * W1 * W2 * W3 * W4) *
        (((X ^ 2 + X + C t) + (C s * X) * C v0) *
          ((X ^ 2 + X + C t) + (C s * X) * C v1) *
          ((X ^ 2 + X + C t) + (C s * X) * C v2) *
          ((X ^ 2 + X + C t) + (C s * X) * C v3) *
          ((X ^ 2 + X + C t) + (C s * X) * C v4)) := by
      rw [hfac_i W0 v0 h0, hfac_i W1 v1 h1, hfac_i W2 v2 h2, hfac_i W3 v3 h3, hfac_i W4 v4 h4]
      simp only [map_mul]
      ring
    _ = C r5 * ((X ^ 2 + X + C t) ^ 5 + C (d1 * s) * X * (X ^ 2 + X + C t) ^ 4 +
        C (d2 * s ^ 2) * X ^ 2 * (X ^ 2 + X + C t) ^ 3 +
        C (d3 * s ^ 3) * X ^ 3 * (X ^ 2 + X + C t) ^ 2 +
        C (d4 * s ^ 4) * X ^ 4 * (X ^ 2 + X + C t) + C (d5 * s ^ 5) * X ^ 5) := by
      rw [prod_five_homog_poly, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5]
      have hW5 : W0 * W1 * W2 * W3 * W4 = r5 := hr5.symm
      rw [hW5]
      simp only [map_mul, map_pow]
      ring

private lemma dobbertin_r4_r5_of_eval {L : Type*} [CommRing L] [CharP L 2]
    {s r t r1 r2 r3 r4 r5 : L} (ht : t = r ^ 2 + r)
    (hRr : r ^ 5 + r1 * r ^ 4 + r2 * r ^ 3 + r3 * r ^ 2 + r4 * r + r5 = s ^ 2 * (r + t))
    (hRr1 : (r + 1) ^ 5 + r1 * (r + 1) ^ 4 + r2 * (r + 1) ^ 3 + r3 * (r + 1) ^ 2 +
      r4 * (r + 1) + r5 = s ^ 2 * (r + 1 + t)) :
    r4 = s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3 ∧
    r5 = s ^ 2 * t + t + r1 * (t + t ^ 2) + r2 * t + r3 * t := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  subst ht
  constructor <;> grind

/-- `s = 0` branch of `dobbertin_sol_data`: derives `C0Val = 0` and `x^2 + x = d5⁻¹ * v`. -/
private lemma dobbertin_sol_s_zero {L : Type*} [Field L] [CharP L 2] {k : ℕ}
    {v0 v1 v2 v3 v4 d1 d2 d3 d4 d5 x α : L}
    (hv1 : v1 = v0 ^ (2 ^ k)) (hv2 : v2 = v1 ^ (2 ^ k))
    (hv3 : v3 = v2 ^ (2 ^ k)) (hv4 : v4 = v3 ^ (2 ^ k))
    (hd1_def : d1 = sym1 v0 v1 v2 v3 v4) (hd2_def : d2 = sym2 v0 v1 v2 v3 v4)
    (hd3_def : d3 = sym3 v0 v1 v2 v3 v4) (hd4_def : d4 = sym4 v0 v1 v2 v3 v4)
    (hd5_def : d5 = sym5 v0 v1 v2 v3 v4)
    (hd5_ne : d5 ≠ 0) (hα_ne : α ≠ 0) (hα_pow : α ^ (2 ^ k) = α)
    (hα_sq : α ^ 2 = relNorm5 k x) (hβ_sq : α ^ 2 = relNorm5 k (x + 1))
    (hx2_eq : x ^ 2 + x = α * v0) :
    C0Val d1 d2 d3 d4 d5 = 0 ∧ x ^ 2 + x = d5⁻¹ * v0 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hd5_eq : d5 = relNorm5 k v0 := by rw [hd5_def, hv4, hv3, hv2, hv1]; rfl
  have hαd5 : α * d5 = 1 := by
    have hN := congrArg (relNorm5 k) hx2_eq
    rw [show x ^ 2 + x = x * (x + 1) by ring, relNorm5_mul, ← hα_sq, ← hβ_sq,
      relNorm5_mul, relNorm5_of_pow_eq hα_pow, ← hd5_eq] at hN
    have hmul : α ^ 4 * (α * d5) = α ^ 4 * 1 := by linear_combination -hN
    exact mul_left_cancel₀ (pow_ne_zero 4 hα_ne) hmul
  set x0 : L := x; set x1 : L := x0 ^ (2 ^ k); set x2 : L := x1 ^ (2 ^ k)
  set x3 : L := x2 ^ (2 ^ k); set x4 : L := x3 ^ (2 ^ k)
  obtain ⟨p1, hp1⟩ : ∃ z : L, z = sym1 x0 x1 x2 x3 x4 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ z : L, z = sym2 x0 x1 x2 x3 x4 := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ z : L, z = sym3 x0 x1 x2 x3 x4 := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ z : L, z = sym4 x0 x1 x2 x3 x4 := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ z : L, z = sym5 x0 x1 x2 x3 x4 := ⟨_, rfl⟩
  have hp5_eq : p5 = α ^ 2 := by rw [hp5]; exact hα_sq.symm
  have hp4_eq : p4 = 1 + p1 + p2 + p3 := by
    have hP1 := prod_five_add (1 : L) x0 x1 x2 x3 x4
    rw [← hp1, ← hp2, ← hp3, ← hp4, ← hp5] at hP1
    have hN1 : (1 + x0) * (1 + x1) * (1 + x2) * (1 + x3) * (1 + x4) = relNorm5 k (x + 1) := by
      unfold relNorm5
      simp only [add_pow_two_pow, one_pow, add_comm (1 : L)]
      rfl
    rw [hN1, ← hβ_sq, ← hp5_eq] at hP1
    linear_combination -hP1 - (1 + p1 + p2 + p3) * h20
  have hconj_x : ∀ (t u : L), t ^ 2 + t = α * u →
      (t ^ (2 ^ k)) ^ 2 + t ^ (2 ^ k) = α * u ^ (2 ^ k) := by
    intro t u ht
    have hp := congrArg (· ^ (2 ^ k)) ht
    rw [add_pow_two_pow, mul_pow, hα_pow, show (t ^ 2) ^ (2 ^ k) = (t ^ (2 ^ k)) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]] at hp
    exact hp
  have hx1_q : x1 ^ 2 + x1 = α * v1 := by rw [hv1]; exact hconj_x x0 v0 hx2_eq
  have hx2_q : x2 ^ 2 + x2 = α * v2 := by rw [hv2]; exact hconj_x x1 v1 hx1_q
  have hx3_q : x3 ^ 2 + x3 = α * v3 := by rw [hv3]; exact hconj_x x2 v2 hx2_q
  have hx4_q : x4 ^ 2 + x4 = α * v4 := by rw [hv4]; exact hconj_x x3 v3 hx3_q
  have hpoly0 := prod_five_pair_poly hp1 hp2 hp3 hp4 hp5 hd1_def hd2_def hd3_def hd4_def hd5_def
    hx2_eq hx1_q hx2_q hx3_q hx4_q
  have hC0 : C0Val d1 d2 d3 d4 d5 = 0 :=
    dobbertin_s_zero_C0_eq_zero hα_ne hαd5 hp5_eq hp4_eq hpoly0
  have hα_inv : α = d5⁻¹ := by
    apply mul_right_cancel₀ hd5_ne
    rw [hαd5, inv_mul_cancel₀ hd5_ne]
  exact ⟨hC0, by rw [hx2_eq, hα_inv]⟩

/-- `s ≠ 0` branch of `dobbertin_sol_data`. -/
private lemma dobbertin_sol_s_nonzero {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hcardK : Fintype.card K = 2 ^ k)
    {v0 v1 v2 v3 v4 d1 d2 d3 d4 d5 x α β s : L}
    (hvK : v0 ∉ Set.range (algebraMap K L))
    (hv1 : v1 = v0 ^ (2 ^ k)) (hv2 : v2 = v1 ^ (2 ^ k))
    (hv3 : v3 = v2 ^ (2 ^ k)) (hv4 : v4 = v3 ^ (2 ^ k))
    (hd1_def : d1 = sym1 v0 v1 v2 v3 v4) (hd2_def : d2 = sym2 v0 v1 v2 v3 v4)
    (hd3_def : d3 = sym3 v0 v1 v2 v3 v4) (hd4_def : d4 = sym4 v0 v1 v2 v3 v4)
    (hd5_def : d5 = sym5 v0 v1 v2 v3 v4)
    (hd5_ne : d5 ≠ 0) (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0)
    (hα_pow : α ^ (2 ^ k) = α) (hα_sq : α ^ 2 = relNorm5 k x)
    (hβ_sq : β ^ 2 = relNorm5 k (x + 1)) (hs_def : s = α + β)
    (hs_pow : s ^ (2 ^ k) = s) (hs0 : s ≠ 0) (hquad_v : x ^ 2 + x = v0 * (s * x + α)) :
    s ^ 2 * C2Val d1 d2 d3 d4 d5 + C0Val d1 d2 d3 d4 d5 = 0 ∧
      ∃ t W : L, t ≠ 0 ∧ t ^ (2 ^ k) = t ∧ x ^ 2 + x = s * v0 * W ∧
        W ^ 2 + (1 + s * v0) * W + t = 0 ∧ W ∉ Set.range (algebraMap K L) ∧
        eq3Val s t d1 d2 d4 d5 = 0 ∧ eq2Val s t d1 d3 d4 d5 = 0 ∧
        ∃ r1 r2 r3 r4 r5 : L,
          r1 = (s ^ 2 * d4 + 1) / (s * d5) ∧
          r2 = (s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) +
            s ^ 2 * d5 ^ 2 * (1 + t) + s * d5 * (s ^ 2 * d4 + 1)) / (s ^ 2 * d5 ^ 2) ∧
          r3 = (s * d5 * t + s ^ 2 * d5 ^ 2 * (s ^ 2 + 1) +
            r1 * s ^ 2 * d5 ^ 2 + r2 * s ^ 2 * d5 ^ 2 + t * r1 * s ^ 2 * d5 ^ 2) /
            (s ^ 2 * d5 ^ 2) ∧
          r4 = s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3 ∧
          r5 = t ^ 2 / (s * d5) ∧
          ∀ T : L, (T + W) * (T + W ^ (2 ^ k)) * (T + (W ^ (2 ^ k)) ^ (2 ^ k)) *
            (T + ((W ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) *
            (T + (((W ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) =
            T ^ 5 + r1 * T ^ 4 + r2 * T ^ 3 + r3 * T ^ 2 + r4 * T + r5 := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hd5_eq : d5 = relNorm5 k v0 := by rw [hd5_def, hv4, hv3, hv2, hv1]; rfl
  obtain ⟨r, hr_def⟩ : ∃ z : L, z = α / s := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ z : L, z = r ^ 2 + r := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ z : L, z = x + r := ⟨_, rfl⟩
  have hr_pow : r ^ (2 ^ k) = r := by rw [hr_def, div_pow, hα_pow, hs_pow]
  have ht_pow : t ^ (2 ^ k) = t := by
    rw [ht_def, add_pow_two_pow, show (r ^ 2) ^ (2 ^ k) = (r ^ (2 ^ k)) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul], hr_pow]
  have ht_eq : t = α * β / s ^ 2 := by
    have h1 : r ^ 2 + r = (α ^ 2 + α * s) / s ^ 2 := by rw [hr_def]; field_simp [hs0]
    rw [ht_def, h1]
    congr 1
    rw [hs_def]
    linear_combination α ^ 2 * h20
  have ht_ne : t ≠ 0 := by
    rw [ht_eq]; exact div_ne_zero (mul_ne_zero hα_ne hβ_ne) (pow_ne_zero 2 hs0)
  have hW_eq : x ^ 2 + x = s * v0 * W := by
    have h1 : s * W = s * x + α := by
      rw [hW_def, hr_def]
      calc s * (x + α / s) = s * x + s * (α / s) := by ring
        _ = s * x + α := by rw [mul_div_cancel₀ _ hs0]
    rw [hquad_v, ← h1]; ring
  have hW_quad : W ^ 2 + (1 + s * v0) * W + t = 0 := by
    have h1 : W ^ 2 + W + t = x ^ 2 + x := by
      rw [hW_def, ht_def]; linear_combination (x * r + r ^ 2 + r) * h20
    linear_combination h1 + hW_eq + s * v0 * W * h20
  have hW_notK : W ∉ Set.range (algebraMap K L) := by
    intro hWK
    have hW_ne : W ≠ 0 := by
      intro h0; rw [h0] at hW_quad
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at hW_quad
      exact ht_ne hW_quad
    have hW_pow : W ^ (2 ^ k) = W := (mem_range_algebraMap_iff_pow_eq hcardK W).mp hWK
    have hsv : s * v0 * W = W ^ 2 + W + t := by linear_combination -hW_quad + s * v0 * W * h20
    have hsv_pow : (s * v0) ^ (2 ^ k) = s * v0 := by
      apply mul_right_cancel₀ hW_ne
      calc (s * v0) ^ (2 ^ k) * W = (s * v0 * W) ^ (2 ^ k) := by rw [mul_pow (s * v0) W, hW_pow]
        _ = (W ^ 2 + W + t) ^ (2 ^ k) := by rw [hsv]
        _ = W ^ 2 + W + t := by
          rw [add_pow_two_pow, add_pow_two_pow,
            show (W ^ 2) ^ (2 ^ k) = (W ^ (2 ^ k)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul],
            hW_pow, ht_pow]
        _ = s * v0 * W := hsv.symm
    have hv_pow : v0 ^ (2 ^ k) = v0 := by
      apply mul_left_cancel₀ hs0; rw [← hs_pow, ← mul_pow, hsv_pow, hs_pow]
    exact hvK ((mem_range_algebraMap_iff_pow_eq hcardK v0).mpr hv_pow)
  set W0 : L := W; set W1 : L := W0 ^ (2 ^ k); set W2 : L := W1 ^ (2 ^ k)
  set W3 : L := W2 ^ (2 ^ k); set W4 : L := W3 ^ (2 ^ k)
  obtain ⟨r1, hr1⟩ : ∃ z : L, z = sym1 W0 W1 W2 W3 W4 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ z : L, z = sym2 W0 W1 W2 W3 W4 := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ z : L, z = sym3 W0 W1 W2 W3 W4 := ⟨_, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ z : L, z = sym4 W0 W1 W2 W3 W4 := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ z : L, z = sym5 W0 W1 W2 W3 W4 := ⟨_, rfl⟩
  have hr5_norm : r5 * s * d5 = t ^ 2 := by
    have hN := congrArg (relNorm5 k) hW_eq
    rw [show x ^ 2 + x = x * (x + 1) by ring, relNorm5_mul, ← hα_sq, ← hβ_sq,
      relNorm5_mul, relNorm5_mul, relNorm5_of_pow_eq hs_pow, ← hd5_eq] at hN
    have hr5_eq : relNorm5 k W = r5 := hr5.symm
    rw [hr5_eq] at hN
    have ht2 : α ^ 2 * β ^ 2 = s ^ 4 * t ^ 2 := by
      rw [ht_eq, div_pow, mul_pow, show (s ^ 2) ^ 2 = s ^ 4 by ring,
        mul_div_cancel₀ _ (pow_ne_zero 4 hs0)]
    rw [ht2] at hN
    have hmul : s ^ 4 * (r5 * s * d5) = s ^ 4 * t ^ 2 := by linear_combination -hN
    exact mul_left_cancel₀ (pow_ne_zero 4 hs0) hmul
  have hRr : r ^ 5 + r1 * r ^ 4 + r2 * r ^ 3 + r3 * r ^ 2 + r4 * r + r5 = s ^ 2 * (r + t) := by
    rw [hr1, hr2, hr3, hr4, hr5, ← prod_five_add]
    have hprod : (r + W0) * (r + W1) * (r + W2) * (r + W3) * (r + W4) = relNorm5 k x := by
      have hrx : r + W0 = x := by
        rw [hW_def]
        linear_combination r * h20
      unfold relNorm5
      have h1 : r + W1 = x ^ (2 ^ k) := by rw [← hrx, add_pow_two_pow, hr_pow]
      have h2 : r + W2 = (x ^ (2 ^ k)) ^ (2 ^ k) := by rw [← h1, add_pow_two_pow, hr_pow]
      have h3 : r + W3 = ((x ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) := by
        rw [← h2, add_pow_two_pow, hr_pow]
      have h4 : r + W4 = (((x ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) := by
        rw [← h3, add_pow_two_pow, hr_pow]
      rw [hrx, h1, h2, h3, h4]
    rw [hprod, ← hα_sq]
    have hαr : α = s * r := by rw [hr_def]; exact (mul_div_cancel₀ α hs0).symm
    have hr2' : r ^ 2 = r + t := by linear_combination -ht_def - r * h20
    rw [hαr, mul_pow, hr2']
  have hRr1 : (r + 1) ^ 5 + r1 * (r + 1) ^ 4 + r2 * (r + 1) ^ 3 + r3 * (r + 1) ^ 2 +
      r4 * (r + 1) + r5 = s ^ 2 * (r + 1 + t) := by
    rw [hr1, hr2, hr3, hr4, hr5, ← prod_five_add]
    have hprod : (r + 1 + W0) * (r + 1 + W1) * (r + 1 + W2) * (r + 1 + W3) * (r + 1 + W4) =
        relNorm5 k (x + 1) := by
      have hrx : r + 1 + W0 = x + 1 := by
        rw [hW_def]
        linear_combination r * h20
      have hr1_pow : (r + 1) ^ (2 ^ k) = r + 1 := by rw [add_pow_two_pow, hr_pow, one_pow]
      unfold relNorm5
      have h1 : r + 1 + W1 = (x + 1) ^ (2 ^ k) := by rw [← hrx, add_pow_two_pow, hr1_pow]
      have h2 : r + 1 + W2 = ((x + 1) ^ (2 ^ k)) ^ (2 ^ k) := by
        rw [← h1, add_pow_two_pow, hr1_pow]
      have h3 : r + 1 + W3 = (((x + 1) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) := by
        rw [← h2, add_pow_two_pow, hr1_pow]
      have h4 : r + 1 + W4 = ((((x + 1) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) := by
        rw [← h3, add_pow_two_pow, hr1_pow]
      rw [hrx, h1, h2, h3, h4]
    rw [hprod, ← hβ_sq]
    have hβr : β = s * (r + 1) := by
      have hαr : α = s * r := by rw [hr_def]; exact (mul_div_cancel₀ α hs0).symm
      rw [hs_def] at hαr ⊢
      linear_combination hαr - α * h20
    have hr2' : r ^ 2 = r + t := by linear_combination -ht_def - r * h20
    rw [hβr]
    calc (s * (r + 1)) ^ 2 = s ^ 2 * (r ^ 2 + 1) := by linear_combination s ^ 2 * r * h20
      _ = s ^ 2 * (r + 1 + t) := by rw [hr2']; ring
  have ⟨hr4_eq, hr5_eq⟩ := dobbertin_r4_r5_of_eval ht_def hRr hRr1
  have hconj_W : ∀ (Wi vi : L), Wi ^ 2 + (1 + s * vi) * Wi + t = 0 →
      (Wi ^ (2 ^ k)) ^ 2 + (1 + s * vi ^ (2 ^ k)) * Wi ^ (2 ^ k) + t = 0 := by
    intro Wi vi hW
    have hp := congrArg (· ^ (2 ^ k)) hW
    rw [zero_pow (by positivity)] at hp
    simp only [add_pow_two_pow, mul_pow, one_pow, hs_pow, ht_pow,
      show (Wi ^ 2) ^ (2 ^ k) = (Wi ^ (2 ^ k)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]] at hp
    exact hp
  have hW1_q : W1 ^ 2 + (1 + s * v1) * W1 + t = 0 := by rw [hv1]; exact hconj_W W0 v0 hW_quad
  have hW2_q : W2 ^ 2 + (1 + s * v2) * W2 + t = 0 := by rw [hv2]; exact hconj_W W1 v1 hW1_q
  have hW3_q : W3 ^ 2 + (1 + s * v3) * W3 + t = 0 := by rw [hv3]; exact hconj_W W2 v2 hW2_q
  have hW4_q : W4 ^ 2 + (1 + s * v4) * W4 + t = 0 := by rw [hv4]; exact hconj_W W3 v3 hW3_q
  have hpoly_s := prod_five_W_poly hr1 hr2 hr3 hr4 hr5 hd1_def hd2_def hd3_def hd4_def hd5_def
    hW_quad hW1_q hW2_q hW3_q hW4_q
  have ⟨hT9, hT8, hT7, hT6⟩ := dobbertin_s_nonzero_coeffs hpoly_s
  have ⟨hr1_f, hr2_f, hr3_f, heq3, heq2, hmain⟩ :=
    dobbertin_s_nonzero_elim hs0 ht_ne hd5_ne hr5_norm hr4_eq hr5_eq hT9 hT8 hT7 hT6
  have hsd5_ne : s * d5 ≠ 0 := mul_ne_zero hs0 hd5_ne
  have hs2d52_ne : s ^ 2 * d5 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs0) (pow_ne_zero 2 hd5_ne)
  have hr1_div : r1 = (s ^ 2 * d4 + 1) / (s * d5) :=
    (eq_div_iff hsd5_ne).mpr (by linear_combination hr1_f)
  have hr2_div : r2 = (s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) +
      s ^ 2 * d5 ^ 2 * (1 + t) + s * d5 * (s ^ 2 * d4 + 1)) / (s ^ 2 * d5 ^ 2) :=
    (eq_div_iff hs2d52_ne).mpr (by linear_combination hr2_f)
  have hr3_div : r3 = (s * d5 * t + s ^ 2 * d5 ^ 2 * (s ^ 2 + 1) +
      r1 * s ^ 2 * d5 ^ 2 + r2 * s ^ 2 * d5 ^ 2 + t * r1 * s ^ 2 * d5 ^ 2) /
      (s ^ 2 * d5 ^ 2) :=
    (eq_div_iff hs2d52_ne).mpr (by linear_combination hr3_f)
  have hr5_div : r5 = t ^ 2 / (s * d5) :=
    (eq_div_iff hsd5_ne).mpr (by linear_combination hr5_norm)
  refine ⟨hmain, t, W, ht_ne, ht_pow, hW_eq, hW_quad, hW_notK, heq3, heq2,
    r1, r2, r3, r4, r5, hr1_div, hr2_div, hr3_div, hr4_eq, hr5_div, fun T ↦ ?_⟩
  rw [hr1, hr2, hr3, hr4, hr5]
  exact prod_five_add T W0 W1 W2 W3 W4

/-- Extract invariant data `(s, t, W)` for any solution `x` to `(x + 1)^d + x^d = b` when
`b ∉ K`. -/
private lemma dobbertin_sol_data {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {b v0 v1 v2 v3 v4 d1 d2 d3 d4 d5 : L} (hb0 : b ≠ 0) (hbK : b ∉ Set.range (algebraMap K L))
    (hv_def : v0 = (b ^ (2 ^ (5 * k - 1)))⁻¹)
    (hv1 : v1 = v0 ^ (2 ^ k)) (hv2 : v2 = v1 ^ (2 ^ k))
    (hv3 : v3 = v2 ^ (2 ^ k)) (hv4 : v4 = v3 ^ (2 ^ k))
    (hd1_def : d1 = sym1 v0 v1 v2 v3 v4) (hd2_def : d2 = sym2 v0 v1 v2 v3 v4)
    (hd3_def : d3 = sym3 v0 v1 v2 v3 v4) (hd4_def : d4 = sym4 v0 v1 v2 v3 v4)
    (hd5_def : d5 = sym5 v0 v1 v2 v3 v4)
    {x : L} (hx : (x + 1) ^ dobbertinExp k + x ^ dobbertinExp k = b) :
    ∃ s : L, s ^ (2 ^ k) = s ∧ s ^ 2 * C2Val d1 d2 d3 d4 d5 + C0Val d1 d2 d3 d4 d5 = 0 ∧
      ((s = 0 ∧ x ^ 2 + x = d5⁻¹ * v0) ∨
       (s ≠ 0 ∧ ∃ t W : L, t ≠ 0 ∧ t ^ (2 ^ k) = t ∧ x ^ 2 + x = s * v0 * W ∧
          W ^ 2 + (1 + s * v0) * W + t = 0 ∧ W ∉ Set.range (algebraMap K L) ∧
          eq3Val s t d1 d2 d4 d5 = 0 ∧ eq2Val s t d1 d3 d4 d5 = 0 ∧
          ∃ r1 r2 r3 r4 r5 : L,
            r1 = (s ^ 2 * d4 + 1) / (s * d5) ∧
            r2 = (s ^ 2 * d5 * d1 + (s ^ 2 * d4 + 1) +
              s ^ 2 * d5 ^ 2 * (1 + t) + s * d5 * (s ^ 2 * d4 + 1)) / (s ^ 2 * d5 ^ 2) ∧
            r3 = (s * d5 * t + s ^ 2 * d5 ^ 2 * (s ^ 2 + 1) +
              r1 * s ^ 2 * d5 ^ 2 + r2 * s ^ 2 * d5 ^ 2 + t * r1 * s ^ 2 * d5 ^ 2) /
              (s ^ 2 * d5 ^ 2) ∧
            r4 = s ^ 2 + 1 + t + t ^ 2 + r1 + (1 + t) * r2 + r3 ∧
            r5 = t ^ 2 / (s * d5) ∧
            ∀ T : L, (T + W) * (T + W ^ (2 ^ k)) * (T + (W ^ (2 ^ k)) ^ (2 ^ k)) *
              (T + ((W ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) *
              (T + (((W ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) =
              T ^ 5 + r1 * T ^ 4 + r2 * T ^ 3 + r3 * T ^ 2 + r4 * T + r5)) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have h5k_pos : 1 ≤ 5 * k := by omega
  set d := dobbertinExp k
  set c : L := b ^ (2 ^ (5 * k - 1))
  have hc_sq : c ^ 2 = b := pow_two_pow_sub_one_sq h5k_pos hcardL b
  have hc0 : c ≠ 0 := fun h ↦ hb0 (by rw [← hc_sq, h]; ring)
  have hcK : c ∉ Set.range (algebraMap K L) := by
    intro h; rcases h with ⟨c₀, hc₀⟩
    exact hbK ⟨c₀ ^ 2, by rw [map_pow, hc₀, hc_sq]⟩
  have hv0 : v0 ≠ 0 := by rw [hv_def]; exact inv_ne_zero hc0
  have hvK : v0 ∉ Set.range (algebraMap K L) := by
    intro h; rcases h with ⟨v', hv'⟩
    rw [hv_def] at hv'
    exact hcK ⟨v'⁻¹, by rw [map_inv₀, hv', inv_inv]⟩
  have hd5_eq : d5 = relNorm5 k v0 := by rw [hd5_def, hv4, hv3, hv2, hv1]; rfl
  have hd5_ne : d5 ≠ 0 := by rw [hd5_eq]; exact relNorm5_ne_zero k hv0
  have hx0 : x ≠ 0 := by
    intro h; subst h
    rw [zero_add, one_pow, zero_pow (dobbertinExp_pos hk).ne', add_zero] at hx
    exact hbK ⟨1, by rw [map_one, hx]⟩
  have hx1 : x + 1 ≠ 0 := by
    intro h
    have h1 : x = 1 := eq_of_add_eq_zero_charTwo h
    subst h1
    rw [add_self_eq_zero_charTwo, zero_pow (dobbertinExp_pos hk).ne', one_pow, zero_add] at hx
    exact hbK ⟨1, by rw [map_one, hx]⟩
  set α : L := (relNorm5 k x) ^ (2 ^ (5 * k - 1))
  set β : L := (relNorm5 k (x + 1)) ^ (2 ^ (5 * k - 1))
  have hα_sq : α ^ 2 = relNorm5 k x := pow_two_pow_sub_one_sq h5k_pos hcardL _
  have hβ_sq : β ^ 2 = relNorm5 k (x + 1) := pow_two_pow_sub_one_sq h5k_pos hcardL _
  have hα_ne : α ≠ 0 := fun h0 ↦ relNorm5_ne_zero k hx0 (by rw [← hα_sq, h0]; ring)
  have hβ_ne : β ≠ 0 := fun h0 ↦ relNorm5_ne_zero k hx1 (by rw [← hβ_sq, h0]; ring)
  have hα_pow : α ^ (2 ^ k) = α := by
    apply eq_of_sq_eq_charTwo
    rw [← pow_mul, mul_comm, pow_mul, hα_sq, relNorm5_pow_frob hcardL x]
  have hβ_pow : β ^ (2 ^ k) = β := by
    apply eq_of_sq_eq_charTwo
    rw [← pow_mul, mul_comm, pow_mul, hβ_sq, relNorm5_pow_frob hcardL (x + 1)]
  set s : L := α + β
  have hs_pow : s ^ (2 ^ k) = s := by rw [add_pow_two_pow, hα_pow, hβ_pow]
  have hquad_c : c * (x ^ 2 + x) = s * x + α := by
    apply eq_of_sq_eq_charTwo
    have hL : (c * (x ^ 2 + x)) ^ 2 = b * x ^ 2 * (x + 1) ^ 2 := by rw [mul_pow, hc_sq]; ring
    have hR : (s * x + α) ^ 2 = ((x + 1) ^ d + x ^ d) * x ^ 2 * (x + 1) ^ 2 := by
      have h1 : (s * x + α) ^ 2 = β ^ 2 * x ^ 2 + α ^ 2 * (x + 1) ^ 2 := by
        linear_combination (α * β * x ^ 2 + (α + β) * α * x - α ^ 2 * x) * h20
      rw [h1, hα_sq, hβ_sq, ← pow_dobbertinExp_mul_sq x, ← pow_dobbertinExp_mul_sq (x + 1)]
      ring
    rw [hL, hR, hx]
  have hquad_v : x ^ 2 + x = v0 * (s * x + α) := by
    rw [hv_def]
    calc x ^ 2 + x = c⁻¹ * (c * (x ^ 2 + x)) := (inv_mul_cancel_left₀ hc0 _).symm
      _ = c⁻¹ * (s * x + α) := by rw [hquad_c]
  by_cases hs0 : s = 0
  · have hαβ : β = α := (eq_of_add_eq_zero_charTwo hs0).symm
    have hx2_eq : x ^ 2 + x = α * v0 := by rw [hquad_v, hs0, zero_mul, zero_add, mul_comm]
    have ⟨hC0, hx2⟩ := dobbertin_sol_s_zero hv1 hv2 hv3 hv4 hd1_def hd2_def hd3_def hd4_def hd5_def
      hd5_ne hα_ne hα_pow hα_sq (hαβ ▸ hβ_sq) hx2_eq
    exact ⟨s, hs_pow, by rw [hs0, zero_pow (by norm_num), zero_mul, zero_add, hC0],
      Or.inl ⟨hs0, hx2⟩⟩
  · have ⟨hmain, hrest⟩ := dobbertin_sol_s_nonzero hcardK hvK hv1 hv2 hv3 hv4
      hd1_def hd2_def hd3_def hd4_def hd5_def hd5_ne hα_ne hβ_ne hα_pow hα_sq hβ_sq rfl
      hs_pow hs0 hquad_v
    exact ⟨s, hs_pow, hmain, Or.inr ⟨hs0, hrest⟩⟩

/-- **Dobbertin's APN Theorem** (Dobbertin, Fq5 2001): For every `k ≥ 1`, the Dobbertin power
function `x ↦ x^(2^(4k) + 2^(3k) + 2^(2k) + 2^k - 1)` is APN over `L ≃ 𝔽_{2^{5k}}`. -/
theorem dobbertin_isAPN {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [CharP L 2] {k : ℕ} (hk : 1 ≤ k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k)) :
    IsAPN (fun x : L ↦ x ^ dobbertinExp k) := by
  have h20 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  rw [isAPN_pow_iff]
  intro b
  set d := dobbertinExp k
  -- Case 1: b = 0.
  by_cases hb0 : b = 0
  · subst hb0
    rw [diffCount_eq_ncard]
    -- Solutions satisfy x ≠ 0, x ≠ 1, and t = 1 + x⁻¹ satisfies t^2 + t + 1 = 0.
    have hsub : {x : L | (x + 1) ^ d + x ^ d = 0} ⊆
        (fun t : L ↦ (t + 1)⁻¹) '' {t : L | t ^ 2 + t + 1 = 0} := by
      intro x hx
      change (x + 1) ^ d + x ^ d = 0 at hx
      have hx0 : x ≠ 0 := by
        intro h; subst h
        rw [zero_add, one_pow, zero_pow (dobbertinExp_pos hk).ne', add_zero] at hx
        exact one_ne_zero hx
      have hx1 : x + 1 ≠ 0 := by
        intro h
        have h1 : x = 1 := eq_of_add_eq_zero_charTwo h
        subst h1
        rw [add_self_eq_zero_charTwo, zero_pow (dobbertinExp_pos hk).ne', one_pow, zero_add] at hx
        exact one_ne_zero hx
      have heq_d : (x + 1) ^ d = x ^ d := eq_of_add_eq_zero_charTwo hx
      set t : L := (x + 1) / x
      have ht0 : t ≠ 0 := div_ne_zero hx1 hx0
      have ht1 : t ≠ 1 := by
        intro h
        have : x + 1 = x := (div_eq_one_iff_eq hx0).mp h
        have : (1 : L) = 0 := by linear_combination this
        exact one_ne_zero this
      have htd : t ^ d = 1 := by
        rw [div_pow, heq_d, div_self (pow_ne_zero d hx0)]
      have htq : t ^ (2 ^ (5 * k) - 1) = 1 := by
        rw [← hcardL]; exact FiniteField.pow_card_sub_one_eq_one t ht0
      have hord : orderOf t ∣ 3 := by
        have hg := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one htd) (orderOf_dvd_of_pow_eq_one htq)
        rw [gcd_dobbertinExp_pow_sub_one hk] at hg
        exact hg.trans (Nat.gcd_dvd_left _ _)
      have ht3 : t ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
      have hquad : t ^ 2 + t + 1 = 0 := by
        have hfac : (t + 1) * (t ^ 2 + t + 1) = 0 := by
          have : (t + 1) * (t ^ 2 + t + 1) = t ^ 3 + 1 := by
            linear_combination (t ^ 2 + t) * h20
          rw [this, ht3, add_self_eq_zero_charTwo]
        exact (mul_eq_zero.mp hfac).resolve_left (fun h ↦ ht1 (eq_of_add_eq_zero_charTwo h))
      refine ⟨t, hquad, ?_⟩
      have ht1_eq : t + 1 = x⁻¹ := by
        have : t = 1 + x⁻¹ := by
          rw [show t = (x + 1) / x from rfl, add_div, div_self hx0, one_div]
        rw [this]
        linear_combination h20
      dsimp only
      rw [ht1_eq, inv_inv]
    have hroots : Set.ncard {t : L | t ^ 2 + t + 1 = 0} ≤ 2 := by
      apply ncard_le_two_of_quad_eq
      intro a ha c hc
      change a ^ 2 + a + 1 = 0 at ha
      change c ^ 2 + c + 1 = 0 at hc
      linear_combination ha - hc
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans hroots)
  -- Case 2: b ∈ K* (uses Lemma 3.1).
  by_cases hbK : b ∈ Set.range (algebraMap K L)
  · rcases hbK with ⟨b₀, rfl⟩
    have hb₀ : b₀ ≠ 0 := fun h ↦ hb0 (by rw [h, map_zero])
    rw [diffCount_eq_ncard]
    apply ncard_le_two_of_quad_eq
    intro x hx y hy
    change (x + 1) ^ d + x ^ d = algebraMap K L b₀ at hx
    change (y + 1) ^ d + y ^ d = algebraMap K L b₀ at hy
    have hxK : x ∈ Set.range (algebraMap K L) := by
      by_contra hnot
      exact dobbertin_special_eq_no_solution hcardK hcardL hb₀ hnot hx
    have hyK : y ∈ Set.range (algebraMap K L) := by
      by_contra hnot
      exact dobbertin_special_eq_no_solution hcardK hcardL hb₀ hnot hy
    have hcube : ∀ z : L, z ∈ Set.range (algebraMap K L) →
        (z + 1) ^ d + z ^ d = z ^ 2 + z + 1 := by
      rintro _ ⟨w, rfl⟩
      have h1 : algebraMap K L w + 1 = algebraMap K L (w + 1) := by simp
      rw [h1, pow_dobbertinExp_eq_cube_of_mem hk hcardK (w + 1),
        pow_dobbertinExp_eq_cube_of_mem hk hcardK w, map_pow, map_pow, map_add, map_one]
      linear_combination (algebraMap K L w ^ 3 + algebraMap K L w ^ 2 + algebraMap K L w) * h20
    rw [hcube x hxK] at hx
    rw [hcube y hyK] at hy
    linear_combination hx - hy
  -- Case 3: b ∉ K.
  have h5k_pos : 1 ≤ 5 * k := by omega
  set c : L := b ^ (2 ^ (5 * k - 1))
  have hc_sq : c ^ 2 = b := pow_two_pow_sub_one_sq h5k_pos hcardL b
  have hc0 : c ≠ 0 := fun h ↦ hb0 (by rw [← hc_sq, h]; ring)
  have hcK : c ∉ Set.range (algebraMap K L) := by
    intro h
    rcases h with ⟨c₀, hc₀⟩
    exact hbK ⟨c₀ ^ 2, by rw [map_pow, hc₀, hc_sq]⟩
  obtain ⟨v, hv_def⟩ : ∃ z : L, z = c⁻¹ := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by rw [hv_def]; exact inv_ne_zero hc0
  have hvK : v ∉ Set.range (algebraMap K L) := by
    intro h
    rcases h with ⟨v₀, hv₀⟩
    rw [hv_def] at hv₀
    exact hcK ⟨v₀⁻¹, by rw [map_inv₀, hv₀, inv_inv]⟩
  -- Define the 5 conjugates of v and their elementary symmetric polynomials d1..d5.
  set v0 : L := v
  set v1 : L := v0 ^ (2 ^ k)
  set v2 : L := v1 ^ (2 ^ k)
  set v3 : L := v2 ^ (2 ^ k)
  set v4 : L := v3 ^ (2 ^ k)
  have hv4_pow : v4 ^ (2 ^ k) = v0 := frob_five_pow hcardL v
  obtain ⟨d1, hd1_def⟩ : ∃ z : L, z = sym1 v0 v1 v2 v3 v4 := ⟨_, rfl⟩
  obtain ⟨d2, hd2_def⟩ : ∃ z : L, z = sym2 v0 v1 v2 v3 v4 := ⟨_, rfl⟩
  obtain ⟨d3, hd3_def⟩ : ∃ z : L, z = sym3 v0 v1 v2 v3 v4 := ⟨_, rfl⟩
  obtain ⟨d4, hd4_def⟩ : ∃ z : L, z = sym4 v0 v1 v2 v3 v4 := ⟨_, rfl⟩
  obtain ⟨d5, hd5_def⟩ : ∃ z : L, z = sym5 v0 v1 v2 v3 v4 := ⟨_, rfl⟩
  have hd5_eq : d5 = relNorm5 k v := hd5_def
  have hd5_ne : d5 ≠ 0 := by rw [hd5_eq]; exact relNorm5_ne_zero k hv0
  have hd4_pow : d4 ^ (2 ^ k) = d4 := by
    rw [hd4_def]
    unfold sym4
    simp only [add_pow_two_pow, mul_pow, show v0 ^ (2 ^ k) = v1 from rfl,
      show v1 ^ (2 ^ k) = v2 from rfl, show v2 ^ (2 ^ k) = v3 from rfl,
      show v3 ^ (2 ^ k) = v4 from rfl, hv4_pow]
    ring
  have hd5_pow : d5 ^ (2 ^ k) = d5 := by rw [hd5_eq]; exact relNorm5_pow_frob hcardL v
  -- Nonvanishing of C2 = ∏_{i=0}^4 (d4 + d5 * v_i) since v_i ∉ K.
  have hC2_ne : C2Val d1 d2 d3 d4 d5 ≠ 0 := by
    have hfac : C2Val d1 d2 d3 d4 d5 = (d4 + d5 * v0) * (d4 + d5 * v1) * (d4 + d5 * v2) *
        (d4 + d5 * v3) * (d4 + d5 * v4) := by
      rw [prod_five_homog, ← hd1_def, ← hd2_def, ← hd3_def, ← hd4_def, ← hd5_def]
      unfold C2Val
      ring
    rw [hfac]
    have hnot : ∀ t : L, t ∉ Set.range (algebraMap K L) → d4 + d5 * t ≠ 0 := by
      intro t ht h0
      have hdt : d5 * t = d4 := (eq_of_add_eq_zero_charTwo h0).symm
      have htK : t ^ (2 ^ k) = t := by
        apply mul_left_cancel₀ hd5_ne
        calc
          d5 * t ^ (2 ^ k) = (d5 * t) ^ (2 ^ k) := by rw [mul_pow, hd5_pow]
          _ = d4 ^ (2 ^ k) := by rw [hdt]
          _ = d4 := hd4_pow
          _ = d5 * t := hdt.symm
      exact ht ((mem_range_algebraMap_iff_pow_eq hcardK t).mpr htK)
    have hv1K : v1 ∉ Set.range (algebraMap K L) := pow_two_k_notMem_range hcardK hcardL hvK
    have hv2K : v2 ∉ Set.range (algebraMap K L) := pow_two_k_notMem_range hcardK hcardL hv1K
    have hv3K : v3 ∉ Set.range (algebraMap K L) := pow_two_k_notMem_range hcardK hcardL hv2K
    have hv4K : v4 ∉ Set.range (algebraMap K L) := pow_two_k_notMem_range hcardK hcardL hv3K
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hnot v0 hvK) (hnot v1 hv1K))
      (hnot v2 hv2K)) (hnot v3 hv3K)) (hnot v4 hv4K)
  -- Combine: any two solutions x₁, x₂ have x₁^2 + x₁ = x₂^2 + x₂!
  rw [diffCount_eq_ncard]
  apply ncard_le_two_of_quad_eq
  intro x₁ hx₁ x₂ hx₂
  change (x₁ + 1) ^ d + x₁ ^ d = b at hx₁
  change (x₂ + 1) ^ d + x₂ ^ d = b at hx₂
  rcases dobbertin_sol_data hk hcardK hcardL hb0 hbK hv_def rfl rfl rfl rfl
      hd1_def hd2_def hd3_def hd4_def hd5_def hx₁ with ⟨s₁, _, hmain₁, hcase₁⟩
  rcases dobbertin_sol_data hk hcardK hcardL hb0 hbK hv_def rfl rfl rfl rfl
      hd1_def hd2_def hd3_def hd4_def hd5_def hx₂ with ⟨s₂, _, hmain₂, hcase₂⟩
  -- Step 1: s₁ = s₂ because s^2 * C2 + C0 = 0 and C2 ≠ 0.
  have hs_eq : s₁ = s₂ := by
    apply eq_of_sq_eq_charTwo
    have hdiff : (s₁ ^ 2 + s₂ ^ 2) * C2Val d1 d2 d3 d4 d5 = 0 := by
      linear_combination hmain₁ + hmain₂ - C0Val d1 d2 d3 d4 d5 * h20
    exact eq_of_add_eq_zero_charTwo ((mul_eq_zero.mp hdiff).resolve_right hC2_ne)
  subst hs_eq
  rcases hcase₁ with ⟨hs0, hq₁⟩ | ⟨hsne, t₁, W₁, ht₁_ne, ht₁_pow, hW₁_eq, hW₁_quad, hW₁_notK,
      heq3₁, heq2₁, r1₁, r2₁, r3₁, r4₁, r5₁, hr1₁, hr2₁, hr3₁, hr4₁, hr5₁, hR₁⟩
  · rcases hcase₂ with ⟨_, hq₂⟩ | ⟨hsne, _⟩
    · rw [hq₁, hq₂]
    · exact (hsne hs0).elim
  · rcases hcase₂ with ⟨hs0, _⟩ | ⟨_, t₂, W₂, _, _, hW₂_eq, hW₂_quad, _,
        heq3₂, heq2₂, r1₂, r2₂, r3₂, r4₂, r5₂, hr1₂, hr2₂, hr3₂, hr4₂, hr5₂, hR₂⟩
    · exact (hsne hs0).elim
    · -- Step 2: t₁ = t₂ from eq3 (if A ≠ 0) or eq2 (if A = 0).
      have ht_eq : t₁ = t₂ := by
        unfold eq3Val at heq3₁ heq3₂
        unfold eq2Val at heq2₁ heq2₂
        by_cases hA : s₁ ^ 3 * d4 * d5 ^ 2 + s₁ ^ 2 * d5 ^ 3 = 0
        · have hdiff : s₁ ^ 4 * d5 ^ 4 * (t₁ ^ 2 + t₂ ^ 2) = 0 := by
            have hA' : s₁ ^ 6 * d4 ^ 2 * d5 ^ 2 + s₁ ^ 5 * d4 * d5 ^ 3 =
                s₁ ^ 3 * d4 * (s₁ ^ 3 * d4 * d5 ^ 2 + s₁ ^ 2 * d5 ^ 3) := by ring
            rw [hA', hA, mul_zero, zero_mul] at heq2₁ heq2₂
            linear_combination heq2₁ - heq2₂ + s₁ ^ 4 * d5 ^ 4 * t₂ ^ 2 * h20
          exact eq_of_sq_eq_charTwo (eq_of_add_eq_zero_charTwo
            ((mul_eq_zero.mp hdiff).resolve_left
              (mul_ne_zero (pow_ne_zero 4 hsne) (pow_ne_zero 4 hd5_ne))))
        · have hdiff : (s₁ ^ 3 * d4 * d5 ^ 2 + s₁ ^ 2 * d5 ^ 3) * (t₁ + t₂) = 0 := by
            linear_combination heq3₁ - heq3₂ + (s₁ ^ 3 * d4 * d5 ^ 2 + s₁ ^ 2 * d5 ^ 3) * t₂ * h20
          exact eq_of_add_eq_zero_charTwo ((mul_eq_zero.mp hdiff).resolve_left hA)
      subst ht_eq
      have hr1_eq : r1₁ = r1₂ := hr1₁.trans hr1₂.symm
      have hr2_eq : r2₁ = r2₂ := hr2₁.trans hr2₂.symm
      subst hr1_eq hr2_eq
      have hr3_eq : r3₁ = r3₂ := hr3₁.trans hr3₂.symm
      subst hr3_eq
      have hr4_eq : r4₁ = r4₂ := hr4₁.trans hr4₂.symm
      have hr5_eq : r5₁ = r5₂ := hr5₁.trans hr5₂.symm
      subst hr4_eq hr5_eq
      -- Step 3: W₁ = W₂ since both solve the same quadratic and share the same char poly R.
      have hW_eq : W₁ = W₂ := by
        by_contra hWne
        have hW_prod : W₁ * W₂ = t₁ := by
          have hsub : (W₁ + W₂) * (W₁ + W₂ + 1 + s₁ * v) = 0 := by
            linear_combination hW₁_quad - hW₂_quad +
              (W₂ ^ 2 + W₁ * W₂ + (1 + s₁ * v) * W₂) * h20
          have hsum : W₁ + W₂ = 1 + s₁ * v := by
            have h0 := (mul_eq_zero.mp hsub).resolve_left
              (fun h ↦ hWne (eq_of_add_eq_zero_charTwo h))
            exact eq_of_add_eq_zero_charTwo (by linear_combination h0)
          linear_combination -hW₁_quad + W₁ * hsum + (W₁ * (1 + s₁ * v)) * h20
        -- Since W₂ is a root of R(T) = ∏ (T + W₁^(2^(i*k))), W₂ is a Frobenius conjugate of W₁.
        have hR_eq : (W₂ + W₁) * (W₂ + W₁ ^ (2 ^ k)) * (W₂ + (W₁ ^ (2 ^ k)) ^ (2 ^ k)) *
            (W₂ + ((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) *
            (W₂ + (((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) = 0 := by
          rw [hR₁ W₂, ← hR₂ W₂]
          simp [add_self_eq_zero_charTwo]
        have hW1_ne : W₁ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hW_prod; exact ht₁_ne hW_prod.symm
        -- Case split on which conjugate equals W₂; each j ∈ {1, 2, 3, 4} yields W₁ ∈ K!
        rcases mul_eq_zero.mp hR_eq with h1234 | h4
        · rcases mul_eq_zero.mp h1234 with h123 | h3
          · rcases mul_eq_zero.mp h123 with h12 | h2
            · rcases mul_eq_zero.mp h12 with h0 | h1
              · exact hWne (eq_of_add_eq_zero_charTwo h0).symm
              · -- W₂ = W₁^(2^k) => W₁ * W₁^(2^k) = t₁ ∈ K => W₁^(2^(2k)) = W₁ => W₁ ∈ K!
                have hW2 : W₂ = W₁ ^ (2 ^ k) := eq_of_add_eq_zero_charTwo h1
                rw [hW2] at hW_prod
                have hp := congrArg (· ^ (2 ^ k)) hW_prod
                rw [mul_pow, ht₁_pow, ← hW_prod] at hp
                have hfix : (W₁ ^ (2 ^ k)) ^ (2 ^ k) = W₁ :=
                  mul_left_cancel₀ (pow_ne_zero _ hW1_ne) (by rw [hp, mul_comm])
                exact hW₁_notK (mem_range_of_pow_two_k_eq hcardK hcardL hfix)
            · -- W₂ = W₁^(2^(2k)) => W₁^(2^(4k)) = W₁ => W₁ ∈ K!
              have hW2 : W₂ = (W₁ ^ (2 ^ k)) ^ (2 ^ k) := eq_of_add_eq_zero_charTwo h2
              rw [hW2] at hW_prod
              have hp := congrArg (fun z : L ↦ (z ^ (2 ^ k)) ^ (2 ^ k)) hW_prod
              simp only [mul_pow, ht₁_pow] at hp
              rw [← hW_prod] at hp
              have hfix : (((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = W₁ :=
                mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hW1_ne)) (by rw [hp, mul_comm])
              exact hW₁_notK (mem_range_of_pow_four_k_eq hcardK hcardL hfix)
          · -- W₂ = W₁^(2^(3k)) => W₁^(2^(6k)) = W₁^(2^k) = W₁ => W₁ ∈ K!
            have hW2 : W₂ = ((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) := eq_of_add_eq_zero_charTwo h3
            rw [hW2] at hW_prod
            have hp := congrArg (fun z : L ↦ ((z ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) hW_prod
            simp only [mul_pow, ht₁_pow] at hp
            rw [← hW_prod] at hp
            have h6 : (((((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) =
                W₁ ^ (2 ^ k) := by rw [frob_five_pow hcardL W₁]
            rw [h6] at hp
            have hfix : W₁ ^ (2 ^ k) = W₁ :=
              mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hW1_ne)))
                (by rw [hp, mul_comm])
            exact hW₁_notK ((mem_range_algebraMap_iff_pow_eq hcardK W₁).mpr hfix)
        · -- W₂ = W₁^(2^(4k)) implies W₁^(2^(3k)) = W₁, hence W₁ ∈ K.
          have hW2 : W₂ = (((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) :=
            eq_of_add_eq_zero_charTwo h4
          rw [hW2] at hW_prod
          have hp := congrArg (· ^ (2 ^ k)) hW_prod
          rw [mul_pow, frob_five_pow hcardL W₁, ht₁_pow, ← hW_prod] at hp
          have hfix : (((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = W₁ ^ (2 ^ k) :=
            mul_left_cancel₀ hW1_ne (by rw [← hp, mul_comm])
          have h3 : ((W₁ ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k) = W₁ := by
            have := congrArg (· ^ (2 ^ k)) hfix
            rw [frob_five_pow hcardL W₁] at this
            have hp2 := congrArg (fun z : L ↦ (((z ^ (2 ^ k)) ^ (2 ^ k)) ^ (2 ^ k))) this
            rw [frob_five_pow hcardL W₁] at hp2
            exact hp2
          exact hW₁_notK (mem_range_of_pow_three_k_eq hcardK hcardL h3)
      rw [hW₁_eq, hW₂_eq, hW_eq]

end Papers.arxiv_2103_10687

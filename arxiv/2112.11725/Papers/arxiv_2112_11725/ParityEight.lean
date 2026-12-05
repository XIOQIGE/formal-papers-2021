module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shichun Yang, Qunying Liao, Shan Du,
   Huili Wang, "The Explicit Formula and Parity for Some Generalized Euler Functions",
   arXiv:2112.11725v1, https://arxiv.org/abs/2112.11725v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11725.ParityEightSinglePrime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity of $\varphi_8(n)$ (`arXiv:2112.11725`, Section 5, Theorem 5.1)

This file formalizes Theorem 5.1 (`\label{thm:5.1}`) of Section 5 of Yang–Liao–Du–Wang
(`arXiv:2112.11725`) under standard Lean axioms, proving the two-prime and three-or-more-prime
cases and assembling the full equivalence characterizing all positive integers $n$ for which
$\varphi_8(n)$ is odd.

## Main declarations

- `Papers.«arxiv-2112.11725».odd_generalizedTotient_eight_iff`: equivalence
  $\mathrm{Odd}(\varphi_8(n)) \iff \mathrm{IsOddPhiEightForm}(n)$ for every positive integer $n$,
  where `IsOddPhiEightForm` is defined in `Papers.«arxiv-2112.11725».ParityEightSinglePrime`.

## Source correspondence

- `main.tex` (`\label{sec:5}`, lines 734–837: `\label{thm:5.1}`).
-/

public section

namespace Papers.arxiv_2112_11725

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

section MultiPrimeCases

private theorem odd_iff_eight_mul_mod_sixteen (k : ℕ) :
    Odd k ↔ (8 * (k : ℤ)) % 16 = 8 := by
  rw [Nat.odd_iff]
  omega

private theorem even_of_sixteen_dvd_eight_mul {k : ℕ} (h : (16 : ℤ) ∣ (8 * (k : ℤ))) :
    Even k := by
  rw [Nat.even_iff]
  omega

private theorem neg_one_pow_cases (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  rcases Nat.even_or_odd k with hk | hk
  · exact Or.inl hk.neg_one_pow
  · exact Or.inr hk.neg_one_pow

private theorem cardFactors_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    Ω (p ^ a * m) = a + Ω m := by
  rw [cardFactors_mul (pow_ne_zero a hp.ne_zero) hm.ne', cardFactors_apply_prime_pow hp]

private theorem image_mod_eight_eq_three_seven_iff (m : ℕ) :
    (m.primeFactors.image (· % 8) = {3, 7} ∨ m.primeFactors.image (· % 8) = {3}) ↔
      (∀ p ∈ m.primeFactors, p % 8 = 3 ∨ p % 8 = 7) ∧ (∃ p ∈ m.primeFactors, p % 8 = 3) := by
  set R := m.primeFactors.image (· % 8)
  constructor
  · rintro (h | h)
    · constructor
      · intro p hp
        have hr : p % 8 ∈ R := Finset.mem_image_of_mem _ hp
        rw [h] at hr
        simpa using hr
      · have h3 : 3 ∈ R := by rw [h]; simp
        simpa [R] using h3
    · constructor
      · intro p hp
        have hr : p % 8 ∈ R := Finset.mem_image_of_mem _ hp
        rw [h] at hr
        exact Or.inl (Finset.mem_singleton.1 hr)
      · have h3 : 3 ∈ R := by rw [h]; simp
        simpa [R] using h3
  · rintro ⟨hall, ⟨p0, hp0, h3⟩⟩
    by_cases h7 : 7 ∈ R
    · left
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
        exact hall p hp
      · rintro (rfl | rfl)
        · exact Finset.mem_image.2 ⟨p0, hp0, h3⟩
        · exact h7
    · right
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
        rcases hall p hp with hp3 | hp7
        · exact hp3
        · exact absurd (hp7 ▸ Finset.mem_image_of_mem (· % 8) hp) h7
      · rintro rfl
        exact Finset.mem_image.2 ⟨p0, hp0, h3⟩

private theorem image_mod_eight_eq_seven_iff {m : ℕ} (hm1 : 1 < m) :
    m.primeFactors.image (· % 8) = {7} ↔ ∀ p ∈ m.primeFactors, p % 8 = 7 := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hm1
  constructor
  · intro h p hp
    have hr : p % 8 ∈ m.primeFactors.image (· % 8) := Finset.mem_image_of_mem _ hp
    rw [h] at hr
    exact Finset.mem_singleton.1 hr
  · intro hall
    ext r
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hall p hp
    · rintro rfl
      rcases hne with ⟨p, hp⟩
      exact ⟨p, hp, hall p hp⟩

private theorem forall_mod_four_eq_three_iff {m : ℕ} (hm1 : 1 < m) (hodd : Odd m) :
    (∀ p ∈ m.primeFactors, p % 4 = 3) ↔
      ((m.primeFactors.image (· % 8) = {3, 7} ∨ m.primeFactors.image (· % 8) = {3}) ∨
        m.primeFactors.image (· % 8) = {7}) := by
  have h37 : (∀ p ∈ m.primeFactors, p % 4 = 3) ↔
      (∀ p ∈ m.primeFactors, p % 8 = 3 ∨ p % 8 = 7) := by
    refine forall₂_congr fun p hp ↦ ?_
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
    omega
  rw [h37, image_mod_eight_eq_three_seven_iff m, image_mod_eight_eq_seven_iff hm1]
  constructor
  · intro hall
    by_cases h3 : ∃ p ∈ m.primeFactors, p % 8 = 3
    · exact Or.inl ⟨hall, h3⟩
    · right
      intro p hp
      rcases hall p hp with hp3 | hp7
      · exact absurd ⟨p, hp, hp3⟩ h3
      · exact hp7
  · rintro (⟨hall, _⟩ | hall)
    · exact hall
    · intro p hp
      exact Or.inr (hall p hp)

private theorem prime_pow_totient_mod_eight {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : 1 ≤ c) :
    ((p ^ c).totient : ℤ) % 8 =
      if p % 8 = 1 then 0
      else if p % 8 = 5 then 4
      else if p % 8 = 3 then (if Even c then 6 else 2)
      else (if Even c then 2 else 6) := by
  have hp2le := hp.two_le
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have ht16 := odd_totient_mod_sixteen hp hp2 hc
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hmod16_8 : ∀ z : ℤ, z % 8 = (z % 16) % 8 := fun z ↦ by omega
  rw [hmod16_8, ht16]
  rcases Nat.even_or_odd c with hev | hodd_c
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 hev)]
    simp only [hev, ↓reduceIte]
    rcases hp8 with h | h | h | h
    · have hpm : (p - 1) % 16 = 0 ∨ (p - 1) % 16 = 8 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num
    · have hpm : (p - 1) % 16 = 2 ∨ (p - 1) % 16 = 10 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num
    · have hpm : (p - 1) % 16 = 4 ∨ (p - 1) % 16 = 12 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num
    · have hpm : (p - 1) % 16 = 6 ∨ (p - 1) % 16 = 14 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num
  · rw [ite_eq_left hodd_c]
    simp only [Nat.not_even_iff_odd.2 hodd_c, ↓reduceIte]
    rcases hp8 with h | h | h | h
    · have hpm : (p - 1) % 16 = 0 ∨ (p - 1) % 16 = 8 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num
    · have hpm : (p - 1) % 16 = 2 ∨ (p - 1) % 16 = 10 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num
    · have hpm : (p - 1) % 16 = 4 ∨ (p - 1) % 16 = 12 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num
    · have hpm : (p - 1) % 16 = 6 ∨ (p - 1) % 16 = 14 := by omega
      rcases hpm with hm | hm <;> rw [h, hm] <;> norm_num

private theorem totient_mul_mod_sixteen {x y : ℤ} (hx2 : 2 ∣ x) (hy2 : 2 ∣ y) :
    (x * y) % 16 = ((x % 8) * (y % 8)) % 16 := by
  set ax := x / 8; set bx := x % 8
  set ay := y / 8; set by_ := y % 8
  have hdx : x = 8 * ax + bx := by omega
  have hdy : y = 8 * ay + by_ := by omega
  have hbx2 : 2 ∣ bx := by omega
  have hby2 : 2 ∣ by_ := by omega
  rcases hbx2 with ⟨ux, hux⟩
  rcases hby2 with ⟨uy, huy⟩
  have hprod : x * y = 16 * (4 * ax * ay + ax * uy + ay * ux) + bx * by_ := by
    rw [hdx, hdy, hux, huy]; ring
  rw [hprod]
  omega

private theorem odd_phi_eight_two_primes {a p₁ p₂ α₁ α₂ : ℕ} (ha : a = 0 ∨ a = 1)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hpne : p₁ ≠ p₂)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    Odd (Nat.generalizedTotient 8 (2 ^ a * p₁ ^ α₁ * p₂ ^ α₂)) ↔
      ((p₁ % 8 = 3 ∧ p₂ % 8 = 3) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 5) ∨
        (p₁ % 8 = 3 ∧ p₂ % 8 = 5) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 3)) := by
  have hp₁2le := hp₁.two_le
  have hp₂2le := hp₂.two_le
  have hp₁odd : Odd p₁ := hp₁.odd_of_ne_two hp₁2
  have hp₂odd : Odd p₂ := hp₂.odd_of_ne_two hp₂2
  have hp₁_mod2 : p₁ % 2 = 1 := Nat.odd_iff.1 hp₁odd
  have hp₂_mod2 : p₂ % 2 = 1 := Nat.odd_iff.1 hp₂odd
  set m := p₁ ^ α₁ * p₂ ^ α₂
  have hm_pos : 0 < m := mul_pos (pow_pos hp₁.pos α₁) (pow_pos hp₂.pos α₂)
  have hm_odd : Odd m := hp₁odd.pow.mul hp₂odd.pow
  have hm_not2 : ¬ 2 ∣ m := Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hm_odd)
  have hm_pf : m.primeFactors = {p₁, p₂} := by
    rw [show m = p₁ ^ α₁ * p₂ ^ α₂ from rfl,
      Nat.primeFactors_mul (pow_ne_zero α₁ hp₁.ne_zero) (pow_ne_zero α₂ hp₂.ne_zero),
      Nat.primeFactors_pow p₁ (by omega), Nat.primeFactors_pow p₂ (by omega),
      hp₁.primeFactors, hp₂.primeFactors, Finset.singleton_union]
  have hm_om : ω m = 2 := by
    rw [cardDistinctFactors_eq_card_primeFactors, hm_pf, Finset.card_pair hpne]
  have hm_Om : Ω m = α₁ + α₂ := by
    rw [show m = p₁ ^ α₁ * p₂ ^ α₂ from rfl,
      cardFactors_mul (pow_ne_zero α₁ hp₁.ne_zero) (pow_ne_zero α₂ hp₂.ne_zero),
      cardFactors_apply_prime_pow hp₁, cardFactors_apply_prime_pow hp₂]
  have hm_tot : m.totient = (p₁ ^ α₁).totient * (p₂ ^ α₂).totient := by
    have hcop : (p₁ ^ α₁).Coprime (p₂ ^ α₂) :=
      ((Nat.coprime_primes hp₁ hp₂).2 hpne).pow α₁ α₂
    exact Nat.totient_mul hcop
  have hn8 : 8 < 2 ^ a * m := by
    have h3 : 3 ≤ p₁ ^ α₁ := calc 3 ≤ p₁ := by omega
      _ = p₁ ^ 1 := (pow_one p₁).symm
      _ ≤ p₁ ^ α₁ := Nat.pow_le_pow_right hp₁.pos hα₁
    have h5 : 3 ≤ p₂ ^ α₂ := calc 3 ≤ p₂ := by omega
      _ = p₂ ^ 1 := (pow_one p₂).symm
      _ ≤ p₂ ^ α₂ := Nat.pow_le_pow_right hp₂.pos hα₂
    have hm9 : 9 ≤ m := by dsimp [m]; nlinarith
    have h2 : 1 ≤ 2 ^ a := pow_pos (by decide : 0 < 2) a
    nlinarith
  have hmain := ratCast_generalizedTotient_eight_eq hn8
  have hfac2 : (2 ^ a * m).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hm_pos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm_not2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hR_eq : ((2 ^ a * m).primeFactors.erase 2).image (· % 8) = {p₁ % 8, p₂ % 8} := by
    rw [primeFactors_erase_two_of_two_pow_mul hm_pos hm_not2, hm_pf, Finset.image_insert,
      Finset.image_singleton]
  have htot : (2 ^ a * m).totient = m.totient := by
    rw [Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left a)]
    rcases ha with rfl | rfl <;> simp
  have hOm : Ω (2 ^ a * m) = a + Ω m := by
    rw [cardFactors_mul (pow_ne_zero a (by decide)) hm_pos.ne',
      cardFactors_apply_prime_pow Nat.prime_two]
  have hom : ω (2 ^ a * m) = a + 2 := by
    rcases ha with rfl | rfl
    · simpa using hm_om
    · have h2m : 2 * m = 2 ^ 1 * m := by ring
      rw [pow_one, h2m, cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) hm_pos
        hm_not2, hm_om]
  rw [hfac2, hR_eq, htot, hOm, hom] at hmain
  rw [show 2 ^ a * p₁ ^ α₁ * p₂ ^ α₂ = 2 ^ a * m by simp [m, mul_assoc],
    odd_iff_eight_mul_mod_sixteen]
  have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
      if ({p₁ % 8, p₂ % 8} : Finset ℕ) = {5, 7} ∨ ({p₁ % 8, p₂ % 8} : Finset ℕ) = {5} then
        (m.totient : ℤ) + 8 * (-1 : ℤ) ^ (a + Ω m)
      else if ({p₁ % 8, p₂ % 8} : Finset ℕ) = {3, 7} ∨ ({p₁ % 8, p₂ % 8} : Finset ℕ) = {3} then
        (m.totient : ℤ) + 4 * (-1 : ℤ) ^ (a + Ω m - (a + 1) / 2)
      else if ({p₁ % 8, p₂ % 8} : Finset ℕ) = {7} then
        (m.totient : ℤ) + 4 * (-1 : ℤ) ^ (a + Ω m - a / 2) +
          8 * (1 - (((a + 1) / 2 : ℕ) : ℤ)) * (-1 : ℤ) ^ (a + Ω m)
      else
        (m.totient : ℤ) := by
    rcases ha with rfl | rfl
    · simp only [true_or, true_and, Nat.zero_le, Nat.sub_zero, Nat.zero_add,
        show (0 + 1 : ℕ) / 2 = 0 by decide, Nat.zero_mod, Nat.cast_zero, sub_zero, one_mul,
        show 0 + 2 = 2 by decide] at hmain ⊢
      have hmain0 := hmain
      rw [pow_zero] at hmain0
      split_ifs at hmain0 ⊢
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 0 * m) : ℤ) : ℚ) =
            (((m.totient : ℤ) + 8 * (-1 : ℤ) ^ Ω m : ℤ) : ℚ) := by
          push_cast; rw [hmain0]; ring
        exact_mod_cast hq
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 0 * m) : ℤ) : ℚ) =
            (((m.totient : ℤ) + 4 * (-1 : ℤ) ^ Ω m : ℤ) : ℚ) := by
          push_cast; rw [hmain0]; ring
        exact_mod_cast hq
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 0 * m) : ℤ) : ℚ) =
            (((m.totient : ℤ) + 4 * (-1 : ℤ) ^ Ω m +
              8 * (1 - (((0 + 1) / 2 : ℕ) : ℤ)) * (-1 : ℤ) ^ Ω m : ℤ) : ℚ) := by
          push_cast; rw [hmain0]; norm_num; ring
        exact_mod_cast hq
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 0 * m) : ℤ) : ℚ) =
            ((m.totient : ℤ) : ℚ) := by
          push_cast; rw [hmain0]; ring
        exact_mod_cast hq
    · simp only [or_true, true_and, show (1 : ℕ) ≤ 2 by decide,
        show (1 + 2 - 1 : ℕ) = 2 by decide, show (1 + 1 : ℕ) / 2 = 1 by decide,
        show (1 : ℕ) / 2 = 0 by decide, show (1 : ℕ) % 2 = 1 by decide,
        Nat.sub_zero, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_div, add_zero] at hmain ⊢
      have hmain1 := hmain
      rw [pow_one] at hmain1
      split_ifs at hmain1 ⊢
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 1 * m) : ℤ) : ℚ) =
            (((m.totient : ℤ) + 8 * (-1 : ℤ) ^ (1 + Ω m) : ℤ) : ℚ) := by
          push_cast; rw [hmain1]; ring
        exact_mod_cast hq
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 1 * m) : ℤ) : ℚ) =
            (((m.totient : ℤ) + 4 * (-1 : ℤ) ^ (1 + Ω m - 1) : ℤ) : ℚ) := by
          push_cast; rw [hmain1]; ring
        exact_mod_cast hq
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 1 * m) : ℤ) : ℚ) =
            (((m.totient : ℤ) + 4 * (-1 : ℤ) ^ (1 + Ω m) : ℤ) : ℚ) := by
          push_cast; rw [hmain1]; ring
        exact_mod_cast hq
      · have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 1 * m) : ℤ) : ℚ) =
            ((m.totient : ℤ) : ℚ) := by
          push_cast; rw [hmain1]; ring
        exact_mod_cast hq
  have hx2 : 2 ∣ ((p₁ ^ α₁).totient : ℤ) := by
    exact_mod_cast (show 2 ∣ (p₁ ^ α₁).totient by
      rw [Nat.totient_prime_pow hp₁ hα₁]; exact dvd_mul_of_dvd_right (by omega : 2 ∣ p₁ - 1) _)
  have hy2 : 2 ∣ ((p₂ ^ α₂).totient : ℤ) := by
    exact_mod_cast (show 2 ∣ (p₂ ^ α₂).totient by
      rw [Nat.totient_prime_pow hp₂ hα₂]; exact dvd_mul_of_dvd_right (by omega : 2 ∣ p₂ - 1) _)
  have hm16 : (m.totient : ℤ) % 16 =
      ((((p₁ ^ α₁).totient : ℤ) % 8) * (((p₂ ^ α₂).totient : ℤ) % 8)) % 16 := by
    have hmul : (m.totient : ℤ) = ((p₁ ^ α₁).totient : ℤ) * ((p₂ ^ α₂).totient : ℤ) := by
      exact_mod_cast hm_tot
    rw [hmul]
    exact totient_mul_mod_sixteen hx2 hy2
  have h1 := prime_pow_totient_mod_eight hp₁ hp₁2 hα₁
  have h2 := prime_pow_totient_mod_eight hp₂ hp₂2 hα₂
  have hp₁8 : p₁ % 8 = 1 ∨ p₁ % 8 = 3 ∨ p₁ % 8 = 5 ∨ p₁ % 8 = 7 := by omega
  have hp₂8 : p₂ % 8 = 1 ∨ p₂ % 8 = 3 ∨ p₂ % 8 = 5 ∨ p₂ % 8 = 7 := by omega
  have hR_no_1 : ∀ x : ℕ,
      ¬ (({1, x} : Finset ℕ) = {5, 7} ∨ ({1, x} : Finset ℕ) = {5}) ∧
      ¬ (({1, x} : Finset ℕ) = {3, 7} ∨ ({1, x} : Finset ℕ) = {3}) ∧
      ({1, x} : Finset ℕ) ≠ {7} := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · rcases h with h | h
      · have hm : (1 : ℕ) ∈ ({5, 7} : Finset ℕ) := h ▸ by simp
        simp at hm
      · have hm : (1 : ℕ) ∈ ({5} : Finset ℕ) := h ▸ by simp
        simp at hm
    · rcases h with h | h
      · have hm : (1 : ℕ) ∈ ({3, 7} : Finset ℕ) := h ▸ by simp
        simp at hm
      · have hm : (1 : ℕ) ∈ ({3} : Finset ℕ) := h ▸ by simp
        simp at hm
    · have hm : (1 : ℕ) ∈ ({7} : Finset ℕ) := h ▸ by simp
      simp at hm
  by_cases h1eq : p₁ % 8 = 1
  · have hcond := hR_no_1 (p₂ % 8)
    rw [h1eq] at h8z h1 ⊢
    rw [ite_eq_right hcond.1, ite_eq_right hcond.2.1, ite_eq_right hcond.2.2] at h8z
    simp only [↓reduceIte] at h1
    have hm0' : (m.totient : ℤ) % 16 = 0 := by rw [hm16, h1, zero_mul, Int.zero_emod]
    rw [h8z, hm0']
    simp
  · by_cases h2eq : p₂ % 8 = 1
    · have hcond := hR_no_1 (p₁ % 8)
      rw [h2eq, Finset.pair_comm] at h8z
      rw [h2eq] at h2 ⊢
      rw [ite_eq_right hcond.1, ite_eq_right hcond.2.1, ite_eq_right hcond.2.2] at h8z
      simp only [↓reduceIte] at h2
      have hm0' : (m.totient : ℤ) % 16 = 0 := by rw [hm16, h2, mul_zero, Int.zero_emod]
      rw [h8z, hm0']
      simp
    · rcases hp₁8 with h1m | h1m | h1m | h1m
      · exact absurd h1m h1eq
      · rcases hp₂8 with h2m | h2m | h2m | h2m
        · exact absurd h2m h2eq
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_no5 : ¬ (({3, 3} : Finset ℕ) = {5, 7} ∨ ({3, 3} : Finset ℕ) = {5}) := by decide
          have hb_3 : ({3, 3} : Finset ℕ) = {3, 7} ∨ ({3, 3} : Finset ℕ) = {3} := by decide
          rw [ite_eq_right ha_no5, ite_eq_left hb_3] at h8z
          simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 5 by decide, ↓reduceIte] at h1 h2
          have hexp : a + Ω m - (a + 1) / 2 = α₁ + α₂ := by
            rw [hm_Om]; rcases ha with rfl | rfl <;> omega
          rw [h8z, hexp]
          rcases Nat.even_or_odd α₁ with e1 | o1 <;> rcases Nat.even_or_odd α₂ with e2 | o2
          · simp only [e1, e2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(e1.add e2).neg_one_pow]; omega
          · simp only [e1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(e1.add_odd o2).neg_one_pow]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, e2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(o1.add_even e2).neg_one_pow]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(o1.add_odd o2).neg_one_pow]; omega
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_no5 : ¬ (({3, 5} : Finset ℕ) = {5, 7} ∨ ({3, 5} : Finset ℕ) = {5}) := by decide
          have hb_no3 : ¬ (({3, 5} : Finset ℕ) = {3, 7} ∨ ({3, 5} : Finset ℕ) = {3}) := by decide
          have hc_no7 : ({3, 5} : Finset ℕ) ≠ {7} := by decide
          rw [ite_eq_right ha_no5, ite_eq_right hb_no3, ite_eq_right hc_no7] at h8z
          simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 5 by decide,
            show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at h1 h2
          rw [h8z]
          rcases Nat.even_or_odd α₁ with e1 | o1
          · simp only [e1, ↓reduceIte] at h1
            rw [h1, h2] at hm16; norm_num at hm16; omega
          · simp only [Nat.not_even_iff_odd.2 o1, ↓reduceIte] at h1
            rw [h1, h2] at hm16; norm_num at hm16; omega
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_no5 : ¬ (({3, 7} : Finset ℕ) = {5, 7} ∨ ({3, 7} : Finset ℕ) = {5}) := by decide
          have hb_37 : ({3, 7} : Finset ℕ) = {3, 7} ∨ ({3, 7} : Finset ℕ) = {3} := by decide
          rw [ite_eq_right ha_no5, ite_eq_left hb_37] at h8z
          simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 5 by decide,
            show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 5 by decide,
            show (7 : ℕ) ≠ 3 by decide, ↓reduceIte] at h1 h2
          have hexp : a + Ω m - (a + 1) / 2 = α₁ + α₂ := by
            rw [hm_Om]; rcases ha with rfl | rfl <;> omega
          rw [h8z, hexp]
          rcases Nat.even_or_odd α₁ with e1 | o1 <;> rcases Nat.even_or_odd α₂ with e2 | o2
          · simp only [e1, e2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(e1.add e2).neg_one_pow]; omega
          · simp only [e1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(e1.add_odd o2).neg_one_pow]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, e2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(o1.add_even e2).neg_one_pow]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(o1.add_odd o2).neg_one_pow]; omega
      · rcases hp₂8 with h2m | h2m | h2m | h2m
        · exact absurd h2m h2eq
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_no5 : ¬ (({5, 3} : Finset ℕ) = {5, 7} ∨ ({5, 3} : Finset ℕ) = {5}) := by decide
          have hb_no3 : ¬ (({5, 3} : Finset ℕ) = {3, 7} ∨ ({5, 3} : Finset ℕ) = {3}) := by decide
          have hc_no7 : ({5, 3} : Finset ℕ) ≠ {7} := by decide
          rw [ite_eq_right ha_no5, ite_eq_right hb_no3, ite_eq_right hc_no7] at h8z
          simp only [show (5 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 5 by decide, ↓reduceIte] at h1 h2
          rw [h8z]
          rcases Nat.even_or_odd α₂ with e2 | o2
          · simp only [e2, ↓reduceIte] at h2
            rw [h1, h2] at hm16; norm_num at hm16; omega
          · simp only [Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h2
            rw [h1, h2] at hm16; norm_num at hm16; omega
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_5 : ({5, 5} : Finset ℕ) = {5, 7} ∨ ({5, 5} : Finset ℕ) = {5} := by decide
          rw [ite_eq_left ha_5] at h8z
          simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at h1 h2
          rw [h1, h2] at hm16; norm_num at hm16
          rw [h8z]
          rcases neg_one_pow_cases (a + Ω m) with hs | hs <;> rw [hs] <;> omega
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_57 : ({5, 7} : Finset ℕ) = {5, 7} ∨ ({5, 7} : Finset ℕ) = {5} := by decide
          rw [ite_eq_left ha_57] at h8z
          simp only [show (5 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 1 by decide,
            show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 3 by decide, ↓reduceIte] at h1 h2
          rw [h8z]
          rcases Nat.even_or_odd α₂ with e2 | o2 <;>
            rcases neg_one_pow_cases (a + Ω m) with hs | hs
          · simp only [e2, ↓reduceIte] at h2
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
          · simp only [e2, ↓reduceIte] at h2
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
          · simp only [Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h2
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
          · simp only [Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h2
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
      · rcases hp₂8 with h2m | h2m | h2m | h2m
        · exact absurd h2m h2eq
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_no5 : ¬ (({7, 3} : Finset ℕ) = {5, 7} ∨ ({7, 3} : Finset ℕ) = {5}) := by decide
          have hb_73 : ({7, 3} : Finset ℕ) = {3, 7} ∨ ({7, 3} : Finset ℕ) = {3} := by decide
          rw [ite_eq_right ha_no5, ite_eq_left hb_73] at h8z
          simp only [show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 5 by decide,
            show (7 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 5 by decide, ↓reduceIte] at h1 h2
          have hexp : a + Ω m - (a + 1) / 2 = α₁ + α₂ := by
            rw [hm_Om]; rcases ha with rfl | rfl <;> omega
          rw [h8z, hexp]
          rcases Nat.even_or_odd α₁ with e1 | o1 <;> rcases Nat.even_or_odd α₂ with e2 | o2
          · simp only [e1, e2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(e1.add e2).neg_one_pow]; omega
          · simp only [e1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(e1.add_odd o2).neg_one_pow]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, e2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(o1.add_even e2).neg_one_pow]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
            rw [h1, h2] at hm16; norm_num at hm16
            rw [(o1.add_odd o2).neg_one_pow]; omega
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_75 : ({7, 5} : Finset ℕ) = {5, 7} ∨ ({7, 5} : Finset ℕ) = {5} := by decide
          rw [ite_eq_left ha_75] at h8z
          simp only [show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 5 by decide,
            show (7 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at h1 h2
          rw [h8z]
          rcases Nat.even_or_odd α₁ with e1 | o1 <;>
            rcases neg_one_pow_cases (a + Ω m) with hs | hs
          · simp only [e1, ↓reduceIte] at h1
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
          · simp only [e1, ↓reduceIte] at h1
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, ↓reduceIte] at h1
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
          · simp only [Nat.not_even_iff_odd.2 o1, ↓reduceIte] at h1
            rw [h1, h2] at hm16; norm_num at hm16; rw [hs]; omega
        · rw [h1m] at h8z h1 ⊢; rw [h2m] at h8z h2 ⊢
          have ha_no5 : ¬ (({7, 7} : Finset ℕ) = {5, 7} ∨ ({7, 7} : Finset ℕ) = {5}) := by decide
          have hb_no3 : ¬ (({7, 7} : Finset ℕ) = {3, 7} ∨ ({7, 7} : Finset ℕ) = {3}) := by decide
          have hc_7 : ({7, 7} : Finset ℕ) = {7} := by decide
          rw [ite_eq_right ha_no5, ite_eq_right hb_no3, ite_eq_left hc_7] at h8z
          simp only [show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 5 by decide,
            show (7 : ℕ) ≠ 3 by decide, ↓reduceIte] at h1 h2
          rw [h8z, hm_Om]
          rcases ha with rfl | rfl
          · simp only [zero_add, Nat.sub_zero,
              show (1 : ℕ) / 2 = 0 by decide, Nat.cast_zero, sub_zero, mul_one]
            rcases Nat.even_or_odd α₁ with e1 | o1 <;> rcases Nat.even_or_odd α₂ with e2 | o2
            · simp only [e1, e2, ↓reduceIte] at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [(e1.add e2).neg_one_pow]; omega
            · simp only [e1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [(e1.add_odd o2).neg_one_pow]; omega
            · simp only [Nat.not_even_iff_odd.2 o1, e2, ↓reduceIte] at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [(o1.add_even e2).neg_one_pow]; omega
            · simp only [Nat.not_even_iff_odd.2 o1, Nat.not_even_iff_odd.2 o2, ↓reduceIte]
                at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [(o1.add_odd o2).neg_one_pow]; omega
          · simp only [show (1 : ℕ) / 2 = 0 by decide, Nat.sub_zero,
              show (1 + 1 : ℕ) / 2 = 1 by decide, Nat.cast_one, sub_self]
            rcases Nat.even_or_odd α₁ with e1 | o1 <;> rcases Nat.even_or_odd α₂ with e2 | o2
            · simp only [e1, e2, ↓reduceIte] at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [show 1 + (α₁ + α₂) = (α₁ + α₂) + 1 by omega, pow_succ,
                (e1.add e2).neg_one_pow]; omega
            · simp only [e1, Nat.not_even_iff_odd.2 o2, ↓reduceIte] at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [show 1 + (α₁ + α₂) = (α₁ + α₂) + 1 by omega, pow_succ,
                (e1.add_odd o2).neg_one_pow]; omega
            · simp only [Nat.not_even_iff_odd.2 o1, e2, ↓reduceIte] at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [show 1 + (α₁ + α₂) = (α₁ + α₂) + 1 by omega, pow_succ,
                (o1.add_even e2).neg_one_pow]; omega
            · simp only [Nat.not_even_iff_odd.2 o1, Nat.not_even_iff_odd.2 o2, ↓reduceIte]
                at h1 h2
              rw [h1, h2] at hm16; norm_num at hm16
              rw [show 1 + (α₁ + α₂) = (α₁ + α₂) + 1 by omega, pow_succ,
                (o1.add_odd o2).neg_one_pow]; omega

private theorem even_phi_eight_two_primes_alpha_ge_two {a m : ℕ} (ha : 2 ≤ a) (hm1 : 1 < m)
    (hodd : Odd m) (hcard : m.primeFactors.card = 2) :
    Even (Nat.generalizedTotient 8 (2 ^ a * m)) := by
  have hm0 : 0 < m := by omega
  have hm_not2 : ¬ 2 ∣ m := Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hodd)
  have hm9 : 9 ≤ m := by
    rcases two_primes_of_card_two hm0.ne' hodd hcard with
      ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, _, hα₁, hα₂, rfl, _⟩
    have hp₁2le := hp₁.two_le
    have hp₂2le := hp₂.two_le
    have hp₁m : p₁ % 2 = 1 := Nat.odd_iff.1 (hp₁.odd_of_ne_two hp₁2)
    have hp₂m : p₂ % 2 = 1 := Nat.odd_iff.1 (hp₂.odd_of_ne_two hp₂2)
    have h3 : 3 ≤ p₁ ^ α₁ := calc 3 ≤ p₁ := by omega
      _ = p₁ ^ 1 := (pow_one p₁).symm
      _ ≤ p₁ ^ α₁ := Nat.pow_le_pow_right hp₁.pos hα₁
    have h5 : 3 ≤ p₂ ^ α₂ := calc 3 ≤ p₂ := by omega
      _ = p₂ ^ 1 := (pow_one p₂).symm
      _ ≤ p₂ ^ α₂ := Nat.pow_le_pow_right hp₂.pos hα₂
    nlinarith
  have hn8 : 8 < 2 ^ a * m := by
    have h4 : 4 ≤ 2 ^ a := calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    nlinarith
  have hmain := ratCast_generalizedTotient_eight_eq hn8
  have hfac2 : (2 ^ a * m).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hm0.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm_not2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hR_eq : ((2 ^ a * m).primeFactors.erase 2).image (· % 8) = m.primeFactors.image (· % 8) := by
    rw [primeFactors_erase_two_of_two_pow_mul hm0 hm_not2]
  have htot : (2 ^ a * m).totient = 2 ^ (a - 1) * m.totient := by
    rw [Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left a),
      Nat.totient_prime_pow Nat.prime_two (by omega), show 2 - 1 = 1 by decide, mul_one]
  have h4dvd : 4 ∣ m.totient := by
    have h := two_pow_dvd_totient_of_odd hm0.ne' hodd
    rwa [hcard, show (2 ^ 2 : ℕ) = 4 by decide] at h
  rw [hfac2, hR_eq, htot] at hmain
  rcases eq_or_lt_of_le ha with rfl | ha3
  · have hOm : Ω (2 ^ 2 * m) = 2 + Ω m := by
      rw [cardFactors_mul (by decide) hm0.ne', cardFactors_apply_prime_pow Nat.prime_two]
    have hom : ω (2 ^ 2 * m) = 1 + ω m := by
      rw [cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) hm0 hm_not2]
    have hm_om : ω m = 2 := by rw [cardDistinctFactors_eq_card_primeFactors, hcard]
    rw [hOm, hom, hm_om] at hmain
    simp only [show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 1) by decide, false_and, ↓reduceIte,
      show (2 : ℕ) ≤ 2 by decide, true_and, show (2 + 1 : ℕ) / 2 = 1 by decide,
      show (2 : ℕ) % 2 = 0 by decide, Nat.sub_zero, Nat.cast_one, sub_self, zero_mul,
      zero_div, add_zero, show (1 + 2 : ℕ) = 3 by decide,
      show 2 - 1 = 1 by decide, pow_one] at hmain
    refine even_of_sixteen_dvd_eight_mul ?_
    have h4iff := forall_mod_four_eq_three_iff hm1 hodd
    by_cases h37 : (m.primeFactors.image (· % 8) = {3, 7} ∨
        m.primeFactors.image (· % 8) = {3}) ∨ m.primeFactors.image (· % 8) = {7}
    · have hall3 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 h37
      have hmod8 : m.totient % 8 = 4 :=
        totient_mod_eight_of_card_two_mod_four hm0.ne' hodd hcard hall3
      rcases h37 with h3 | h7
      · have h8z : (8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) =
            2 * (m.totient : ℤ) + 8 * (-1 : ℤ) ^ (2 + Ω m - 1) := by
          rw [ite_eq_left h3] at hmain
          have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) : ℚ) =
              ((2 * (m.totient : ℤ) + 8 * (-1 : ℤ) ^ (2 + Ω m - 1) : ℤ) : ℚ) := by
            push_cast
            have hmain4 := hmain
            rw [show (2 : ℕ) ^ 2 = 4 by decide] at hmain4
            rw [hmain4]
            push_cast
            ring
          exact_mod_cast hq
        rw [h8z]
        rcases neg_one_pow_cases (2 + Ω m - 1) with hp | hp <;> rw [hp] <;> omega
      · have h3not : ¬ (m.primeFactors.image (· % 8) = {3, 7} ∨
            m.primeFactors.image (· % 8) = {3}) := by
          intro h3
          rcases h3 with h3 | h3
          · have hmem : 3 ∈ m.primeFactors.image (· % 8) := by rw [h3]; simp
            rw [h7] at hmem; simp at hmem
          · have hmem : 3 ∈ m.primeFactors.image (· % 8) := by rw [h3]; simp
            rw [h7] at hmem; simp at hmem
        have h8z : (8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) =
            2 * (m.totient : ℤ) + 8 * (-1 : ℤ) ^ (2 + Ω m - 1) := by
          rw [ite_eq_right h3not, ite_eq_left h7] at hmain
          have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) : ℚ) =
              ((2 * (m.totient : ℤ) + 8 * (-1 : ℤ) ^ (2 + Ω m - 1) : ℤ) : ℚ) := by
            push_cast
            have hmain4 := hmain
            rw [show (2 : ℕ) ^ 2 = 4 by decide] at hmain4
            rw [hmain4]
            push_cast
            ring
          exact_mod_cast hq
        rw [h8z]
        rcases neg_one_pow_cases (2 + Ω m - 1) with hp | hp <;> rw [hp] <;> omega
    · have hnot4 : ¬ ∀ p ∈ m.primeFactors, p % 4 = 3 := by
        rw [h4iff]; exact h37
      push Not at hnot4
      rcases hnot4 with ⟨p0, hp0, hp0ne3⟩
      have hp0_odd : Odd p0 := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp0)
      have hp0_4 : 4 ∣ p0 - 1 := by
        have := Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hp0_odd)
        omega
      have h8dvd : 8 ∣ m.totient := by
        have h := two_pow_succ_dvd_totient_of_exists_mod_four hm0.ne' hodd p0 hp0 hp0_4
        rwa [hcard, show (2 ^ 3 : ℕ) = 8 by decide] at h
      have ⟨h3not, h7not⟩ := not_or.1 h37
      have h8z : (8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) = 2 * (m.totient : ℤ) := by
        rw [ite_eq_right h3not, ite_eq_right h7not] at hmain
        have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) : ℚ) =
            ((2 * (m.totient : ℤ) : ℤ) : ℚ) := by
          push_cast
          have hmain4 := hmain
          rw [show (2 : ℕ) ^ 2 = 4 by decide] at hmain4
          rw [hmain4]
          push_cast
          ring
        exact_mod_cast hq
      rcases h8dvd with ⟨t, ht⟩
      rw [h8z, ht]
      exact ⟨t, by push_cast; ring⟩
  · have hnot01 : ¬ (a = 0 ∨ a = 1) := by omega
    have hnotle2 : ¬ a ≤ 2 := by omega
    simp only [hnot01, hnotle2, false_and, ↓reduceIte] at hmain
    have h16dvd : 16 ∣ 2 ^ (a - 1) * m.totient := by
      have h4pow : 4 ∣ 2 ^ (a - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      have : 4 * 4 ∣ 2 ^ (a - 1) * m.totient := mul_dvd_mul h4pow h4dvd
      simpa using this
    have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
        ((2 ^ (a - 1) * m.totient : ℕ) : ℤ) := by
      have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
          (((2 ^ (a - 1) * m.totient : ℕ) : ℤ) : ℚ) := by
        push_cast; rw [hmain]; push_cast; ring
      exact_mod_cast hq
    refine even_of_sixteen_dvd_eight_mul ?_
    rw [h8z]
    exact_mod_cast h16dvd

private theorem even_phi_eight_of_card_ge_three {a m : ℕ} (hm1 : 1 < m) (hodd : Odd m)
    (hcard : 3 ≤ m.primeFactors.card) (hn : 8 < 2 ^ a * m) :
    Even (Nat.generalizedTotient 8 (2 ^ a * m)) := by
  have hm0 : 0 < m := by omega
  have hm_not2 : ¬ 2 ∣ m := Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hodd)
  have hmain := ratCast_generalizedTotient_eight_eq hn
  have hfac2 : (2 ^ a * m).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hm0.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm_not2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hR_eq : ((2 ^ a * m).primeFactors.erase 2).image (· % 8) = m.primeFactors.image (· % 8) := by
    rw [primeFactors_erase_two_of_two_pow_mul hm0 hm_not2]
  have hm_om : ω m = m.primeFactors.card := cardDistinctFactors_eq_card_primeFactors
  have hom_ge : 3 ≤ ω m := hm_om ▸ hcard
  have h8dvd : 8 ∣ m.totient := by
    have h := two_pow_dvd_totient_of_odd hm0.ne' hodd
    exact dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hcard) h
  refine even_of_sixteen_dvd_eight_mul ?_
  rcases Nat.lt_trichotomy a 2 with ha01 | rfl | ha3
  · have htot : (2 ^ a * m).totient = m.totient := by
      rw [Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left a)]
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> simp
    have hom : ω (2 ^ a * m) = a + ω m := by
      rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
      · simp
      · have h2m : 2 * m = 2 ^ 1 * m := by ring
        rw [pow_one, h2m, cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) hm0 hm_not2]
    have hpow16 : (16 : ℤ) ∣ 2 * (2 : ℤ) ^ (a + ω m - a) := by
      rw [show a + ω m - a = ω m by omega, show (16 : ℤ) = 2 * 2 ^ 3 by decide]
      exact mul_dvd_mul_left 2 (by
        have h : 2 ^ 3 ∣ 2 ^ ω m := Nat.pow_dvd_pow 2 hom_ge
        exact_mod_cast h)
    rw [hfac2, hR_eq, htot, hom] at hmain
    dsimp only at hmain
    have h4iff := forall_mod_four_eq_three_iff hm1 hodd
    set Rm := m.primeFactors.image (· % 8)
    by_cases h5 : Rm = {5, 7} ∨ Rm = {5}
    · have h16dvd_m : 16 ∣ m.totient := by
        have h5in : 5 ∈ Rm := by rcases h5 with h | h <;> rw [h] <;> simp
        rcases Finset.mem_image.1 h5in with ⟨p0, hp0, hp05⟩
        have h := two_pow_succ_dvd_totient_of_exists_mod_four hm0.ne' hodd p0 hp0 (by omega)
        exact dvd_trans
          (by rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 (by omega)) h
      have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
          (m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ a * m) * (2 * (2 : ℤ) ^ (a + ω m - a)) := by
        simp only [show a = 0 ∨ a = 1 by omega, true_and, h5, ↓reduceIte] at hmain
        have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
            (((m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ a * m) *
              (2 * (2 : ℤ) ^ (a + ω m - a)) : ℤ) : ℚ) := by
          push_cast; rw [hmain]; ring
        exact_mod_cast hq
      rw [h8z]
      exact dvd_add (by exact_mod_cast h16dvd_m) (dvd_mul_of_dvd_right hpow16 _)
    · by_cases h37 : (Rm = {3, 7} ∨ Rm = {3}) ∨ Rm = {7}
      · have hall3 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 h37
        have hm16 : 16 ∣ m.totient ∨ m.totient % 16 = 8 := by
          rcases eq_or_lt_of_le hcard with hcard3 | hcard4
          · exact Or.inr (totient_mod_sixteen_of_card_three_mod_four hm0.ne' hodd hcard3.symm
              hall3)
          · have h := two_pow_dvd_totient_of_odd hm0.ne' hodd
            exact Or.inl (dvd_trans
              (by rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 hcard4) h)
        have h5' : ¬ ((a = 0 ∨ a = 1) ∧ (Rm = {5, 7} ∨ Rm = {5})) := fun h ↦ h5 h.2
        rcases hm16 with h16 | h8m
        · have h16err : (16 : ℤ) ∣ (2 : ℤ) ^ (a + ω m - a % 2) := by
            have hge4 : 4 ≤ a + ω m - a % 2 := by
              have hc4 : 4 ≤ m.primeFactors.card := by
                by_contra hlt
                have h3' : m.primeFactors.card = 3 := by omega
                have := totient_mod_sixteen_of_card_three_mod_four hm0.ne' hodd h3' hall3
                omega
              have : 4 ≤ ω m := hm_om ▸ hc4
              rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> omega
            rw [show (16 : ℤ) = 2 ^ 4 by decide]
            exact_mod_cast Nat.pow_dvd_pow 2 hge4
          have h16err2 : (16 : ℤ) ∣ 2 * (2 : ℤ) ^ (a + ω m) := by
            rw [show (16 : ℤ) = 2 * 2 ^ 3 by decide]
            exact mul_dvd_mul_left 2 (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 3 ≤ a + ω m))
          have ha2 : a ≤ 2 := by omega
          rcases h37 with h3 | h7
          · have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
                (m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - (a + 1) / 2) *
                  (2 : ℤ) ^ (a + ω m - a % 2) := by
              rw [ite_eq_right h5', ite_eq_left ⟨ha2, h3⟩] at hmain
              have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
                  (((m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - (a + 1) / 2) *
                    (2 : ℤ) ^ (a + ω m - a % 2) : ℤ) : ℚ) := by
                push_cast; rw [hmain]; ring
              exact_mod_cast hq
            rw [h8z]
            exact dvd_add (by exact_mod_cast h16) (dvd_mul_of_dvd_right h16err _)
          · have h3not : ¬ (Rm = {3, 7} ∨ Rm = {3}) := by
              intro h3
              rcases h3 with h3 | h3
              · have hmem : 3 ∈ Rm := by rw [h3]; simp
                rw [h7] at hmem; simp at hmem
              · have hmem : 3 ∈ Rm := by rw [h3]; simp
                rw [h7] at hmem; simp at hmem
            have h3not' : ¬ (a ≤ 2 ∧ (Rm = {3, 7} ∨ Rm = {3})) := fun h ↦ h3not h.2
            have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
                (m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - a / 2) *
                  (2 : ℤ) ^ (a + ω m - a % 2) +
                (1 - (((a + 1) / 2 : ℕ) : ℤ)) *
                  ((-1 : ℤ) ^ Ω (2 ^ a * m) * (2 * (2 : ℤ) ^ (a + ω m))) := by
              rw [ite_eq_right h5', ite_eq_right h3not', ite_eq_left ⟨ha2, h7⟩] at hmain
              have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
                  (((m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - a / 2) *
                    (2 : ℤ) ^ (a + ω m - a % 2) +
                    (1 - (((a + 1) / 2 : ℕ) : ℤ)) *
                      ((-1 : ℤ) ^ Ω (2 ^ a * m) * (2 * (2 : ℤ) ^ (a + ω m))) : ℤ) : ℚ) := by
                have hdiv : (a + 1) / 2 = a := by omega
                have hmain' := hmain
                rw [hdiv] at hmain' ⊢
                push_cast; rw [hmain']; ring
              exact_mod_cast hq
            rw [h8z]
            exact dvd_add (dvd_add (by exact_mod_cast h16) (dvd_mul_of_dvd_right h16err _))
              (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h16err2 _) _)
        · have hcard3 : ω m = 3 := by
            by_contra hne
            have h4 : 4 ≤ m.primeFactors.card := by rw [← hm_om]; omega
            have h := two_pow_dvd_totient_of_odd hm0.ne' hodd
            have h16 : 16 ∣ m.totient := dvd_trans
              (by rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 h4) h
            omega
          have ha2 : a ≤ 2 := by omega
          rcases h37 with h3 | h7
          · have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
                (m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - (a + 1) / 2) *
                  (2 : ℤ) ^ (a + ω m - a % 2) := by
              rw [ite_eq_right h5', ite_eq_left ⟨ha2, h3⟩] at hmain
              have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
                  (((m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - (a + 1) / 2) *
                    (2 : ℤ) ^ (a + ω m - a % 2) : ℤ) : ℚ) := by
                push_cast; rw [hmain]; ring
              exact_mod_cast hq
            rw [h8z, hcard3]
            have hexp : a + 3 - a % 2 = 3 := by
              rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> omega
            rw [hexp]
            rcases neg_one_pow_cases (Ω (2 ^ a * m) - (a + 1) / 2) with hs | hs <;>
              rw [hs] <;> omega
          · have h3not : ¬ (Rm = {3, 7} ∨ Rm = {3}) := by
              intro h3
              rcases h3 with h3 | h3
              · have hmem : 3 ∈ Rm := by rw [h3]; simp
                rw [h7] at hmem; simp at hmem
              · have hmem : 3 ∈ Rm := by rw [h3]; simp
                rw [h7] at hmem; simp at hmem
            have h3not' : ¬ (a ≤ 2 ∧ (Rm = {3, 7} ∨ Rm = {3})) := fun h ↦ h3not h.2
            have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
                (m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - a / 2) *
                  (2 : ℤ) ^ (a + ω m - a % 2) +
                (1 - (((a + 1) / 2 : ℕ) : ℤ)) *
                  ((-1 : ℤ) ^ Ω (2 ^ a * m) * (2 * (2 : ℤ) ^ (a + ω m))) := by
              rw [ite_eq_right h5', ite_eq_right h3not', ite_eq_left ⟨ha2, h7⟩] at hmain
              have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
                  (((m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ a * m) - a / 2) *
                    (2 : ℤ) ^ (a + ω m - a % 2) +
                    (1 - (((a + 1) / 2 : ℕ) : ℤ)) *
                      ((-1 : ℤ) ^ Ω (2 ^ a * m) * (2 * (2 : ℤ) ^ (a + ω m))) : ℤ) : ℚ) := by
                have hdiv : (a + 1) / 2 = a := by omega
                have hmain' := hmain
                rw [hdiv] at hmain' ⊢
                push_cast; rw [hmain']; ring
              exact_mod_cast hq
            rw [h8z, hcard3]
            rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
            · norm_num
              rcases neg_one_pow_cases (Ω m) with hs | hs <;> rw [hs] <;> omega
            · norm_num
              rcases neg_one_pow_cases (Ω (2 * m)) with hs | hs <;> rw [hs] <;> omega
      · have hnot4 : ¬ ∀ p ∈ m.primeFactors, p % 4 = 3 := by
          rw [h4iff]; exact h37
        push Not at hnot4
        rcases hnot4 with ⟨p0, hp0, hp0ne3⟩
        have hp0_odd : Odd p0 := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp0)
        have hp0_4 : 4 ∣ p0 - 1 := by
          have := Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hp0_odd)
          omega
        have h16dvd : 16 ∣ m.totient := by
          have h := two_pow_succ_dvd_totient_of_exists_mod_four hm0.ne' hodd p0 hp0 hp0_4
          exact dvd_trans
            (by rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact Nat.pow_dvd_pow 2 (by omega)) h
        have ⟨h3not, h7not⟩ := not_or.1 h37
        have h5' : ¬ ((a = 0 ∨ a = 1) ∧ (Rm = {5, 7} ∨ Rm = {5})) := fun h ↦ h5 h.2
        have h3' : ¬ (a ≤ 2 ∧ (Rm = {3, 7} ∨ Rm = {3})) := fun h ↦ h3not h.2
        have h7' : ¬ (a ≤ 2 ∧ Rm = {7}) := fun h ↦ h7not h.2
        have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) = (m.totient : ℤ) := by
          rw [ite_eq_right h5', ite_eq_right h3', ite_eq_right h7'] at hmain
          have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
              ((m.totient : ℤ) : ℚ) := by
            push_cast; rw [hmain]; ring
          exact_mod_cast hq
        rw [h8z]
        exact_mod_cast h16dvd
  · have htot : (2 ^ 2 * m).totient = 2 * m.totient := by
      rw [Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left 2),
        Nat.totient_prime_pow Nat.prime_two (by decide)]
      ring
    have hom : ω (2 ^ 2 * m) = 1 + ω m := by
      rw [cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) hm0 hm_not2]
    rw [hfac2, hR_eq, htot, hom] at hmain
    simp only [show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 1) by decide, false_and, ↓reduceIte,
      show (2 : ℕ) ≤ 2 by decide, true_and, show (2 + 1 : ℕ) / 2 = 1 by decide,
      show (2 : ℕ) % 2 = 0 by decide, Nat.sub_zero, Nat.cast_one, sub_self, zero_mul,
      zero_div, add_zero] at hmain
    have h16tot : 16 ∣ 2 * m.totient := by
      rcases h8dvd with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    have h16err : (16 : ℤ) ∣ (2 : ℤ) ^ (1 + ω m) := by
      rw [show (16 : ℤ) = 2 ^ 4 by decide]
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 4 ≤ 1 + ω m)
    split_ifs at hmain
    · have h8z : (8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) =
          (2 * m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ 2 * m) - 1) * (2 : ℤ) ^ (1 + ω m) := by
        have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) : ℚ) =
            (((2 * m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ 2 * m) - 1) *
              (2 : ℤ) ^ (1 + ω m) : ℤ) : ℚ) := by
          push_cast
          have hmain4 := hmain
          rw [show (2 : ℕ) ^ 2 = 4 by decide] at hmain4
          rw [hmain4]
          push_cast
          ring
        exact_mod_cast hq
      rw [h8z]
      exact dvd_add (by exact_mod_cast h16tot) (dvd_mul_of_dvd_right h16err _)
    · have h8z : (8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) =
          (2 * m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ 2 * m) - 1) * (2 : ℤ) ^ (1 + ω m) := by
        have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) : ℚ) =
            (((2 * m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ 2 * m) - 1) *
              (2 : ℤ) ^ (1 + ω m) : ℤ) : ℚ) := by
          push_cast
          have hmain4 := hmain
          rw [show (2 : ℕ) ^ 2 = 4 by decide] at hmain4
          rw [hmain4]
          push_cast
          ring
        exact_mod_cast hq
      rw [h8z]
      exact dvd_add (by exact_mod_cast h16tot) (dvd_mul_of_dvd_right h16err _)
    · have h8z : (8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) = (2 * m.totient : ℤ) := by
        have hq : ((8 * Nat.generalizedTotient 8 (2 ^ 2 * m) : ℤ) : ℚ) =
            ((2 * m.totient : ℤ) : ℚ) := by
          push_cast
          have hmain4 := hmain
          rw [show (2 : ℕ) ^ 2 = 4 by decide] at hmain4
          rw [hmain4]
          push_cast
          ring
        exact_mod_cast hq
      rw [h8z]
      exact_mod_cast h16tot
  · have htot : (2 ^ a * m).totient = 2 ^ (a - 1) * m.totient := by
      rw [Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left a),
        Nat.totient_prime_pow Nat.prime_two (by omega), show 2 - 1 = 1 by decide, mul_one]
    have hnot01 : ¬ (a = 0 ∨ a = 1) := by omega
    have hnotle2 : ¬ a ≤ 2 := by omega
    rw [hfac2, htot] at hmain
    simp only [hnot01, hnotle2, false_and, ↓reduceIte] at hmain
    have h16dvd : 16 ∣ 2 ^ (a - 1) * m.totient := by
      have h4pow : 2 ∣ 2 ^ (a - 1) := by
        rw [show (2 : ℕ) = 2 ^ 1 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      have := mul_dvd_mul h4pow h8dvd
      simpa using this
    have h8z : (8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) =
        ((2 ^ (a - 1) * m.totient : ℕ) : ℤ) := by
      have hq : ((8 * Nat.generalizedTotient 8 (2 ^ a * m) : ℤ) : ℚ) =
          (((2 ^ (a - 1) * m.totient : ℕ) : ℤ) : ℚ) := by
        push_cast; rw [hmain]; push_cast; ring
      exact_mod_cast hq
    rw [h8z]
    exact_mod_cast h16dvd

end MultiPrimeCases

section MainTheorem

/-- Necessary and sufficient parity criterion for $\varphi_8(n)$: for every positive integer $n$,
$\varphi_8(n)$ is odd if and only if $n \in \{8, 16\}$ or $n$ belongs to one of the six canonical
prime-power families characterized by `IsOddPhiEightForm`. -/
theorem odd_generalizedTotient_eight_iff {n : ℕ} (hn : 0 < n) :
    Odd (Nat.generalizedTotient 8 n) ↔ IsOddPhiEightForm n := by
  rw [isOddPhiEightForm_def]
  constructor
  · intro hodd
    set a := n.factorization 2
    obtain ⟨m, hm_not2, hnm⟩ : ∃ m, ¬ 2 ∣ m ∧ n = 2 ^ a * m :=
      ⟨ordCompl[2] n, Nat.not_dvd_ordCompl Nat.prime_two hn.ne',
        (Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hnm; omega
      · exact h
    have hmodd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hm_not2)
    rcases eq_or_ne m 1 with rfl | hm_ne1
    · have hn_eq : n = 2 ^ a := by simpa using hnm
      rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
      · rw [hn_eq, ha0, pow_zero] at hodd
        have : Nat.generalizedTotient 8 1 = 0 := Nat.generalizedTotient_eq_zero_of_lt (by decide)
        rw [this] at hodd
        exact False.elim ((by decide : ¬ Odd 0) hodd)
      · rw [hn_eq] at hodd
        rw [generalizedTotient_eight_two_pow ha_pos] at hodd
        split_ifs at hodd with h12 h3
        · exact False.elim ((by decide : ¬ Odd 0) hodd)
        · left; rw [hn_eq, h3]; decide
        · have ha4 : 4 ≤ a := by
            by_contra hlt
            have h123 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
            rcases h123 with ha1 | ha2 | ha3
            · exact absurd (Or.inl ha1) h12
            · exact absurd (Or.inr ha2) h12
            · exact absurd ha3 h3
          rcases eq_or_lt_of_le ha4 with ha_eq4 | ha5
          · right; left; rw [hn_eq, ← ha_eq4]; decide
          · have hev : Even (2 ^ (a - 4)) := even_iff_two_dvd.2
              (dvd_pow_self 2 (by omega))
            exact False.elim ((Nat.not_odd_iff_even.2 hev) hodd)
    · have hm1 : 1 < m := by omega
      have hn8 : 8 < n := by
        by_contra hle
        have hle' : n ≤ 8 := by omega
        rcases eq_or_lt_of_le hle' with rfl | hlt
        · have hm8 : m ∣ 8 := ⟨2 ^ a, by linarith⟩
          have hmle : m ≤ 8 := Nat.le_of_dvd (by decide) hm8
          have hm_mod2 : m % 2 = 1 := Nat.odd_iff.1 hmodd
          have hm1357 : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by omega
          rcases hm1357 with rfl | rfl | rfl | rfl
          · exact hm_ne1 rfl
          · exact absurd hm8 (by decide)
          · exact absurd hm8 (by decide)
          · exact absurd hm8 (by decide)
        · rw [Nat.generalizedTotient_eq_zero_of_lt hlt] at hodd
          exact (by decide : ¬ Odd 0) hodd
      by_cases hcard3 : 3 ≤ m.primeFactors.card
      · have hev := even_phi_eight_of_card_ge_three hm1 hmodd hcard3 (hnm ▸ hn8)
        rw [← hnm] at hev
        exact False.elim ((Nat.not_odd_iff_even.2 hev) hodd)
      · have hm_pf_pos : 0 < m.primeFactors.card :=
          Finset.card_pos.2 (Nat.nonempty_primeFactors.2 hm1)
        have hcard12 : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
        rcases hcard12 with hcard1 | hcard2
        · rcases one_prime_of_card_one hmpos.ne' hmodd hcard1 with
            ⟨p, α₁, hp, hp2, hα₁, rfl, _⟩
          rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | ha_gt1
          · have ha_eq : a = 0 := by omega
            have hn_eq : n = p ^ α₁ := by simpa [ha_eq] using hnm
            rw [hn_eq] at hodd hn8
            have hcond := (odd_phi_eight_single_prime_alpha_zero hp hp2 hα₁ hn8).1 hodd
            exact Or.inr (Or.inr (Or.inl ⟨p, α₁, hp, hp2, hα₁, hn_eq, hcond⟩))
          · have hn_eq : n = 2 * p ^ α₁ := by simpa [ha1] using hnm
            rw [hn_eq] at hodd hn8
            have hcond := (odd_phi_eight_single_prime_alpha_one hp hp2 hα₁ hn8).1 hodd
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, α₁, hp, hp2, hα₁, hn_eq, hcond⟩)))
          · rcases eq_or_lt_of_le (show 2 ≤ a by omega) with ha2 | ha_gt2
            · have hn_eq : n = 4 * p ^ α₁ := by simpa [← ha2] using hnm
              rw [hn_eq] at hodd
              have hcond := (odd_phi_eight_single_prime_alpha_two hp hp2 hα₁).1 hodd
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, α₁, hp, hp2, hα₁, hn_eq, hcond⟩))))
            · rcases eq_or_lt_of_le (show 3 ≤ a by omega) with ha3 | ha_ge4
              · have hn_eq : n = 8 * p ^ α₁ := by simpa [← ha3] using hnm
                rw [hn_eq] at hodd
                have hcond := (odd_phi_eight_single_prime_alpha_three hp hp2 hα₁).1 hodd
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨p, α₁, hp, hp2, hα₁, hn_eq, hcond⟩)))))
              · have h16n : 8 < n := hn8
                have hmain := ratCast_generalizedTotient_eight_eq h16n
                have hfac2 : n.factorization 2 = a := rfl
                have hnot01 : ¬ (a = 0 ∨ a = 1) := by omega
                have hnotle2 : ¬ a ≤ 2 := by omega
                rw [hfac2] at hmain
                simp only [hnot01, hnotle2, false_and, ↓reduceIte] at hmain
                have hnot2 : ¬ 2 ∣ p ^ α₁ := fun h2 ↦
                  hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
                    (Nat.prime_two.dvd_of_dvd_pow h2)).symm
                have htot : n.totient = 2 ^ (a - 1) * (p ^ α₁).totient := by
                  rw [hnm, Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hnot2).pow_left a),
                    Nat.totient_prime_pow Nat.prime_two (by omega), show 2 - 1 = 1 by decide,
                    mul_one]
                have h16dvd : 16 ∣ n.totient := by
                  rw [htot, Nat.totient_prime_pow hp hα₁]
                  have h8pow : 8 ∣ 2 ^ (a - 1) := by
                    rw [show (8 : ℕ) = 2 ^ 3 by decide]
                    exact Nat.pow_dvd_pow 2 (by omega)
                  have h2p : 2 ∣ p - 1 := by
                    have := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
                    omega
                  have := mul_dvd_mul h8pow (dvd_mul_of_dvd_left h2p (p ^ (α₁ - 1)))
                  simpa [mul_assoc, mul_left_comm, mul_comm] using this
                have h8z : (8 * Nat.generalizedTotient 8 n : ℤ) = (n.totient : ℤ) := by
                  have hq : ((8 * Nat.generalizedTotient 8 n : ℤ) : ℚ) =
                      ((n.totient : ℤ) : ℚ) := by
                    push_cast; rw [hmain]; ring
                  exact_mod_cast hq
                have hev : Even (Nat.generalizedTotient 8 n) :=
                  even_of_sixteen_dvd_eight_mul
                    (by rw [h8z]; exact_mod_cast h16dvd)
                exact False.elim ((Nat.not_odd_iff_even.2 hev) hodd)
        · rcases two_primes_of_card_two hmpos.ne' hmodd hcard2 with
            ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, rfl, _⟩
          rcases Nat.lt_trichotomy a 2 with ha01 | ha_ge2
          · have ha' : a = 0 ∨ a = 1 := by omega
            have hcond := (odd_phi_eight_two_primes ha' hp₁ hp₂ hp₁2 hp₂2 hpne hα₁ hα₂).1
              (by simpa [mul_assoc] using hnm ▸ hodd)
            rcases ha' with ha0 | ha1
            · have hn_eq : n = p₁ ^ α₁ * p₂ ^ α₂ := by simpa [ha0] using hnm
              rcases hcond with h33 | h55 | h35 | h53
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, hn_eq,
                    Or.inl h33⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, hn_eq,
                    Or.inr (Or.inl h55)⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, hn_eq,
                    Or.inr (Or.inr h35)⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨p₂, p₁, α₂, α₁, hp₂, hp₁, hp₂2, hp₁2, hpne.symm, hα₂, hα₁,
                    by rw [hn_eq, mul_comm], Or.inr (Or.inr ⟨h53.2, h53.1⟩)⟩))))))
            · have hn_eq : n = 2 * p₁ ^ α₁ * p₂ ^ α₂ := by simpa [ha1, mul_assoc] using hnm
              rcases hcond with h33 | h55 | h35 | h53
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, hn_eq,
                    Or.inl h33⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, hn_eq,
                    Or.inr (Or.inl h55)⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, hn_eq,
                    Or.inr (Or.inr h35)⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨p₂, p₁, α₂, α₁, hp₂, hp₁, hp₂2, hp₁2, hpne.symm, hα₂, hα₁,
                    by rw [hn_eq]; ring, Or.inr (Or.inr ⟨h53.2, h53.1⟩)⟩))))))
          · have ha2 : 2 ≤ a := by omega
            have hev := even_phi_eight_two_primes_alpha_ge_two ha2 hm1 hmodd hcard2
            rw [← hnm] at hev
            exact False.elim ((Nat.not_odd_iff_even.2 hev) hodd)
  · rintro (rfl | rfl | ⟨p, α, hp, hp2, hα, rfl, hcond⟩ |
      ⟨p, α, hp, hp2, hα, rfl, hcond⟩ | ⟨p, α, hp, hp2, hα, rfl, hcond⟩ |
      ⟨p, α, hp, hp2, hα, rfl, hcond⟩ |
      ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, rfl, hcond⟩ |
      ⟨p₁, p₂, α₁, α₂, hp₁, hp₂, hp₁2, hp₂2, hpne, hα₁, hα₂, rfl, hcond⟩)
    · rw [Nat.generalizedTotient_self (by decide)]; exact odd_one
    · have : Nat.generalizedTotient 8 16 = 1 := by
        simpa using generalizedTotient_eight_two_pow (α := 4) (by decide)
      rw [this]; exact odd_one
    · have hp_odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
      have hn8 : 8 < p ^ α := by
        rcases eq_or_lt_of_le hα with rfl | hα2
        · simp only [Nat.not_even_iff_odd.2 (by decide : Odd 1), (by decide : Odd 1),
            and_false, and_true, false_or] at hcond
          rw [pow_one]
          omega
        · have hp2le := hp.two_le
          have hp3 : 3 ≤ p := by omega
          have h9 : 9 ≤ p ^ 2 := by nlinarith
          calc 8 < 9 := by decide
            _ ≤ p ^ 2 := h9
            _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα2
      exact (odd_phi_eight_single_prime_alpha_zero hp hp2 hα hn8).2 hcond
    · have hp_odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
      have hn8 : 8 < 2 * p ^ α := by
        rcases eq_or_lt_of_le hα with rfl | hα2
        · simp only [Nat.not_even_iff_odd.2 (by decide : Odd 1), (by decide : Odd 1),
            and_false, and_true, false_or] at hcond
          rw [pow_one]
          omega
        · have hp2le := hp.two_le
          have hp3 : 3 ≤ p := by omega
          have h9 : 9 ≤ p ^ 2 := by nlinarith
          have hpa : 9 ≤ p ^ α := le_trans h9 (Nat.pow_le_pow_right hp.pos hα2)
          omega
      exact (odd_phi_eight_single_prime_alpha_one hp hp2 hα hn8).2 hcond
    · exact (odd_phi_eight_single_prime_alpha_two hp hp2 hα).2 hcond
    · exact (odd_phi_eight_single_prime_alpha_three hp hp2 hα).2 hcond
    · have h := (odd_phi_eight_two_primes (a := 0) (Or.inl rfl) hp₁ hp₂ hp₁2 hp₂2 hpne hα₁ hα₂).2
      have hcond' : (p₁ % 8 = 3 ∧ p₂ % 8 = 3) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 5) ∨
          (p₁ % 8 = 3 ∧ p₂ % 8 = 5) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 3) :=
        hcond.elim Or.inl (Or.elim · (fun x ↦ Or.inr (Or.inl x))
          (fun x ↦ Or.inr (Or.inr (Or.inl x))))
      simpa using h hcond'
    · have h := (odd_phi_eight_two_primes (a := 1) (Or.inr rfl) hp₁ hp₂ hp₁2 hp₂2 hpne hα₁ hα₂).2
      have hcond' : (p₁ % 8 = 3 ∧ p₂ % 8 = 3) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 5) ∨
          (p₁ % 8 = 3 ∧ p₂ % 8 = 5) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 3) :=
        hcond.elim Or.inl (Or.elim · (fun x ↦ Or.inr (Or.inl x))
          (fun x ↦ Or.inr (Or.inr (Or.inl x))))
      simpa [mul_assoc] using h hcond'

end MainTheorem

end Papers.arxiv_2112_11725

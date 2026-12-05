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

public import Papers.arxiv_2112_11725.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Formula for $\varphi_8(n)$ (`arXiv:2112.11725`, Section 3)

This file formalizes Section 3 (`\label{sec:3}`) of Yang–Liao–Du–Wang (`arXiv:2112.11725`) in
standard Lean axioms, proving the explicit formulas for Cai's generalized Euler function
$\varphi_8(n)$ at powers of $2$ and for all integers $n > 8$.

## Main declarations

- `Papers.«arxiv-2112.11725».generalizedTotient_eight_two_pow`: explicit evaluation of
  $\varphi_8(2^\alpha)$ for $\alpha \ge 1$.
- `Papers.«arxiv-2112.11725».eight_mul_generalizedTotient_eight_of_odd`: exact integer formula for
  $8\varphi_8(m)$ when $m > 1$ is odd.
- `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_eight_eq`: explicit formula for
  $\varphi_8(n)$ for all $n > 8$.
- `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_eight_eq_of_prod`: prime-power product
  form of the explicit formula for $\varphi_8(n)$.
- `Papers.«arxiv-2112.11725».generalizedTotient_eight_examples`: concrete verification across the
  four branches of Theorem 3.1.

## Source correspondence

- `main.tex` (`\label{sec:3}`: `\label{eq:A0}`, `\label{eq:n/8}`,
  `\label{thm:3.1}`, `\label{eq:A1}`).
-/

public section

namespace Papers.arxiv_2112_11725

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.omega
open scoped NumberTheorySymbols

section Helpers

private theorem cardFactors_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    Ω (p ^ a * m) = a + Ω m := by
  rw [cardFactors_mul (pow_ne_zero a hp.ne_zero) hm.ne', cardFactors_apply_prime_pow hp]

private theorem odd_prime_mod_eight {p : ℕ} (hpodd : Odd p) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
  omega

private theorem image_mod_eight_eq_five_seven_iff (m : ℕ) :
    (m.primeFactors.image (· % 8) = {5, 7} ∨ m.primeFactors.image (· % 8) = {5}) ↔
      (∀ p ∈ m.primeFactors, p % 8 = 5 ∨ p % 8 = 7) ∧ (∃ p ∈ m.primeFactors, p % 8 = 5) := by
  set R := m.primeFactors.image (· % 8)
  constructor
  · rintro (h | h)
    · constructor
      · intro p hp
        have hr : p % 8 ∈ R := Finset.mem_image_of_mem _ hp
        rw [h] at hr
        simpa using hr
      · have h5 : 5 ∈ R := by rw [h]; simp
        simpa [R] using h5
    · constructor
      · intro p hp
        have hr : p % 8 ∈ R := Finset.mem_image_of_mem _ hp
        rw [h] at hr
        exact Or.inl (Finset.mem_singleton.1 hr)
      · have h5 : 5 ∈ R := by rw [h]; simp
        simpa [R] using h5
  · rintro ⟨hall, ⟨p0, hp0, h5⟩⟩
    by_cases h7 : 7 ∈ R
    · left
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
        exact hall p hp
      · rintro (rfl | rfl)
        · exact Finset.mem_image.2 ⟨p0, hp0, h5⟩
        · exact h7
    · right
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
        rcases hall p hp with hp5 | hp7
        · exact hp5
        · exact absurd (hp7 ▸ Finset.mem_image_of_mem (· % 8) hp) h7
      · rintro rfl
        exact Finset.mem_image.2 ⟨p0, hp0, h5⟩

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

private theorem five_mem_of_mod_eight_eq_five {R : Finset ℕ}
    (h : R = {5, 7} ∨ R = {5}) : 5 ∈ R := by
  rcases h with rfl | rfl <;> simp

private theorem not_three_of_five {R : Finset ℕ} (h5 : R = {5, 7} ∨ R = {5}) :
    ¬ (R = {3, 7} ∨ R = {3}) := by
  intro h3
  have hm := five_mem_of_mod_eight_eq_five h5
  rcases h3 with rfl | rfl <;> simp at hm

private theorem not_seven_of_five {R : Finset ℕ} (h5 : R = {5, 7} ∨ R = {5}) : R ≠ {7} := by
  intro h7
  have hm := five_mem_of_mod_eight_eq_five h5
  rw [h7] at hm
  simp at hm

end Helpers

section ExplicitEight

/-- Explicit evaluation of $\varphi_8(2^\alpha)$ for $\alpha \ge 1$. -/
theorem generalizedTotient_eight_two_pow {α : ℕ} (hα : 1 ≤ α) :
    Nat.generalizedTotient 8 (2 ^ α) =
      if α = 1 ∨ α = 2 then 0 else if α = 3 then 1 else 2 ^ (α - 4) := by
  rcases Nat.lt_trichotomy α 3 with hlt | rfl | hgt
  · have hα12 : α = 1 ∨ α = 2 := by omega
    simp only [hα12, ↓reduceIte]
    have hlt8 : 2 ^ α < 8 := by
      rcases hα12 with rfl | rfl <;> decide
    exact Nat.generalizedTotient_eq_zero_of_lt hlt8
  · simp only [show ¬ ((3 : ℕ) = 1 ∨ (3 : ℕ) = 2) by decide, ↓reduceIte]
    exact Nat.generalizedTotient_self (by decide)
  · have hne12 : ¬ (α = 1 ∨ α = 2) := by omega
    have hne3 : α ≠ 3 := by omega
    simp only [hne12, hne3, ↓reduceIte]
    have hdvd : 8 ∣ 2 ^ α := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hpos : 0 < 2 ^ α := pow_pos (by decide) α
    have hmul := Nat.mul_generalizedTotient_eq_totient_of_factorization_lt (by decide : 0 < 8)
      hpos hdvd (fun p hp ↦ by
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1
          (hprime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))
        subst hp2
        have h8 : (8 : ℕ).factorization 2 = 3 := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two]
          simp
        rw [h8, Nat.Prime.factorization_pow Nat.prime_two]
        simp [hgt])
    have htot : (2 ^ α).totient = 8 * 2 ^ (α - 4) := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp only [show (2 : ℕ) - 1 = 1 by decide, mul_one,
        show α - 1 = 3 + (α - 4) by omega, pow_add]
      norm_num
    rw [htot] at hmul
    omega

/-- Exact integer formula for $8\varphi_8(m)$ when $m > 1$ is odd, expressed in terms of the
residue set $R = \{p \bmod 8 : p \mid m\}$ and the prime-factor counts $\Omega(m)$ and $\omega(m)$.
-/
theorem eight_mul_generalizedTotient_eight_of_odd {m : ℕ} (hm1 : 1 < m) (hodd : Odd m) :
    let R := m.primeFactors.image (· % 8)
    (8 * Nat.generalizedTotient 8 m : ℤ) =
      if R = {5, 7} ∨ R = {5} then
        (m.totient : ℤ) + 2 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
      else if R = {3, 7} ∨ R = {3} then
        (m.totient : ℤ) + (-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m)
      else if R = {7} then
        (m.totient : ℤ) + 3 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
      else
        (m.totient : ℤ) := by
  intro R
  have hm0 : 0 < m := by omega
  have hcast : (8 * Nat.generalizedTotient 8 m : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * (8 * (d / 8 : ℕ) : ℤ) := by
    rw [Nat.cast_generalizedTotient_eq_sum_moebius hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hstep : ∑ d ∈ m.divisors, μ (m / d) * (8 * (d / 8 : ℕ) : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 4 + 2 * J(-2 | d) + J(-1 | d)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdodd : Odd d := hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    rw [Nat.eight_mul_div_eight_of_odd hdodd]
  have hsplit :
      ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 4 + 2 * J(-2 | d) + J(-1 | d)) =
        (∑ d ∈ m.divisors, μ (m / d) * (d : ℤ)) - 4 * (∑ d ∈ m.divisors, μ (m / d)) +
          2 * (∑ d ∈ m.divisors, μ (m / d) * J(-2 | d)) +
          (∑ d ∈ m.divisors, μ (m / d) * J(-1 | d)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hcast, hstep, hsplit, sum_moebius_mul_self hm0, sum_moebius_div_eq_zero hm1, mul_zero,
    sub_zero, Nat.sum_moebius_mul_jacobiSym (-2) hm0.ne',
    Nat.sum_moebius_mul_jacobiSym (-1) hm0.ne']
  have hJneg2_neg1 : ∀ p ∈ m.primeFactors, p % 8 = 5 ∨ p % 8 = 7 → J(-2 | p) = -1 := by
    intro p hp h57
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.jacobiSym_neg_two_eq_ite hpodd]
    rcases h57 with h | h <;> simp [h]
  have hJneg2_1 : ∀ p ∈ m.primeFactors, p % 8 = 1 ∨ p % 8 = 3 → J(-2 | p) = 1 := by
    intro p hp h13
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.jacobiSym_neg_two_eq_ite hpodd]
    rcases h13 with h | h <;> simp [h]
  have hJneg1_neg1 : ∀ p ∈ m.primeFactors, p % 8 = 3 ∨ p % 8 = 7 → J(-1 | p) = -1 := by
    intro p hp h37
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.jacobiSym_neg_one_eq_ite hpodd]
    have hne1 : p % 4 ≠ 1 := by omega
    simp [hne1]
  have hJneg1_1 : ∀ p ∈ m.primeFactors, p % 8 = 1 ∨ p % 8 = 5 → J(-1 | p) = 1 := by
    intro p hp h15
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.jacobiSym_neg_one_eq_ite hpodd]
    have h4 : p % 4 = 1 := by omega
    simp [h4]
  have h57_iff := image_mod_eight_eq_five_seven_iff m
  have h37_iff := image_mod_eight_eq_three_seven_iff m
  have h7_iff := image_mod_eight_eq_seven_iff hm1
  dsimp only [R]
  split_ifs with hR5 hR3 hR7
  · rw [h57_iff] at hR5
    rcases hR5 with ⟨hall, p0, hp0, hp05⟩
    rw [Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one
        (fun p hp ↦ hJneg2_neg1 p hp (hall p hp)),
      Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p0, hp0, hJneg1_1 p0 hp0 (Or.inr hp05)⟩,
      add_zero]
  · rw [h37_iff] at hR3
    rcases hR3 with ⟨hall, p0, hp0, hp03⟩
    rw [Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p0, hp0, hJneg2_1 p0 hp0 (Or.inr hp03)⟩,
      mul_zero, add_zero,
      Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one (fun p hp ↦ hJneg1_neg1 p hp (hall p hp))]
  · rw [h7_iff] at hR7
    rw [Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one
        (fun p hp ↦ hJneg2_neg1 p hp (Or.inr (hR7 p hp))),
      Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one
        (fun p hp ↦ hJneg1_neg1 p hp (Or.inr (hR7 p hp)))]
    ring
  · have hex13 : ∃ p ∈ m.primeFactors, p % 8 = 1 ∨ p % 8 = 3 := by
      by_contra hno
      push Not at hno
      have hall57 : ∀ p ∈ m.primeFactors, p % 8 = 5 ∨ p % 8 = 7 := by
        intro p hp
        have hpodd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hmod := odd_prime_mod_eight hpodd
        have hne := hno p hp
        omega
      by_cases h5 : ∃ p ∈ m.primeFactors, p % 8 = 5
      · exact hR5 (h57_iff.2 ⟨hall57, h5⟩)
      · exact hR7 (h7_iff.2 fun p hp ↦ (hall57 p hp).resolve_left fun hp5 ↦ h5 ⟨p, hp, hp5⟩)
    have hex15 : ∃ p ∈ m.primeFactors, p % 8 = 1 ∨ p % 8 = 5 := by
      by_contra hno
      push Not at hno
      have hall37 : ∀ p ∈ m.primeFactors, p % 8 = 3 ∨ p % 8 = 7 := by
        intro p hp
        have hpodd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hmod := odd_prime_mod_eight hpodd
        have hne := hno p hp
        omega
      by_cases h3 : ∃ p ∈ m.primeFactors, p % 8 = 3
      · exact hR3 (h37_iff.2 ⟨hall37, h3⟩)
      · exact hR7 (h7_iff.2 fun p hp ↦ (hall37 p hp).resolve_left fun hp3 ↦ h3 ⟨p, hp, hp3⟩)
    rcases hex13 with ⟨p1, hp1, h13⟩
    rcases hex15 with ⟨p2, hp2, h15⟩
    rw [Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p1, hp1, hJneg2_1 p1 hp1 h13⟩,
      Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p2, hp2, hJneg1_1 p2 hp2 h15⟩,
      mul_zero, add_zero, add_zero]

/-- Explicit formula for $\varphi_8(n)$ for every integer $n > 8$ (Yang–Liao–Du–Wang). -/
theorem ratCast_generalizedTotient_eight_eq {n : ℕ} (hn : 8 < n) :
    let α := n.factorization 2
    let R := (n.primeFactors.erase 2).image (· % 8)
    (Nat.generalizedTotient 8 n : ℚ) =
      if (α = 0 ∨ α = 1) ∧ (R = {5, 7} ∨ R = {5}) then
        (n.totient : ℚ) / 8 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - α)) / 4
      else if α ≤ 2 ∧ (R = {3, 7} ∨ R = {3}) then
        (n.totient : ℚ) / 8 +
          ((-1 : ℚ) ^ (Ω n - (α + 1) / 2) * (2 : ℚ) ^ (ω n - α % 2)) / 8
      else if α ≤ 2 ∧ R = {7} then
        (n.totient : ℚ) / 8 +
          ((-1 : ℚ) ^ (Ω n - α / 2) * (2 : ℚ) ^ (ω n - α % 2)) / 8 +
          ((1 - (((α + 1) / 2 : ℕ) : ℚ)) * ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n))) / 4
      else
        (n.totient : ℚ) / 8 := by
  intro α R
  have hn0 : 0 < n := by omega
  obtain ⟨m, hm_not2, hnm⟩ : ∃ m, ¬ 2 ∣ m ∧ n = 2 ^ α * m :=
    ⟨ordCompl[2] n, Nat.not_dvd_ordCompl Nat.prime_two hn0.ne',
      (Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hnm; omega
    · exact h
  have hmodd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hm_not2)
  have hcop2m : (2 ^ α).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left α
  have hR_eq : R = m.primeFactors.image (· % 8) := by
    dsimp [R]
    rw [hnm, primeFactors_erase_two_of_two_pow_mul hmpos hm_not2]
  simp only [hR_eq]
  rcases eq_or_ne m 1 with rfl | hm_ne1
  · have hα_ge4 : 4 ≤ α := by
      have h2pow : 2 ^ 3 < 2 ^ α := by
        simpa [hnm] using hn
      by_contra hlt
      have hle : α ≤ 3 := by omega
      have hpow_le : 2 ^ α ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle
      omega
    have hnot01 : ¬ (α = 0 ∨ α = 1) := by omega
    have hnotle2 : ¬ α ≤ 2 := by omega
    simp only [hnot01, false_and, ↓reduceIte, hnotle2]
    have hn_eq : n = 2 ^ α := by simpa using hnm
    have hne12 : ¬ (α = 1 ∨ α = 2) := by omega
    have hne3 : α ≠ 3 := by omega
    rw [hn_eq, generalizedTotient_eight_two_pow (by omega),
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp only [hne12, hne3, ↓reduceIte]
    have hpow : 2 ^ (α - 1) = 8 * 2 ^ (α - 4) := by
      rw [show α - 1 = 3 + (α - 4) by omega, pow_add]
      norm_num
    rw [hpow]
    push_cast
    ring
  · have hm1 : 1 < m := by omega
    have hm_om : 1 ≤ ω m := by
      have : 0 < ω m := cardDistinctFactors_pos.2 hm1
      omega
    rcases lt_trichotomy α 1 with hα0 | hα1 | hα_gt1
    · have hα_eq : α = 0 := by omega
      have hnm_eq : n = m := by simpa [hα_eq] using hnm
      rw [hnm_eq]
      have h8m := eight_mul_generalizedTotient_eight_of_odd hm1 hmodd
      have h8mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h8m
      simp only [hα_eq, true_or, true_and, Nat.zero_le, Nat.sub_zero, Nat.zero_add,
        show (0 + 1 : ℕ) / 2 = 0 by decide,
        Nat.zero_mod, Nat.cast_zero, sub_zero, one_mul]
      split_ifs at h8mq ⊢ <;> push_cast at h8mq ⊢ <;> linarith
    · have hnm_eq : n = 2 * m := by simpa [hα1] using hnm
      have hrec := Nat.cast_generalizedTotient_mul_prime (e := 8) Nat.prime_two hmpos hm_not2
        (by decide)
      rw [show (8 / 2 : ℕ) = 4 by decide, ← hnm_eq] at hrec
      have h4m := Nat.four_mul_generalizedTotient_four_of_odd hm1 hmodd
      have h8m := eight_mul_generalizedTotient_eight_of_odd hm1 hmodd
      have htot : n.totient = m.totient := by
        rw [hnm_eq, Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.2 hm_not2)]
        simp
      have hOm : Ω n = 1 + Ω m := by
        rw [hnm_eq]
        simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_two hmpos
      have hom : ω n = 1 + ω m := by
        rw [hnm_eq]
        simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_two (by decide) hmpos
          hm_not2
      have h4iff := forall_mod_four_eq_three_iff hm1 hmodd
      have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
      have h4mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
      have h8mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h8m
      simp only [hα1, or_true, true_and, show (1 : ℕ) ≤ 2 by decide,
        hom, Nat.add_sub_cancel_left,
        show (1 + 1 : ℕ) / 2 = 1 by decide, show (1 : ℕ) / 2 = 0 by decide,
        show (1 : ℕ) % 2 = 1 by decide, Nat.cast_one, sub_self, zero_mul, zero_div, add_zero,
        htot, hOm, Nat.add_sub_cancel_left, Nat.sub_zero, pow_add, pow_one]
      set Rm := m.primeFactors.image (· % 8)
      by_cases hR5 : Rm = {5, 7} ∨ Rm = {5}
      · have hR3 : ¬ (Rm = {3, 7} ∨ Rm = {3}) := not_three_of_five hR5
        have hR7 : Rm ≠ {7} := not_seven_of_five hR5
        have hnot4 : ¬ ∀ p ∈ m.primeFactors, p % 4 = 3 := by
          rw [h4iff]
          exact not_or.2 ⟨hR3, hR7⟩
        rw [ite_eq_right hnot4] at h4m
        change (8 * Nat.generalizedTotient 8 m : ℤ) =
          if Rm = {5, 7} ∨ Rm = {5} then
            (m.totient : ℤ) + 2 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
          else if Rm = {3, 7} ∨ Rm = {3} then
            (m.totient : ℤ) + (-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m)
          else if Rm = {7} then
            (m.totient : ℤ) + 3 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
          else
            (m.totient : ℤ) at h8m
        rw [ite_eq_left hR5] at h8m
        rw [ite_eq_left hR5]
        have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
        have h8mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h8m
        push_cast at hrecq h4mq' h8mq' ⊢
        linarith
      · by_cases hR3 : Rm = {3, 7} ∨ Rm = {3}
        · have h4 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 (Or.inl hR3)
          rw [ite_eq_left h4] at h4m
          change (8 * Nat.generalizedTotient 8 m : ℤ) =
            if Rm = {5, 7} ∨ Rm = {5} then
              (m.totient : ℤ) + 2 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
            else if Rm = {3, 7} ∨ Rm = {3} then
              (m.totient : ℤ) + (-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m)
            else if Rm = {7} then
              (m.totient : ℤ) + 3 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
            else
              (m.totient : ℤ) at h8m
          rw [ite_eq_right hR5, ite_eq_left hR3] at h8m
          rw [ite_eq_right hR5, ite_eq_left hR3]
          have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
          have h8mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h8m
          push_cast at hrecq h4mq' h8mq' ⊢
          linarith
        · by_cases hR7 : Rm = {7}
          · have h4 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 (Or.inr hR7)
            rw [ite_eq_left h4] at h4m
            change (8 * Nat.generalizedTotient 8 m : ℤ) =
              if Rm = {5, 7} ∨ Rm = {5} then
                (m.totient : ℤ) + 2 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
              else if Rm = {3, 7} ∨ Rm = {3} then
                (m.totient : ℤ) + (-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m)
              else if Rm = {7} then
                (m.totient : ℤ) + 3 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
              else
                (m.totient : ℤ) at h8m
            rw [ite_eq_right hR5, ite_eq_right hR3, ite_eq_left hR7] at h8m
            rw [ite_eq_right hR5, ite_eq_right hR3, ite_eq_left hR7]
            have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
            have h8mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h8m
            push_cast at hrecq h4mq' h8mq' ⊢
            linarith
          · have hnot4 : ¬ ∀ p ∈ m.primeFactors, p % 4 = 3 := by
              rw [h4iff]
              exact not_or.2 ⟨hR3, hR7⟩
            rw [ite_eq_right hnot4] at h4m
            change (8 * Nat.generalizedTotient 8 m : ℤ) =
              if Rm = {5, 7} ∨ Rm = {5} then
                (m.totient : ℤ) + 2 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
              else if Rm = {3, 7} ∨ Rm = {3} then
                (m.totient : ℤ) + (-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m)
              else if Rm = {7} then
                (m.totient : ℤ) + 3 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
              else
                (m.totient : ℤ) at h8m
            rw [ite_eq_right hR5, ite_eq_right hR3, ite_eq_right hR7] at h8m
            rw [ite_eq_right hR5, ite_eq_right hR3, ite_eq_right hR7]
            have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
            have h8mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h8m
            push_cast at hrecq h4mq' h8mq' ⊢
            linarith
    · rcases eq_or_lt_of_le (show 2 ≤ α by omega) with hα2' | hα_ge3
      · have hα2 : α = 2 := hα2'.symm
        have hnm_eq : n = 4 * m := by simpa [hα2] using hnm
        have hm2 : 2 < m := by
          have := Nat.odd_iff.1 hmodd
          omega
        have hstep := Nat.generalizedTotient_prime_pow_mul (e := 8) (a := 2) Nat.prime_two
          (le_refl 2) hmpos hm_not2 (by decide)
        rw [show (8 / 2 : ℕ) = 4 by decide, show (2 ^ (2 - 1) : ℕ) = 2 by decide,
          show (2 ^ 2 : ℕ) = 4 by decide, ← hnm_eq] at hstep
        have hrec := Nat.cast_generalizedTotient_mul_prime (e := 4) Nat.prime_two hmpos hm_not2
          (by decide)
        rw [show (4 / 2 : ℕ) = 2 by decide, ← hstep] at hrec
        have h2m := Nat.two_mul_generalizedTotient_two_left hm2
        have h4m := Nat.four_mul_generalizedTotient_four_of_odd hm1 hmodd
        have htot : n.totient = 2 * m.totient := by
          rw [hnm_eq, Nat.totient_mul (by
            have := (Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left 2
            simpa using this), show (4 : ℕ) = 2 ^ 2 by decide,
            Nat.totient_prime_pow Nat.prime_two (by decide)]
          ring
        have hOm : Ω n = 2 + Ω m := by
          rw [hnm_eq]
          simpa using cardFactors_prime_pow_mul (a := 2) Nat.prime_two hmpos
        have hom : ω n = 1 + ω m := by
          rw [hnm_eq]
          simpa using cardDistinctFactors_prime_pow_mul (a := 2) Nat.prime_two (by decide) hmpos
            hm_not2
        have h4iff := forall_mod_four_eq_three_iff hm1 hmodd
        have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
        have h2mq := congrArg (fun k : ℕ ↦ (k : ℚ)) h2m
        simp only [hα2, show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 1) by decide, false_and, ↓reduceIte,
          show (2 : ℕ) ≤ 2 by decide, true_and,
          show (2 + 1 : ℕ) / 2 = 1 by decide,
          show (2 : ℕ) % 2 = 0 by decide, Nat.sub_zero, Nat.cast_one, sub_self, zero_mul,
          zero_div, add_zero, htot, hOm, hom, show 2 + Ω m - 1 = 1 + Ω m by omega,
          pow_add, pow_one]
        set Rm := m.primeFactors.image (· % 8)
        by_cases hR3 : Rm = {3, 7} ∨ Rm = {3}
        · have h4 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 (Or.inl hR3)
          rw [ite_eq_left h4] at h4m
          rw [ite_eq_left hR3]
          have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
          push_cast at hrecq h2mq h4mq' ⊢
          linarith
        · by_cases hR7 : Rm = {7}
          · have h4 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 (Or.inr hR7)
            rw [ite_eq_left h4] at h4m
            rw [ite_eq_right hR3, ite_eq_left hR7]
            have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
            push_cast at hrecq h2mq h4mq' ⊢
            linarith
          · have hnot4 : ¬ ∀ p ∈ m.primeFactors, p % 4 = 3 := by
              rw [h4iff]
              exact not_or.2 ⟨hR3, hR7⟩
            rw [ite_eq_right hnot4] at h4m
            rw [ite_eq_right hR3, ite_eq_right hR7]
            have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
            push_cast at hrecq h2mq h4mq' ⊢
            linarith
      · have hnot01 : ¬ (α = 0 ∨ α = 1) := by omega
        have hnotle2 : ¬ α ≤ 2 := by omega
        simp only [hnot01, false_and, ↓reduceIte, hnotle2]
        have hstep1 := Nat.generalizedTotient_prime_pow_mul (e := 8) (a := α) Nat.prime_two
          (by omega) hmpos hm_not2 (by decide)
        rw [show (8 / 2 : ℕ) = 4 by decide, ← hnm] at hstep1
        have hstep2 := Nat.generalizedTotient_prime_pow_mul (e := 4) (a := α - 1) Nat.prime_two
          (by omega) hmpos hm_not2 (by decide)
        rw [show (4 / 2 : ℕ) = 2 by decide, show α - 1 - 1 = α - 2 by omega] at hstep2
        have hgt2 : 2 < 2 ^ (α - 2) * m := by
          have hm3 : 3 ≤ m := by
            have := Nat.odd_iff.1 hmodd
            omega
          have hpow : 2 ≤ 2 ^ (α - 2) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (α - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          nlinarith
        have h2 := Nat.two_mul_generalizedTotient_two_left hgt2
        have h8 : 8 * Nat.generalizedTotient 8 n = n.totient := by
          have hcop2' : (2 ^ (α - 2)).Coprime m :=
            (Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left (α - 2)
          have htot_eq : n.totient = 4 * (2 ^ (α - 2) * m).totient := by
            rw [hnm, Nat.totient_mul hcop2m, Nat.totient_mul hcop2',
              Nat.totient_prime_pow Nat.prime_two (by omega),
              Nat.totient_prime_pow Nat.prime_two (by omega)]
            have hpow : 2 ^ (α - 1) = 4 * 2 ^ (α - 2 - 1) := by
              rw [show α - 1 = 2 + (α - 2 - 1) by omega, pow_add]
              norm_num
            rw [hpow]
            ring
          rw [htot_eq, hstep1, hstep2, ← h2]
          ring
        have h8q := congrArg (fun k : ℕ ↦ (k : ℚ)) h8
        push_cast at h8q ⊢
        linarith

/-- Product-parameterized explicit formula for $\varphi_8(n)$ (Yang–Liao–Du–Wang): for
$n = 2^\alpha \prod_{p \in P} p^{a(p)} > 8$ with $P$ a finite set of odd primes and $a(p) \ge 1$
for all $p \in P$. -/
theorem ratCast_generalizedTotient_eight_eq_of_prod {α : ℕ} {P : Finset ℕ} {a : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : ∀ p ∈ P, 1 ≤ a p)
    (hn : 8 < 2 ^ α * ∏ p ∈ P, p ^ a p) :
    let n := 2 ^ α * ∏ p ∈ P, p ^ a p
    let R := P.image (· % 8)
    (Nat.generalizedTotient 8 n : ℚ) =
      if (α = 0 ∨ α = 1) ∧ (R = {5, 7} ∨ R = {5}) then
        (n.totient : ℚ) / 8 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - α)) / 4
      else if α ≤ 2 ∧ (R = {3, 7} ∨ R = {3}) then
        (n.totient : ℚ) / 8 +
          ((-1 : ℚ) ^ (Ω n - (α + 1) / 2) *
            (2 : ℚ) ^ ((ω n : ℤ) - (1 - (-1 : ℤ) ^ α) / 2)) / 8
      else if α ≤ 2 ∧ R = {7} then
        (n.totient : ℚ) / 8 +
          ((-1 : ℚ) ^ (Ω n - α / 2) *
            (2 : ℚ) ^ ((ω n : ℤ) - (1 - (-1 : ℤ) ^ α) / 2)) / 8 +
          ((1 - (((α + 1) / 2 : ℕ) : ℚ)) * ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n))) / 4
      else
        (n.totient : ℚ) / 8 := by
  intro n R
  set m := ∏ p ∈ P, p ^ a p
  have hmpos : 0 < m :=
    Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos (a p)
  have hm_not2 : ¬ 2 ∣ m := by
    intro h2
    rcases (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h2 with ⟨p, hp, h2p⟩
    have h2p' : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2p
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).1 h2p').symm
  have hfac2 : n.factorization 2 = α := by
    have h := @Nat.factorization_mul (2 ^ α) m (pow_ne_zero α (by decide)) hmpos.ne'
    have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h
    have hm2 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hm_not2
    simpa [n, m, hm2, Nat.Prime.factorization_pow Nat.prime_two] using h2
  have hpf_m : m.primeFactors = P := primeFactors_prod_prime_pow (fun p hp ↦ (hP p hp).1) ha
  have hR_eq : (n.primeFactors.erase 2).image (· % 8) = R := by
    dsimp [R, n]
    rw [primeFactors_erase_two_of_two_pow_mul hmpos hm_not2, hpf_m]
  have hmain := ratCast_generalizedTotient_eight_eq (n := n) hn
  dsimp only at hmain
  rw [hfac2, hR_eq] at hmain
  rw [hmain]
  have hzpow_eq : ∀ {k : ℕ}, k ≤ 2 → (1 - (-1 : ℤ) ^ k) / 2 = ((k % 2 : ℕ) : ℤ) := by
    intro k hk
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have : k = 0 := by omega
      subst this; decide
    · decide
    · have : k = 2 := by omega
      subst this; decide
  split_ifs with h1 h2 h3
  · rfl
  · have hPne : P.Nonempty := by
      rcases h2 with ⟨_, hR3 | hR3⟩
      · have h3mem : 3 ∈ R := by rw [hR3]; simp
        rcases Finset.mem_image.1 h3mem with ⟨p, hp, _⟩
        exact ⟨p, hp⟩
      · have h3mem : 3 ∈ R := by rw [hR3]; simp
        rcases Finset.mem_image.1 h3mem with ⟨p, hp, _⟩
        exact ⟨p, hp⟩
    have hom_ge : α % 2 ≤ ω n := by
      have hm_om : 1 ≤ ω m := by
        rw [cardDistinctFactors_eq_card_primeFactors, hpf_m]
        exact Finset.Nonempty.card_pos hPne
      rcases Nat.eq_zero_or_pos α with rfl | hαpos
      · simp
      · have : ω n = 1 + ω m := by
          dsimp [n]
          exact cardDistinctFactors_prime_pow_mul Nat.prime_two hαpos hmpos hm_not2
        have hmod : α % 2 ≤ 1 := by omega
        omega
    have hexp : ((ω n : ℤ) - (1 - (-1 : ℤ) ^ α) / 2) = ((ω n - α % 2 : ℕ) : ℤ) := by
      rw [hzpow_eq h2.1]
      omega
    rw [hexp, zpow_natCast]
  · have hPne : P.Nonempty := by
      have h7mem : 7 ∈ R := by rw [h3.2]; simp
      rcases Finset.mem_image.1 h7mem with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    have hom_ge : α % 2 ≤ ω n := by
      have hm_om : 1 ≤ ω m := by
        rw [cardDistinctFactors_eq_card_primeFactors, hpf_m]
        exact Finset.Nonempty.card_pos hPne
      rcases Nat.eq_zero_or_pos α with rfl | hαpos
      · simp
      · have : ω n = 1 + ω m := by
          dsimp [n]
          exact cardDistinctFactors_prime_pow_mul Nat.prime_two hαpos hmpos hm_not2
        have hmod : α % 2 ≤ 1 := by omega
        omega
    have hexp : ((ω n : ℤ) - (1 - (-1 : ℤ) ^ α) / 2) = ((ω n - α % 2 : ℕ) : ℤ) := by
      rw [hzpow_eq h3.1]
      omega
    rw [hexp, zpow_natCast]
  · rfl

end ExplicitEight

section ConcreteExamples

/-- Concrete verification of `ratCast_generalizedTotient_eight_eq` across the four
formula branches ($n = 35, 21, 49, 15$). -/
theorem generalizedTotient_eight_examples :
    Nat.generalizedTotient 8 35 = 4 ∧
    Nat.generalizedTotient 8 21 = 2 ∧
    Nat.generalizedTotient 8 49 = 6 ∧
    Nat.generalizedTotient 8 15 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Nat.generalizedTotient_def] <;> decide

end ConcreteExamples

end Papers.arxiv_2112_11725

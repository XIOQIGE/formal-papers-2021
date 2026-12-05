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
# Explicit Formula for $\varphi_{12}(n)$ (`arXiv:2112.11725`, Section 4, Theorem 4.2)

This file formalizes Theorem 4.2 (`\label{thm:4.2}`) of Section 4 of Yang–Liao–Du–Wang
(`arXiv:2112.11725`) under standard Lean axioms, proving the explicit formula for
$\varphi_{12}(n)$ when $n > 12$ has at least one prime divisor greater than $3$.

## Main declarations

- `Papers.«arxiv-2112.11725».twelve_mul_generalizedTotient_twelve_of_coprime_six`: exact integer
  formula for $12\varphi_{12}(m)$ when $m > 1$ is coprime to $6$.
- `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_twelve_eq`: explicit formula for
  $\varphi_{12}(n)$ for $n > 12$ having a prime divisor $p > 3$.
- `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_twelve_eq_of_prod`: prime-power product
  form of Theorem 4.2 matching `\label{eq:A3}`.
- `Papers.«arxiv-2112.11725».generalizedTotient_twelve_examples`: concrete verification across
  formula branches.

## Source correspondence

- `main.tex` (`\label{sec:4}`, lines 477–725: `\label{thm:4.2}`,
  `\label{eq:A3}`).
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

private theorem coprime_six_prime_mod_twelve {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : ¬ 2 ∣ p := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
  have h3 : ¬ 3 ∣ p := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  omega

private theorem image_mod_twelve_pair_iff (m : ℕ) (a b : ℕ) (hab : a ≠ b) :
    (m.primeFactors.image (· % 12) = {a, b} ∨ m.primeFactors.image (· % 12) = {a}) ↔
      (∀ p ∈ m.primeFactors, p % 12 = a ∨ p % 12 = b) ∧ (∃ p ∈ m.primeFactors, p % 12 = a) := by
  set R := m.primeFactors.image (· % 12)
  constructor
  · rintro (h | h)
    · constructor
      · intro p hp
        have hr : p % 12 ∈ R := Finset.mem_image_of_mem _ hp
        rw [h] at hr
        simpa using hr
      · have ha : a ∈ R := by rw [h]; simp
        simpa [R] using ha
    · constructor
      · intro p hp
        have hr : p % 12 ∈ R := Finset.mem_image_of_mem _ hp
        rw [h] at hr
        exact Or.inl (Finset.mem_singleton.1 hr)
      · have ha : a ∈ R := by rw [h]; simp
        simpa [R] using ha
  · rintro ⟨hall, ⟨p0, hp0, ha⟩⟩
    by_cases hb : b ∈ R
    · left
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
        exact hall p hp
      · rintro (rfl | rfl)
        · exact Finset.mem_image.2 ⟨p0, hp0, ha⟩
        · exact hb
    · right
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
        rcases hall p hp with hpa | hpb
        · exact hpa
        · exact absurd (hpb ▸ Finset.mem_image_of_mem (· % 12) hp) hb
      · rintro rfl
        exact Finset.mem_image.2 ⟨p0, hp0, ha⟩

private theorem image_mod_twelve_eq_singleton_iff {m : ℕ} (hm1 : 1 < m) (c : ℕ) :
    m.primeFactors.image (· % 12) = {c} ↔ ∀ p ∈ m.primeFactors, p % 12 = c := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hm1
  constructor
  · intro h p hp
    have hr : p % 12 ∈ m.primeFactors.image (· % 12) := Finset.mem_image_of_mem _ hp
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

private theorem forall_mod_four_eq_three_mod_twelve_iff {m : ℕ} (hm1 : 1 < m)
    (hcop : m.Coprime 6) :
    (∀ p ∈ m.primeFactors, p % 4 = 3) ↔
      ((m.primeFactors.image (· % 12) = {7, 11} ∨ m.primeFactors.image (· % 12) = {7}) ∨
        m.primeFactors.image (· % 12) = {11}) := by
  have h711 : (∀ p ∈ m.primeFactors, p % 4 = 3) ↔
      (∀ p ∈ m.primeFactors, p % 12 = 7 ∨ p % 12 = 11) := by
    refine forall₂_congr fun p hp ↦ ?_
    have hpcop := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hp3 : ¬ 3 ∣ p :=
      Nat.prime_three.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
    omega
  rw [h711, image_mod_twelve_pair_iff m 7 11 (by decide),
    image_mod_twelve_eq_singleton_iff hm1 11]
  constructor
  · intro hall
    by_cases h7 : ∃ p ∈ m.primeFactors, p % 12 = 7
    · exact Or.inl ⟨hall, h7⟩
    · right
      intro p hp
      rcases hall p hp with hp7 | hp11
      · exact absurd ⟨p, hp, hp7⟩ h7
      · exact hp11
  · rintro (⟨hall, _⟩ | hall)
    · exact hall
    · intro p hp
      exact Or.inr (hall p hp)

private theorem forall_mod_six_eq_five_mod_twelve_iff {m : ℕ} (hm1 : 1 < m) :
    (∀ p ∈ m.primeFactors, p % 6 = 5) ↔
      ((m.primeFactors.image (· % 12) = {5, 11} ∨ m.primeFactors.image (· % 12) = {5}) ∨
        m.primeFactors.image (· % 12) = {11}) := by
  have h511 : (∀ p ∈ m.primeFactors, p % 6 = 5) ↔
      (∀ p ∈ m.primeFactors, p % 12 = 5 ∨ p % 12 = 11) := by
    refine forall₂_congr fun p hp ↦ ?_
    omega
  rw [h511, image_mod_twelve_pair_iff m 5 11 (by decide),
    image_mod_twelve_eq_singleton_iff hm1 11]
  constructor
  · intro hall
    by_cases h5 : ∃ p ∈ m.primeFactors, p % 12 = 5
    · exact Or.inl ⟨hall, h5⟩
    · right
      intro p hp
      rcases hall p hp with hp5 | hp11
      · exact absurd ⟨p, hp, hp5⟩ h5
      · exact hp11
  · rintro (⟨hall, _⟩ | hall)
    · exact hall
    · intro p hp
      exact Or.inr (hall p hp)

private theorem not_dvd_two_three_of_coprime_six {m : ℕ} (hm0 : 0 < m)
    (hcop : m.Coprime 6) (β : ℕ) :
    ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ 0 < 3 ^ β * m ∧ ¬ 2 ∣ 3 ^ β * m := by
  have hm2 : ¬ 2 ∣ m :=
    Nat.prime_two.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right (by decide)).symm
  have hm3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right (by decide)).symm
  have h3m_pos : 0 < 3 ^ β * m := mul_pos (pow_pos (by decide) β) hm0
  have h3m_not2 : ¬ 2 ∣ 3 ^ β * m := by
    intro h2
    rcases Nat.prime_two.dvd_mul.1 h2 with h23 | h2m
    · have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h23
      omega
    · exact hm2 h2m
  exact ⟨hm2, hm3, h3m_pos, h3m_not2⟩

private theorem seven_mem_of_seven_branch {R : Finset ℕ} (h : R = {7, 11} ∨ R = {7}) :
    7 ∈ R := by
  rcases h with rfl | rfl <;> simp

private theorem five_mem_of_five_branch {R : Finset ℕ} (h : R = {5, 11} ∨ R = {5}) :
    5 ∈ R := by
  rcases h with rfl | rfl <;> simp

private theorem seven_not_five_branch {R : Finset ℕ} (h7 : R = {7, 11} ∨ R = {7}) :
    ¬ (R = {5, 11} ∨ R = {5}) := by
  intro h5
  have m7 := seven_mem_of_seven_branch h7
  rcases h5 with rfl | rfl <;> simp at m7

private theorem seven_not_eleven {R : Finset ℕ} (h7 : R = {7, 11} ∨ R = {7}) :
    R ≠ {11} := by
  intro h11
  have m7 := seven_mem_of_seven_branch h7
  rw [h11] at m7
  simp at m7

private theorem five_not_eleven {R : Finset ℕ} (h5 : R = {5, 11} ∨ R = {5}) :
    R ≠ {11} := by
  intro h11
  have m5 := five_mem_of_five_branch h5
  rw [h11] at m5
  simp at m5

private theorem five_le_of_one_lt_coprime_six {m : ℕ} (hm1 : 1 < m) (hcop : m.Coprime 6) :
    5 ≤ m := by
  have h2 : ¬ 2 ∣ m :=
    Nat.prime_two.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right (by decide)).symm
  have h3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right (by decide)).symm
  omega

end Helpers

section CoprimeSixBase

/-- Exact integer formula for $12\varphi_{12}(m)$ when $m > 1$ is coprime to $6$. -/
theorem twelve_mul_generalizedTotient_twelve_of_coprime_six {m : ℕ} (hm1 : 1 < m)
    (hcop : m.Coprime 6) :
    let R := m.primeFactors.image (· % 12)
    (12 * Nat.generalizedTotient 12 m : ℤ) =
      if R = {7, 11} ∨ R = {7} then
        (m.totient : ℤ) + 3 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
      else if R = {5, 11} ∨ R = {5} then
        (m.totient : ℤ) + 2 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
      else if R = {11} then
        (m.totient : ℤ) + 5 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
      else
        (m.totient : ℤ) := by
  intro R
  have hm0 : 0 < m := by omega
  have hcast : (12 * Nat.generalizedTotient 12 m : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * (12 * (d / 12 : ℕ) : ℤ) := by
    rw [Nat.cast_generalizedTotient_eq_sum_moebius hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hstep : ∑ d ∈ m.divisors, μ (m / d) * (12 * (d / 12 : ℕ) : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 6 + 3 * J(-1 | d) + 2 * J(-3 | d)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdcop : d.Coprime 6 := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
    rw [Nat.twelve_mul_div_twelve_of_coprime_six hdcop]
  have hsplit :
      ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 6 + 3 * J(-1 | d) + 2 * J(-3 | d)) =
        (∑ d ∈ m.divisors, μ (m / d) * (d : ℤ)) - 6 * (∑ d ∈ m.divisors, μ (m / d)) +
          3 * (∑ d ∈ m.divisors, μ (m / d) * J(-1 | d)) +
          2 * (∑ d ∈ m.divisors, μ (m / d) * J(-3 | d)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hcast, hstep, hsplit, sum_moebius_mul_self hm0, sum_moebius_div_eq_zero hm1, mul_zero,
    sub_zero, Nat.sum_moebius_mul_jacobiSym (-1) hm0.ne',
    Nat.sum_moebius_mul_jacobiSym (-3) hm0.ne']
  have hJ1_neg1 : ∀ p ∈ m.primeFactors, p % 12 = 7 ∨ p % 12 = 11 → J(-1 | p) = -1 := by
    intro p hp h711
    have hpcop := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hpodd : Odd p := Nat.odd_iff.2 (by
      have h2 : ¬ 2 ∣ p :=
        Nat.prime_two.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
      omega)
    rw [Nat.jacobiSym_neg_one_eq_ite hpodd]
    have hne1 : p % 4 ≠ 1 := by omega
    simp [hne1]
  have hJ1_1 : ∀ p ∈ m.primeFactors, p % 12 = 1 ∨ p % 12 = 5 → J(-1 | p) = 1 := by
    intro p hp h15
    have hpcop := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hpodd : Odd p := Nat.odd_iff.2 (by
      have h2 : ¬ 2 ∣ p :=
        Nat.prime_two.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
      omega)
    rw [Nat.jacobiSym_neg_one_eq_ite hpodd]
    have h4 : p % 4 = 1 := by omega
    simp [h4]
  have hJ3_neg1 : ∀ p ∈ m.primeFactors, p % 12 = 5 ∨ p % 12 = 11 → J(-3 | p) = -1 := by
    intro p hp h511
    have hpcop := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.jacobiSym_neg_three_eq_ite hpcop]
    have hne1 : p % 3 ≠ 1 := by omega
    simp [hne1]
  have hJ3_1 : ∀ p ∈ m.primeFactors, p % 12 = 1 ∨ p % 12 = 7 → J(-3 | p) = 1 := by
    intro p hp h17
    have hpcop := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.jacobiSym_neg_three_eq_ite hpcop]
    have h3 : p % 3 = 1 := by omega
    simp [h3]
  have h711_iff := image_mod_twelve_pair_iff m 7 11 (by decide)
  have h511_iff := image_mod_twelve_pair_iff m 5 11 (by decide)
  have h11_iff := image_mod_twelve_eq_singleton_iff hm1 11
  dsimp only [R]
  split_ifs with hR7 hR5 hR11
  · rw [h711_iff] at hR7
    rcases hR7 with ⟨hall, p0, hp0, hp07⟩
    rw [Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one (fun p hp ↦ hJ1_neg1 p hp (hall p hp)),
      Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p0, hp0, hJ3_1 p0 hp0 (Or.inr hp07)⟩,
      mul_zero, add_zero]
  · rw [h511_iff] at hR5
    rcases hR5 with ⟨hall, p0, hp0, hp05⟩
    rw [Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p0, hp0, hJ1_1 p0 hp0 (Or.inr hp05)⟩,
      mul_zero, add_zero,
      Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one (fun p hp ↦ hJ3_neg1 p hp (hall p hp))]
  · rw [h11_iff] at hR11
    rw [Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one
        (fun p hp ↦ hJ1_neg1 p hp (Or.inr (hR11 p hp))),
      Nat.prod_pow_sub_pow_pred_eq_of_forall_neg_one
        (fun p hp ↦ hJ3_neg1 p hp (Or.inr (hR11 p hp)))]
    ring
  · have hex15 : ∃ p ∈ m.primeFactors, p % 12 = 1 ∨ p % 12 = 5 := by
      by_contra hno
      push Not at hno
      have hall711 : ∀ p ∈ m.primeFactors, p % 12 = 7 ∨ p % 12 = 11 := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpcop := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact Nat.prime_two.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
            (by decide)
        have hp3 : p ≠ 3 := by
          rintro rfl
          exact Nat.prime_three.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
            (by decide)
        have hmod := coprime_six_prime_mod_twelve hpr hp2 hp3
        have hne := hno p hp
        omega
      by_cases h7 : ∃ p ∈ m.primeFactors, p % 12 = 7
      · exact hR7 (h711_iff.2 ⟨hall711, h7⟩)
      · exact hR11 (h11_iff.2 fun p hp ↦ (hall711 p hp).resolve_left fun hp7 ↦ h7 ⟨p, hp, hp7⟩)
    have hex17 : ∃ p ∈ m.primeFactors, p % 12 = 1 ∨ p % 12 = 7 := by
      by_contra hno
      push Not at hno
      have hall511 : ∀ p ∈ m.primeFactors, p % 12 = 5 ∨ p % 12 = 11 := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpcop := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact Nat.prime_two.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
            (by decide)
        have hp3 : p ≠ 3 := by
          rintro rfl
          exact Nat.prime_three.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
            (by decide)
        have hmod := coprime_six_prime_mod_twelve hpr hp2 hp3
        have hne := hno p hp
        omega
      by_cases h5 : ∃ p ∈ m.primeFactors, p % 12 = 5
      · exact hR5 (h511_iff.2 ⟨hall511, h5⟩)
      · exact hR11 (h11_iff.2 fun p hp ↦ (hall511 p hp).resolve_left fun hp5 ↦ h5 ⟨p, hp, hp5⟩)
    rcases hex15 with ⟨p1, hp1, h15⟩
    rcases hex17 with ⟨p2, hp2, h17⟩
    rw [Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p1, hp1, hJ1_1 p1 hp1 h15⟩,
      Nat.prod_pow_sub_pow_pred_eq_zero_of_exists_one ⟨p2, hp2, hJ3_1 p2 hp2 h17⟩,
      mul_zero, mul_zero, add_zero, add_zero]

end CoprimeSixBase

section TheoremFourTwo

private theorem generalizedTotient_twelve_alpha_zero {β m : ℕ} (hm1 : 1 < m)
    (hcop : m.Coprime 6) :
    let n := 3 ^ β * m
    let R := m.primeFactors.image (· % 12)
    (Nat.generalizedTotient 12 n : ℚ) =
      if β = 0 ∧ (R = {7, 11} ∨ R = {7}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n)) / 4
      else if 2 ≤ β ∧ (R = {7, 11} ∨ R = {7} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n + 1) * (2 : ℚ) ^ (ω n)) / 4
      else if β ≤ 1 ∧ (R = {5, 11} ∨ R = {5}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - β)) / 6
      else if β = 1 ∧ R = {11} then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1)) / 6
      else if β = 0 ∧ R = {11} then
        (n.totient : ℚ) / 12 + 5 * ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n)) / 12
      else
        (n.totient : ℚ) / 12 := by
  intro n R
  have hm0 : 0 < m := by omega
  have hm_odd : Odd m := Nat.odd_iff.2 (by
    have h2 : ¬ 2 ∣ m :=
      Nat.prime_two.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right (by decide)).symm
    omega)
  have hm3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right (by decide)).symm
  have h4iff := forall_mod_four_eq_three_mod_twelve_iff hm1 hcop
  dsimp only [R]
  rcases Nat.lt_trichotomy β 1 with hβ0 | hβ1 | hβ2
  · have hβ_eq : β = 0 := by omega
    subst hβ_eq
    have hn_eq : n = m := by simp [n]
    rw [hn_eq]
    have h12m := twelve_mul_generalizedTotient_twelve_of_coprime_six hm1 hcop
    dsimp only at h12m
    have h12mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h12m
    simp only [true_and, Nat.zero_le, Nat.sub_zero, show (0 : ℕ) ≠ 1 by decide,
      false_and, ↓reduceIte, show ¬ (2 ≤ (0 : ℕ)) by omega]
    split_ifs at h12mq ⊢ <;> push_cast at h12mq ⊢ <;> linarith
  · have hβ_eq : β = 1 := hβ1
    subst hβ_eq
    have hn_eq : n = 3 * m := by simp [n]
    have hrec := Nat.cast_generalizedTotient_mul_prime (e := 12) Nat.prime_three hm0 hm3
      (by decide)
    rw [show (12 / 3 : ℕ) = 4 by decide, ← hn_eq] at hrec
    have h4m := Nat.four_mul_generalizedTotient_four_of_odd hm1 hm_odd
    have h12m := twelve_mul_generalizedTotient_twelve_of_coprime_six hm1 hcop
    dsimp only at h12m
    have htot : n.totient = 2 * m.totient := by
      rw [hn_eq, Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.2 hm3),
        Nat.totient_prime Nat.prime_three]
    have hOm : Ω n = 1 + Ω m := by
      rw [hn_eq]; simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_three hm0
    have hom : ω n = 1 + ω m := by
      rw [hn_eq]
      simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_three (by decide) hm0 hm3
    have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
    simp only [one_ne_zero, false_and, ↓reduceIte, show ¬ (2 ≤ (1 : ℕ)) by omega,
      show (1 : ℕ) ≤ 1 by decide, true_and, hom, Nat.add_sub_cancel_left]
    rw [htot, hOm, pow_add, pow_one]
    set Rm := m.primeFactors.image (· % 12)
    by_cases hR7 : Rm = {7, 11} ∨ Rm = {7}
    · have h4 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 (Or.inl hR7)
      have h5 : ¬ (Rm = {5, 11} ∨ Rm = {5}) := seven_not_five_branch hR7
      have h11 : Rm ≠ {11} := seven_not_eleven hR7
      rw [ite_eq_left h4] at h4m
      rw [ite_eq_left hR7] at h12m
      rw [ite_eq_right h5, ite_eq_right h11]
      have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
      have h12mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h12m
      push_cast at hrecq h4mq' h12mq' ⊢
      linarith
    · by_cases hR5 : Rm = {5, 11} ∨ Rm = {5}
      · have hnot4 : ¬ ∀ p ∈ m.primeFactors, p % 4 = 3 := by
          rw [h4iff]
          exact not_or.2 ⟨hR7, five_not_eleven hR5⟩
        rw [ite_eq_right hnot4] at h4m
        rw [ite_eq_right hR7, ite_eq_left hR5] at h12m
        rw [ite_eq_left hR5]
        have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
        have h12mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h12m
        push_cast at hrecq h4mq' h12mq' ⊢
        linarith
      · by_cases hR11 : Rm = {11}
        · have h4 : ∀ p ∈ m.primeFactors, p % 4 = 3 := h4iff.2 (Or.inr hR11)
          rw [ite_eq_left h4] at h4m
          rw [ite_eq_right hR7, ite_eq_right hR5, ite_eq_left hR11] at h12m
          rw [ite_eq_right hR5, ite_eq_left hR11]
          have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
          have h12mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h12m
          push_cast at hrecq h4mq' h12mq' ⊢
          linarith
        · have hnot4 : ¬ ∀ p ∈ m.primeFactors, p % 4 = 3 := by
            rw [h4iff]
            exact not_or.2 ⟨hR7, hR11⟩
          rw [ite_eq_right hnot4] at h4m
          rw [ite_eq_right hR7, ite_eq_right hR5, ite_eq_right hR11] at h12m
          rw [ite_eq_right hR5, ite_eq_right hR11]
          have h4mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
          have h12mq' := congrArg (fun z : ℤ ↦ (z : ℚ)) h12m
          push_cast at hrecq h4mq' h12mq' ⊢
          linarith
  · have hβ_ge2 : 2 ≤ β := hβ2
    have hne0 : β ≠ 0 := by omega
    have hne1 : β ≠ 1 := by omega
    have hnotle1 : ¬ β ≤ 1 := by omega
    simp only [hne0, hne1, false_and, ↓reduceIte, hβ_ge2, true_and, hnotle1]
    set u := 3 ^ (β - 1) * m
    have hstep : Nat.generalizedTotient 12 n = Nat.generalizedTotient 4 u := by
      dsimp [n, u]
      simpa using Nat.generalizedTotient_prime_pow_mul (e := 12) Nat.prime_three hβ_ge2 hm0
        hm3 (by decide)
    have hu4 : 4 < u := by
      have hm5 : 5 ≤ m := five_le_of_one_lt_coprime_six hm1 hcop
      have h3 : 3 ≤ 3 ^ (β - 1) :=
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (β - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [u]
      nlinarith
    have h4 := Nat.ratCast_generalizedTotient_four_eq hu4
    have hu_not2 : ¬ 2 ∣ u := by
      intro h2
      rcases Nat.prime_two.dvd_mul.1 h2 with h23 | h2m
      · have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h23
        omega
      · exact (Nat.odd_iff.1 hm_odd) |> fun h ↦ by omega
    have hfac2 : u.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hu_not2
    have hpf_u : (∀ p ∈ u.primeFactors, p ≠ 2 → p % 4 = 3) ↔
        (∀ p ∈ m.primeFactors, p % 4 = 3) := by
      rw [show u = 3 ^ (β - 1) * m from rfl,
        Nat.primeFactors_mul (pow_ne_zero (β - 1) (by decide)) hm0.ne',
        Nat.primeFactors_pow 3 (by omega), Nat.prime_three.primeFactors]
      constructor
      · intro h p hp
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact hu_not2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _)
        exact h p (Finset.mem_union_right _ hp) hp2
      · intro h p hp _
        rcases Finset.mem_union.1 hp with h3 | hm
        · rw [Finset.mem_singleton.1 h3]
        · exact h p hm
    have htot : n.totient = 3 * u.totient := by
      rw [show n = 3 ^ β * m from rfl, show u = 3 ^ (β - 1) * m from rfl,
        Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.2 hm3).pow_left β),
        Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.2 hm3).pow_left (β - 1)),
        Nat.totient_prime_pow Nat.prime_three (by omega),
        Nat.totient_prime_pow Nat.prime_three (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, β = k + 2 := ⟨β - 2, by omega⟩
      rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
      ring
    have hOm : Ω n = 1 + Ω u := by
      rw [show n = 3 ^ β * m from rfl, show u = 3 ^ (β - 1) * m from rfl,
        cardFactors_prime_pow_mul Nat.prime_three hm0,
        cardFactors_prime_pow_mul Nat.prime_three hm0]
      omega
    have hom : ω n = ω u := by
      rw [show n = 3 ^ β * m from rfl, show u = 3 ^ (β - 1) * m from rfl,
        cardDistinctFactors_prime_pow_mul Nat.prime_three (by omega) hm0 hm3,
        cardDistinctFactors_prime_pow_mul Nat.prime_three (by omega) hm0 hm3]
    simp only [hfac2, hpf_u, h4iff] at h4
    rw [hstep, h4, htot, hOm, hom]
    simp only [Nat.zero_le, true_and, Nat.sub_zero]
    rw [show 1 + Ω u + 1 = 2 + Ω u by omega, pow_add, show (-1 : ℚ) ^ 2 = 1 by norm_num,
      one_mul]
    set Rm := m.primeFactors.image (· % 12)
    by_cases hR : Rm = {7, 11} ∨ Rm = {7} ∨ Rm = {11}
    · have hR' : (Rm = {7, 11} ∨ Rm = {7}) ∨ Rm = {11} := by tauto
      rw [ite_eq_left hR', ite_eq_left hR]
      push_cast
      ring
    · have hR' : ¬ ((Rm = {7, 11} ∨ Rm = {7}) ∨ Rm = {11}) := by tauto
      rw [ite_eq_right hR', ite_eq_right hR]
      push_cast
      ring

private theorem generalizedTotient_twelve_alpha_one {β m : ℕ} (hm1 : 1 < m) (hcop : m.Coprime 6)
    (hn : 12 < 2 * (3 ^ β * m)) :
    let n := 2 * (3 ^ β * m)
    let R := m.primeFactors.image (· % 12)
    (Nat.generalizedTotient 12 n : ℚ) =
      if β = 0 ∧ (R = {7, 11} ∨ R = {7}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1)) / 4
      else if 2 ≤ β ∧ (R = {7, 11} ∨ R = {7} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n + 1) * (2 : ℚ) ^ (ω n - 1)) / 4
      else if (β ≤ 1 ∧ (R = {5, 11} ∨ R = {5})) ∨ (β = 1 ∧ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n + 1) * (2 : ℚ) ^ (ω n - 1 - β)) / 6
      else if β = 0 ∧ R = {11} then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1)) / 12
      else
        (n.totient : ℚ) / 12 := by
  intro n R
  have hm0 : 0 < m := by omega
  obtain ⟨hm2, hm3, h3m_pos, h3m_not2⟩ := not_dvd_two_three_of_coprime_six hm0 hcop β
  have hrec := Nat.cast_generalizedTotient_mul_prime (e := 12) Nat.prime_two h3m_pos h3m_not2
    (by decide)
  rw [show (12 / 2 : ℕ) = 6 by decide] at hrec
  have h6gt : 6 < 3 ^ β * m := by
    rcases Nat.eq_zero_or_pos β with hβ0 | hβpos
    · rw [hβ0, pow_zero, one_mul] at hn ⊢
      omega
    · have hm5 : 5 ≤ m := five_le_of_one_lt_coprime_six hm1 hcop
      have h3 : 3 ≤ 3 ^ β :=
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ β := Nat.pow_le_pow_right (by decide) hβpos
      nlinarith
  have h6 := Nat.ratCast_generalizedTotient_six_eq h6gt
  have h12 := generalizedTotient_twelve_alpha_zero (β := β) hm1 hcop
  dsimp only at h12
  have h3m_fac2 : (3 ^ β * m).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h3m_not2
  have h3m_fac3 : (3 ^ β * m).factorization 3 = β := by
    rw [Nat.factorization_mul (pow_ne_zero β (by decide)) hm0.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm3, add_zero,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hpf6 : (∀ p ∈ (3 ^ β * m).primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5) ↔
      (∀ p ∈ m.primeFactors, p % 6 = 5) := by
    rw [Nat.primeFactors_mul (pow_ne_zero β (by decide)) hm0.ne']
    constructor
    · intro h p hp
      have hp2 : p ≠ 2 := by rintro rfl; exact hm2 (Nat.dvd_of_mem_primeFactors hp)
      have hp3 : p ≠ 3 := by rintro rfl; exact hm3 (Nat.dvd_of_mem_primeFactors hp)
      exact h p (Finset.mem_union_right _ hp) hp2 hp3
    · intro h p hp _ hp3
      rcases Finset.mem_union.1 hp with h3 | hm
      · have hpr := Nat.prime_of_mem_primeFactors h3
        have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1
          (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h3))
        exact absurd this hp3
      · exact h p hm
  have h5iff := forall_mod_six_eq_five_mod_twelve_iff hm1
  simp only [h3m_fac2, h3m_fac3, hpf6, h5iff, ↓reduceIte] at h6
  have htot : n.totient = (3 ^ β * m).totient := by
    rw [show n = 2 * (3 ^ β * m) from rfl,
      Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.2 h3m_not2)]
    simp
  have hOm : Ω n = 1 + Ω (3 ^ β * m) := by
    rw [show n = 2 * (3 ^ β * m) from rfl]
    simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_two h3m_pos
  have hom : ω n = 1 + ω (3 ^ β * m) := by
    rw [show n = 2 * (3 ^ β * m) from rfl]
    simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_two (by decide) h3m_pos
      h3m_not2
  have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
  push_cast at hrecq
  dsimp only [n]
  rw [htot, hOm, hom]
  simp only [Nat.add_sub_cancel_left]
  rw [show 1 + Ω (3 ^ β * m) + 1 = 2 + Ω (3 ^ β * m) by omega]
  change _ = if β = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
        m.primeFactors.image (· % 12) = {7}) then _ else
    if 2 ≤ β ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
        m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11}) then _ else
    if (β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
        m.primeFactors.image (· % 12) = {5})) ∨
        (β = 1 ∧ m.primeFactors.image (· % 12) = {11}) then _ else
    if β = 0 ∧ m.primeFactors.image (· % 12) = {11} then _ else _
  by_cases hR7 : m.primeFactors.image (· % 12) = {7, 11} ∨
      m.primeFactors.image (· % 12) = {7}
  · have hnot5 : ¬ (m.primeFactors.image (· % 12) = {5, 11} ∨
        m.primeFactors.image (· % 12) = {5}) := seven_not_five_branch hR7
    have hnot11 : m.primeFactors.image (· % 12) ≠ {11} := seven_not_eleven hR7
    have h6c : ¬ (β ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
        m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11})) :=
      fun ⟨_, h⟩ ↦ h.elim hnot5 hnot11
    rw [ite_eq_right h6c] at h6
    rcases Nat.lt_trichotomy β 1 with hβ0 | hβ1 | hβ2
    · have hβeq : β = 0 := by omega
      subst hβeq
      have h12c : (0 : ℕ) = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7}) := ⟨rfl, hR7⟩
      rw [ite_eq_left h12c] at h12
      rw [ite_eq_left h12c, pow_add (M := ℚ) (-1) 1 _, pow_one, hrecq, h6, h12]
      ring
    · subst hβ1
      have hc1 : ¬ ((1 : ℕ) = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7})) := fun h ↦ by cases h.1
      have hc2 : ¬ (2 ≤ (1 : ℕ) ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11})) :=
        fun h ↦ by omega
      have hc3 : ¬ ((1 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
          m.primeFactors.image (· % 12) = {5})) := fun h ↦ hnot5 h.2
      have hc4 : ¬ ((1 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11}) := fun h ↦ hnot11 h.2
      have hc5 : ¬ ((1 : ℕ) = 0 ∧ m.primeFactors.image (· % 12) = {11}) := fun h ↦ by cases h.1
      have hc3' : ¬ (((1 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
          m.primeFactors.image (· % 12) = {5})) ∨
          ((1 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11})) := fun h ↦ h.elim hc3 hc4
      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4,
        ite_eq_right hc5] at h12
      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3', ite_eq_right hc5, hrecq, h6, h12]
      ring
    · have hβge2 : 2 ≤ β := hβ2
      have hc1 : ¬ (β = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7})) := fun h ↦ by omega
      have hc2 : 2 ≤ β ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11}) :=
        ⟨hβge2, hR7.elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩
      rw [ite_eq_right hc1, ite_eq_left hc2] at h12
      rw [ite_eq_right hc1, ite_eq_left hc2,
        show 2 + Ω (3 ^ β * m) = 1 + (Ω (3 ^ β * m) + 1) by omega,
        pow_add (M := ℚ) (-1) 1 _, pow_one, hrecq, h6, h12]
      ring
  · by_cases hR5 : m.primeFactors.image (· % 12) = {5, 11} ∨
        m.primeFactors.image (· % 12) = {5}
    · have hnot11 : m.primeFactors.image (· % 12) ≠ {11} := five_not_eleven hR5
      have hc1 : ¬ (β = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7})) := fun h ↦ hR7 h.2
      have hc2 : ¬ (2 ≤ β ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11})) :=
        fun ⟨_, h⟩ ↦ h.elim (fun h711 ↦ hR7 (Or.inl h711))
          (Or.elim · (fun h7 ↦ hR7 (Or.inr h7)) hnot11)
      rw [ite_eq_right hc1, ite_eq_right hc2] at h12
      rw [ite_eq_right hc1, ite_eq_right hc2]
      rcases Nat.lt_trichotomy β 1 with hβ0 | hβ1 | hβ2
      · have hβeq : β = 0 := by omega
        subst hβeq
        have h6c : (0 : ℕ) ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11}) :=
          ⟨Nat.zero_le 1, Or.inl hR5⟩
        have h12c : (0 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5}) := ⟨Nat.zero_le 1, hR5⟩
        have hgc : ((0 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) ∨
            ((0 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11}) := Or.inl h12c
        rw [ite_eq_left h6c] at h6
        rw [ite_eq_left h12c] at h12
        rw [ite_eq_left hgc]
        simp only [Nat.sub_zero] at h6 h12 ⊢
        rw [pow_add, pow_one] at h6
        rw [pow_add, hrecq, h6, h12]
        ring
      · subst hβ1
        have h6c : (1 : ℕ) ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11}) :=
          ⟨le_refl 1, Or.inl hR5⟩
        have h12c : (1 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5}) := ⟨le_refl 1, hR5⟩
        have hgc : ((1 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) ∨
            ((1 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11}) := Or.inl h12c
        rw [ite_eq_left h6c] at h6
        rw [ite_eq_left h12c] at h12
        rw [ite_eq_left hgc]
        simp only [Nat.add_sub_cancel] at h6 h12 ⊢
        have hom_ge : 1 ≤ ω (3 ^ 1 * m) := by
          have hlt : 1 < 3 ^ 1 * m := by nlinarith
          have h0 : 0 < ω (3 ^ 1 * m) := cardDistinctFactors_pos.2 hlt
          omega
        have hpow : (2 : ℚ) ^ (ω (3 ^ 1 * m)) = 2 * (2 : ℚ) ^ (ω (3 ^ 1 * m) - 1) := by
          conv_lhs => rw [show ω (3 ^ 1 * m) = (ω (3 ^ 1 * m) - 1) + 1 by omega, pow_succ']
        rw [hpow] at h6
        rw [pow_add, hrecq, h6, h12]
        ring
      · have hnot1 : ¬ β ≤ 1 := by omega
        have h6c : ¬ (β ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11})) :=
          fun h ↦ hnot1 h.1
        have h12c3 : ¬ (β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) := fun h ↦ hnot1 h.1
        have h12c4 : ¬ (β = 1 ∧ m.primeFactors.image (· % 12) = {11}) := fun h ↦ by omega
        have h12c5 : ¬ (β = 0 ∧ m.primeFactors.image (· % 12) = {11}) := fun h ↦ by omega
        have hgc : ¬ ((β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) ∨
            (β = 1 ∧ m.primeFactors.image (· % 12) = {11})) :=
          fun h ↦ h.elim h12c3 h12c4
        rw [ite_eq_right h6c] at h6
        rw [ite_eq_right h12c3, ite_eq_right h12c4, ite_eq_right h12c5] at h12
        rw [ite_eq_right hgc, ite_eq_right h12c5, hrecq, h6, h12]
        ring
    · by_cases hR11 : m.primeFactors.image (· % 12) = {11}
      · have hc1 : ¬ (β = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
            m.primeFactors.image (· % 12) = {7})) := fun h ↦ hR7 h.2
        have hc3 : ¬ (β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) := fun h ↦ hR5 h.2
        rw [ite_eq_right hc1] at h12
        rw [ite_eq_right hc1]
        rcases Nat.lt_trichotomy β 1 with hβ0 | hβ1 | hβ2
        · have hβeq : β = 0 := by omega
          subst hβeq
          have hc2 : ¬ (2 ≤ (0 : ℕ) ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
              m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11})) :=
            fun h ↦ by omega
          have h6c : (0 : ℕ) ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
              m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11}) :=
            ⟨Nat.zero_le 1, Or.inr hR11⟩
          have hc4 : ¬ ((0 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11}) := fun h ↦ by cases h.1
          have hc5 : (0 : ℕ) = 0 ∧ m.primeFactors.image (· % 12) = {11} := ⟨rfl, hR11⟩
          have hgc : ¬ (((0 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
              m.primeFactors.image (· % 12) = {5})) ∨
              ((0 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11})) :=
            fun h ↦ h.elim hc3 hc4
          rw [ite_eq_left h6c] at h6
          rw [ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4, ite_eq_left hc5] at h12
          rw [ite_eq_right hc2, ite_eq_right hgc, ite_eq_left hc5]
          simp only [Nat.sub_zero] at h6 h12 ⊢
          have hpow : (2 : ℚ) ^ (ω (3 ^ 0 * m) + 1) = 2 * (2 : ℚ) ^ (ω (3 ^ 0 * m)) := by
            rw [pow_succ']
          rw [hpow] at h6
          rw [pow_add, pow_one, hrecq, h6, h12]
          ring
        · subst hβ1
          have hc2 : ¬ (2 ≤ (1 : ℕ) ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
              m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11})) :=
            fun h ↦ by omega
          have h6c : (1 : ℕ) ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
              m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11}) :=
            ⟨le_refl 1, Or.inr hR11⟩
          have hc4 : (1 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11} := ⟨rfl, hR11⟩
          have hgc : ((1 : ℕ) ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
              m.primeFactors.image (· % 12) = {5})) ∨
              ((1 : ℕ) = 1 ∧ m.primeFactors.image (· % 12) = {11}) := Or.inr hc4
          rw [ite_eq_left h6c] at h6
          rw [ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4] at h12
          rw [ite_eq_right hc2, ite_eq_left hgc]
          simp only [Nat.add_sub_cancel] at h6 h12 ⊢
          have hom_ge : 1 ≤ ω (3 ^ 1 * m) := by
            have hlt : 1 < 3 ^ 1 * m := by nlinarith
            have h0 : 0 < ω (3 ^ 1 * m) := cardDistinctFactors_pos.2 hlt
            omega
          have hpow : (2 : ℚ) ^ (ω (3 ^ 1 * m)) = 2 * (2 : ℚ) ^ (ω (3 ^ 1 * m) - 1) := by
            conv_lhs => rw [show ω (3 ^ 1 * m) = (ω (3 ^ 1 * m) - 1) + 1 by omega, pow_succ']
          rw [hpow] at h6
          rw [pow_add, hrecq, h6, h12]
          ring
        · have hβge2 : 2 ≤ β := hβ2
          have hc2 : 2 ≤ β ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
              m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11}) :=
            ⟨hβge2, Or.inr (Or.inr hR11)⟩
          have h6c : ¬ (β ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
              m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11})) :=
            fun h ↦ by omega
          rw [ite_eq_right h6c] at h6
          rw [ite_eq_left hc2] at h12
          rw [ite_eq_left hc2,
            show 2 + Ω (3 ^ β * m) = 1 + (Ω (3 ^ β * m) + 1) by omega,
            pow_add (M := ℚ) (-1) 1 _, pow_one, hrecq, h6, h12]
          ring
      · have h6c : ¬ (β ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11})) :=
          fun ⟨_, h⟩ ↦ h.elim hR5 hR11
        have hc1 : ¬ (β = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
            m.primeFactors.image (· % 12) = {7})) := fun h ↦ hR7 h.2
        have hc2 : ¬ (2 ≤ β ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
            m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11})) :=
          fun ⟨_, h⟩ ↦ h.elim (fun h711 ↦ hR7 (Or.inl h711))
            (Or.elim · (fun h7 ↦ hR7 (Or.inr h7)) hR11)
        have hc3 : ¬ (β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) := fun h ↦ hR5 h.2
        have hc4 : ¬ (β = 1 ∧ m.primeFactors.image (· % 12) = {11}) := fun h ↦ hR11 h.2
        have hc5 : ¬ (β = 0 ∧ m.primeFactors.image (· % 12) = {11}) := fun h ↦ hR11 h.2
        have hgc : ¬ ((β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) ∨
            (β = 1 ∧ m.primeFactors.image (· % 12) = {11})) :=
          fun h ↦ h.elim hc3 hc4
        rw [ite_eq_right h6c] at h6
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4,
          ite_eq_right hc5] at h12
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hgc, ite_eq_right hc5, hrecq, h6, h12]
        ring

private theorem generalizedTotient_twelve_alpha_two {β m : ℕ} (hm1 : 1 < m) (hcop : m.Coprime 6) :
    let n := 4 * (3 ^ β * m)
    let R := m.primeFactors.image (· % 12)
    (Nat.generalizedTotient 12 n : ℚ) =
      if β ≤ 1 ∧ (R = {5, 11} ∨ R = {5} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n + 1) * (2 : ℚ) ^ (ω n - 1 - β)) / 6
      else
        (n.totient : ℚ) / 12 := by
  intro n R
  have hm0 : 0 < m := by omega
  obtain ⟨hm2, hm3, h3m_pos, h3m_not2⟩ := not_dvd_two_three_of_coprime_six hm0 hcop β
  have hstep := Nat.generalizedTotient_prime_pow_mul (e := 12) (a := 2) Nat.prime_two
    (le_refl 2) h3m_pos h3m_not2 (by decide)
  rw [show (12 / 2 : ℕ) = 6 by decide, show 2 - 1 = 1 by decide, pow_one,
    show (2 ^ 2 : ℕ) = 4 by decide] at hstep
  have h6gt : 6 < 2 * (3 ^ β * m) := by
    have hm5 : 5 ≤ m := five_le_of_one_lt_coprime_six hm1 hcop
    have h3 : 1 ≤ 3 ^ β := pow_pos (by decide : 0 < 3) β
    nlinarith
  have h6 := Nat.ratCast_generalizedTotient_six_eq h6gt
  set u := 2 * (3 ^ β * m)
  have hufac2 : u.factorization 2 = 1 := by
    rw [show u = 2 * (3 ^ β * m) from rfl, Nat.factorization_mul (by decide) h3m_pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h3m_not2, add_zero,
      Nat.Prime.factorization_self Nat.prime_two]
  have hufac3 : u.factorization 3 = β := by
    have h23 : ¬ 3 ∣ (2 : ℕ) := by decide
    rw [show u = 2 * (3 ^ β * m) from rfl, Nat.factorization_mul (by decide) h3m_pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h23, zero_add,
      Nat.factorization_mul (pow_ne_zero β (by decide)) hm0.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm3, add_zero,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hpf_u : (∀ p ∈ u.primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5) ↔
      (∀ p ∈ m.primeFactors, p % 6 = 5) := by
    have hpf_erase_u : (u.primeFactors.erase 2).erase 3 = m.primeFactors := by
      rw [show u = 2 ^ 1 * 3 ^ β * m by simp [u, mul_assoc]]
      exact primeFactors_erase_two_three_of_mul hm0 hm2 hm3
    rw [← hpf_erase_u]
    constructor
    · intro h' p hp
      have hp3 := Finset.ne_of_mem_erase hp
      have hp2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      exact h' p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) hp2 hp3
    · intro h' p hp hp2 hp3
      exact h' p (Finset.mem_erase.2 ⟨hp3, Finset.mem_erase.2 ⟨hp2, hp⟩⟩)
  have h5iff := forall_mod_six_eq_five_mod_twelve_iff hm1
  simp only [hufac2, hufac3, hpf_u, h5iff] at h6
  have htot : n.totient = 2 * u.totient := by
    rw [show n = 2 ^ 2 * (3 ^ β * m) by simp [n],
      Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 h3m_not2).pow_left 2),
      show u = 2 * (3 ^ β * m) from rfl,
      Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.2 h3m_not2),
      Nat.totient_prime_pow Nat.prime_two (by decide),
      Nat.totient_prime Nat.prime_two]
    ring
  have hOm : Ω n = 1 + Ω u := by
    rw [show n = 2 ^ 2 * (3 ^ β * m) by simp [n],
      show u = 2 ^ 1 * (3 ^ β * m) by simp [u],
      cardFactors_prime_pow_mul Nat.prime_two h3m_pos,
      cardFactors_prime_pow_mul Nat.prime_two h3m_pos]
    omega
  have hom : ω n = ω u := by
    rw [show n = 2 ^ 2 * (3 ^ β * m) by simp [n],
      show u = 2 ^ 1 * (3 ^ β * m) by simp [u],
      cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) h3m_pos h3m_not2,
      cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) h3m_pos h3m_not2]
  rw [hstep, h6, htot, hOm, hom]
  dsimp only [R]
  by_cases hcond : β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
      m.primeFactors.image (· % 12) = {5} ∨ m.primeFactors.image (· % 12) = {11})
  · have hcond' : β ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
        m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11}) := by
      tauto
    rw [ite_eq_left hcond', ite_eq_left hcond]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show 1 + Ω u + 1 = 2 + Ω u by omega, pow_add,
      show (-1 : ℚ) ^ 2 = 1 by norm_num, one_mul]
    push_cast
    ring
  · have hcond' : ¬ (β ≤ 1 ∧ ((m.primeFactors.image (· % 12) = {5, 11} ∨
        m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11})) := by
      tauto
    rw [ite_eq_right hcond', ite_eq_right hcond]
    push_cast
    ring

private theorem generalizedTotient_twelve_alpha_ge_three {α β m : ℕ} (hα : 3 ≤ α) (hm1 : 1 < m)
    (hcop : m.Coprime 6) :
    let n := 2 ^ α * 3 ^ β * m
    let R := m.primeFactors.image (· % 12)
    (Nat.generalizedTotient 12 n : ℚ) =
      if β ≤ 1 ∧ (R = {5, 11} ∨ R = {5} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - β)) / 6
      else
        (n.totient : ℚ) / 12 := by
  intro n R
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by
    dsimp [n]
    exact mul_pos (mul_pos (pow_pos (by decide) α) (pow_pos (by decide) β)) hm0
  obtain ⟨hm2, hm3, h3m_pos, h3m_not2⟩ := not_dvd_two_three_of_coprime_six hm0 hcop β
  by_cases hβ1 : β ≤ 1
  · set u := 2 ^ (α - 1) * (3 ^ β * m)
    have hstep : Nat.generalizedTotient 12 n = Nat.generalizedTotient 6 u := by
      rw [show n = 2 ^ α * (3 ^ β * m) by simp [n, mul_assoc]]
      simpa [u] using Nat.generalizedTotient_prime_pow_mul (e := 12) (a := α)
        Nat.prime_two (by omega) h3m_pos h3m_not2 (by decide)
    have h6gt : 6 < u := by
      have hm5 : 5 ≤ m := five_le_of_one_lt_coprime_six hm1 hcop
      have h4 : 4 ≤ 2 ^ (α - 1) :=
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3m5 : 5 ≤ 3 ^ β * m := by
        have h1 : 1 ≤ 3 ^ β := pow_pos (by decide : 0 < 3) β
        nlinarith
      dsimp [u]
      nlinarith
    have h6 := Nat.ratCast_generalizedTotient_six_eq h6gt
    have hufac2 : u.factorization 2 = α - 1 := by
      rw [show u = 2 ^ (α - 1) * (3 ^ β * m) from rfl,
        Nat.factorization_mul (pow_ne_zero (α - 1) (by decide)) h3m_pos.ne',
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h3m_not2,
        add_zero, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hufac3 : u.factorization 3 = β := by
      have h23 : ¬ 3 ∣ 2 ^ (α - 1) := fun h32 ↦ by
        have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h32
        omega
      rw [show u = 2 ^ (α - 1) * (3 ^ β * m) from rfl,
        Nat.factorization_mul (pow_ne_zero (α - 1) (by decide)) h3m_pos.ne',
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h23, zero_add,
        Nat.factorization_mul (pow_ne_zero β (by decide)) hm0.ne', Finsupp.coe_add,
        Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm3, add_zero,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    have hpf_u : (∀ p ∈ u.primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5) ↔
        (∀ p ∈ m.primeFactors, p % 6 = 5) := by
      have hpf_erase_u : (u.primeFactors.erase 2).erase 3 = m.primeFactors := by
        rw [show u = 2 ^ (α - 1) * 3 ^ β * m by simp [u, mul_assoc]]
        exact primeFactors_erase_two_three_of_mul hm0 hm2 hm3
      rw [← hpf_erase_u]
      constructor
      · intro h' p hp
        have hp3 := Finset.ne_of_mem_erase hp
        have hp2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        exact h' p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) hp2 hp3
      · intro h' p hp hp2 hp3
        exact h' p (Finset.mem_erase.2 ⟨hp3, Finset.mem_erase.2 ⟨hp2, hp⟩⟩)
    have h5iff := forall_mod_six_eq_five_mod_twelve_iff hm1
    simp only [hufac2, hufac3, hpf_u, h5iff] at h6
    have htot : n.totient = 2 * u.totient := by
      rw [show n = 2 ^ α * (3 ^ β * m) by simp [n, mul_assoc],
        Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 h3m_not2).pow_left α),
        show u = 2 ^ (α - 1) * (3 ^ β * m) from rfl,
        Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 h3m_not2).pow_left (α - 1)),
        Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime_pow Nat.prime_two (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, α = k + 2 := ⟨α - 2, by omega⟩
      rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
      ring
    have hOm : Ω n = 1 + Ω u := by
      rw [show n = 2 ^ α * (3 ^ β * m) by simp [n, mul_assoc],
        cardFactors_prime_pow_mul Nat.prime_two h3m_pos,
        show u = 2 ^ (α - 1) * (3 ^ β * m) from rfl,
        cardFactors_prime_pow_mul Nat.prime_two h3m_pos]
      omega
    have hom : ω n = ω u := by
      rw [show n = 2 ^ α * (3 ^ β * m) by simp [n, mul_assoc],
        cardDistinctFactors_prime_pow_mul Nat.prime_two (by omega) h3m_pos h3m_not2,
        show u = 2 ^ (α - 1) * (3 ^ β * m) from rfl,
        cardDistinctFactors_prime_pow_mul Nat.prime_two (by omega) h3m_pos h3m_not2]
    rw [hstep, h6, htot, hOm, hom]
    simp only [hβ1, true_and, show α - 1 ≠ 0 by omega, show α - 1 ≠ 1 by omega, ↓reduceIte]
    dsimp only [R]
    by_cases hR : m.primeFactors.image (· % 12) = {5, 11} ∨
        m.primeFactors.image (· % 12) = {5} ∨ m.primeFactors.image (· % 12) = {11}
    · have hR' : (m.primeFactors.image (· % 12) = {5, 11} ∨
          m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11} := by tauto
      rw [ite_eq_left hR', ite_eq_left hR, pow_add, pow_one]
      push_cast
      ring
    · have hR' : ¬ ((m.primeFactors.image (· % 12) = {5, 11} ∨
          m.primeFactors.image (· % 12) = {5}) ∨ m.primeFactors.image (· % 12) = {11}) := by
        tauto
      rw [ite_eq_right hR', ite_eq_right hR]
      push_cast
      ring
  · have hβ2 : 2 ≤ β := by omega
    simp only [hβ1, false_and, ↓reduceIte]
    have h12dvd : 12 ∣ n := by
      rw [show n = 2 ^ α * 3 ^ β * m from rfl, show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide]
      exact dvd_mul_of_dvd_left
        (mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))) m
    have hfac2 : n.factorization 2 = α := by
      rw [show n = 2 ^ α * (3 ^ β * m) by simp [n, mul_assoc],
        Nat.factorization_mul (pow_ne_zero α (by decide)) h3m_pos.ne',
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h3m_not2,
        add_zero, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hfac3 : n.factorization 3 = β := by
      have h23 : ¬ 3 ∣ 2 ^ α := fun h32 ↦ by
        have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h32
        omega
      rw [show n = 2 ^ α * (3 ^ β * m) by simp [n, mul_assoc],
        Nat.factorization_mul (pow_ne_zero α (by decide)) h3m_pos.ne',
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h23, zero_add,
        Nat.factorization_mul (pow_ne_zero β (by decide)) hm0.ne', Finsupp.coe_add,
        Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm3, add_zero,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    have hfac : ∀ p ∈ n.primeFactors, (12 : ℕ).factorization p < n.factorization p := by
      intro p hp
      by_cases hp2 : p = 2
      · subst hp2
        have h12_2 : (12 : ℕ).factorization 2 = 2 := by
          rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        rw [h12_2, hfac2]
        omega
      · by_cases hp3 : p = 3
        · subst hp3
          have h12_3 : (12 : ℕ).factorization 3 = 1 := by
            rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide,
              Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2 ^ 2), zero_add,
              Nat.Prime.factorization_self Nat.prime_three]
          rw [h12_3, hfac3]
          omega
        · have h12_p : (12 : ℕ).factorization p = 0 := by
            refine Nat.factorization_eq_zero_of_not_dvd fun hp12 ↦ ?_
            have hpr := Nat.prime_of_mem_primeFactors hp
            have : p = 2 ∨ p = 3 := by
              have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hp12
              interval_cases p <;> first
                | exact Or.inl rfl
                | exact Or.inr rfl
                | exact absurd hpr (by decide)
                | exact absurd hp12 (by decide)
            rcases this with rfl | rfl <;> contradiction
          rw [h12_p]
          exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0.ne'
            (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.ratCast_generalizedTotient_eq_totient_div (by decide) hn0 h12dvd hfac

/-- Explicit formula for $\varphi_{12}(n)$ for every integer $n > 12$ having at least one prime
factor greater than $3$ (Yang–Liao–Du–Wang). -/
theorem ratCast_generalizedTotient_twelve_eq {n : ℕ} (hn : 12 < n)
    (hm_nonempty : ((n.primeFactors.erase 2).erase 3).Nonempty) :
    let α := n.factorization 2
    let β := n.factorization 3
    let R := ((n.primeFactors.erase 2).erase 3).image (· % 12)
    (Nat.generalizedTotient 12 n : ℚ) =
      if (α = 0 ∨ α = 1) ∧ β = 0 ∧ (R = {7, 11} ∨ R = {7}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - α)) / 4
      else if (α = 0 ∨ α = 1) ∧ 2 ≤ β ∧ (R = {7, 11} ∨ R = {7} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n + 1) * (2 : ℚ) ^ (ω n - α)) / 4
      else if (α ≤ 2 ∧ β ≤ 1 ∧ (R = {5, 11} ∨ R = {5})) ∨
          ((α = 0 ∨ α = 1) ∧ β = 1 ∧ R = {11}) ∨ (α = 2 ∧ β ≤ 1 ∧ R = {11}) then
        (n.totient : ℚ) / 12 +
          ((-1 : ℚ) ^ (Ω n + (α + 1) / 2) * (2 : ℚ) ^ (ω n - (α + 1) / 2 - β)) / 6
      else if 3 ≤ α ∧ β ≤ 1 ∧ (R = {5, 11} ∨ R = {5} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - β)) / 6
      else if α = 0 ∧ β = 0 ∧ R = {11} then
        (n.totient : ℚ) / 12 + 5 * ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n)) / 12
      else if α = 1 ∧ β = 0 ∧ R = {11} then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1)) / 12
      else
        (n.totient : ℚ) / 12 := by
  intro α β R
  have hn0 : 0 < n := by omega
  obtain ⟨n', hn'_not2, hnn'⟩ : ∃ n', ¬ 2 ∣ n' ∧ n = 2 ^ α * n' :=
    ⟨ordCompl[2] n, Nat.not_dvd_ordCompl Nat.prime_two hn0.ne',
      (Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩
  have hn'pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with rfl | h
    · simp at hnn'; omega
    · exact h
  have hβ_eq : n'.factorization 3 = β := by
    have h23 : ¬ 3 ∣ 2 ^ α := fun h32 ↦ by
      have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h32
      omega
    dsimp [β]
    rw [hnn', Nat.factorization_mul (pow_ne_zero α (by decide)) hn'pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h23, zero_add]
  obtain ⟨m, hm_not3, hn'm⟩ : ∃ m, ¬ 3 ∣ m ∧ n' = 3 ^ β * m := by
    rw [← hβ_eq]
    exact ⟨ordCompl[3] n', Nat.not_dvd_ordCompl Nat.prime_three hn'pos.ne',
      (Nat.ordProj_mul_ordCompl_eq_self n' 3).symm⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hn'm; omega
    · exact h
  have hm_not2 : ¬ 2 ∣ m :=
    fun h ↦ hn'_not2 (hn'm ▸ dvd_mul_of_dvd_right h (3 ^ β))
  have hmcop6 : m.Coprime 6 :=
    ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).symm)
  have hnm : n = 2 ^ α * 3 ^ β * m := by rw [hnn', hn'm, mul_assoc]
  have hpf_erase : ((n.primeFactors.erase 2).erase 3) = m.primeFactors := by
    rw [hnm]
    exact primeFactors_erase_two_three_of_mul hmpos hm_not2 hm_not3
  have hm1 : 1 < m := by
    rw [← Nat.nonempty_primeFactors, ← hpf_erase]
    exact hm_nonempty
  have hR_eq : R = m.primeFactors.image (· % 12) := by
    dsimp [R]
    rw [hpf_erase]
  simp only [hR_eq]
  rcases Nat.lt_trichotomy α 1 with hα0 | hα1 | hα_gt1
  · have hα_eq : α = 0 := by omega
    have hnm_eq : n = 3 ^ β * m := by simpa [hα_eq] using hnm
    have h0 := generalizedTotient_twelve_alpha_zero (β := β) hm1 hmcop6
    dsimp only at h0
    rw [← hnm_eq] at h0
    rw [h0]
    simp only [hα_eq, Nat.zero_le, show (0 + 1 : ℕ) / 2 = 0 by decide, add_zero, Nat.sub_zero,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
      show ¬ (3 ≤ (0 : ℕ)) by omega, true_and, false_and, or_false]
    by_cases hc1 : β = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
        m.primeFactors.image (· % 12) = {7})
    · simp [hc1]
    · by_cases hc2 : 2 ≤ β ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11})
      · simp [hc1, hc2]
      · by_cases hc3 : β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})
        · simp [hc1, hc2, hc3]
        · by_cases hc4 : β = 1 ∧ m.primeFactors.image (· % 12) = {11}
          · simp [hc4]
          · by_cases hc5 : β = 0 ∧ m.primeFactors.image (· % 12) = {11}
            · simp [hc5]
            · simp [hc1, hc2, hc3, hc4, hc5]
  · have hnm_eq : n = 2 * (3 ^ β * m) := by simpa [hα1, mul_assoc] using hnm
    have hn_lt : 12 < 2 * (3 ^ β * m) := hnm_eq ▸ hn
    have h1 := generalizedTotient_twelve_alpha_one hm1 hmcop6 hn_lt
    dsimp only at h1
    rw [← hnm_eq] at h1
    rw [h1]
    simp only [hα1, or_true, show (1 : ℕ) ≤ 2 by decide, show (1 + 1 : ℕ) / 2 = 1 by decide,
      show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show ¬ (3 ≤ (1 : ℕ)) by omega,
      true_and, false_and, or_false]
    by_cases hc1 : β = 0 ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
        m.primeFactors.image (· % 12) = {7})
    · simp [hc1]
    · by_cases hc2 : 2 ≤ β ∧ (m.primeFactors.image (· % 12) = {7, 11} ∨
          m.primeFactors.image (· % 12) = {7} ∨ m.primeFactors.image (· % 12) = {11})
      · simp [hc1, hc2]
      · by_cases hc3 : (β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) ∨
            (β = 1 ∧ m.primeFactors.image (· % 12) = {11})
        · simp only [hc1, hc2, hc3, ↓reduceIte]
        · simp only [hc1, hc2, hc3, ↓reduceIte]
  · rcases eq_or_lt_of_le (show 2 ≤ α by omega) with hα2' | hα_ge3
    · have hα2 : α = 2 := hα2'.symm
      have hnm_eq : n = 4 * (3 ^ β * m) := by
        rw [hnm, hα2]
        ring
      have h2 := generalizedTotient_twelve_alpha_two (β := β) hm1 hmcop6
      dsimp only at h2
      rw [← hnm_eq] at h2
      rw [h2]
      simp only [hα2, show (2 : ℕ) ≤ 2 by decide, show (2 + 1 : ℕ) / 2 = 1 by decide,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show ¬ (3 ≤ (2 : ℕ)) by omega,
        true_and, false_and, false_or, or_false, ↓reduceIte]
      by_cases hc : β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
          m.primeFactors.image (· % 12) = {5} ∨ m.primeFactors.image (· % 12) = {11})
      · have hc' : (β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) ∨
            (β ≤ 1 ∧ m.primeFactors.image (· % 12) = {11}) := by tauto
        rw [ite_eq_left hc, ite_eq_left hc']
      · have hc' : ¬ ((β ≤ 1 ∧ (m.primeFactors.image (· % 12) = {5, 11} ∨
            m.primeFactors.image (· % 12) = {5})) ∨
            (β ≤ 1 ∧ m.primeFactors.image (· % 12) = {11})) := by tauto
        rw [ite_eq_right hc, ite_eq_right hc']
    · have hα3 : 3 ≤ α := hα_ge3
      have h3 := generalizedTotient_twelve_alpha_ge_three (α := α) (β := β) hα3 hm1 hmcop6
      dsimp only at h3
      rw [← hnm] at h3
      rw [h3]
      simp only [hα3, show α ≠ 0 by omega, show α ≠ 1 by omega, show ¬ (α ≤ 2) by omega,
        show α ≠ 2 by omega, true_and, false_and, or_false, ↓reduceIte]

/-- Product-parameterized explicit formula for $\varphi_{12}(n)$ for
$n = 2^\alpha 3^\beta \prod_{p \in P} p^{a(p)} > 12$ with nonempty $P$ of primes coprime to $6$ and
$a(p) \ge 1$. -/
theorem ratCast_generalizedTotient_twelve_eq_of_prod {α β : ℕ} {P : Finset ℕ} {a : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime 6) (ha : ∀ p ∈ P, 1 ≤ a p) (hPne : P.Nonempty)
    (hn : 12 < 2 ^ α * 3 ^ β * ∏ p ∈ P, p ^ a p) :
    let n := 2 ^ α * 3 ^ β * ∏ p ∈ P, p ^ a p
    let R := P.image (· % 12)
    (Nat.generalizedTotient 12 n : ℚ) =
      if (α = 0 ∨ α = 1) ∧ β = 0 ∧ (R = {7, 11} ∨ R = {7}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - α)) / 4
      else if (α = 0 ∨ α = 1) ∧ 2 ≤ β ∧ (R = {7, 11} ∨ R = {7} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n + 1) * (2 : ℚ) ^ (ω n - α)) / 4
      else if (α ≤ 2 ∧ β ≤ 1 ∧ (R = {5, 11} ∨ R = {5})) ∨
          ((α = 0 ∨ α = 1) ∧ β = 1 ∧ R = {11}) ∨ (α = 2 ∧ β ≤ 1 ∧ R = {11}) then
        (n.totient : ℚ) / 12 +
          ((-1 : ℚ) ^ (Ω n + (α + 1) / 2) * (2 : ℚ) ^ (ω n - (α + 1) / 2 - β)) / 6
      else if 3 ≤ α ∧ β ≤ 1 ∧ (R = {5, 11} ∨ R = {5} ∨ R = {11}) then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - β)) / 6
      else if α = 0 ∧ β = 0 ∧ R = {11} then
        (n.totient : ℚ) / 12 + 5 * ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n)) / 12
      else if α = 1 ∧ β = 0 ∧ R = {11} then
        (n.totient : ℚ) / 12 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1)) / 12
      else
        (n.totient : ℚ) / 12 := by
  intro n R
  set m := ∏ p ∈ P, p ^ a p
  have hmpos : 0 < m := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos (a p)
  have hm_cop6 : m.Coprime 6 := Nat.Coprime.prod_left fun p hp ↦ (hP p hp).2.pow_left (a p)
  obtain ⟨hm2, hm3, h3m_pos, h3m_not2⟩ := not_dvd_two_three_of_coprime_six hmpos hm_cop6 β
  have h2a_not3 : ¬ 3 ∣ 2 ^ α := by
    intro h3
    have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
    omega
  have hfac2 : n.factorization 2 = α := by
    have h := @Nat.factorization_mul (2 ^ α) (3 ^ β * m) (pow_ne_zero α (by decide)) h3m_pos.ne'
    have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h
    have h3m_fac : (3 ^ β * m).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h3m_not2
    simpa [n, m, mul_assoc, h3m_fac, Nat.Prime.factorization_pow Nat.prime_two] using h2
  have hfac3 : n.factorization 3 = β := by
    have h1 := @Nat.factorization_mul (2 ^ α) (3 ^ β * m) (pow_ne_zero α (by decide)) h3m_pos.ne'
    have h2 := @Nat.factorization_mul (3 ^ β) m (pow_ne_zero β (by decide)) hmpos.ne'
    have hf1 := congrArg (fun f : ℕ →₀ ℕ ↦ f 3) h1
    have hf2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 3) h2
    have h2a_fac : (2 ^ α).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h2a_not3
    have hm_fac : m.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hm3
    simp only [Finsupp.coe_add, Pi.add_apply, h2a_fac, zero_add] at hf1
    simp only [Finsupp.coe_add, Pi.add_apply, hm_fac, add_zero,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same] at hf2
    simpa [n, m, mul_assoc, hf2] using hf1
  have hpf_m : m.primeFactors = P := primeFactors_prod_prime_pow (fun p hp ↦ (hP p hp).1) ha
  have hpf_erase : (n.primeFactors.erase 2).erase 3 = P := by
    dsimp [n]
    rw [primeFactors_erase_two_three_of_mul hmpos hm2 hm3, hpf_m]
  have hm_ne : ((n.primeFactors.erase 2).erase 3).Nonempty := by
    rw [hpf_erase]
    exact hPne
  have hmain := ratCast_generalizedTotient_twelve_eq (n := n) hn hm_ne
  dsimp only at hmain ⊢
  rw [hfac2, hfac3, hpf_erase] at hmain
  exact hmain

end TheoremFourTwo

section ConcreteExamples

/-- Concrete verification of `ratCast_generalizedTotient_twelve_eq` at $n = 19, 17, 23, 13$. -/
theorem generalizedTotient_twelve_examples :
    Nat.generalizedTotient 12 19 = 1 ∧
    Nat.generalizedTotient 12 17 = 1 ∧
    Nat.generalizedTotient 12 23 = 1 ∧
    Nat.generalizedTotient 12 13 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Nat.generalizedTotient_def] <;> decide

end ConcreteExamples

end Papers.arxiv_2112_11725

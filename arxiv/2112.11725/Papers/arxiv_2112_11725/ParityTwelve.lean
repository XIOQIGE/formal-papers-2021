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

public import Papers.arxiv_2112_11725.ParityTwelveSinglePrime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_11725.ExplicitTwelveSmooth

/-!
# Parity of $\varphi_{12}(n)$ (`arXiv:2112.11725`, Section 5, Theorem 5.2)

This file formalizes Theorem 5.2 (`\label{thm:5.2}`) of Section 5 of Yang–Liao–Du–Wang
(`arXiv:2112.11725`) under standard Lean axioms, proving the $\{2, 3\}$-smooth parity
characterization and the two-or-more-odd-prime parity vanishing, and assembling the full
equivalence characterizing all positive integers $n$ for which $\varphi_{12}(n)$ is odd.

It also commits the compiling counterexample `thm_5_2_prose_three_mul_seven_counterexample` at
$n = 21 = 3 \cdot 7^1$ refuting the intermediate prose claim at `main.tex` line 886 that
$\varphi_{12}(3 p_1^\alpha)$ is always even when $p_1 \equiv 7 \pmod{12}$.

## Main declarations

- `Papers.«arxiv-2112.11725».odd_generalizedTotient_twelve_iff`: equivalence
  $\mathrm{Odd}(\varphi_{12}(n)) \iff \mathrm{IsOddPhiTwelveForm}(n)$ for every positive
  integer $n$.
- `Papers.«arxiv-2112.11725».thm_5_2_prose_three_mul_seven_counterexample`: counterexample at
  $n = 21$ to the proof-prose remark at `main.tex` line 886.

## Source correspondence

- `main.tex` (`\label{sec:5}`, lines 840–988: `\label{thm:5.2}`).
-/

public section

namespace Papers.arxiv_2112_11725

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

section SmoothParity

private theorem even_of_eight_dvd_twelve_mul_main {k : ℕ} (h : (8 : ℤ) ∣ (12 * (k : ℤ))) :
    Even k := by
  rw [Nat.even_iff]
  omega

private theorem neg_one_pow_cases_main (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  rcases Nat.even_or_odd k with hk | hk
  · exact Or.inl hk.neg_one_pow
  · exact Or.inr hk.neg_one_pow

private theorem three_pow_mod_four_main (k : ℕ) : 3 ^ k % 4 = if Even k then 1 else 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hnot]
    · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hev]

private theorem odd_phi_twelve_smooth (α β : ℕ) :
    Odd (Nat.generalizedTotient 12 (2 ^ α * 3 ^ β)) ↔
      (4 ≤ α ∧ β = 0) ∨ (2 ≤ α ∧ β = 1) ∨ (α = 1 ∧ 2 ≤ β) ∨ (α = 2 ∧ 2 ≤ β) := by
  by_cases hn12 : 2 ^ α * 3 ^ β < 12
  · rw [generalizedTotient_twelve_eq_zero_of_lt hn12]
    have hnot1 : ¬ (4 ≤ α ∧ β = 0) := by
      rintro ⟨hα, rfl⟩
      have h16 : 16 ≤ 2 ^ α := calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by decide : 0 < 2) hα
      omega
    have hnot2 : ¬ (2 ≤ α ∧ β = 1) := by
      rintro ⟨hα, rfl⟩
      have h4 : 4 ≤ 2 ^ α := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by decide : 0 < 2) hα
      omega
    have hnot3 : ¬ (α = 1 ∧ 2 ≤ β) := by
      rintro ⟨rfl, hβ⟩
      have h9 : 9 ≤ 3 ^ β := calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ β := Nat.pow_le_pow_right (by decide : 0 < 3) hβ
      omega
    have hnot4 : ¬ (α = 2 ∧ 2 ≤ β) := by
      rintro ⟨rfl, hβ⟩
      have h9 : 9 ≤ 3 ^ β := calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ β := Nat.pow_le_pow_right (by decide : 0 < 3) hβ
      omega
    simp [hnot1, hnot2, hnot3, hnot4]
  · have hge12 : 12 ≤ 2 ^ α * 3 ^ β := not_lt.1 hn12
    by_cases h12 : 2 ^ α * 3 ^ β = 12
    · rw [h12, generalizedTotient_twelve_twelve]
      have hβ : β = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h0 | h2
        · have hβ0 : β = 0 := by omega
          subst hβ0
          simp only [pow_zero, mul_one] at h12
          have h3 : 3 ∣ 2 ^ α := h12 ▸ by decide
          have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
          omega
        · have h9 : 9 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 h2) _
          rw [h12] at h9
          omega
      subst hβ
      have hα : α = 2 := by
        have h2a : 2 ^ α = 4 := by omega
        rcases lt_trichotomy α 2 with h | rfl | h
        · have : 2 ^ α < 2 ^ 2 := Nat.pow_lt_pow_right (by decide) h
          omega
        · rfl
        · have : 2 ^ 2 < 2 ^ α := Nat.pow_lt_pow_right (by decide) h
          omega
      subst hα
      simp [odd_one]
    · by_cases h24 : 2 ^ α * 3 ^ β = 24
      · rw [h24, generalizedTotient_twelve_twenty_four]
        have hβ : β = 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h0 | h2
          · have hβ0 : β = 0 := by omega
            subst hβ0
            simp only [pow_zero, mul_one] at h24
            have h3 : 3 ∣ 2 ^ α := h24 ▸ by decide
            have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
            omega
          · have h9 : 9 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 h2) _
            rw [h24] at h9
            omega
        subst hβ
        have hα : α = 3 := by
          have h2a : 2 ^ α = 8 := by omega
          rcases lt_trichotomy α 3 with h | rfl | h
          · have : 2 ^ α < 2 ^ 3 := Nat.pow_lt_pow_right (by decide) h
            omega
          · rfl
          · have : 2 ^ 3 < 2 ^ α := Nat.pow_lt_pow_right (by decide) h
            omega
        subst hα
        simp [odd_one]
      · have hn : 12 < 2 ^ α * 3 ^ β := by omega
        rcases Nat.lt_trichotomy α 1 with hα0 | rfl | hα2
        · have hα : α = 0 := by omega
          subst hα
          have hβ3 : 3 ≤ β := by
            by_contra hlt
            have hle : β ≤ 2 := by omega
            have : 3 ^ β ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 3) hle
            norm_num at hn
            omega
          have h2eq := generalizedTotient_twelve_three_pow hβ3
          have h3mod : ((3 : ℤ) ^ (β - 2)) % 4 = if Even (β - 2) then 1 else 3 := by
            exact_mod_cast three_pow_mod_four_main (β - 2)
          have hev : Even (Nat.generalizedTotient 12 (2 ^ 0 * 3 ^ β)) := by
            rw [pow_zero, one_mul, Nat.even_iff]
            rcases Nat.even_or_odd β with hb | hb
            · have hb2 : Even (β - 2) := (Nat.even_sub (by omega : 2 ≤ β)).2 (by simp [hb])
              simp only [hb2, ↓reduceIte] at h3mod
              rw [hb.neg_one_pow] at h2eq
              omega
            · have hb2 : Odd (β - 2) := by
                obtain ⟨k, hk⟩ : ∃ k, β = k + 2 := ⟨β - 2, by omega⟩
                rw [hk, Nat.add_sub_cancel]
                exact (Nat.odd_add.1 (hk ▸ hb)).2 (by decide)
              simp only [Nat.not_even_iff_odd.2 hb2, ↓reduceIte] at h3mod
              rw [hb.neg_one_pow] at h2eq
              omega
          have hnot : ¬ ((4 ≤ 0 ∧ β = 0) ∨ (2 ≤ 0 ∧ β = 1) ∨ (0 = 1 ∧ 2 ≤ β) ∨
              (0 = 2 ∧ 2 ≤ β)) := by omega
          simpa [hnot] using Nat.not_odd_iff_even.2 hev
        · have hβ2 : 2 ≤ β := by
            by_contra hlt
            have hle : β ≤ 1 := by omega
            have : 3 ^ β ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 3) hle
            norm_num at hn
            omega
          have h2eq := generalizedTotient_twelve_two_mul_three_pow hβ2
          have h3mod : ((3 : ℤ) ^ (β - 2)) % 4 = if Even (β - 2) then 1 else 3 := by
            exact_mod_cast three_pow_mod_four_main (β - 2)
          have hodd : Odd (Nat.generalizedTotient 12 (2 ^ 1 * 3 ^ β)) := by
            rw [pow_one, Nat.odd_iff]
            rcases Nat.even_or_odd β with hb | hb
            · have hb2 : Even (β - 2) := (Nat.even_sub (by omega : 2 ≤ β)).2 (by simp [hb])
              simp only [hb2, ↓reduceIte] at h3mod
              rw [hb.neg_one_pow] at h2eq
              omega
            · have hb2 : Odd (β - 2) := by
                obtain ⟨k, hk⟩ : ∃ k, β = k + 2 := ⟨β - 2, by omega⟩
                rw [hk, Nat.add_sub_cancel]
                exact (Nat.odd_add.1 (hk ▸ hb)).2 (by decide)
              simp only [Nat.not_even_iff_odd.2 hb2, ↓reduceIte] at h3mod
              rw [hb.neg_one_pow] at h2eq
              omega
          rw [pow_one] at hodd
          simpa [hβ2] using hodd
        · rcases eq_or_lt_of_le (show 2 ≤ α by omega) with rfl | hα3
          · have hβ2 : 2 ≤ β := by
              by_contra hlt
              have hle : β ≤ 1 := by omega
              rcases show β = 0 ∨ β = 1 by omega with rfl | rfl
              · norm_num at hn
              · norm_num at h12
            rw [generalizedTotient_twelve_two_pow_mul_three_pow_ge le_rfl hβ2]
            have hodd : Odd (3 ^ (β - 2)) := Odd.pow (by decide : Odd 3) (n := β - 2)
            simpa [hβ2] using hodd
          · rcases Nat.lt_trichotomy β 2 with hβ01 | hβ2
            · have hβ : β = 0 ∨ β = 1 := by omega
              have hα4 : 4 ≤ α := by
                by_contra hlt
                have hα3' : α = 3 := by omega
                subst hα3'
                rcases hβ with rfl | rfl
                · norm_num at hn
                · norm_num at h24
              have h3eq := generalizedTotient_twelve_two_pow_ge_four hα4 hβ
              have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (α + β - 3) := by
                rw [show (2 : ℤ) = 2 ^ 1 by decide]
                exact pow_dvd_pow 2 (by omega)
              rcases h2dvd with ⟨t, ht⟩
              have hodd : Odd (Nat.generalizedTotient 12 (2 ^ α * 3 ^ β)) := by
                rw [ht] at h3eq
                rw [Nat.odd_iff]
                rcases neg_one_pow_cases_main (α + β) with hs | hs
                · rw [hs] at h3eq; omega
                · rw [hs] at h3eq; omega
              have hα2' : 2 ≤ α := by omega
              rcases hβ with rfl | rfl
              · have hodd' : Odd (Nat.generalizedTotient 12 (2 ^ α)) := by simpa using hodd
                simpa [hα4] using hodd'
              · have hodd' : Odd (Nat.generalizedTotient 12 (2 ^ α * 3)) := by simpa using hodd
                simpa [hα2'] using hodd'
            · rw [generalizedTotient_twelve_two_pow_mul_three_pow_ge (by omega) (by omega)]
              have hev : Even (2 ^ (α - 2) * 3 ^ (β - 2)) :=
                even_iff_two_dvd.2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
              have hnot : ¬ ((4 ≤ α ∧ β = 0) ∨ (2 ≤ α ∧ β = 1) ∨ (α = 1 ∧ 2 ≤ β) ∨
                  (α = 2 ∧ 2 ≤ β)) := by omega
              simpa [hnot] using Nat.not_odd_iff_even.2 hev

end SmoothParity

section MultiPrimeCases

private theorem even_phi_twelve_of_card_ge_two {α β m : ℕ} (hm1 : 1 < m) (hcop6 : m.Coprime 6)
    (hcard : 2 ≤ m.primeFactors.card) :
    Even (Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m)) := by
  have hmpos : 0 < m := by omega
  have hm_not2 : ¬ 2 ∣ m :=
    Nat.prime_two.coprime_iff_not_dvd.1 (hcop6.coprime_dvd_right (by decide)).symm
  have hm_not3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hcop6.coprime_dvd_right (by decide)).symm
  have hm_odd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hm_not2)
  have hm12 : 12 < m := by
    rcases Finset.one_lt_card.1 (lt_of_lt_of_le (by decide : 1 < 2) hcard) with
      ⟨p₁, hp₁, p₂, hp₂, hpne⟩
    have hp₁pr := Nat.prime_of_mem_primeFactors hp₁
    have hp₂pr := Nat.prime_of_mem_primeFactors hp₂
    have hp₁2 : p₁ ≠ 2 := fun h ↦ hm_not2 (h ▸ Nat.dvd_of_mem_primeFactors hp₁)
    have hp₂2 : p₂ ≠ 2 := fun h ↦ hm_not2 (h ▸ Nat.dvd_of_mem_primeFactors hp₂)
    have hp₁3 : p₁ ≠ 3 := fun h ↦ hm_not3 (h ▸ Nat.dvd_of_mem_primeFactors hp₁)
    have hp₂3 : p₂ ≠ 3 := fun h ↦ hm_not3 (h ▸ Nat.dvd_of_mem_primeFactors hp₂)
    have hp₁odd : p₁ % 2 = 1 := Nat.odd_iff.1 (hp₁pr.odd_of_ne_two hp₁2)
    have hp₂odd : p₂ % 2 = 1 := Nat.odd_iff.1 (hp₂pr.odd_of_ne_two hp₂2)
    have hp₁5 : 5 ≤ p₁ := by have := hp₁pr.two_le; omega
    have hp₂5 : 5 ≤ p₂ := by have := hp₂pr.two_le; omega
    have hmul_dvd : p₁ * p₂ ∣ m :=
      ((Nat.coprime_primes hp₁pr hp₂pr).2 hpne).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp₁) (Nat.dvd_of_mem_primeFactors hp₂)
    have hmul_le : p₁ * p₂ ≤ m := Nat.le_of_dvd hmpos hmul_dvd
    nlinarith
  have hn : 12 < 2 ^ α * 3 ^ β * m := by
    have h2 : 1 ≤ 2 ^ α := pow_pos (by decide : 0 < 2) α
    have h3 : 1 ≤ 3 ^ β := pow_pos (by decide : 0 < 3) β
    calc 12 < 1 * 1 * m := by omega
      _ ≤ 2 ^ α * 3 ^ β * m := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) le_rfl
  have h3m_pos : 0 < 3 ^ β * m := mul_pos (pow_pos (by decide : 0 < 3) β) hmpos
  have h3m_not2 : ¬ 2 ∣ 3 ^ β * m := by
    intro h2
    rcases Nat.prime_two.dvd_mul.1 h2 with h23 | h2m
    · have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h23
      omega
    · exact hm_not2 h2m
  have h2a_not3 : ¬ 3 ∣ 2 ^ α := by
    intro h3
    have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
    omega
  have hfac2 : (2 ^ α * 3 ^ β * m).factorization 2 = α := by
    rw [mul_assoc, Nat.factorization_mul (pow_ne_zero α (by decide)) h3m_pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h3m_not2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hfac3 : (2 ^ α * 3 ^ β * m).factorization 3 = β := by
    rw [mul_assoc, Nat.factorization_mul (pow_ne_zero α (by decide)) h3m_pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h2a_not3, zero_add,
      Nat.factorization_mul (pow_ne_zero β (by decide)) hmpos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hm_not3, add_zero,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hpf_erase : ((2 ^ α * 3 ^ β * m).primeFactors.erase 2).erase 3 = m.primeFactors :=
    primeFactors_erase_two_three_of_mul hmpos hm_not2 hm_not3
  have hm_ne : (((2 ^ α * 3 ^ β * m).primeFactors.erase 2).erase 3).Nonempty := by
    rw [hpf_erase]
    exact Nat.nonempty_primeFactors.2 hm1
  have hR : (((2 ^ α * 3 ^ β * m).primeFactors.erase 2).erase 3).image (· % 12) =
      m.primeFactors.image (· % 12) := by
    rw [hpf_erase]
  have hdisj : Disjoint ((2 ^ α).primeFactors ∪ (3 ^ β).primeFactors) m.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp hpm
    rcases Finset.mem_union.1 hp with h2 | h3
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h2)
        Nat.prime_two).1 ((Nat.prime_of_mem_primeFactors h2).dvd_of_dvd_pow
          (Nat.dvd_of_mem_primeFactors h2))
      exact hm_not2 (this ▸ Nat.dvd_of_mem_primeFactors hpm)
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h3)
        Nat.prime_three).1 ((Nat.prime_of_mem_primeFactors h3).dvd_of_dvd_pow
          (Nat.dvd_of_mem_primeFactors h3))
      exact hm_not3 (this ▸ Nat.dvd_of_mem_primeFactors hpm)
  have hm_om : ω m = m.primeFactors.card := cardDistinctFactors_eq_card_primeFactors
  have hom_ge : 2 ≤ ω m := hm_om ▸ hcard
  have hom : ω (2 ^ α * 3 ^ β * m) =
      (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) + ω m := by
    rw [cardDistinctFactors_eq_card_primeFactors,
      Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide)))
        hmpos.ne',
      Nat.primeFactors_mul (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide)),
      Finset.card_union_of_disjoint hdisj, ← hm_om]
    have hdisj23 : Disjoint (2 ^ α).primeFactors (3 ^ β).primeFactors :=
      ((by decide : Nat.Coprime 2 3).pow α β).disjoint_primeFactors
    rw [Finset.card_union_of_disjoint hdisj23]
    rcases Nat.eq_zero_or_pos α with rfl | hα <;> rcases Nat.eq_zero_or_pos β with rfl | hβ
    · simp
    · simp [hβ, Nat.primeFactors_pow 3 hβ.ne', Nat.prime_three.primeFactors]
    · simp [hα, Nat.primeFactors_pow 2 hα.ne', Nat.prime_two.primeFactors]
    · simp [hα, hβ, Nat.primeFactors_pow 2 hα.ne', Nat.primeFactors_pow 3 hβ.ne',
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  have htot : (2 ^ α * 3 ^ β * m).totient =
      (2 ^ α).totient * (3 ^ β).totient * m.totient := by
    have h23 : (2 ^ α).Coprime (3 ^ β) := (by decide : Nat.Coprime 2 3).pow α β
    have h2m : (2 ^ α).Coprime m := (Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).pow_left α
    have h3m : (3 ^ β).Coprime m := (Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).pow_left β
    rw [Nat.totient_mul (h2m.mul_left h3m), Nat.totient_mul h23]
  have h4dvd : 4 ∣ m.totient := by
    have h := two_pow_dvd_totient_of_odd hmpos.ne' hm_odd
    exact dvd_trans (by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 hcard) h
  have hmain := ratCast_generalizedTotient_twelve_eq hn hm_ne
  dsimp only at hmain
  rw [hfac2, hfac3, hR, hom, htot] at hmain
  refine even_of_eight_dvd_twelve_mul_main ?_
  by_cases hα2 : 2 ≤ α
  · have h2tot : 2 ∣ (2 ^ α).totient := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega), show 2 - 1 = 1 by decide, mul_one]
      exact dvd_pow_self 2 (by omega)
    have h8tot : 8 ∣ (2 ^ α).totient * (3 ^ β).totient * m.totient := by
      rcases mul_dvd_mul h2tot h4dvd with ⟨k, hk⟩
      exact ⟨(3 ^ β).totient * k, by
        calc (2 ^ α).totient * (3 ^ β).totient * m.totient
            = (2 ^ α).totient * m.totient * (3 ^ β).totient := by ring
          _ = 2 * 4 * k * (3 ^ β).totient := by rw [hk]
          _ = 8 * ((3 ^ β).totient * k) := by ring⟩
    have hnot01 : ¬ (α = 0 ∨ α = 1) := by omega
    simp only [hnot01, false_and, ↓reduceIte] at hmain
    rcases eq_or_lt_of_le hα2 with rfl | hα3
    · have hnot3 : ¬ (3 ≤ (2 : ℕ)) := by decide
      have hnot0 : ¬ ((2 : ℕ) = 0) := by decide
      have hnot1 : ¬ ((2 : ℕ) = 1) := by decide
      simp only [hnot3, hnot0, hnot1, show (2 : ℕ) ≤ 2 by decide,
        show (2 + 1 : ℕ) / 2 = 1 by decide, show (0 : ℕ) < 2 by decide, ↓reduceIte,
        false_and, true_and, false_or] at hmain
      set R := m.primeFactors.image (· % 12)
      by_cases hc : β ≤ 1 ∧ (R = {5, 11} ∨ R = {5} ∨ R = {11})
      · have hc' : (β ≤ 1 ∧ (R = {5, 11} ∨ R = {5})) ∨ (β ≤ 1 ∧ R = {11}) := by
          rcases hc with ⟨hb, hr | hr | hr⟩
          · exact Or.inl ⟨hb, Or.inl hr⟩
          · exact Or.inl ⟨hb, Or.inr hr⟩
          · exact Or.inr ⟨hb, hr⟩
        rw [ite_eq_left hc'] at hmain
        have hexp : 1 + (if 0 < β then 1 else 0) + ω m - 1 - β = ω m := by
          rcases show β = 0 ∨ β = 1 by omega with rfl | rfl <;> simp
        rw [hexp] at hmain
        have h8err : (8 : ℤ) ∣ 2 * (2 : ℤ) ^ ω m := by
          rw [show (8 : ℤ) = 2 * 2 ^ 2 by decide]
          exact mul_dvd_mul_left 2 (by exact_mod_cast Nat.pow_dvd_pow 2 hom_ge)
        have h12z : (12 * Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ β * m) : ℤ) =
            ((2 ^ 2).totient * (3 ^ β).totient * m.totient : ℕ) +
              (-1 : ℤ) ^ (Ω (2 ^ 2 * 3 ^ β * m) + 1) * (2 * (2 : ℤ) ^ ω m) := by
          have hq : ((12 * Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ β * m) : ℤ) : ℚ) =
              ((((2 ^ 2).totient * (3 ^ β).totient * m.totient : ℕ) : ℤ) +
                (-1 : ℤ) ^ (Ω (2 ^ 2 * 3 ^ β * m) + 1) * (2 * (2 : ℤ) ^ ω m) : ℚ) := by
            rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain]
            push_cast
            ring
          exact_mod_cast hq
        rw [h12z]
        exact dvd_add (by exact_mod_cast h8tot) (dvd_mul_of_dvd_right h8err _)
      · have hc' : ¬ ((β ≤ 1 ∧ (R = {5, 11} ∨ R = {5})) ∨ (β ≤ 1 ∧ R = {11})) := by
          rintro (⟨hb, hr | hr⟩ | ⟨hb, hr⟩)
          · exact hc ⟨hb, Or.inl hr⟩
          · exact hc ⟨hb, Or.inr (Or.inl hr)⟩
          · exact hc ⟨hb, Or.inr (Or.inr hr)⟩
        rw [ite_eq_right hc'] at hmain
        have h12z : (12 * Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ β * m) : ℤ) =
            ((2 ^ 2).totient * (3 ^ β).totient * m.totient : ℕ) := by
          have hq : ((12 * Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ β * m) : ℤ) : ℚ) =
              (((2 ^ 2).totient * (3 ^ β).totient * m.totient : ℕ) : ℚ) := by
            rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain]
            push_cast
            ring
          exact_mod_cast hq
        rw [h12z]
        exact_mod_cast h8tot
    · have hnotle2 : ¬ (α ≤ 2) := by omega
      have hnot2 : ¬ (α = 2) := by omega
      have hnot0 : ¬ (α = 0) := by omega
      have hnot1 : ¬ (α = 1) := by omega
      simp only [hnotle2, hnot2, hnot0, hnot1, show 3 ≤ α by omega, show 0 < α by omega,
        ↓reduceIte, false_and, or_self, true_and] at hmain
      set R := m.primeFactors.image (· % 12)
      by_cases hc : β ≤ 1 ∧ (R = {5, 11} ∨ R = {5} ∨ R = {11})
      · rw [ite_eq_left hc] at hmain
        have hexp : 1 + (if 0 < β then 1 else 0) + ω m - β = 1 + ω m := by
          rcases show β = 0 ∨ β = 1 by omega with rfl | rfl <;> simp
        rw [hexp] at hmain
        have h8err : (8 : ℤ) ∣ 2 * (2 : ℤ) ^ (1 + ω m) := by
          rw [show (8 : ℤ) = 2 * 2 ^ 2 by decide]
          exact mul_dvd_mul_left 2 (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 2 ≤ 1 + ω m))
        have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) =
            ((2 ^ α).totient * (3 ^ β).totient * m.totient : ℕ) +
              (-1 : ℤ) ^ Ω (2 ^ α * 3 ^ β * m) * (2 * (2 : ℤ) ^ (1 + ω m)) := by
          have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) : ℚ) =
              ((((2 ^ α).totient * (3 ^ β).totient * m.totient : ℕ) : ℤ) +
                (-1 : ℤ) ^ Ω (2 ^ α * 3 ^ β * m) * (2 * (2 : ℤ) ^ (1 + ω m)) : ℚ) := by
            push_cast; rw [hmain]; push_cast; ring
          exact_mod_cast hq
        rw [h12z]
        exact dvd_add (by exact_mod_cast h8tot) (dvd_mul_of_dvd_right h8err _)
      · rw [ite_eq_right hc] at hmain
        have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) =
            ((2 ^ α).totient * (3 ^ β).totient * m.totient : ℕ) := by
          have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) : ℚ) =
              (((2 ^ α).totient * (3 ^ β).totient * m.totient : ℕ) : ℚ) := by
            push_cast; rw [hmain]; push_cast; ring
          exact_mod_cast hq
        rw [h12z]
        exact_mod_cast h8tot
  · have hα01 : α = 0 ∨ α = 1 := by omega
    have hαle2 : α ≤ 2 := by omega
    have hnot3 : ¬ (3 ≤ α) := by omega
    have hnot2 : ¬ (α = 2) := by omega
    have h2tot : (2 ^ α).totient = 1 := by rcases hα01 with rfl | rfl <;> simp
    have hdivα : (α + 1) / 2 = α := by omega
    have hifα : (if 0 < α then 1 else 0) = α := by rcases hα01 with rfl | rfl <;> simp
    rw [h2tot, one_mul, hdivα, hifα] at hmain
    by_cases hβ1 : 1 ≤ β
    · have h3tot : 2 ∣ (3 ^ β).totient := by
        rw [Nat.totient_prime_pow Nat.prime_three hβ1, show 3 - 1 = 2 by decide]
        exact dvd_mul_left 2 _
      have h8tot : 8 ∣ (3 ^ β).totient * m.totient := by
        simpa [show 2 * 4 = 8 by decide] using mul_dvd_mul h3tot h4dvd
      have hnotβ0 : ¬ (β = 0) := by omega
      have hifβ : (if 0 < β then 1 else 0) = 1 := by simp [show 0 < β by omega]
      simp only [hα01, hαle2, hnot3, hnot2, hnotβ0, hifβ, true_and, false_and,
        or_false, ↓reduceIte] at hmain
      set R := m.primeFactors.image (· % 12)
      rcases eq_or_lt_of_le hβ1 with rfl | hβ2
      · have hnotle2 : ¬ (2 ≤ (1 : ℕ)) := by decide
        simp only [hnotle2, le_refl, false_and, and_false, true_and, ↓reduceIte] at hmain
        have hexp : α + 1 + ω m - α - 1 = ω m := by omega
        rw [hexp] at hmain
        by_cases hc : (R = {5, 11} ∨ R = {5}) ∨ R = {11}
        · rw [ite_eq_left hc] at hmain
          have h8err : (8 : ℤ) ∣ 2 * (2 : ℤ) ^ ω m := by
            rw [show (8 : ℤ) = 2 * 2 ^ 2 by decide]
            exact mul_dvd_mul_left 2 (by exact_mod_cast Nat.pow_dvd_pow 2 hom_ge)
          have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ 1 * m) : ℤ) =
              ((3 ^ 1).totient * m.totient : ℕ) +
                (-1 : ℤ) ^ (Ω (2 ^ α * 3 ^ 1 * m) + α) * (2 * (2 : ℤ) ^ ω m) := by
            have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ 1 * m) : ℤ) : ℚ) =
                ((((3 ^ 1).totient * m.totient : ℕ) : ℤ) +
                  (-1 : ℤ) ^ (Ω (2 ^ α * 3 ^ 1 * m) + α) * (2 * (2 : ℤ) ^ ω m) : ℚ) := by
              rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain]
              push_cast
              ring
            exact_mod_cast hq
          rw [h12z]
          exact dvd_add (by exact_mod_cast h8tot) (dvd_mul_of_dvd_right h8err _)
        · rw [ite_eq_right hc] at hmain
          have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ 1 * m) : ℤ) =
              ((3 ^ 1).totient * m.totient : ℕ) := by
            have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ 1 * m) : ℤ) : ℚ) =
                (((3 ^ 1).totient * m.totient : ℕ) : ℚ) := by
              rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain]
              push_cast
              ring
            exact_mod_cast hq
          rw [h12z]
          exact_mod_cast h8tot
      · have hnotle1 : ¬ (β ≤ 1) := by omega
        have hnot1 : ¬ (β = 1) := by omega
        simp only [show 2 ≤ β by omega, hnotle1, hnot1, true_and, false_and, and_false, or_self,
          ↓reduceIte] at hmain
        have hexp : α + 1 + ω m - α = 1 + ω m := by omega
        rw [hexp] at hmain
        by_cases hc : R = {7, 11} ∨ R = {7} ∨ R = {11}
        · rw [ite_eq_left hc] at hmain
          have h8err : (8 : ℤ) ∣ 3 * (2 : ℤ) ^ (1 + ω m) := by
            exact dvd_mul_of_dvd_right
              (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 3 ≤ 1 + ω m)) 3
          have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) =
              ((3 ^ β).totient * m.totient : ℕ) +
                (-1 : ℤ) ^ (Ω (2 ^ α * 3 ^ β * m) + 1) * (3 * (2 : ℤ) ^ (1 + ω m)) := by
            have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) : ℚ) =
                ((((3 ^ β).totient * m.totient : ℕ) : ℤ) +
                  (-1 : ℤ) ^ (Ω (2 ^ α * 3 ^ β * m) + 1) * (3 * (2 : ℤ) ^ (1 + ω m)) : ℚ) := by
              push_cast; rw [hmain]; push_cast; ring
            exact_mod_cast hq
          rw [h12z]
          exact dvd_add (by exact_mod_cast h8tot) (dvd_mul_of_dvd_right h8err _)
        · rw [ite_eq_right hc] at hmain
          have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) =
              ((3 ^ β).totient * m.totient : ℕ) := by
            have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * m) : ℤ) : ℚ) =
                (((3 ^ β).totient * m.totient : ℕ) : ℚ) := by
              push_cast; rw [hmain]; push_cast; ring
            exact_mod_cast hq
          rw [h12z]
          exact_mod_cast h8tot
    · have hβ0 : β = 0 := by omega
      subst hβ0
      rw [show (3 ^ 0 : ℕ) = 1 by decide, mul_one]
      simp only [pow_zero, mul_one, Nat.totient_one, one_mul, lt_self_iff_false,
        ↓reduceIte, add_zero, hα01, hαle2, hnot3, hnot2, Nat.zero_le, show ¬ (2 ≤ (0 : ℕ))
          by decide, show (0 : ℕ) ≠ 1 by decide, Nat.sub_zero, true_and, false_and,
        or_false] at hmain
      have hexp : α + ω m - α = ω m := by omega
      rw [hexp] at hmain
      set R := m.primeFactors.image (· % 12)
      by_cases hcard3 : 3 ≤ m.primeFactors.card
      · have h8tot : 8 ∣ m.totient := by
          have h := two_pow_dvd_totient_of_odd hmpos.ne' hm_odd
          exact dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hcard3) h
        have h8pow : (8 : ℤ) ∣ (2 : ℤ) ^ ω m := by
          rw [show (8 : ℤ) = 2 ^ 3 by decide]
          exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 3 ≤ ω m)
        by_cases h1 : R = {7, 11} ∨ R = {7}
        · rw [ite_eq_left h1] at hmain
          have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) =
              (m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ α * m) * (3 * (2 : ℤ) ^ ω m) := by
            have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) : ℚ) =
                (((m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ α * m) *
                  (3 * (2 : ℤ) ^ ω m) : ℤ) : ℚ) := by
              push_cast; rw [hmain]; ring
            exact_mod_cast hq
          rw [h12z]
          exact dvd_add (by exact_mod_cast h8tot)
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h8pow 3) _)
        · rw [ite_eq_right h1] at hmain
          by_cases h3 : R = {5, 11} ∨ R = {5}
          · rw [ite_eq_left h3] at hmain
            have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) =
                (m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ α * m) + α) * (2 * (2 : ℤ) ^ ω m) := by
              have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) : ℚ) =
                  (((m.totient : ℤ) + (-1 : ℤ) ^ (Ω (2 ^ α * m) + α) *
                    (2 * (2 : ℤ) ^ ω m) : ℤ) : ℚ) := by
                push_cast; rw [hmain]; ring
              exact_mod_cast hq
            rw [h12z]
            exact dvd_add (by exact_mod_cast h8tot)
              (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h8pow 2) _)
          · rw [ite_eq_right h3] at hmain
            by_cases h5 : α = 0 ∧ R = {11}
            · rw [ite_eq_left h5] at hmain
              have hα0 : α = 0 := h5.1
              rw [hα0, zero_add] at hmain
              have h12z : (12 * Nat.generalizedTotient 12 (2 ^ 0 * m) : ℤ) =
                  (m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ 0 * m) * (5 * (2 : ℤ) ^ ω m) := by
                have hq : ((12 * Nat.generalizedTotient 12 (2 ^ 0 * m) : ℤ) : ℚ) =
                    (((m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ 0 * m) *
                      (5 * (2 : ℤ) ^ ω m) : ℤ) : ℚ) := by
                  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain]
                  push_cast
                  ring
                exact_mod_cast hq
              rw [hα0, h12z]
              exact dvd_add (by exact_mod_cast h8tot)
                (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h8pow 5) _)
            · rw [ite_eq_right h5] at hmain
              by_cases h6 : α = 1 ∧ R = {11}
              · rw [ite_eq_left h6] at hmain
                have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) =
                    (m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ α * m) *
                      (2 : ℤ) ^ (α + ω m - 1) := by
                  have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) : ℚ) =
                      (((m.totient : ℤ) + (-1 : ℤ) ^ Ω (2 ^ α * m) *
                        (2 : ℤ) ^ (α + ω m - 1) : ℤ) : ℚ) := by
                    push_cast; rw [hmain]; ring
                  exact_mod_cast hq
                have h8pow' : (8 : ℤ) ∣ (2 : ℤ) ^ (α + ω m - 1) := by
                  rw [show (8 : ℤ) = 2 ^ 3 by decide]
                  exact_mod_cast Nat.pow_dvd_pow 2 (by omega : 3 ≤ α + ω m - 1)
                rw [h12z]
                exact dvd_add (by exact_mod_cast h8tot) (dvd_mul_of_dvd_right h8pow' _)
              · rw [ite_eq_right h6] at hmain
                have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) =
                    (m.totient : ℤ) := by
                  have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) : ℚ) =
                      ((m.totient : ℤ) : ℚ) := by
                    push_cast; rw [hmain]; ring
                  exact_mod_cast hq
                rw [h12z]
                exact_mod_cast h8tot
      · have hcard2 : m.primeFactors.card = 2 := by omega
        have hom2 : ω m = 2 := by rw [hm_om, hcard2]
        rw [hom2] at hmain
        by_cases hall3 : ∀ p ∈ m.primeFactors, p % 4 = 3
        · have hm8 : m.totient % 8 = 4 :=
            totient_mod_eight_of_card_two_mod_four hmpos.ne' hm_odd hcard2 hall3
          have hR_sub : ∀ r ∈ R, r = 7 ∨ r = 11 := by
            intro r hr
            rcases Finset.mem_image.1 hr with ⟨p, hp, rfl⟩
            have hp_ndvd3 : ¬ 3 ∣ p :=
              fun h ↦ hm_not3 (dvd_trans h (Nat.dvd_of_mem_primeFactors hp))
            have hp4 := hall3 p hp
            omega
          have hno5 : ¬ (R = {5, 11} ∨ R = {5}) := by
            rintro (h | h)
            · have h5 : 5 ∈ R := by rw [h]; simp
              rcases hR_sub 5 h5 with h5' | h5' <;> omega
            · have h5 : 5 ∈ R := by rw [h]; simp
              rcases hR_sub 5 h5 with h5' | h5' <;> omega
          by_cases h7in : 7 ∈ R
          · have h7or : R = {7, 11} ∨ R = {7} := by
              by_cases h11in : 11 ∈ R
              · left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨hR_sub x, by rintro (rfl | rfl) <;> assumption⟩
              · right; ext x; simp only [Finset.mem_singleton]
                exact ⟨fun hx ↦ (hR_sub x hx).resolve_right (fun h11 ↦ h11in (h11 ▸ hx)),
                  by rintro rfl; exact h7in⟩
            rw [ite_eq_left h7or] at hmain
            have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) =
                (m.totient : ℤ) + 12 * (-1 : ℤ) ^ Ω (2 ^ α * m) := by
              have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) : ℚ) =
                  (((m.totient : ℤ) + 12 * (-1 : ℤ) ^ Ω (2 ^ α * m) : ℤ) : ℚ) := by
                push_cast; rw [hmain]; ring
              exact_mod_cast hq
            rw [h12z]
            rcases neg_one_pow_cases_main (Ω (2 ^ α * m)) with hs | hs <;> rw [hs] <;> omega
          · have hR11 : R = {11} := by
              have hRne : R.Nonempty := by
                rcases Finset.card_pos.1 (by omega : 0 < m.primeFactors.card) with ⟨p, hp⟩
                exact ⟨p % 12, Finset.mem_image_of_mem _ hp⟩
              ext x; simp only [Finset.mem_singleton]
              constructor
              · intro hx
                exact (hR_sub x hx).resolve_left (fun h7 ↦ h7in (h7 ▸ hx))
              · rintro rfl
                rcases hRne with ⟨y, hy⟩
                have := (hR_sub y hy).resolve_left (fun h7 ↦ h7in (h7 ▸ hy))
                exact this ▸ hy
            have hno7 : ¬ (R = {7, 11} ∨ R = {7}) := by
              rintro (h | h)
              · have := Finset.mem_insert_self 7 {11}
                rw [← h, hR11] at this
                simp at this
              · have := Finset.mem_singleton_self 7
                rw [← h, hR11] at this
                simp at this
            rw [ite_eq_right hno7, ite_eq_right hno5] at hmain
            rcases hα01 with rfl | rfl
            · simp only [true_and, hR11, ↓reduceIte] at hmain
              have h12z : (12 * Nat.generalizedTotient 12 (2 ^ 0 * m) : ℤ) =
                  (m.totient : ℤ) + 20 * (-1 : ℤ) ^ Ω (2 ^ 0 * m) := by
                have hq : ((12 * Nat.generalizedTotient 12 (2 ^ 0 * m) : ℤ) : ℚ) =
                    (((m.totient : ℤ) + 20 * (-1 : ℤ) ^ Ω (2 ^ 0 * m) : ℤ) : ℚ) := by
                  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain]
                  push_cast
                  ring
                exact_mod_cast hq
              rw [h12z]
              rcases neg_one_pow_cases_main (Ω (2 ^ 0 * m)) with hs | hs <;>
                rw [hs] <;> omega
            · simp only [show (1 : ℕ) ≠ 0 by decide, false_and, true_and, hR11, ↓reduceIte]
                at hmain
              have h12z : (12 * Nat.generalizedTotient 12 (2 ^ 1 * m) : ℤ) =
                  (m.totient : ℤ) + 4 * (-1 : ℤ) ^ Ω (2 ^ 1 * m) := by
                have hq : ((12 * Nat.generalizedTotient 12 (2 ^ 1 * m) : ℤ) : ℚ) =
                    (((m.totient : ℤ) + 4 * (-1 : ℤ) ^ Ω (2 ^ 1 * m) : ℤ) : ℚ) := by
                  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain]
                  push_cast
                  ring
                exact_mod_cast hq
              rw [h12z]
              rcases neg_one_pow_cases_main (Ω (2 ^ 1 * m)) with hs | hs <;>
                rw [hs] <;> omega
        · push Not at hall3
          rcases hall3 with ⟨p0, hp0, hp0ne3⟩
          have hp0_odd : Odd p0 := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp0)
          have hp0_4 : 4 ∣ p0 - 1 := by
            have := Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hp0_odd)
            omega
          have h8tot : 8 ∣ m.totient := by
            have h := two_pow_succ_dvd_totient_of_exists_mod_four hmpos.ne' hm_odd p0 hp0 hp0_4
            rwa [hcard2, show (2 ^ 3 : ℕ) = 8 by decide] at h
          have hp0_12 : p0 % 12 = 1 ∨ p0 % 12 = 5 := by
            have hp0_ndvd3 : ¬ 3 ∣ p0 :=
              fun h ↦ hm_not3 (dvd_trans h (Nat.dvd_of_mem_primeFactors hp0))
            have hp0_mod4 : p0 % 4 = 1 := by
              have := Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hp0_odd)
              omega
            omega
          have hno7 : ¬ (R = {7, 11} ∨ R = {7}) := by
            have hmem : p0 % 12 ∈ R := Finset.mem_image_of_mem _ hp0
            rintro (h | h) <;> rw [h] at hmem <;> simp only [Finset.mem_insert,
              Finset.mem_singleton] at hmem <;> omega
          have hno11 : R ≠ {11} := by
            have hmem : p0 % 12 ∈ R := Finset.mem_image_of_mem _ hp0
            intro h
            rw [h] at hmem
            simp only [Finset.mem_singleton] at hmem
            omega
          rw [ite_eq_right hno7] at hmain
          by_cases h3 : R = {5, 11} ∨ R = {5}
          · rw [ite_eq_left h3] at hmain
            have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) =
                (m.totient : ℤ) + 8 * (-1 : ℤ) ^ (Ω (2 ^ α * m) + α) := by
              have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) : ℚ) =
                  (((m.totient : ℤ) + 8 * (-1 : ℤ) ^ (Ω (2 ^ α * m) + α) : ℤ) : ℚ) := by
                push_cast; rw [hmain]; ring
              exact_mod_cast hq
            rw [h12z]
            exact dvd_add (by exact_mod_cast h8tot) (dvd_mul_right 8 _)
          · rw [ite_eq_right h3] at hmain
            simp only [hno11, and_false, ↓reduceIte] at hmain
            have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) =
                (m.totient : ℤ) := by
              have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * m) : ℤ) : ℚ) =
                  ((m.totient : ℤ) : ℚ) := by
                push_cast; rw [hmain]; ring
              exact_mod_cast hq
            rw [h12z]
            exact_mod_cast h8tot

end MultiPrimeCases

section MainTheorem

/-- Necessary and sufficient parity criterion for $\varphi_{12}(n)$: for every positive integer $n$,
$\varphi_{12}(n)$ is odd if and only if $n$ belongs to one of the four $\{2, 3\}$-smooth families
or six single-prime families characterized by `IsOddPhiTwelveForm`. -/
theorem odd_generalizedTotient_twelve_iff {n : ℕ} (hn : 0 < n) :
    Odd (Nat.generalizedTotient 12 n) ↔ IsOddPhiTwelveForm n := by
  rw [isOddPhiTwelveForm_def]
  constructor
  · intro hodd
    set α := n.factorization 2
    obtain ⟨n', hn'_not2, hnn'⟩ : ∃ n', ¬ 2 ∣ n' ∧ n = 2 ^ α * n' :=
      ⟨ordCompl[2] n, Nat.not_dvd_ordCompl Nat.prime_two hn.ne',
        (Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩
    have hn'pos : 0 < n' := by
      rcases Nat.eq_zero_or_pos n' with rfl | h
      · simp at hnn'; omega
      · exact h
    set β := n'.factorization 3
    obtain ⟨m, hm_not3, hn'm⟩ : ∃ m, ¬ 3 ∣ m ∧ n' = 3 ^ β * m :=
      ⟨ordCompl[3] n', Nat.not_dvd_ordCompl Nat.prime_three hn'pos.ne',
        (Nat.ordProj_mul_ordCompl_eq_self n' 3).symm⟩
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hn'm; omega
      · exact h
    have hm_not2 : ¬ 2 ∣ m :=
      fun h ↦ hn'_not2 (hn'm ▸ dvd_mul_of_dvd_right h (3 ^ β))
    have hm_cop6 : m.Coprime 6 :=
      ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).symm).mul_right
        ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).symm)
    have hnm : n = 2 ^ α * 3 ^ β * m := by rw [hnn', hn'm, mul_assoc]
    rcases eq_or_ne m 1 with rfl | hm_ne1
    · have hn_eq : n = 2 ^ α * 3 ^ β := by simpa using hnm
      rw [hn_eq] at hodd
      rcases (odd_phi_twelve_smooth α β).1 hodd with
        ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩
      · exact Or.inl ⟨α, hα, by simpa [hβ] using hn_eq⟩
      · exact Or.inr (Or.inl ⟨α, hα, by rw [hn_eq, hβ]; ring⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨β, hβ, by rw [hn_eq, hα]; ring⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨β, hβ, by rw [hn_eq, hα]; ring⟩)))
    · have hm1 : 1 < m := by omega
      have hm_odd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hm_not2)
      by_cases hcard2 : 2 ≤ m.primeFactors.card
      · have hev := even_phi_twelve_of_card_ge_two (α := α) (β := β) hm1 hm_cop6 hcard2
        rw [← hnm] at hev
        exact False.elim ((Nat.not_odd_iff_even.2 hev) hodd)
      · have hpf_pos : 0 < m.primeFactors.card :=
          Finset.card_pos.2 (Nat.nonempty_primeFactors.2 hm1)
        have hcard1 : m.primeFactors.card = 1 := by omega
        rcases one_prime_of_card_one hmpos.ne' hm_odd hcard1 with
          ⟨p, γ, hp, hp2, hγ, rfl, _⟩
        have hp3ne : p ≠ 3 := by
          intro h3
          apply hm_not3
          rw [h3]
          exact dvd_pow_self 3 (by omega)
        have hp3 : 3 < p := by have := hp.two_le; omega
        by_cases hother : (2 ≤ β ∧ α ≤ 2) ∨ 3 ≤ α
        · have hev := even_phi_twelve_single_prime_other hp hp3 hγ hother
          rw [← hnm] at hev
          exact False.elim ((Nat.not_odd_iff_even.2 hev) hodd)
        · have hcases : (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) ∨
              (α = 2 ∧ β = 0) ∨ (α = 1 ∧ β = 1) ∨ (α = 2 ∧ β = 1) := by omega
          rcases hcases with ⟨hα0, hβ0⟩ | ⟨hα1, hβ0⟩ | ⟨hα0, hβ1⟩ |
              ⟨hα2, hβ0⟩ | ⟨hα1, hβ1⟩ | ⟨hα2, hβ1⟩
          · have hn_eq : n = p ^ γ := by simpa [hα0, hβ0] using hnm
            rw [hn_eq] at hodd
            have hc := (odd_phi_twelve_single_prime_zero_zero hp hp3 hγ).1 hodd
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, γ, hp, hp3, hγ, hn_eq, hc⟩))))
          · have hn_eq : n = 2 * p ^ γ := by simpa [hα1, hβ0] using hnm
            rw [hn_eq] at hodd
            have hc := (odd_phi_twelve_single_prime_one_zero hp hp3 hγ).1 hodd
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨p, γ, hp, hp3, hγ, hn_eq, hc⟩)))))
          · have hn_eq : n = 3 * p ^ γ := by simpa [hα0, hβ1] using hnm
            rw [hn_eq] at hodd
            have hc := (odd_phi_twelve_single_prime_zero_one hp hp3 hγ).1 hodd
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨p, γ, hp, hp3, hγ, hn_eq, hc⟩))))))
          · have hn_eq : n = 4 * p ^ γ := by rw [hnm, hα2, hβ0]; ring
            rw [hn_eq] at hodd
            have hc := (odd_phi_twelve_single_prime_two_zero hp hp3 hγ).1 hodd
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨p, γ, hp, hp3, hγ, hn_eq, hc⟩)))))))
          · have hn_eq : n = 6 * p ^ γ := by rw [hnm, hα1, hβ1]; ring
            rw [hn_eq] at hodd
            have hc := (odd_phi_twelve_single_prime_one_one hp hp3 hγ).1 hodd
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨p, γ, hp, hp3, hγ, hn_eq, hc⟩))))))))
          · have hn_eq : n = 12 * p ^ γ := by rw [hnm, hα2, hβ1]; ring
            rw [hn_eq] at hodd
            have hc := (odd_phi_twelve_single_prime_two_one hp hp3 hγ).1 hodd
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨p, γ, hp, hp3, hγ, hn_eq, hc⟩))))))))
  · rintro (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ |
      ⟨p, α, hp, hp3, hα, rfl, hcond⟩ | ⟨p, α, hp, hp3, hα, rfl, hcond⟩ |
      ⟨p, α, hp, hp3, hα, rfl, hcond⟩ | ⟨p, α, hp, hp3, hα, rfl, hcond⟩ |
      ⟨p, α, hp, hp3, hα, rfl, hcond⟩ | ⟨p, α, hp, hp3, hα, rfl, hcond⟩)
    · simpa using (odd_phi_twelve_smooth α 0).2 (Or.inl ⟨hα, rfl⟩)
    · simpa [mul_comm] using (odd_phi_twelve_smooth α 1).2 (Or.inr (Or.inl ⟨hα, rfl⟩))
    · simpa using (odd_phi_twelve_smooth 1 β).2 (Or.inr (Or.inr (Or.inl ⟨rfl, hβ⟩)))
    · simpa [show (4 : ℕ) = 2 ^ 2 by decide] using
        (odd_phi_twelve_smooth 2 β).2 (Or.inr (Or.inr (Or.inr ⟨rfl, hβ⟩)))
    · exact (odd_phi_twelve_single_prime_zero_zero hp hp3 hα).2 hcond
    · exact (odd_phi_twelve_single_prime_one_zero hp hp3 hα).2 hcond
    · exact (odd_phi_twelve_single_prime_zero_one hp hp3 hα).2 hcond
    · exact (odd_phi_twelve_single_prime_two_zero hp hp3 hα).2 hcond
    · exact (odd_phi_twelve_single_prime_one_one hp hp3 hα).2 hcond
    · exact (odd_phi_twelve_single_prime_two_one hp hp3 hα).2 hcond

end MainTheorem

section ProseErratum

/-- Counterexample at $n = 21 = 3 \cdot 7^1$ refuting the intermediate prose remark at
`main.tex` line 886 claiming that $\varphi_{12}(3 p_1^\alpha)$
is always even when $p_1 \equiv 7 \pmod{12}$: in fact $\varphi_{12}(21) = 1$ is odd. -/
theorem thm_5_2_prose_three_mul_seven_counterexample :
    ∃ (p α : ℕ), p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ p % 12 = 7 ∧
      Nat.generalizedTotient 12 (3 * p ^ α) = 1 ∧
      Odd (Nat.generalizedTotient 12 (3 * p ^ α)) := by
  refine ⟨7, 1, by decide, by decide, le_rfl, by decide, ?_, ?_⟩
  · rw [pow_one, Nat.generalizedTotient_def]
    decide
  · rw [pow_one, Nat.generalizedTotient_def]
    decide

end ProseErratum

end Papers.arxiv_2112_11725

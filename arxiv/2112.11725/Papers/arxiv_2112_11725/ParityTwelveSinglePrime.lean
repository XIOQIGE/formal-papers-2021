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

public import Papers.arxiv_2112_11725.ExplicitTwelve
public import Papers.arxiv_2112_11725.ParityEightSinglePrime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity Classification of $\varphi_{12}(n)$: Predicate and Single-Prime Cases (`arXiv:2112.11725`)

This file defines the parity classification predicate `IsOddPhiTwelveForm` for Theorem 5.2
(`\label{thm:5.2}`) of Yang–Liao–Du–Wang (`arXiv:2112.11725`) and proves the parity
characterization for all single-prime families $2^\alpha 3^\beta p^\gamma$ with $p > 3$ prime and
$\gamma \ge 1$.

## Main declarations

- `Papers.«arxiv-2112.11725».IsOddPhiTwelveForm`,
  `Papers.«arxiv-2112.11725».isOddPhiTwelveForm_def`: classification predicate matching the four
  $3$-smooth families and six single-prime families of Theorem 5.2.
- `Papers.«arxiv-2112.11725».odd_phi_twelve_single_prime_zero_zero`,
  `Papers.«arxiv-2112.11725».odd_phi_twelve_single_prime_one_zero`,
  `Papers.«arxiv-2112.11725».odd_phi_twelve_single_prime_zero_one`,
  `Papers.«arxiv-2112.11725».odd_phi_twelve_single_prime_two_zero`,
  `Papers.«arxiv-2112.11725».odd_phi_twelve_single_prime_one_one`,
  `Papers.«arxiv-2112.11725».odd_phi_twelve_single_prime_two_one`: exact parity criteria for
  $p^\gamma$, $2 p^\gamma$, $3 p^\gamma$, $4 p^\gamma$, $6 p^\gamma$, and $12 p^\gamma$.
- `Papers.«arxiv-2112.11725».even_phi_twelve_single_prime_other`: parity of
  $\varphi_{12}(2^\alpha 3^\beta p^\gamma)$ for all remaining exponent pairs
  ($\beta \ge 2$ with $\alpha \le 2$, or $\alpha \ge 3$).

## Source correspondence

- `main.tex` (`\label{sec:5}`, lines 840–988: `\label{thm:5.2}`).
-/

public section

namespace Papers.arxiv_2112_11725

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

section ParityPredicate

/-- Classification predicate characterizing positive integers $n$ for which $\varphi_{12}(n)$ is
odd, matching the four $\{2, 3\}$-smooth families and six single-prime families of Theorem 5.2 of
Yang–Liao–Du–Wang (`arXiv:2112.11725`). -/
def IsOddPhiTwelveForm (n : ℕ) : Prop :=
  (∃ α : ℕ, 4 ≤ α ∧ n = 2 ^ α) ∨
  (∃ α : ℕ, 2 ≤ α ∧ n = 3 * 2 ^ α) ∨
  (∃ β : ℕ, 2 ≤ β ∧ n = 2 * 3 ^ β) ∨
  (∃ β : ℕ, 2 ≤ β ∧ n = 4 * 3 ^ β) ∨
  (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = p ^ α ∧
    (p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23)) ∨
  (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 2 * p ^ α ∧
    (p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17)) ∨
  (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 3 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 7)) ∨
  (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 4 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 7)) ∨
  (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 6 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 7)) ∨
  (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 12 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 11))

/-- Unfolding lemma for `IsOddPhiTwelveForm`. -/
theorem isOddPhiTwelveForm_def (n : ℕ) :
    IsOddPhiTwelveForm n ↔
      (∃ α : ℕ, 4 ≤ α ∧ n = 2 ^ α) ∨
      (∃ α : ℕ, 2 ≤ α ∧ n = 3 * 2 ^ α) ∨
      (∃ β : ℕ, 2 ≤ β ∧ n = 2 * 3 ^ β) ∨
      (∃ β : ℕ, 2 ≤ β ∧ n = 4 * 3 ^ β) ∨
      (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = p ^ α ∧
        (p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23)) ∨
      (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 2 * p ^ α ∧
        (p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17)) ∨
      (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 3 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 7)) ∨
      (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 4 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 7)) ∨
      (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 6 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 7)) ∨
      (∃ p α : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ α ∧ n = 12 * p ^ α ∧ (p % 12 = 5 ∨ p % 12 = 11)) :=
  Iff.rfl

end ParityPredicate

section Helpers

private theorem odd_iff_twelve_mul_mod_eight (k : ℕ) :
    Odd k ↔ (12 * (k : ℤ)) % 8 = 4 := by
  rw [Nat.odd_iff]
  omega

private theorem even_of_eight_dvd_twelve_mul {k : ℕ} (h : (8 : ℤ) ∣ (12 * (k : ℤ))) :
    Even k := by
  rw [Nat.even_iff]
  omega

private theorem neg_one_pow_cases (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  rcases Nat.even_or_odd k with hk | hk
  · exact Or.inl hk.neg_one_pow
  · exact Or.inr hk.neg_one_pow

private theorem odd_pow_mod_eight_local {p : ℕ} (hp : Odd p) (k : ℕ) :
    p ^ k % 8 = if Even k then 1 else p % 8 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.1 hp
  have hsq : p * p % 8 = 1 := by
    have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.mul_mod, h]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hnot]
    · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hev, hsq]

private theorem int_add_emod_eight {x r : ℤ} (hx : x % 8 = r) (c : ℤ) :
    (x + c) % 8 = (r + c) % 8 := by
  rw [Int.add_emod x c 8, ← Int.emod_emod x 8, ← Int.add_emod (x % 8) c 8, hx]

private theorem five_le_prime_pow_of_three_lt {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) : 5 ≤ p ^ γ := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  calc 5 ≤ p := by omega
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ γ := Nat.pow_le_pow_right hp.pos hγ

private theorem prime_pow_totient_mod_eight_local {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : 1 ≤ c) :
    ((p ^ c).totient : ℤ) % 8 =
      if p % 8 = 1 then 0
      else if p % 8 = 5 then 4
      else if p % 8 = 3 then (if Even c then 6 else 2)
      else (if Even c then 2 else 6) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
  have hpow8 := odd_pow_mod_eight_local hpodd (c - 1)
  have hpar : Even (c - 1) ↔ Odd c := by
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.odd_add_one]
    exact Nat.not_odd_iff_even.symm
  have hr1 : p ^ (c - 1) % 8 = if Odd c then 1 else p % 8 := by simpa [hpar] using hpow8
  rw [Nat.totient_prime_pow hp hc]
  have hmod : (((p ^ (c - 1) * (p - 1) : ℕ) : ℤ) % 8) =
      (((p ^ (c - 1) % 8 : ℕ) * ((p - 1) % 8 : ℕ) : ℕ) : ℤ) % 8 := by
    have h := congrArg (fun k : ℕ ↦ (k : ℤ)) (Nat.mul_mod (p ^ (c - 1)) (p - 1) 8)
    rw [Int.natCast_emod, Int.natCast_emod] at h
    exact h
  rw [hmod, hr1]
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases Nat.even_or_odd c with hev | hodd_c
  · have hno : ¬ Odd c := Nat.not_odd_iff_even.2 hev
    simp only [hno, hev, ↓reduceIte]
    rcases hp8 with h | h | h | h
    · have hpm : (p - 1) % 8 = 0 := by omega
      rw [h, hpm]; norm_num
    · have hpm : (p - 1) % 8 = 2 := by omega
      rw [h, hpm]; norm_num
    · have hpm : (p - 1) % 8 = 4 := by omega
      rw [h, hpm]; norm_num
    · have hpm : (p - 1) % 8 = 6 := by omega
      rw [h, hpm]; norm_num
  · have hne : ¬ Even c := Nat.not_even_iff_odd.2 hodd_c
    simp only [hodd_c, hne, ↓reduceIte]
    rcases hp8 with h | h | h | h
    · have hpm : (p - 1) % 8 = 0 := by omega
      rw [h, hpm]; norm_num
    · have hpm : (p - 1) % 8 = 2 := by omega
      rw [h, hpm]; norm_num
    · have hpm : (p - 1) % 8 = 4 := by omega
      rw [h, hpm]; norm_num
    · have hpm : (p - 1) % 8 = 6 := by omega
      rw [h, hpm]; norm_num

private theorem prime_pow_totient_mod_four {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    ((p ^ γ).totient : ℤ) % 4 = if p % 4 = 1 then 0 else 2 := by
  have hp2 : p ≠ 2 := by omega
  have ht := prime_pow_totient_mod_eight_local hp hp2 hγ
  have hp_odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have h84 : ∀ z : ℤ, z % 4 = (z % 8) % 4 := fun z ↦ by omega
  rw [h84, ht]
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · have h4 : p % 4 = 1 := by omega
    simp [h, h4]
  · have h4 : p % 4 ≠ 1 := by omega
    by_cases hev : Even γ <;> simp [h, h4, hev]
  · have h4 : p % 4 = 1 := by omega
    simp [h, h4]
  · have h4 : p % 4 ≠ 1 := by omega
    by_cases hev : Even γ <;> simp [h, h4, hev]

private theorem totient_mod_eight_three_seven_shift {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) (hp4 : p % 4 = 3) (c : ℤ) (hc : c % 4 = 2) :
    (((p ^ γ).totient : ℤ) + c * (-1 : ℤ) ^ γ) % 8 =
      if p % 8 = 3 then (6 + c) % 8 else (2 + c) % 8 := by
  have ht := prime_pow_totient_mod_eight_local hp (by omega) hγ
  have h8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases Nat.even_or_odd γ with hev | hodd_γ
  · simp only [hev, ↓reduceIte, hev.neg_one_pow, mul_one] at ht ⊢
    rcases h8 with h | h
    · simp only [h, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 5 by decide, ↓reduceIte] at ht ⊢
      exact int_add_emod_eight ht c
    · simp only [h, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 3 by decide, ↓reduceIte] at ht ⊢
      exact int_add_emod_eight ht c
  · simp only [Nat.not_even_iff_odd.2 hodd_γ, ↓reduceIte, hodd_γ.neg_one_pow, mul_neg_one]
      at ht ⊢
    rcases h8 with h | h
    · simp only [h, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 5 by decide, ↓reduceIte] at ht ⊢
      rw [int_add_emod_eight ht (-c)]
      omega
    · simp only [h, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 3 by decide, ↓reduceIte] at ht ⊢
      rw [int_add_emod_eight ht (-c)]
      omega

private theorem prime_pow_twelve_stats {α β p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    (2 ^ α * 3 ^ β * p ^ γ).factorization 2 = α ∧
    (2 ^ α * 3 ^ β * p ^ γ).factorization 3 = β ∧
    (((2 ^ α * 3 ^ β * p ^ γ).primeFactors.erase 2).erase 3).image (· % 12) = {p % 12} ∧
    Ω (2 ^ α * 3 ^ β * p ^ γ) = α + β + γ ∧
    ω (2 ^ α * 3 ^ β * p ^ γ) =
      (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) + 1 ∧
    (2 ^ α * 3 ^ β * p ^ γ).totient =
      (2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient := by
  have hp2 : p ≠ 2 := by omega
  have hp3ne : p ≠ 3 := by omega
  have hp_pos : 0 < p ^ γ := pow_pos hp.pos γ
  have hnot2 : ¬ 2 ∣ p ^ γ := fun h2 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  have hnot3 : ¬ 3 ∣ p ^ γ := fun h3 ↦
    hp3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.prime_three.dvd_of_dvd_pow h3)).symm
  have h3p_pos : 0 < 3 ^ β * p ^ γ := mul_pos (pow_pos (by decide) β) hp_pos
  have h3p_not2 : ¬ 2 ∣ 3 ^ β * p ^ γ := by
    intro h2
    rcases Nat.prime_two.dvd_mul.1 h2 with h23 | h2p
    · have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h23
      omega
    · exact hnot2 h2p
  have h2a_not3 : ¬ 3 ∣ 2 ^ α := by
    intro h3
    have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
    omega
  have hfac2 : (2 ^ α * 3 ^ β * p ^ γ).factorization 2 = α := by
    rw [mul_assoc, Nat.factorization_mul (pow_ne_zero α (by decide)) h3p_pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h3p_not2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hfac3 : (2 ^ α * 3 ^ β * p ^ γ).factorization 3 = β := by
    rw [mul_assoc, Nat.factorization_mul (pow_ne_zero α (by decide)) h3p_pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h2a_not3, zero_add,
      Nat.factorization_mul (pow_ne_zero β (by decide)) hp_pos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot3, add_zero,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hpf_p : (p ^ γ).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  have hR : (((2 ^ α * 3 ^ β * p ^ γ).primeFactors.erase 2).erase 3).image (· % 12) =
      {p % 12} := by
    rw [primeFactors_erase_two_three_of_mul hp_pos hnot2 hnot3, hpf_p, Finset.image_singleton]
  have hOm : Ω (2 ^ α * 3 ^ β * p ^ γ) = α + β + γ := by
    rw [cardFactors_mul (mul_ne_zero (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide)))
        hp_pos.ne',
      cardFactors_mul (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide)),
      cardFactors_apply_prime_pow Nat.prime_two,
      cardFactors_apply_prime_pow Nat.prime_three,
      cardFactors_apply_prime_pow hp]
  have hdisj : Disjoint ((2 ^ α).primeFactors ∪ (3 ^ β).primeFactors) (p ^ γ).primeFactors := by
    rw [hpf_p, Finset.disjoint_singleton_right]
    intro hmem
    rcases Finset.mem_union.1 hmem with h2 | h3
    · have h2d := Nat.dvd_of_mem_primeFactors h2
      have : p ∣ 2 := hp.dvd_of_dvd_pow h2d
      exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
    · have h3d := Nat.dvd_of_mem_primeFactors h3
      have : p ∣ 3 := hp.dvd_of_dvd_pow h3d
      exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  have hom : ω (2 ^ α * 3 ^ β * p ^ γ) =
      (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) + 1 := by
    rw [cardDistinctFactors_eq_card_primeFactors,
      Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide)))
        hp_pos.ne',
      Nat.primeFactors_mul (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide)),
      Finset.card_union_of_disjoint hdisj, hpf_p, Finset.card_singleton]
    have hdisj23 : Disjoint (2 ^ α).primeFactors (3 ^ β).primeFactors :=
      ((by decide : Nat.Coprime 2 3).pow α β).disjoint_primeFactors
    rw [Finset.card_union_of_disjoint hdisj23]
    rcases Nat.eq_zero_or_pos α with rfl | hα <;> rcases Nat.eq_zero_or_pos β with rfl | hβ
    · simp
    · simp [hβ, Nat.primeFactors_pow 3 hβ.ne', Nat.prime_three.primeFactors]
    · simp [hα, Nat.primeFactors_pow 2 hα.ne', Nat.prime_two.primeFactors]
    · simp [hα, hβ, Nat.primeFactors_pow 2 hα.ne', Nat.primeFactors_pow 3 hβ.ne',
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  have htot : (2 ^ α * 3 ^ β * p ^ γ).totient =
      (2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient := by
    have h23 : (2 ^ α).Coprime (3 ^ β) := (by decide : Nat.Coprime 2 3).pow α β
    have h2p : (2 ^ α).Coprime (p ^ γ) :=
      (Nat.prime_two.coprime_iff_not_dvd.2 (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_two hp).1 h2).symm)).pow α γ
    have h3p : (3 ^ β).Coprime (p ^ γ) :=
      (Nat.prime_three.coprime_iff_not_dvd.2 (fun h3 ↦ hp3ne ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_three hp).1 h3).symm)).pow β γ
    rw [Nat.totient_mul (h2p.mul_left h3p), Nat.totient_mul h23]
  exact ⟨hfac2, hfac3, hR, hOm, hom, htot⟩

private theorem single_prime_mod_twelve_cases {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have hp2 : p ≠ 2 := by omega
  have hp3ne : p ≠ 3 := by omega
  have h2 : ¬ 2 ∣ p := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
  have h3 : ¬ 3 ∣ p := fun h ↦ hp3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  omega

private theorem single_prime_nonempty_erase {α β p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) : (((2 ^ α * 3 ^ β * p ^ γ).primeFactors.erase 2).erase 3).Nonempty := by
  have hnot2 : ¬ 2 ∣ p ^ γ := fun h2 ↦
    (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  have hnot3 : ¬ 3 ∣ p ^ γ := fun h3 ↦
    (by omega : p ≠ 3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.prime_three.dvd_of_dvd_pow h3)).symm
  rw [primeFactors_erase_two_three_of_mul (pow_pos hp.pos γ) hnot2 hnot3,
    Nat.primeFactors_pow p (by omega), hp.primeFactors]
  exact Finset.singleton_nonempty p

private theorem singleton_eq_seven_pair_iff (r : ℕ) :
    (({r} : Finset ℕ) = {7, 11} ∨ ({r} : Finset ℕ) = {7}) ↔ r = 7 := by
  constructor
  · rintro (h | h)
    · have h7 : 7 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      have h11 : 11 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      simp only [Finset.mem_singleton] at h7 h11
      omega
    · have h7 : 7 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      exact (Finset.mem_singleton.1 h7).symm
  · rintro rfl
    exact Or.inr rfl

private theorem singleton_eq_seven_eleven_iff (r : ℕ) :
    (({r} : Finset ℕ) = {7, 11} ∨ ({r} : Finset ℕ) = {7} ∨ ({r} : Finset ℕ) = {11}) ↔
      r = 7 ∨ r = 11 := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl ((singleton_eq_seven_pair_iff r).1 (Or.inl h))
    · exact Or.inl ((singleton_eq_seven_pair_iff r).1 (Or.inr h))
    · have h11 : 11 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      exact Or.inr (Finset.mem_singleton.1 h11).symm
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem singleton_eq_five_pair_iff (r : ℕ) :
    (({r} : Finset ℕ) = {5, 11} ∨ ({r} : Finset ℕ) = {5}) ↔ r = 5 := by
  constructor
  · rintro (h | h)
    · have h5 : 5 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      have h11 : 11 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      simp only [Finset.mem_singleton] at h5 h11
      omega
    · have h5 : 5 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      exact (Finset.mem_singleton.1 h5).symm
  · rintro rfl
    exact Or.inr rfl

private theorem singleton_eq_five_eleven_iff (r : ℕ) :
    (({r} : Finset ℕ) = {5, 11} ∨ ({r} : Finset ℕ) = {5} ∨ ({r} : Finset ℕ) = {11}) ↔
      r = 5 ∨ r = 11 := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl ((singleton_eq_five_pair_iff r).1 (Or.inl h))
    · exact Or.inl ((singleton_eq_five_pair_iff r).1 (Or.inr h))
    · have h11 : 11 ∈ ({r} : Finset ℕ) := by rw [h]; simp
      exact Or.inr (Finset.mem_singleton.1 h11).symm
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem singleton_eq_eleven_iff (r : ℕ) :
    (({r} : Finset ℕ) = {11}) ↔ r = 11 := by
  constructor
  · intro h
    have h11 : 11 ∈ ({r} : Finset ℕ) := by rw [h]; simp
    exact (Finset.mem_singleton.1 h11).symm
  · rintro rfl; rfl

private theorem ratCast_generalizedTotient_twelve_single_prime {α β p γ : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hγ : 1 ≤ γ) (hn : 12 < 2 ^ α * 3 ^ β * p ^ γ) :
    (Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℚ) =
      if (α = 0 ∨ α = 1) ∧ β = 0 ∧ p % 12 = 7 then
        ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 +
          ((-1 : ℚ) ^ (α + β + γ) * (2 : ℚ) ^ ((if 0 < α then 1 else 0) +
            (if 0 < β then 1 else 0) + 1 - α)) / 4
      else if (α = 0 ∨ α = 1) ∧ 2 ≤ β ∧ (p % 12 = 7 ∨ p % 12 = 11) then
        ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 +
          ((-1 : ℚ) ^ (α + β + γ + 1) * (2 : ℚ) ^ ((if 0 < α then 1 else 0) +
            (if 0 < β then 1 else 0) + 1 - α)) / 4
      else if (α ≤ 2 ∧ β ≤ 1 ∧ p % 12 = 5) ∨
          ((α = 0 ∨ α = 1) ∧ β = 1 ∧ p % 12 = 11) ∨ (α = 2 ∧ β ≤ 1 ∧ p % 12 = 11) then
        ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 +
          ((-1 : ℚ) ^ (α + β + γ + (α + 1) / 2) *
            (2 : ℚ) ^ ((if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) + 1 -
              (α + 1) / 2 - β)) / 6
      else if 3 ≤ α ∧ β ≤ 1 ∧ (p % 12 = 5 ∨ p % 12 = 11) then
        ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 +
          ((-1 : ℚ) ^ (α + β + γ) * (2 : ℚ) ^ ((if 0 < α then 1 else 0) +
            (if 0 < β then 1 else 0) + 1 - β)) / 6
      else if α = 0 ∧ β = 0 ∧ p % 12 = 11 then
        ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 +
          5 * ((-1 : ℚ) ^ (α + β + γ) * (2 : ℚ) ^ ((if 0 < α then 1 else 0) +
            (if 0 < β then 1 else 0) + 1)) / 12
      else if α = 1 ∧ β = 0 ∧ p % 12 = 11 then
        ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 +
          ((-1 : ℚ) ^ (α + β + γ) * (2 : ℚ) ^ ((if 0 < α then 1 else 0) +
            (if 0 < β then 1 else 0) + 1 - 1)) / 12
      else
        ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 := by
  obtain ⟨hfac2, hfac3, hR, hOm, hom, htot⟩ :=
    prime_pow_twelve_stats (α := α) (β := β) hp hp3 hγ
  have hmain := ratCast_generalizedTotient_twelve_eq hn (single_prime_nonempty_erase hp hp3 hγ)
  dsimp only at hmain
  rw [hfac2, hfac3, hR, hOm, hom, htot] at hmain
  simp only [singleton_eq_seven_eleven_iff, singleton_eq_five_eleven_iff] at hmain
  simp only [singleton_eq_seven_pair_iff, singleton_eq_five_pair_iff,
    singleton_eq_eleven_iff] at hmain
  exact hmain

private theorem odd_phi_twelve_of_two_totient {N p γ k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ)
    (hform : (Nat.generalizedTotient 12 N : ℚ) =
      if p % 12 = 5 ∨ p % 12 = 11 then ((p ^ γ).totient : ℚ) / 6 + (-1 : ℚ) ^ k / 3
      else ((p ^ γ).totient : ℚ) / 6) :
    Odd (Nat.generalizedTotient 12 N) ↔ p % 12 = 5 ∨ p % 12 = 7 := by
  have ht4 := prime_pow_totient_mod_four hp hp3 hγ
  have hp12 := single_prime_mod_twelve_cases hp hp3
  rw [odd_iff_twelve_mul_mod_eight]
  rcases hp12 with h | h | h | h
  · have hno : ¬ (p % 12 = 5 ∨ p % 12 = 11) := by omega
    rw [ite_eq_right hno] at hform
    have h12z : (12 * Nat.generalizedTotient 12 N : ℤ) = 2 * ((p ^ γ).totient : ℤ) := by
      have hq : ((12 * Nat.generalizedTotient 12 N : ℤ) : ℚ) =
          ((2 * ((p ^ γ).totient : ℤ) : ℤ) : ℚ) := by
        push_cast [hform]; ring
      exact_mod_cast hq
    have hp4 : p % 4 = 1 := by omega
    simp only [hp4, ↓reduceIte] at ht4
    rw [h12z]; omega
  · have hyes : p % 12 = 5 ∨ p % 12 = 11 := Or.inl h
    rw [ite_eq_left hyes] at hform
    have h12z : (12 * Nat.generalizedTotient 12 N : ℤ) =
        2 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ k := by
      have hq : ((12 * Nat.generalizedTotient 12 N : ℤ) : ℚ) =
          ((2 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ k : ℤ) : ℚ) := by
        push_cast [hform]; ring
      exact_mod_cast hq
    have hp4 : p % 4 = 1 := by omega
    simp only [hp4, ↓reduceIte] at ht4
    rcases neg_one_pow_cases k with hs | hs <;> rw [h12z, hs] <;> omega
  · have hno : ¬ (p % 12 = 5 ∨ p % 12 = 11) := by omega
    rw [ite_eq_right hno] at hform
    have h12z : (12 * Nat.generalizedTotient 12 N : ℤ) = 2 * ((p ^ γ).totient : ℤ) := by
      have hq : ((12 * Nat.generalizedTotient 12 N : ℤ) : ℚ) =
          ((2 * ((p ^ γ).totient : ℤ) : ℤ) : ℚ) := by
        push_cast [hform]; ring
      exact_mod_cast hq
    have hp4 : p % 4 = 3 := by omega
    simp only [hp4, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at ht4
    rw [h12z]; omega
  · have hyes : p % 12 = 5 ∨ p % 12 = 11 := Or.inr h
    rw [ite_eq_left hyes] at hform
    have h12z : (12 * Nat.generalizedTotient 12 N : ℤ) =
        2 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ k := by
      have hq : ((12 * Nat.generalizedTotient 12 N : ℤ) : ℚ) =
          ((2 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ k : ℤ) : ℚ) := by
        push_cast [hform]; ring
      exact_mod_cast hq
    have hp4 : p % 4 = 3 := by omega
    simp only [hp4, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at ht4
    rcases neg_one_pow_cases k with hs | hs <;> rw [h12z, hs] <;> omega

end Helpers

section SinglePrimeCases

/-- Parity criterion for $\varphi_{12}(p^\gamma)$ ($p > 3$ prime, $\gamma \ge 1$):
$\varphi_{12}(p^\gamma)$ is odd if and only if $p \equiv 13, 17, 19, 23 \pmod{24}$. -/
theorem odd_phi_twelve_single_prime_zero_zero {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    Odd (Nat.generalizedTotient 12 (p ^ γ)) ↔
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  by_cases hn12 : p ^ γ ≤ 12
  · have hlt : p ^ γ < 12 := by
      rcases eq_or_lt_of_le hn12 with h12 | hlt
      · have hdvd : p ∣ 12 := h12 ▸ dvd_pow_self p (by omega)
        have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hdvd
        interval_cases p <;> first
          | exact absurd hp (by decide)
          | exact absurd hdvd (by decide)
      · exact hlt
    rw [Nat.generalizedTotient_eq_zero_of_lt hlt]
    have hp12 : p ≤ 12 := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ γ := Nat.pow_le_pow_right hp.pos hγ
        _ ≤ 12 := hn12
    have hfalse : ¬ (p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23) := by omega
    simp [hfalse]
  · have hn : 12 < 2 ^ 0 * 3 ^ 0 * p ^ γ := by simpa using not_le.1 hn12
    have hmain := ratCast_generalizedTotient_twelve_single_prime (α := 0) (β := 0) hp hp3 hγ hn
    rw [show (2 ^ 0 : ℕ).totient = 1 by decide, show (3 ^ 0 : ℕ).totient = 1 by decide] at hmain
    have htmod := prime_pow_totient_mod_eight_local hp (by omega) hγ
    have hp12 := single_prime_mod_twelve_cases hp hp3
    rw [odd_iff_twelve_mul_mod_eight]
    rcases hp12 with h | h | h | h
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) = ((p ^ γ).totient : ℤ) := by
        have hq : ((12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) : ℚ) =
            ((p ^ γ).totient : ℚ) := by
          push_cast [hmain]; ring
        exact_mod_cast hq
      have hp24 : p % 24 = 1 ∨ p % 24 = 13 := by omega
      rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 1 := by omega
        simp only [hp8, ↓reduceIte] at htmod
        rw [h12z]; omega
      · have hp8 : p % 8 = 5 := by omega
        simp only [hp8, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at htmod
        rw [h12z]; omega
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) =
          ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ γ := by
        have hq : ((12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) : ℚ) =
            (((p ^ γ).totient + 4 * (-1 : ℤ) ^ γ : ℤ) : ℚ) := by
          push_cast [hmain]; ring
        exact_mod_cast hq
      have hp24 : p % 24 = 5 ∨ p % 24 = 17 := by omega
      rcases neg_one_pow_cases γ with hs | hs <;> rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 5 := by omega
        simp only [hp8, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
      · have hp8 : p % 8 = 1 := by omega
        simp only [hp8, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
      · have hp8 : p % 8 = 5 := by omega
        simp only [hp8, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
      · have hp8 : p % 8 = 1 := by omega
        simp only [hp8, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) =
          ((p ^ γ).totient : ℤ) + 6 * (-1 : ℤ) ^ γ := by
        have hq : ((12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) : ℚ) =
            (((p ^ γ).totient + 6 * (-1 : ℤ) ^ γ : ℤ) : ℚ) := by
          push_cast [hmain]; ring
        exact_mod_cast hq
      have hsh := totient_mod_eight_three_seven_shift hp hp3 hγ (by omega) 6 (by decide)
      rw [h12z, hsh]
      have hp24 : p % 24 = 7 ∨ p % 24 = 19 := by omega
      rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 7 := by omega
        simp only [hp8, show (7 : ℕ) ≠ 3 by decide, ↓reduceIte]
        omega
      · have hp8 : p % 8 = 3 := by omega
        simp only [hp8, ↓reduceIte]
        omega
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) =
          ((p ^ γ).totient : ℤ) + 10 * (-1 : ℤ) ^ γ := by
        have hq : ((12 * Nat.generalizedTotient 12 (p ^ γ) : ℤ) : ℚ) =
            (((p ^ γ).totient + 10 * (-1 : ℤ) ^ γ : ℤ) : ℚ) := by
          push_cast [hmain]; ring
        exact_mod_cast hq
      have hsh := totient_mod_eight_three_seven_shift hp hp3 hγ (by omega) 10 (by decide)
      rw [h12z, hsh]
      have hp24 : p % 24 = 11 ∨ p % 24 = 23 := by omega
      rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 3 := by omega
        simp only [hp8, ↓reduceIte]
        omega
      · have hp8 : p % 8 = 7 := by omega
        simp only [hp8, show (7 : ℕ) ≠ 3 by decide, ↓reduceIte]
        omega

/-- Parity criterion for $\varphi_{12}(2 p^\gamma)$ ($p > 3$ prime, $\gamma \ge 1$):
$\varphi_{12}(2 p^\gamma)$ is odd if and only if $p \equiv 7, 11, 13, 17 \pmod{24}$. -/
theorem odd_phi_twelve_single_prime_one_zero {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    Odd (Nat.generalizedTotient 12 (2 * p ^ γ)) ↔
      p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 := by
  by_cases hn12 : 2 * p ^ γ ≤ 12
  · have hlt : 2 * p ^ γ < 12 := by
      have hodd : Odd (p ^ γ) := (hp.odd_of_ne_two (by omega)).pow
      have hodd2 : p ^ γ % 2 = 1 := Nat.odd_iff.1 hodd
      omega
    rw [Nat.generalizedTotient_eq_zero_of_lt hlt]
    have hp6 : p ≤ 6 := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ γ := Nat.pow_le_pow_right hp.pos hγ
        _ ≤ 6 := by omega
    have hfalse : ¬ (p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17) := by omega
    simp [hfalse]
  · have hn : 12 < 2 ^ 1 * 3 ^ 0 * p ^ γ := by
      simpa [pow_one, pow_zero, mul_one] using not_le.1 hn12
    have hmain := ratCast_generalizedTotient_twelve_single_prime (α := 1) (β := 0) hp hp3 hγ hn
    rw [show (2 ^ 1 : ℕ).totient = 1 by decide, show (3 ^ 0 : ℕ).totient = 1 by decide] at hmain
    have htmod := prime_pow_totient_mod_eight_local hp (by omega) hγ
    have hp12 := single_prime_mod_twelve_cases hp hp3
    rw [odd_iff_twelve_mul_mod_eight]
    rcases hp12 with h | h | h | h
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) =
          ((p ^ γ).totient : ℤ) := by
        have hq : ((12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) : ℚ) =
            ((p ^ γ).totient : ℚ) := by
          push_cast [hmain]; ring
        exact_mod_cast hq
      have hp24 : p % 24 = 1 ∨ p % 24 = 13 := by omega
      rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 1 := by omega
        simp only [hp8, ↓reduceIte] at htmod
        rw [h12z]; omega
      · have hp8 : p % 8 = 5 := by omega
        simp only [hp8, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at htmod
        rw [h12z]; omega
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) =
          ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ γ := by
        have hq : ((12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) : ℚ) =
            (((p ^ γ).totient + 4 * (-1 : ℤ) ^ γ : ℤ) : ℚ) := by
          push_cast [hmain]
          simp only [pow_add, pow_one]
          ring
        exact_mod_cast hq
      have hp24 : p % 24 = 5 ∨ p % 24 = 17 := by omega
      rcases neg_one_pow_cases γ with hs | hs <;> rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 5 := by omega
        simp only [hp8, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
      · have hp8 : p % 8 = 1 := by omega
        simp only [hp8, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
      · have hp8 : p % 8 = 5 := by omega
        simp only [hp8, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
      · have hp8 : p % 8 = 1 := by omega
        simp only [hp8, ↓reduceIte] at htmod
        rw [h12z, hs]; omega
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) =
          ((p ^ γ).totient : ℤ) + (-6) * (-1 : ℤ) ^ γ := by
        have hq : ((12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) : ℚ) =
            (((p ^ γ).totient + (-6) * (-1 : ℤ) ^ γ : ℤ) : ℚ) := by
          push_cast [hmain]
          simp only [pow_add, pow_one]
          ring
        exact_mod_cast hq
      have hsh := totient_mod_eight_three_seven_shift hp hp3 hγ (by omega) (-6) (by decide)
      rw [h12z, hsh]
      have hp24 : p % 24 = 7 ∨ p % 24 = 19 := by omega
      rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 7 := by omega
        simp only [hp8, show (7 : ℕ) ≠ 3 by decide, ↓reduceIte]
        omega
      · have hp8 : p % 8 = 3 := by omega
        simp only [hp8, ↓reduceIte]
        omega
    · rw [h] at hmain; norm_num at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) =
          ((p ^ γ).totient : ℤ) + (-2) * (-1 : ℤ) ^ γ := by
        have hq : ((12 * Nat.generalizedTotient 12 (2 * p ^ γ) : ℤ) : ℚ) =
            (((p ^ γ).totient + (-2) * (-1 : ℤ) ^ γ : ℤ) : ℚ) := by
          push_cast [hmain]
          simp only [pow_add, pow_one]
          ring
        exact_mod_cast hq
      have hsh := totient_mod_eight_three_seven_shift hp hp3 hγ (by omega) (-2) (by decide)
      rw [h12z, hsh]
      have hp24 : p % 24 = 11 ∨ p % 24 = 23 := by omega
      rcases hp24 with h24 | h24
      · have hp8 : p % 8 = 3 := by omega
        simp only [hp8, ↓reduceIte]
        omega
      · have hp8 : p % 8 = 7 := by omega
        simp only [hp8, show (7 : ℕ) ≠ 3 by decide, ↓reduceIte]
        omega

/-- Parity criterion for $\varphi_{12}(3 p^\gamma)$ ($p > 3$ prime, $\gamma \ge 1$):
$\varphi_{12}(3 p^\gamma)$ is odd if and only if $p \equiv 5, 7 \pmod{12}$. -/
theorem odd_phi_twelve_single_prime_zero_one {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    Odd (Nat.generalizedTotient 12 (3 * p ^ γ)) ↔ p % 12 = 5 ∨ p % 12 = 7 := by
  have hn : 12 < 2 ^ 0 * 3 ^ 1 * p ^ γ := by
    have hp5 := five_le_prime_pow_of_three_lt hp hp3 hγ
    norm_num; omega
  have hmain := ratCast_generalizedTotient_twelve_single_prime (α := 0) (β := 1) hp hp3 hγ hn
  rw [show (2 ^ 0 : ℕ).totient = 1 by decide, show (3 ^ 1 : ℕ).totient = 2 by decide] at hmain
  refine odd_phi_twelve_of_two_totient (k := 1 + γ) hp hp3 hγ ?_
  rcases single_prime_mod_twelve_cases hp hp3 with h | h | h | h <;> rw [h] at hmain ⊢ <;>
    norm_num at hmain ⊢ <;> rw [hmain] <;> ring

/-- Parity criterion for $\varphi_{12}(4 p^\gamma)$ ($p > 3$ prime, $\gamma \ge 1$):
$\varphi_{12}(4 p^\gamma)$ is odd if and only if $p \equiv 5, 7 \pmod{12}$. -/
theorem odd_phi_twelve_single_prime_two_zero {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    Odd (Nat.generalizedTotient 12 (4 * p ^ γ)) ↔ p % 12 = 5 ∨ p % 12 = 7 := by
  have hn : 12 < 2 ^ 2 * 3 ^ 0 * p ^ γ := by
    have hp5 := five_le_prime_pow_of_three_lt hp hp3 hγ
    norm_num; omega
  have hmain := ratCast_generalizedTotient_twelve_single_prime (α := 2) (β := 0) hp hp3 hγ hn
  rw [show (2 ^ 2 : ℕ).totient = 2 by decide, show (3 ^ 0 : ℕ).totient = 1 by decide] at hmain
  refine odd_phi_twelve_of_two_totient (k := 2 + γ + 1) hp hp3 hγ ?_
  rcases single_prime_mod_twelve_cases hp hp3 with h | h | h | h <;> rw [h] at hmain ⊢ <;>
    norm_num at hmain ⊢ <;> rw [hmain] <;> ring

/-- Parity criterion for $\varphi_{12}(6 p^\gamma)$ ($p > 3$ prime, $\gamma \ge 1$):
$\varphi_{12}(6 p^\gamma)$ is odd if and only if $p \equiv 5, 7 \pmod{12}$. -/
theorem odd_phi_twelve_single_prime_one_one {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    Odd (Nat.generalizedTotient 12 (6 * p ^ γ)) ↔ p % 12 = 5 ∨ p % 12 = 7 := by
  have hn : 12 < 2 ^ 1 * 3 ^ 1 * p ^ γ := by
    have hp5 := five_le_prime_pow_of_three_lt hp hp3 hγ
    norm_num; omega
  have hmain := ratCast_generalizedTotient_twelve_single_prime (α := 1) (β := 1) hp hp3 hγ hn
  rw [show (2 ^ 1 : ℕ).totient = 1 by decide, show (3 ^ 1 : ℕ).totient = 2 by decide] at hmain
  refine odd_phi_twelve_of_two_totient (k := 2 + γ + 1) hp hp3 hγ ?_
  rcases single_prime_mod_twelve_cases hp hp3 with h | h | h | h <;> rw [h] at hmain ⊢ <;>
    norm_num at hmain ⊢ <;> rw [hmain] <;> ring

/-- Parity criterion for $\varphi_{12}(12 p^\gamma)$ ($p > 3$ prime, $\gamma \ge 1$):
$\varphi_{12}(12 p^\gamma)$ is odd if and only if $p \equiv 5, 11 \pmod{12}$. -/
theorem odd_phi_twelve_single_prime_two_one {p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) :
    Odd (Nat.generalizedTotient 12 (12 * p ^ γ)) ↔ p % 12 = 5 ∨ p % 12 = 11 := by
  have hn : 12 < 2 ^ 2 * 3 ^ 1 * p ^ γ := by
    have hp5 := five_le_prime_pow_of_three_lt hp hp3 hγ
    norm_num; omega
  have hmain := ratCast_generalizedTotient_twelve_single_prime (α := 2) (β := 1) hp hp3 hγ hn
  rw [show (2 ^ 2 : ℕ).totient = 2 by decide, show (3 ^ 1 : ℕ).totient = 2 by decide] at hmain
  have h2dvd : (2 : ℤ) ∣ ((p ^ γ).totient : ℤ) := by
    rw [Nat.totient_prime_pow hp hγ]
    have hp_odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
    exact_mod_cast dvd_mul_of_dvd_right (by omega : 2 ∣ p - 1) (p ^ (γ - 1))
  have h8dvd : (8 : ℤ) ∣ 4 * ((p ^ γ).totient : ℤ) := by
    rcases h2dvd with ⟨t, ht⟩
    exact ⟨t, by rw [ht]; ring⟩
  have hp12 := single_prime_mod_twelve_cases hp hp3
  rw [odd_iff_twelve_mul_mod_eight]
  rcases hp12 with h | h | h | h
  · rw [h] at hmain; norm_num at hmain
    have h12z : (12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) =
        4 * ((p ^ γ).totient : ℤ) := by
      have hq : ((12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) : ℚ) =
          ((4 * ((p ^ γ).totient : ℤ) : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    rw [h12z]; omega
  · rw [h] at hmain; norm_num at hmain
    have h12z : (12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) =
        4 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ (3 + γ + 1) := by
      have hq : ((12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) : ℚ) =
          ((4 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ (3 + γ + 1) : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    rcases neg_one_pow_cases (3 + γ + 1) with hs | hs <;> rw [h12z, hs] <;> omega
  · rw [h] at hmain; norm_num at hmain
    have h12z : (12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) =
        4 * ((p ^ γ).totient : ℤ) := by
      have hq : ((12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) : ℚ) =
          ((4 * ((p ^ γ).totient : ℤ) : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    rw [h12z]; omega
  · rw [h] at hmain; norm_num at hmain
    have h12z : (12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) =
        4 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ (3 + γ + 1) := by
      have hq : ((12 * Nat.generalizedTotient 12 (12 * p ^ γ) : ℤ) : ℚ) =
          ((4 * ((p ^ γ).totient : ℤ) + 4 * (-1 : ℤ) ^ (3 + γ + 1) : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    rcases neg_one_pow_cases (3 + γ + 1) with hs | hs <;> rw [h12z, hs] <;> omega

/-- Parity of $\varphi_{12}(2^\alpha 3^\beta p^\gamma)$ ($p > 3$ prime, $\gamma \ge 1$) for all
remaining exponent pairs ($\beta \ge 2$ with $\alpha \le 2$, or $\alpha \ge 3$). -/
theorem even_phi_twelve_single_prime_other {α β p γ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hγ : 1 ≤ γ) (hcase : (2 ≤ β ∧ α ≤ 2) ∨ 3 ≤ α) :
    Even (Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ)) := by
  have hn : 12 < 2 ^ α * 3 ^ β * p ^ γ := by
    have hp5 := five_le_prime_pow_of_three_lt hp hp3 hγ
    have h2 : 1 ≤ 2 ^ α := pow_pos (by decide : 0 < 2) α
    have h3 : 1 ≤ 3 ^ β := pow_pos (by decide : 0 < 3) β
    rcases hcase with ⟨hβ, _⟩ | hα
    · have h9 : 9 ≤ 3 ^ β := calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ β := Nat.pow_le_pow_right (by decide : 0 < 3) hβ
      calc 12 < 1 * 9 * 5 := by decide
        _ ≤ 2 ^ α * 3 ^ β * p ^ γ := Nat.mul_le_mul (Nat.mul_le_mul h2 h9) hp5
    · have h8 : 8 ≤ 2 ^ α := calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by decide : 0 < 2) hα
      calc 12 < 8 * 1 * 5 := by decide
        _ ≤ 2 ^ α * 3 ^ β * p ^ γ := Nat.mul_le_mul (Nat.mul_le_mul h8 h3) hp5
  have hmain := ratCast_generalizedTotient_twelve_single_prime (α := α) (β := β) hp hp3 hγ hn
  have ht4 := prime_pow_totient_mod_four hp hp3 hγ
  have h2dvd : 2 ∣ (p ^ γ).totient := by
    rw [Nat.totient_prime_pow hp hγ]
    have hp_odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p - 1) (p ^ (γ - 1))
  refine even_of_eight_dvd_twelve_mul ?_
  rcases hcase with ⟨hβ2, hα2⟩ | hα3
  · have h3tot : (3 ^ β).totient = 2 * 3 ^ (β - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_three (by omega)]; ring
    have h3tot_z : ((3 ^ β).totient : ℤ) = 2 * (3 ^ (β - 1) : ℤ) := by exact_mod_cast h3tot
    have h3odd : (3 ^ (β - 1) : ℤ) % 2 = 1 := by
      have ho : Odd (3 ^ (β - 1)) := Odd.pow (by decide)
      exact_mod_cast Nat.odd_iff.1 ho
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (3 ^ (β - 1) : ℤ) = 2 * s + 1 :=
      ⟨(3 ^ (β - 1) : ℤ) / 2, by omega⟩
    rcases eq_or_lt_of_le hα2 with rfl | hα01
    · have hmain_eq : (Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ β * p ^ γ) : ℚ) =
          ((2 ^ 2).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) / 12 := by
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hmain
        exact hmain
      have h2tot : (2 ^ 2).totient = 2 := by decide
      have h8tot : (8 : ℤ) ∣ ((2 ^ 2).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) := by
        rw [h2tot, h3tot]
        rcases h2dvd with ⟨t, ht⟩
        exact ⟨3 ^ (β - 1) * t, by push_cast [ht]; ring⟩
      have h12z : (12 * Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ β * p ^ γ) : ℤ) =
          (((2 ^ 2).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) : ℤ) := by
        have hq : ((12 * Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ β * p ^ γ) : ℤ) : ℚ) =
            (((2 ^ 2).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) : ℚ) := by
          rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hmain_eq]
          push_cast
          ring
        exact_mod_cast hq
      rw [h12z]; exact h8tot
    · have hα01' : α = 0 ∨ α = 1 := by omega
      have h2tot : (2 ^ α).totient = 1 := by rcases hα01' with rfl | rfl <;> simp
      rw [ite_eq_right (by omega)] at hmain
      by_cases hc2 : (α = 0 ∨ α = 1) ∧ 2 ≤ β ∧ (p % 12 = 7 ∨ p % 12 = 11)
      · rw [ite_eq_left hc2] at hmain
        have hexp : (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) + 1 - α = 2 := by
          rcases hα01' with rfl | rfl <;> simp [show 0 < β by omega]
        rw [hexp] at hmain
        have hp4 : p % 4 = 3 := by rcases hc2 with ⟨_, _, h7 | h11⟩ <;> omega
        simp only [hp4, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at ht4
        obtain ⟨k, hk⟩ : ∃ k : ℤ, ((p ^ γ).totient : ℤ) = 4 * k + 2 :=
          ⟨((p ^ γ).totient : ℤ) / 4, by omega⟩
        have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) =
            ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) +
              12 * (-1 : ℤ) ^ (α + β + γ + 1) := by
          have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) : ℚ) =
              ((((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) : ℤ) +
                12 * (-1 : ℤ) ^ (α + β + γ + 1) : ℚ) := by
            push_cast; rw [hmain]; push_cast; ring
          exact_mod_cast hq
        rw [h12z, Nat.cast_mul, Nat.cast_mul, h2tot, Nat.cast_one, one_mul, h3tot_z, hs, hk]
        rcases neg_one_pow_cases (α + β + γ + 1) with hpos | hneg
        · rw [hpos]; exact ⟨2 * s * k + s + k + 2, by ring⟩
        · rw [hneg]; exact ⟨2 * s * k + s + k - 1, by ring⟩
      · rw [ite_eq_right hc2, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)] at hmain
        have hp12 := single_prime_mod_twelve_cases hp hp3
        have hp4 : p % 4 = 1 := by
          rcases hp12 with h | h | h | h
          · omega
          · omega
          · exfalso; exact hc2 ⟨hα01', hβ2, Or.inl h⟩
          · exfalso; exact hc2 ⟨hα01', hβ2, Or.inr h⟩
        simp only [hp4, ↓reduceIte] at ht4
        obtain ⟨k, hk⟩ : ∃ k : ℤ, ((p ^ γ).totient : ℤ) = 4 * k :=
          ⟨((p ^ γ).totient : ℤ) / 4, by omega⟩
        have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) =
            ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) := by
          have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) : ℚ) =
              (((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) : ℚ) := by
            push_cast; rw [hmain]; push_cast; ring
          exact_mod_cast hq
        rw [h12z, Nat.cast_mul, Nat.cast_mul, h2tot, Nat.cast_one, one_mul, h3tot_z, hk]
        exact ⟨3 ^ (β - 1) * k, by ring⟩
  · have h2tot : 4 ∣ (2 ^ α).totient := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega), show 2 - 1 = 1 by decide, mul_one,
        show (4 : ℕ) = 2 ^ 2 by decide]
      exact Nat.pow_dvd_pow 2 (by omega)
    have h8tot : 8 ∣ (2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient := by
      rcases mul_dvd_mul h2tot h2dvd with ⟨k, hk⟩
      exact ⟨(3 ^ β).totient * k, by
        calc (2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient
            = (2 ^ α).totient * (p ^ γ).totient * (3 ^ β).totient := by ring
          _ = 4 * 2 * k * (3 ^ β).totient := by rw [hk]
          _ = 8 * ((3 ^ β).totient * k) := by ring⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hmain
    by_cases hc4 : 3 ≤ α ∧ β ≤ 1 ∧ (p % 12 = 5 ∨ p % 12 = 11)
    · rw [ite_eq_left hc4] at hmain
      have hexp : (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) + 1 - β = 2 := by
        rcases show β = 0 ∨ β = 1 by omega with rfl | rfl <;> simp [show 0 < α by omega]
      rw [hexp] at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) =
          ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) +
            8 * (-1 : ℤ) ^ (α + β + γ) := by
        have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) : ℚ) =
            ((((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) : ℤ) +
              8 * (-1 : ℤ) ^ (α + β + γ) : ℚ) := by
          push_cast; rw [hmain]; push_cast; ring
        exact_mod_cast hq
      rw [h12z]
      exact dvd_add (by exact_mod_cast h8tot) (dvd_mul_right 8 _)
    · rw [ite_eq_right hc4, ite_eq_right (by omega), ite_eq_right (by omega)] at hmain
      have h12z : (12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) =
          ((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) := by
        have hq : ((12 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β * p ^ γ) : ℤ) : ℚ) =
            (((2 ^ α).totient * (3 ^ β).totient * (p ^ γ).totient : ℕ) : ℚ) := by
          push_cast; rw [hmain]; push_cast; ring
        exact_mod_cast hq
      rw [h12z]
      exact_mod_cast h8tot

end SinglePrimeCases

end Papers.arxiv_2112_11725

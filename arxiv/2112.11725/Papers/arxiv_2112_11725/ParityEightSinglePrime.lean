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

public import Papers.arxiv_2112_11725.ExplicitEight

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity Classification of $\varphi_8(n)$: Predicate and Single-Prime Cases (`arXiv:2112.11725`)

This file defines the parity classification predicate `IsOddPhiEightForm` for Theorem 5.1
(`\label{thm:5.1}`) of Yang–Liao–Du–Wang (`arXiv:2112.11725`), establishes the supporting $2$-adic
totient modular congruences and prime-factorization decompositions, and proves the parity
characterization for all single-odd-prime families $2^a p^\alpha$ ($a \in \{0, 1, 2, 3\}$).

## Main declarations

- `Papers.«arxiv-2112.11725».IsOddPhiEightForm`,
  `Papers.«arxiv-2112.11725».isOddPhiEightForm_def`: classification predicate matching
  $n \in \{8, 16\}$ and the six prime-power families of Theorem 5.1.
- `Papers.«arxiv-2112.11725».odd_totient_mod_sixteen`: congruence for $\varphi(p^\alpha) \bmod 16$
  in terms of $p \bmod 16$ and the parity of $\alpha$.
- `Papers.«arxiv-2112.11725».two_pow_dvd_totient_of_odd`,
  `Papers.«arxiv-2112.11725».two_pow_succ_dvd_totient_of_exists_mod_four`,
  `Papers.«arxiv-2112.11725».totient_mod_sixteen_of_card_three_mod_four`,
  `Papers.«arxiv-2112.11725».totient_mod_eight_of_card_two_mod_four`: $2$-adic valuations and
  modular residues of $\varphi(m)$ for odd $m$.
- `Papers.«arxiv-2112.11725».one_prime_of_card_one`,
  `Papers.«arxiv-2112.11725».two_primes_of_card_two`: prime-power factorizations when
  $\omega(m) \in \{1, 2\}$.
- `Papers.«arxiv-2112.11725».odd_phi_eight_single_prime_alpha_zero`,
  `Papers.«arxiv-2112.11725».odd_phi_eight_single_prime_alpha_one`,
  `Papers.«arxiv-2112.11725».odd_phi_eight_single_prime_alpha_two`,
  `Papers.«arxiv-2112.11725».odd_phi_eight_single_prime_alpha_three`: parity of
  $\varphi_8(2^a p^\alpha)$ for $a \in \{0, 1, 2, 3\}$.

## Source correspondence

- `main.tex` (`\label{sec:5}`, lines 734–837: `\label{thm:5.1}`).
-/

public section

namespace Papers.arxiv_2112_11725

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

section ParityPredicate

/-- Classification predicate characterizing positive integers $n$ for which $\varphi_8(n)$ is odd,
matching `n = 8, 16` and the six prime-power families of Yang–Liao–Du–Wang. -/
def IsOddPhiEightForm (n : ℕ) : Prop :=
  n = 8 ∨ n = 16 ∨
  (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = p ^ α ∧
    ((p % 16 = 9 ∨ p % 16 = 15) ∨
      ((p % 16 = 3 ∨ p % 16 = 5) ∧ Even α) ∨
      ((p % 16 = 11 ∨ p % 16 = 13) ∧ Odd α))) ∨
  (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = 2 * p ^ α ∧
    ((p % 16 = 7 ∨ p % 16 = 9) ∨
      ((p % 16 = 3 ∨ p % 16 = 13) ∧ Even α) ∨
      ((p % 16 = 5 ∨ p % 16 = 11) ∧ Odd α))) ∨
  (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = 4 * p ^ α ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∨
  (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = 8 * p ^ α ∧ (p % 8 = 3 ∨ p % 8 = 7)) ∨
  (∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
    1 ≤ α₁ ∧ 1 ≤ α₂ ∧ n = p₁ ^ α₁ * p₂ ^ α₂ ∧
    ((p₁ % 8 = 3 ∧ p₂ % 8 = 3) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 5) ∨
      (p₁ % 8 = 3 ∧ p₂ % 8 = 5))) ∨
  (∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
    1 ≤ α₁ ∧ 1 ≤ α₂ ∧ n = 2 * p₁ ^ α₁ * p₂ ^ α₂ ∧
    ((p₁ % 8 = 3 ∧ p₂ % 8 = 3) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 5) ∨
      (p₁ % 8 = 3 ∧ p₂ % 8 = 5)))

/-- Unfolding lemma for `IsOddPhiEightForm`. -/
theorem isOddPhiEightForm_def (n : ℕ) :
    IsOddPhiEightForm n ↔
      n = 8 ∨ n = 16 ∨
      (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = p ^ α ∧
        ((p % 16 = 9 ∨ p % 16 = 15) ∨
          ((p % 16 = 3 ∨ p % 16 = 5) ∧ Even α) ∨
          ((p % 16 = 11 ∨ p % 16 = 13) ∧ Odd α))) ∨
      (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = 2 * p ^ α ∧
        ((p % 16 = 7 ∨ p % 16 = 9) ∨
          ((p % 16 = 3 ∨ p % 16 = 13) ∧ Even α) ∨
          ((p % 16 = 5 ∨ p % 16 = 11) ∧ Odd α))) ∨
      (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = 4 * p ^ α ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∨
      (∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ n = 8 * p ^ α ∧ (p % 8 = 3 ∨ p % 8 = 7)) ∨
      (∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
        1 ≤ α₁ ∧ 1 ≤ α₂ ∧ n = p₁ ^ α₁ * p₂ ^ α₂ ∧
        ((p₁ % 8 = 3 ∧ p₂ % 8 = 3) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 5) ∨
          (p₁ % 8 = 3 ∧ p₂ % 8 = 5))) ∨
      (∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
        1 ≤ α₁ ∧ 1 ≤ α₂ ∧ n = 2 * p₁ ^ α₁ * p₂ ^ α₂ ∧
        ((p₁ % 8 = 3 ∧ p₂ % 8 = 3) ∨ (p₁ % 8 = 5 ∧ p₂ % 8 = 5) ∨
          (p₁ % 8 = 3 ∧ p₂ % 8 = 5))) :=
  Iff.rfl

end ParityPredicate

section TotientAndFactorization

private theorem odd_iff_eight_mul_mod_sixteen (k : ℕ) :
    Odd k ↔ (8 * (k : ℤ)) % 16 = 8 := by
  rw [Nat.odd_iff]
  omega

private theorem odd_pow_mod_eight {p : ℕ} (hp : Odd p) (k : ℕ) :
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

/-- Residue of $\varphi(p^\alpha) \bmod 16$ for an odd prime $p$ and $\alpha \ge 1$. -/
theorem odd_totient_mod_sixteen {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    ((p ^ α).totient : ℤ) % 16 =
      (((if Odd α then 1 else p % 8 : ℕ) * ((p - 1) % 16) : ℕ) : ℤ) % 16 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
  have hpow8 := odd_pow_mod_eight hpodd (α - 1)
  have hpar : Even (α - 1) ↔ Odd α := by
    obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.odd_add_one]
    exact Nat.not_odd_iff_even.symm
  have hr1 : p ^ (α - 1) % 8 = if Odd α then 1 else p % 8 := by simpa [hpar] using hpow8
  set q1 := p ^ (α - 1) / 8
  set r1 := p ^ (α - 1) % 8
  set q2 := (p - 1) / 16
  set h2 := ((p - 1) % 16) / 2
  have hdiv1 : p ^ (α - 1) = 8 * q1 + r1 := (Nat.div_add_mod _ 8).symm
  have h2dvd : (p - 1) % 16 = 2 * h2 := by omega
  have hdiv2 : p - 1 = 16 * q2 + 2 * h2 := by omega
  rw [Nat.totient_prime_pow hp hα]
  conv_lhs => rw [hdiv1, hdiv2]
  have hmul : (8 * q1 + r1) * (16 * q2 + 2 * h2) =
      16 * (8 * q1 * q2 + q1 * h2 + r1 * q2) + r1 * (2 * h2) := by ring
  rw [hmul, ← h2dvd, ← hr1]
  have hmod (A B : ℕ) : ((16 * A + B : ℕ) : ℤ) % 16 = (B : ℤ) % 16 := by
    push_cast
    omega
  exact hmod _ _

/-- For an odd positive integer $m$, $2^{\omega(m)} \mid \varphi(m)$. -/
theorem two_pow_dvd_totient_of_odd {m : ℕ} (hm0 : m ≠ 0) (hodd : Odd m) :
    2 ^ m.primeFactors.card ∣ m.totient := by
  rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization]
  calc 2 ^ m.primeFactors.card
      = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
    _ ∣ ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) * (p - 1) := by
        refine Finset.prod_dvd_prod_of_dvd (fun _ ↦ 2)
          (fun p ↦ p ^ (m.factorization p - 1) * (p - 1)) fun p hp ↦ ?_
        have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have h2 : 2 ∣ p - 1 := by
          have := Nat.odd_iff.1 hpodd
          omega
        exact dvd_mul_of_dvd_right h2 _

/-- If an odd positive integer $m$ has a prime divisor $p_0$ with $4 \mid p_0 - 1$, then
$2^{\omega(m) + 1} \mid \varphi(m)$. -/
theorem two_pow_succ_dvd_totient_of_exists_mod_four {m : ℕ} (hm0 : m ≠ 0)
    (hodd : Odd m) (p0 : ℕ) (hp0 : p0 ∈ m.primeFactors) (h4 : 4 ∣ p0 - 1) :
    2 ^ (m.primeFactors.card + 1) ∣ m.totient := by
  classical
  rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization,
    ← Finset.mul_prod_erase m.primeFactors _ hp0]
  have hcard : (m.primeFactors.erase p0).card + 1 = m.primeFactors.card :=
    Finset.card_erase_add_one hp0
  rw [← hcard, show (m.primeFactors.erase p0).card + 1 + 1 =
    2 + (m.primeFactors.erase p0).card by omega, pow_add, show (2 ^ 2 : ℕ) = 4 by decide]
  refine mul_dvd_mul (dvd_mul_of_dvd_right h4 _) ?_
  calc 2 ^ (m.primeFactors.erase p0).card
      = ∏ _p ∈ m.primeFactors.erase p0, 2 := by rw [Finset.prod_const]
    _ ∣ ∏ p ∈ m.primeFactors.erase p0, p ^ (m.factorization p - 1) * (p - 1) := by
        refine Finset.prod_dvd_prod_of_dvd (fun _ ↦ 2)
          (fun p ↦ p ^ (m.factorization p - 1) * (p - 1)) fun p hp ↦ ?_
        have hpodd : Odd p :=
          hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
        have h2 : 2 ∣ p - 1 := by
          have := Nat.odd_iff.1 hpodd
          omega
        exact dvd_mul_of_dvd_right h2 _

/-- If an odd positive integer $m$ has exactly three distinct prime factors, all $\equiv 3 \pmod 4$,
then $\varphi(m) \equiv 8 \pmod{16}$. -/
theorem totient_mod_sixteen_of_card_three_mod_four {m : ℕ} (hm0 : m ≠ 0)
    (hodd : Odd m) (hcard : m.primeFactors.card = 3)
    (h3 : ∀ p ∈ m.primeFactors, p % 4 = 3) : m.totient % 16 = 8 := by
  rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization]
  have hterm : ∀ p ∈ m.primeFactors,
      p ^ (m.factorization p - 1) * (p - 1) =
        2 * (p ^ (m.factorization p - 1) * ((p - 1) / 2)) := by
    intro p hp
    have hp4 := h3 p hp
    have h2 : p - 1 = 2 * ((p - 1) / 2) := by omega
    conv_lhs => rw [h2]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard,
    show (2 ^ 3 : ℕ) = 8 by decide]
  have hodd_prod :
      Odd (∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) * ((p - 1) / 2)) := by
    refine Finset.prod_induction _ (fun x ↦ Odd x) (fun a b ha hb ↦ ha.mul hb) (by decide)
      fun p hp ↦ ?_
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp4 := h3 p hp
    have hhalf : Odd ((p - 1) / 2) := Nat.odd_iff.2 (by omega)
    exact (hpodd.pow).mul hhalf
  rcases hodd_prod with ⟨t, ht⟩
  rw [ht]
  omega

/-- If an odd positive integer $m$ has exactly two distinct prime factors, both $\equiv 3 \pmod 4$,
then $\varphi(m) \equiv 4 \pmod 8$. -/
theorem totient_mod_eight_of_card_two_mod_four {m : ℕ} (hm0 : m ≠ 0)
    (hodd : Odd m) (hcard : m.primeFactors.card = 2)
    (h3 : ∀ p ∈ m.primeFactors, p % 4 = 3) : m.totient % 8 = 4 := by
  rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization]
  have hterm : ∀ p ∈ m.primeFactors,
      p ^ (m.factorization p - 1) * (p - 1) =
        2 * (p ^ (m.factorization p - 1) * ((p - 1) / 2)) := by
    intro p hp
    have hp4 := h3 p hp
    have h2 : p - 1 = 2 * ((p - 1) / 2) := by omega
    conv_lhs => rw [h2]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard,
    show (2 ^ 2 : ℕ) = 4 by decide]
  have hodd_prod :
      Odd (∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) * ((p - 1) / 2)) := by
    refine Finset.prod_induction _ (fun x ↦ Odd x) (fun a b ha hb ↦ ha.mul hb) (by decide)
      fun p hp ↦ ?_
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp4 := h3 p hp
    have hhalf : Odd ((p - 1) / 2) := Nat.odd_iff.2 (by omega)
    exact (hpodd.pow).mul hhalf
  rcases hodd_prod with ⟨t, ht⟩
  rw [ht]
  omega

/-- Decomposition of an odd positive integer $m$ with $\omega(m) = 2$ into $p_1^{\alpha_1}
p_2^{\alpha_2}$. -/
theorem two_primes_of_card_two {m : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (hcard : m.primeFactors.card = 2) :
    ∃ p₁ p₂ α₁ α₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
      1 ≤ α₁ ∧ 1 ≤ α₂ ∧ m = p₁ ^ α₁ * p₂ ^ α₂ ∧ m.primeFactors = {p₁, p₂} := by
  rcases Finset.card_eq_two.1 hcard with ⟨p₁, p₂, hpne, hset⟩
  have hp₁mem : p₁ ∈ m.primeFactors := by rw [hset]; simp
  have hp₂mem : p₂ ∈ m.primeFactors := by rw [hset]; simp
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁mem
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂mem
  have hp₁2 : p₁ ≠ 2 := by
    rintro rfl
    exact (Nat.odd_iff.1 hodd) |> fun h ↦ by
      have := Nat.dvd_of_mem_primeFactors hp₁mem; omega
  have hp₂2 : p₂ ≠ 2 := by
    rintro rfl
    exact (Nat.odd_iff.1 hodd) |> fun h ↦ by
      have := Nat.dvd_of_mem_primeFactors hp₂mem; omega
  have hα₁ : 1 ≤ m.factorization p₁ :=
    hp₁.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp₁mem)
  have hα₂ : 1 ≤ m.factorization p₂ :=
    hp₂.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp₂mem)
  have hm_eq : m = p₁ ^ m.factorization p₁ * p₂ ^ m.factorization p₂ := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hset, Finset.prod_pair hpne] at hprod
    exact hprod.symm
  exact ⟨p₁, p₂, m.factorization p₁, m.factorization p₂, hp₁, hp₂, hp₁2, hp₂2, hpne,
    hα₁, hα₂, hm_eq, hset⟩

/-- Decomposition of an odd positive integer $m$ with $\omega(m) = 1$ into a prime power
$p^\alpha$. -/
theorem one_prime_of_card_one {m : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (hcard : m.primeFactors.card = 1) :
    ∃ p α : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ α ∧ m = p ^ α ∧ m.primeFactors = {p} := by
  rcases Finset.card_eq_one.1 hcard with ⟨p, hset⟩
  have hpmem : p ∈ m.primeFactors := by rw [hset]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.odd_iff.1 hodd) |> fun h ↦ by
      have := Nat.dvd_of_mem_primeFactors hpmem; omega
  have hα : 1 ≤ m.factorization p :=
    hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hpmem)
  have hm_eq : m = p ^ m.factorization p := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hset, Finset.prod_singleton] at hprod
    exact hprod.symm
  exact ⟨p, m.factorization p, hp, hp2, hα, hm_eq, hset⟩

end TotientAndFactorization

section SinglePrimeCases

private theorem single_prime_pow_stats {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    (p ^ α).factorization 2 = 0 ∧
    ((p ^ α).primeFactors.erase 2).image (· % 8) = {p % 8} ∧
    Ω (p ^ α) = α ∧ ω (p ^ α) = 1 := by
  have hfac2 : (p ^ α).factorization 2 = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd fun h2 ↦ ?_
    have hdvd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hdvd).symm hp2
  have hpf : (p ^ α).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  have hR : ((p ^ α).primeFactors.erase 2).image (· % 8) = {p % 8} := by
    rw [hpf, Finset.erase_eq_of_notMem (by simp [hp2.symm]), Finset.image_singleton]
  have hOm : Ω (p ^ α) = α := by rw [cardFactors_apply_prime_pow hp]
  have hom : ω (p ^ α) = 1 := by
    rw [cardDistinctFactors_eq_card_primeFactors, hpf, Finset.card_singleton]
  exact ⟨hfac2, hR, hOm, hom⟩

private theorem two_mul_prime_pow_stats {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    (2 * p ^ α).factorization 2 = 1 ∧
    ((2 * p ^ α).primeFactors.erase 2).image (· % 8) = {p % 8} ∧
    Ω (2 * p ^ α) = 1 + α ∧ ω (2 * p ^ α) = 2 ∧
    (2 * p ^ α).totient = (p ^ α).totient := by
  have hp_pos : 0 < p ^ α := pow_pos hp.pos α
  have hnot2 : ¬ 2 ∣ p ^ α := fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
    (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  have hfac2 : (2 * p ^ α).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hp_pos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero,
      Nat.Prime.factorization_self Nat.prime_two]
  have hpf : (2 * p ^ α).primeFactors.erase 2 = {p} := by
    rw [show 2 * p ^ α = 2 ^ 1 * p ^ α by ring,
      primeFactors_erase_two_of_two_pow_mul hp_pos hnot2,
      Nat.primeFactors_pow p (by omega), hp.primeFactors]
  have hR : ((2 * p ^ α).primeFactors.erase 2).image (· % 8) = {p % 8} := by
    rw [hpf, Finset.image_singleton]
  have hOm : Ω (2 * p ^ α) = 1 + α := by
    rw [cardFactors_mul (by decide) hp_pos.ne', cardFactors_apply_prime Nat.prime_two,
      cardFactors_apply_prime_pow hp]
  have hom : ω (2 * p ^ α) = 2 := by
    rw [show 2 * p ^ α = 2 ^ 1 * p ^ α by ring,
      cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) hp_pos hnot2,
      cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_pow p (by omega),
      hp.primeFactors, Finset.card_singleton]
  have htot : (2 * p ^ α).totient = (p ^ α).totient := by
    rw [Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.2 hnot2)]
    simp
  exact ⟨hfac2, hR, hOm, hom, htot⟩

private theorem four_mul_prime_pow_stats {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    (4 * p ^ α).factorization 2 = 2 ∧
    ((4 * p ^ α).primeFactors.erase 2).image (· % 8) = {p % 8} ∧
    Ω (4 * p ^ α) = 2 + α ∧ ω (4 * p ^ α) = 2 ∧
    (4 * p ^ α).totient = 2 * (p ^ α).totient := by
  have hp_pos : 0 < p ^ α := pow_pos hp.pos α
  have hnot2 : ¬ 2 ∣ p ^ α := fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
    (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  have hfac2 : (4 * p ^ α).factorization 2 = 2 := by
    rw [show 4 * p ^ α = 2 ^ 2 * p ^ α by ring,
      Nat.factorization_mul (by decide) hp_pos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hpf : (4 * p ^ α).primeFactors.erase 2 = {p} := by
    rw [show 4 * p ^ α = 2 ^ 2 * p ^ α by ring,
      primeFactors_erase_two_of_two_pow_mul hp_pos hnot2,
      Nat.primeFactors_pow p (by omega), hp.primeFactors]
  have hR : ((4 * p ^ α).primeFactors.erase 2).image (· % 8) = {p % 8} := by
    rw [hpf, Finset.image_singleton]
  have hOm : Ω (4 * p ^ α) = 2 + α := by
    rw [show 4 * p ^ α = 2 ^ 2 * p ^ α by ring,
      cardFactors_mul (by decide) hp_pos.ne', cardFactors_apply_prime_pow Nat.prime_two,
      cardFactors_apply_prime_pow hp]
  have hom : ω (4 * p ^ α) = 2 := by
    rw [show 4 * p ^ α = 2 ^ 2 * p ^ α by ring,
      cardDistinctFactors_prime_pow_mul Nat.prime_two (by decide) hp_pos hnot2,
      cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_pow p (by omega),
      hp.primeFactors, Finset.card_singleton]
  have htot : (4 * p ^ α).totient = 2 * (p ^ α).totient := by
    rw [show 4 * p ^ α = 2 ^ 2 * p ^ α by ring,
      Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hnot2).pow_left 2),
      Nat.totient_prime_pow Nat.prime_two (by decide)]
    ring
  exact ⟨hfac2, hR, hOm, hom, htot⟩

private theorem eight_mul_phi_eight_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) (hn : 8 < p ^ α) :
    (8 * Nat.generalizedTotient 8 (p ^ α) : ℤ) =
      ((p ^ α).totient : ℤ) +
        (if p % 8 = 5 then 4 else if p % 8 = 3 then 2 else if p % 8 = 7 then 6 else 0) *
          (-1 : ℤ) ^ α := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
  obtain ⟨hfac2, hR, hOm, hom⟩ := single_prime_pow_stats hp hp2 hα
  have hmain := ratCast_generalizedTotient_eight_eq hn
  rw [hfac2, hR, hOm, hom] at hmain
  simp only [true_or, true_and, Nat.zero_le, Nat.sub_zero, Nat.zero_add,
    show (0 + 1 : ℕ) / 2 = 0 by decide, Nat.zero_mod, Nat.cast_zero, sub_zero, one_mul,
    pow_one] at hmain
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hp8 with h | h | h | h
  · have ha : ¬ (({1} : Finset ℕ) = {5, 7} ∨ ({1} : Finset ℕ) = {5}) := by decide
    have hb : ¬ (({1} : Finset ℕ) = {3, 7} ∨ ({1} : Finset ℕ) = {3}) := by decide
    have hc : ({1} : Finset ℕ) ≠ {7} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (p ^ α) : ℤ) : ℚ) = ((p ^ α).totient : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq
  · have ha : ¬ (({3} : Finset ℕ) = {5, 7} ∨ ({3} : Finset ℕ) = {5}) := by decide
    have hb : ({3} : Finset ℕ) = {3, 7} ∨ ({3} : Finset ℕ) = {3} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_right ha, ite_eq_left hb] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (p ^ α) : ℤ) : ℚ) =
        (((p ^ α).totient + 2 * (-1 : ℤ) ^ α : ℤ) : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq
  · have ha : ({5} : Finset ℕ) = {5, 7} ∨ ({5} : Finset ℕ) = {5} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_left ha] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (p ^ α) : ℤ) : ℚ) =
        (((p ^ α).totient + 4 * (-1 : ℤ) ^ α : ℤ) : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq
  · have ha : ¬ (({7} : Finset ℕ) = {5, 7} ∨ ({7} : Finset ℕ) = {5}) := by decide
    have hb : ¬ (({7} : Finset ℕ) = {3, 7} ∨ ({7} : Finset ℕ) = {3}) := by decide
    have hc : ({7} : Finset ℕ) = {7} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (p ^ α) : ℤ) : ℚ) =
        (((p ^ α).totient + 6 * (-1 : ℤ) ^ α : ℤ) : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq

/-- Parity characterization of $\varphi_8(p^\alpha)$ for an odd prime $p$ with $p^\alpha > 8$. -/
theorem odd_phi_eight_single_prime_alpha_zero {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) (hn : 8 < p ^ α) :
    Odd (Nat.generalizedTotient 8 (p ^ α)) ↔
      ((p % 16 = 9 ∨ p % 16 = 15) ∨
        ((p % 16 = 3 ∨ p % 16 = 5) ∧ Even α) ∨
        ((p % 16 = 11 ∨ p % 16 = 13) ∧ Odd α)) := by
  have hp2le := hp.two_le
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have h8z := eight_mul_phi_eight_prime_pow hp hp2 hα hn
  have htot_mod := odd_totient_mod_sixteen hp hp2 hα
  rw [odd_iff_eight_mul_mod_sixteen, h8z]
  have hp16 : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
      p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by omega
  rcases Nat.even_or_odd α with hev | hodd_a
  · have hno : ¬ Odd α := Nat.not_odd_iff_even.2 hev
    rw [hev.neg_one_pow]
    rw [ite_eq_right hno] at htot_mod
    simp only [hev, hno, and_true, and_false, or_false]
    rcases hp16 with h | h | h | h | h | h | h | h <;>
      · have h8 : p % 8 = (p % 16) % 8 := by omega
        have hpm : (p - 1) % 16 = (p % 16 - 1) % 16 := by omega
        rw [h] at h8 hpm ⊢
        norm_num at h8 hpm
        rw [h8, hpm] at htot_mod
        rw [h8]
        norm_num at htot_mod
        omega
  · have hne : ¬ Even α := Nat.not_even_iff_odd.2 hodd_a
    rw [hodd_a.neg_one_pow]
    rw [ite_eq_left hodd_a] at htot_mod
    simp only [hodd_a, hne, and_true, and_false, false_or]
    rcases hp16 with h | h | h | h | h | h | h | h <;>
      · have h8 : p % 8 = (p % 16) % 8 := by omega
        have hpm : (p - 1) % 16 = (p % 16 - 1) % 16 := by omega
        rw [h] at h8 hpm ⊢
        norm_num at h8 hpm
        rw [hpm] at htot_mod
        rw [h8]
        norm_num at htot_mod
        omega

private theorem eight_mul_phi_eight_two_mul_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) (hn : 8 < 2 * p ^ α) :
    (8 * Nat.generalizedTotient 8 (2 * p ^ α) : ℤ) =
      ((p ^ α).totient : ℤ) +
        (if p % 8 = 5 then -4 else if p % 8 = 3 then 2 else if p % 8 = 7 then -2 else 0) *
          (-1 : ℤ) ^ α := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
  obtain ⟨hfac2, hR, hOm, hom, htot⟩ := two_mul_prime_pow_stats hp hp2 hα
  have hmain := ratCast_generalizedTotient_eight_eq hn
  rw [hfac2, hR, hOm, hom, htot] at hmain
  simp only [or_true, true_and, show (1 : ℕ) ≤ 2 by decide, show 2 - 1 = 1 by decide,
    show (1 + 1 : ℕ) / 2 = 1 by decide, show (1 : ℕ) / 2 = 0 by decide,
    show (1 : ℕ) % 2 = 1 by decide, Nat.add_sub_cancel_left, Nat.sub_zero, Nat.cast_one,
    sub_self, zero_mul, zero_div, add_zero, pow_one] at hmain
  have hpow : (-1 : ℚ) ^ (1 + α) = -((-1 : ℚ) ^ α) := by rw [add_comm, pow_succ]; ring
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hp8 with h | h | h | h
  · have ha : ¬ (({1} : Finset ℕ) = {5, 7} ∨ ({1} : Finset ℕ) = {5}) := by decide
    have hb : ¬ (({1} : Finset ℕ) = {3, 7} ∨ ({1} : Finset ℕ) = {3}) := by decide
    have hc : ({1} : Finset ℕ) ≠ {7} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (2 * p ^ α) : ℤ) : ℚ) = ((p ^ α).totient : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq
  · have ha : ¬ (({3} : Finset ℕ) = {5, 7} ∨ ({3} : Finset ℕ) = {5}) := by decide
    have hb : ({3} : Finset ℕ) = {3, 7} ∨ ({3} : Finset ℕ) = {3} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_right ha, ite_eq_left hb] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (2 * p ^ α) : ℤ) : ℚ) =
        (((p ^ α).totient + 2 * (-1 : ℤ) ^ α : ℤ) : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq
  · have ha : ({5} : Finset ℕ) = {5, 7} ∨ ({5} : Finset ℕ) = {5} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_left ha, hpow] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (2 * p ^ α) : ℤ) : ℚ) =
        (((p ^ α).totient - 4 * (-1 : ℤ) ^ α : ℤ) : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq
  · have ha : ¬ (({7} : Finset ℕ) = {5, 7} ∨ ({7} : Finset ℕ) = {5}) := by decide
    have hb : ¬ (({7} : Finset ℕ) = {3, 7} ∨ ({7} : Finset ℕ) = {3}) := by decide
    have hc : ({7} : Finset ℕ) = {7} := by decide
    rw [h] at hmain ⊢
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc, hpow] at hmain
    norm_num
    have hq : ((8 * Nat.generalizedTotient 8 (2 * p ^ α) : ℤ) : ℚ) =
        (((p ^ α).totient - 2 * (-1 : ℤ) ^ α : ℤ) : ℚ) := by
      push_cast [hmain]; ring
    exact_mod_cast hq

/-- Parity characterization of $\varphi_8(2p^\alpha)$ for an odd prime $p$ with
$2p^\alpha > 8$. -/
theorem odd_phi_eight_single_prime_alpha_one {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) (hn : 8 < 2 * p ^ α) :
    Odd (Nat.generalizedTotient 8 (2 * p ^ α)) ↔
      ((p % 16 = 7 ∨ p % 16 = 9) ∨
        ((p % 16 = 3 ∨ p % 16 = 13) ∧ Even α) ∨
        ((p % 16 = 5 ∨ p % 16 = 11) ∧ Odd α)) := by
  have hp2le := hp.two_le
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have h8z := eight_mul_phi_eight_two_mul_prime_pow hp hp2 hα hn
  have htot_mod := odd_totient_mod_sixteen hp hp2 hα
  rw [odd_iff_eight_mul_mod_sixteen, h8z]
  have hp16 : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
      p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by omega
  rcases Nat.even_or_odd α with hev | hodd_a
  · have hno : ¬ Odd α := Nat.not_odd_iff_even.2 hev
    rw [hev.neg_one_pow]
    rw [ite_eq_right hno] at htot_mod
    simp only [hev, hno, and_true, and_false, or_false]
    rcases hp16 with h | h | h | h | h | h | h | h <;>
      · have h8 : p % 8 = (p % 16) % 8 := by omega
        have hpm : (p - 1) % 16 = (p % 16 - 1) % 16 := by omega
        rw [h] at h8 hpm ⊢
        norm_num at h8 hpm
        rw [h8, hpm] at htot_mod
        rw [h8]
        norm_num at htot_mod
        omega
  · have hne : ¬ Even α := Nat.not_even_iff_odd.2 hodd_a
    rw [hodd_a.neg_one_pow]
    rw [ite_eq_left hodd_a] at htot_mod
    simp only [hodd_a, hne, and_true, and_false, false_or]
    rcases hp16 with h | h | h | h | h | h | h | h <;>
      · have h8 : p % 8 = (p % 16) % 8 := by omega
        have hpm : (p - 1) % 16 = (p % 16 - 1) % 16 := by omega
        rw [h] at h8 hpm ⊢
        norm_num at h8 hpm
        rw [hpm] at htot_mod
        rw [h8]
        norm_num at htot_mod
        omega

/-- Parity characterization of $\varphi_8(4p^\alpha)$ for an odd prime $p$ and $\alpha \ge 1$. -/
theorem odd_phi_eight_single_prime_alpha_two {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) :
    Odd (Nat.generalizedTotient 8 (4 * p ^ α)) ↔ (p % 8 = 3 ∨ p % 8 = 5) := by
  have hp2le := hp.two_le
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hn8 : 8 < 4 * p ^ α := by
    have hp3 : 3 ≤ p := by omega
    have hpow : 3 ≤ p ^ α := calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα
    omega
  obtain ⟨hfac2, hR, hOm, hom, htot⟩ := four_mul_prime_pow_stats hp hp2 hα
  have hmain := ratCast_generalizedTotient_eight_eq hn8
  rw [hfac2, hR, hOm, hom, htot] at hmain
  simp only [show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 1) by decide, false_and, ↓reduceIte,
    show (2 : ℕ) ≤ 2 by decide, true_and, show (2 + 1 : ℕ) / 2 = 1 by decide,
    show (2 : ℕ) % 2 = 0 by decide, Nat.sub_zero,
    Nat.cast_one, sub_self, zero_mul, zero_div, add_zero,
    show 2 + α - 1 = 1 + α by omega] at hmain
  rw [odd_iff_eight_mul_mod_sixteen]
  have htot_mod := odd_totient_mod_sixteen hp hp2 hα
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hp8 with h | h | h | h
  · have ha : ¬ (({1} : Finset ℕ) = {3, 7} ∨ ({1} : Finset ℕ) = {3}) := by decide
    have hb : ({1} : Finset ℕ) ≠ {7} := by decide
    rw [h] at hmain
    rw [ite_eq_right ha, ite_eq_right hb] at hmain
    have h8z : (8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) = 2 * ((p ^ α).totient : ℤ) := by
      have hq : ((8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) : ℚ) =
          ((2 * (p ^ α).totient : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    have h8div : 8 ∣ (p ^ α).totient := by
      rw [Nat.totient_prime_pow hp hα]
      exact dvd_mul_of_dvd_right (by omega : 8 ∣ p - 1) _
    rcases h8div with ⟨t, ht⟩
    rw [h8z, ht, h]
    omega
  · have ha : ({3} : Finset ℕ) = {3, 7} ∨ ({3} : Finset ℕ) = {3} := by decide
    rw [h] at hmain
    rw [ite_eq_left ha] at hmain
    have h8z : (8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) =
        2 * ((p ^ α).totient : ℤ) + 4 * (-1 : ℤ) ^ (1 + α) := by
      have hq : ((8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) : ℚ) =
          ((2 * (p ^ α).totient + 4 * (-1 : ℤ) ^ (1 + α) : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    have hpm : (p - 1) % 16 = 2 ∨ (p - 1) % 16 = 10 := by omega
    rw [h] at htot_mod ⊢
    rw [h8z]
    rcases Nat.even_or_odd α with hev | hodd_a
    · have hpow1 : (-1 : ℤ) ^ (1 + α) = -1 := by
        rw [add_comm, pow_succ, hev.neg_one_pow]; norm_num
      rw [ite_eq_right (Nat.not_odd_iff_even.2 hev)] at htot_mod
      rw [hpow1]
      rcases hpm with hm | hm <;> rw [hm] at htot_mod <;> norm_num at htot_mod <;> omega
    · have hpow1 : (-1 : ℤ) ^ (1 + α) = 1 := by
        rw [add_comm, pow_succ, hodd_a.neg_one_pow]; norm_num
      rw [ite_eq_left hodd_a] at htot_mod
      rw [hpow1]
      rcases hpm with hm | hm <;> rw [hm] at htot_mod <;> norm_num at htot_mod <;> omega
  · have ha : ¬ (({5} : Finset ℕ) = {3, 7} ∨ ({5} : Finset ℕ) = {3}) := by decide
    have hb : ({5} : Finset ℕ) ≠ {7} := by decide
    rw [h] at hmain
    rw [ite_eq_right ha, ite_eq_right hb] at hmain
    have h8z : (8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) = 2 * ((p ^ α).totient : ℤ) := by
      have hq : ((8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) : ℚ) =
          ((2 * (p ^ α).totient : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    have hpm : (p - 1) % 16 = 4 ∨ (p - 1) % 16 = 12 := by omega
    rw [h] at htot_mod ⊢
    rw [h8z]
    rcases Nat.even_or_odd α with hev | hodd_a
    · rw [ite_eq_right (Nat.not_odd_iff_even.2 hev)] at htot_mod
      rcases hpm with hm | hm <;> rw [hm] at htot_mod <;> norm_num at htot_mod <;> omega
    · rw [ite_eq_left hodd_a] at htot_mod
      rcases hpm with hm | hm <;> rw [hm] at htot_mod <;> norm_num at htot_mod <;> omega
  · have ha : ¬ (({7} : Finset ℕ) = {3, 7} ∨ ({7} : Finset ℕ) = {3}) := by decide
    have hb : ({7} : Finset ℕ) = {7} := by decide
    rw [h] at hmain
    rw [ite_eq_right ha, ite_eq_left hb] at hmain
    have h8z : (8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) =
        2 * ((p ^ α).totient : ℤ) + 4 * (-1 : ℤ) ^ (1 + α) := by
      have hq : ((8 * Nat.generalizedTotient 8 (4 * p ^ α) : ℤ) : ℚ) =
          ((2 * (p ^ α).totient + 4 * (-1 : ℤ) ^ (1 + α) : ℤ) : ℚ) := by
        push_cast [hmain]; ring
      exact_mod_cast hq
    have hpm : (p - 1) % 16 = 6 ∨ (p - 1) % 16 = 14 := by omega
    rw [h] at htot_mod ⊢
    rw [h8z]
    rcases Nat.even_or_odd α with hev | hodd_a
    · have hpow1 : (-1 : ℤ) ^ (1 + α) = -1 := by
        rw [add_comm, pow_succ, hev.neg_one_pow]; norm_num
      rw [ite_eq_right (Nat.not_odd_iff_even.2 hev)] at htot_mod
      rw [hpow1]
      rcases hpm with hm | hm <;> rw [hm] at htot_mod <;> norm_num at htot_mod <;> omega
    · have hpow1 : (-1 : ℤ) ^ (1 + α) = 1 := by
        rw [add_comm, pow_succ, hodd_a.neg_one_pow]; norm_num
      rw [ite_eq_left hodd_a] at htot_mod
      rw [hpow1]
      rcases hpm with hm | hm <;> rw [hm] at htot_mod <;> norm_num at htot_mod <;> omega

/-- Parity characterization of $\varphi_8(8p^\alpha)$ for an odd prime $p$ and $\alpha \ge 1$. -/
theorem odd_phi_eight_single_prime_alpha_three {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) :
    Odd (Nat.generalizedTotient 8 (8 * p ^ α)) ↔ (p % 8 = 3 ∨ p % 8 = 7) := by
  have hp2le := hp.two_le
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
  have hp_pos : 0 < p ^ α := pow_pos hp.pos α
  have hnot2 : ¬ 2 ∣ p ^ α := fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
    (Nat.prime_two.dvd_of_dvd_pow h2)).symm
  have hn8 : 8 < 8 * p ^ α := by
    have : 3 ≤ p ^ α := calc 3 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα
    omega
  have hfac2 : (8 * p ^ α).factorization 2 = 3 := by
    rw [show 8 * p ^ α = 2 ^ 3 * p ^ α by ring,
      Nat.factorization_mul (by decide) hp_pos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hmain := ratCast_generalizedTotient_eight_eq hn8
  rw [hfac2] at hmain
  simp only [show ¬ ((3 : ℕ) = 0 ∨ (3 : ℕ) = 1) by decide, false_and,
    show ¬ ((3 : ℕ) ≤ 2) by decide, ↓reduceIte] at hmain
  have htot : (8 * p ^ α).totient = 4 * (p ^ α).totient := by
    rw [show 8 * p ^ α = 2 ^ 3 * p ^ α by ring,
      Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hnot2).pow_left 3),
      Nat.totient_prime_pow Nat.prime_two (by decide)]
    ring
  rw [htot, Nat.totient_prime_pow hp hα] at hmain
  have h2dvd : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hval : Nat.generalizedTotient 8 (8 * p ^ α) = p ^ (α - 1) * ((p - 1) / 2) := by
    have hq : (Nat.generalizedTotient 8 (8 * p ^ α) : ℚ) =
        ((p ^ (α - 1) * ((p - 1) / 2) : ℕ) : ℚ) := by
      conv_lhs => rw [hmain, h2dvd]
      push_cast
      ring
    exact_mod_cast hq
  rw [hval, Nat.odd_mul]
  have hpow_odd : Odd (p ^ (α - 1)) := hpodd.pow
  simp only [hpow_odd, true_and, Nat.odd_iff]
  omega

end SinglePrimeCases

end Papers.arxiv_2112_11725

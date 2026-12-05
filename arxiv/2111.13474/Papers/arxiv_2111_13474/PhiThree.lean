module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad El-Hindi, Therrar Kadri, "On The
   Generalized Multiplicative Euler Phi Function", arXiv:2111.13474,
   https://arxiv.org/abs/2111.13474. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_13474.Defs

import Papers.arxiv_2111_13474.PhiTwo
import Papers.arxiv_2111_13474.ProductFormula
import Papers.arxiv_2111_13474.Structure
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Equation $\varphi^3(n) = \Phi^3(n)$

This module formalizes Section 4.2 of El-Hindi--Kadri (`arXiv:2111.13474`), proving the global
bound $\varphi^3(n) \le \Phi^3(n)$ for all $n > 0$, classifying all solutions to
$\varphi^3(n) = \Phi^3(n)$ across prime powers, mixed powers $2^\alpha p^\beta$, and integers with
multiple odd prime factors, and deducing that every solution has cyclic second group of units
$U^2(\mathbb{Z}/n\mathbb{Z})$.

## Main declarations

- `genTotient_three_le_iterTotient_three`: $\varphi^3(n) \le \Phi^3(n)$ for all $n > 0$.
- `genTotient_three_eq_iterTotient_three_of_two_pow`: power-of-$2$ solutions are
  $n \in \{2, 4, 8\}$.
- `genTotient_three_eq_iterTotient_three_of_odd_prime`: odd prime solutions (`\label{prime}`).
- `genTotient_three_eq_iterTotient_three_of_odd_prime_sq`: odd prime-square solutions ($p = 3$).
- `genTotient_three_eq_iterTotient_three_of_odd_prime_pow_gt_two`: higher odd prime-power solutions
  ($p = 3$).
- `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six`: repaired classification
  for $n = 2^\alpha p$ ($1 \le \alpha < 6$), including the omitted solution $n = 12$
  (`genTotient_three_twelve_eq_iterTotient_three_twelve`).
- `genTotient_three_ne_iterTotient_three_of_two_pow_mul_odd_prime_ge_six`: no solutions of the
  form $n = 2^\alpha p$ with $\alpha \ge 6$.
- `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_sq`,
  `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_pow`,
  `genTotient_three_ne_iterTotient_three_of_two_odd_primes`: mixed prime-power and multi-prime
  cases.
- `genTotient_three_eq_iterTotient_three_iff`: repaired complete characterization of
  $\varphi^3(n) = \Phi^3(n)$ for all $n > 0$, with counterexamples for the omitted odd families
  $3^a$ and $p = 2q^b + 1$.
- `isCyclic_iteratedUnits_two_of_genTotient_three_eq_iterTotient_three`: every solution of
  $\varphi^3(n) = \Phi^3(n)$ has cyclic $U^2(\mathbb{Z}/n\mathbb{Z})$.

## Source correspondence

- `main.tex` (`arXiv:2111.13474`), Section 4.2 (`main.tex:908-1103`):
  - Lemma (`main.tex:918-928`): `genTotient_three_eq_iterTotient_three_of_two_pow`.
  - Lemma `\label{prime}` (`main.tex:930-945`):
    `genTotient_three_eq_iterTotient_three_of_odd_prime`.
  - Lemma (`main.tex:947-961`): `genTotient_three_eq_iterTotient_three_of_odd_prime_sq`.
  - Lemma (`main.tex:963-1008`): `genTotient_three_eq_iterTotient_three_of_odd_prime_pow_gt_two`.
  - Lemma (`main.tex:1010-1040`):
    `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six`,
    `genTotient_three_twelve_eq_iterTotient_three_twelve`.
  - Lemma (`main.tex:1042-1065`):
    `genTotient_three_ne_iterTotient_three_of_two_pow_mul_odd_prime_ge_six`.
  - Items 1--3 (`main.tex:1071-1079`):
    `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_sq`,
    `genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_pow`,
    `genTotient_three_ten_eq_iterTotient_three_ten`,
    `genTotient_three_ne_iterTotient_three_of_two_odd_primes`.
  - Main Theorem (`main.tex:1084-1088`): `genTotient_three_eq_iterTotient_three_iff`,
    `genTotient_three_three_eq_iterTotient_three_three`,
    `genTotient_three_nine_eq_iterTotient_three_nine`,
    `genTotient_three_seven_eq_iterTotient_three_seven`,
    `three_and_seven_not_in_eq3_paper_list`.
  - Concluding remark (`main.tex:1090-1102`):
    `isCyclic_iteratedUnits_two_of_genTotient_three_eq_iterTotient_three`.
-/

public section

namespace Papers.arxiv_2111_13474

open scoped BigOperators

section Helpers

private lemma two_lt_of_prime_odd {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) : 2 < p := by
  refine lt_of_le_of_ne hp.two_le ?_
  rintro rfl
  exact absurd hp_odd (by decide)

private lemma totient_four : Nat.totient 4 = 2 := by
  simpa using Nat.totient_prime_pow_succ Nat.prime_two 1

private lemma iterTotient_three_two_pow (α : ℕ) :
    iterTotient 3 (2 ^ α) = if α ≤ 2 then 1 else 2 ^ (α - 3) := by
  rcases α with _ | _ | _ | α
  · simp
  · simp
  · simp [totient_four]
  · simp only [show ¬(α + 3 ≤ 2) by omega, ↓reduceIte,
      iterTotient_succ, iterTotient_zero]
    rw [Nat.totient_prime_pow_succ Nat.prime_two (α + 2), show 2 - 1 = 1 by decide, mul_one,
      Nat.totient_prime_pow_succ Nat.prime_two (α + 1), show 2 - 1 = 1 by decide, mul_one,
      Nat.totient_prime_pow_succ Nat.prime_two α, show 2 - 1 = 1 by decide, mul_one]
    congr 1

private lemma coprime_prime_sub_one {p : ℕ} (hp : p.Prime) : Nat.Coprime p (p - 1) :=
  hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega)
    (by have := hp.two_le; omega))

private lemma coprime_prime_totient_sub_one {p : ℕ} (hp : p.Prime) :
    Nat.Coprime p (Nat.totient (p - 1)) := by
  refine hp.coprime_iff_not_dvd.mpr ?_
  have hpos : 0 < Nat.totient (p - 1) := Nat.totient_pos.mpr (by have := hp.two_le; omega)
  have hlt : Nat.totient (p - 1) < p :=
    lt_of_le_of_lt (Nat.totient_le (p - 1)) (by have := hp.two_le; omega)
  exact Nat.not_dvd_of_pos_of_lt hpos hlt

private lemma iterTotient_three_odd_prime_pow_ge_three {p α : ℕ} (hp : p.Prime) (hα : 3 ≤ α) :
    iterTotient 3 (p ^ α) =
      Nat.totient ((p - 1) * Nat.totient (p - 1)) * (p - 1) * p ^ (α - 3) := by
  rw [iterTotient_succ, iterTotient_succ, iterTotient_succ, iterTotient_zero,
    Nat.totient_prime_pow hp (by omega : 0 < α)]
  have hcop1 : Nat.Coprime (p ^ (α - 1)) (p - 1) :=
    Nat.Coprime.pow_left _ (coprime_prime_sub_one hp)
  rw [Nat.totient_mul hcop1, Nat.totient_prime_pow hp (by omega : 0 < α - 1)]
  have hsub1 : α - 1 - 1 = α - 2 := by omega
  rw [hsub1, mul_assoc]
  have hcop2 : Nat.Coprime (p ^ (α - 2)) ((p - 1) * Nat.totient (p - 1)) :=
    Nat.Coprime.pow_left _ ((coprime_prime_sub_one hp).mul_right (coprime_prime_totient_sub_one hp))
  rw [Nat.totient_mul hcop2, Nat.totient_prime_pow hp (by omega : 0 < α - 2)]
  have hsub2 : α - 2 - 1 = α - 3 := by omega
  rw [hsub2]
  ring

private lemma two_dvd_prime_sub_one {p : ℕ} (hp_odd : Odd p) : 2 ∣ p - 1 := by
  rcases hp_odd with ⟨k, rfl⟩
  exact ⟨k, by omega⟩

private lemma two_dvd_totient_of_two_lt {m : ℕ} (hm : 2 < m) : 2 ∣ Nat.totient m := by
  by_cases h4 : 4 ∣ m
  · have := Nat.totient_dvd_of_dvd h4
    rwa [totient_four] at this
  · have hodd_part : 1 < m / 2 ^ m.factorization 2 := by
      have hle : m.factorization 2 ≤ 1 := by
        by_contra hgt
        have h22 : 2 ^ 2 ∣ m :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
        exact h4 h22
      have hdvd : 2 ^ m.factorization 2 ∣ m := Nat.ordProj_dvd m 2
      have hpow : 2 ^ m.factorization 2 ≤ 2 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
      have hmul := Nat.mul_div_cancel' hdvd
      by_contra hle1
      have hle2 : m ≤ 2 := by
        calc
          m = 2 ^ m.factorization 2 * (m / 2 ^ m.factorization 2) := hmul.symm
          _ ≤ 2 * 1 := Nat.mul_le_mul hpow (by omega)
          _ = 2 := by decide
      omega
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m / 2 ^ m.factorization 2 ≠ 1)
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      have hpow : 2 ^ (m.factorization 2 + 1) ∣ m := by
        rw [pow_succ]
        conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)]
        exact mul_dvd_mul_left _ hqm
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
      omega
    have hqdvd : q ∣ m := dvd_trans hqm (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m 2))
    have hphi := Nat.totient_dvd_of_dvd hqdvd
    rw [Nat.totient_prime hq] at hphi
    exact dvd_trans (two_dvd_prime_sub_one (hq.odd_of_ne_two hq_ne2)) hphi

private lemma two_dvd_totient_sub_one_of_gt_three {p : ℕ} (hp3 : 3 < p) :
    2 ∣ Nat.totient (p - 1) :=
  two_dvd_totient_of_two_lt (by omega)

private lemma genTotient_three_le_prime_pow {p α : ℕ} (hp : p.Prime) (hα : 0 < α) :
    genTotient 3 (p ^ α) ≤ iterTotient 3 (p ^ α) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [genTotient_three_two_pow, iterTotient_three_two_pow]
    split_ifs <;> try omega
    · exact Nat.one_le_pow _ 2 (by omega)
    · exact Nat.pow_le_pow_right (by omega) (by omega)
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hp_gt2 : 2 < p := two_lt_of_prime_odd hp hp_odd
    rcases α with _ | _ | _ | α
    · omega
    · rw [show (0 + 1 : ℕ) = 1 by rfl, pow_one, genTotient_three_odd_prime hp hp_odd,
        iterTotient_succ_eq, Nat.totient_prime hp]
      exact genTotient_two_le_iterTotient_two (by omega)
    · rw [genTotient_three_odd_prime_sq hp hp_odd, iterTotient_succ_eq,
        Nat.totient_prime_pow hp (by omega : 0 < 2)]
      simp only [Nat.reduceSub, pow_one]
      have hcop : Nat.Coprime p (p - 1) := coprime_prime_sub_one hp
      have hmul : genTotient 2 (p * (p - 1)) = genTotient 2 (p - 1) * Nat.totient (p - 1) := by
        rw [genTotient_mul 2 hcop, genTotient_two_odd_prime hp hp_odd, mul_comm]
      rw [← hmul]
      exact genTotient_two_le_iterTotient_two (Nat.mul_pos hp.pos (by omega))
    · rw [genTotient_three_odd_prime_pow_ge_three hp hp_odd (by omega : 3 ≤ α + 3),
        iterTotient_three_odd_prime_pow_ge_three hp (by omega : 3 ≤ α + 3)]
      have h1 : genTotient 2 (p - 1) ≤ iterTotient 2 (p - 1) :=
        genTotient_two_le_iterTotient_two (by omega)
      have h2 : iterTotient 2 (p - 1) * Nat.totient (p - 1) ≤
          Nat.totient ((p - 1) * Nat.totient (p - 1)) := by
        have hiter : iterTotient 2 (p - 1) = Nat.totient (Nat.totient (p - 1)) := by
          simp only [iterTotient_succ, iterTotient_zero]
        rw [hiter, mul_comm]
        exact totient_mul_ge_mul (p - 1) (Nat.totient (p - 1))
      have h3 : genTotient 2 (p - 1) * Nat.totient (p - 1) ≤
          Nat.totient ((p - 1) * Nat.totient (p - 1)) :=
        le_trans (Nat.mul_le_mul_right _ h1) h2
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)

private lemma genTotient_three_le_of_finset_prod (s : Finset ℕ) (f : ℕ → ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (hpos : ∀ p ∈ s, 0 < f p) :
    genTotient 3 (∏ p ∈ s, p ^ f p) ≤ iterTotient 3 (∏ p ∈ s, p ^ f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hpp : p.Prime := hprime p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ s, q ^ f q) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hqp : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
        have hpq : p ≠ q := fun h ↦ hps (h ▸ hq)
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp hqp).mpr hpq)
      rw [genTotient_mul 3 hcop]
      have ih' := ih (fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hpos q (Finset.mem_insert_of_mem hq))
      calc
        genTotient 3 (p ^ f p) * genTotient 3 (∏ q ∈ s, q ^ f q)
          ≤ iterTotient 3 (p ^ f p) * iterTotient 3 (∏ q ∈ s, q ^ f q) :=
            Nat.mul_le_mul (genTotient_three_le_prime_pow hpp (hpos p (Finset.mem_insert_self p s)))
              ih'
        _ ≤ iterTotient 3 (p ^ f p * ∏ q ∈ s, q ^ f q) :=
            iterTotient_three_mul_le_of_coprime hcop

private lemma iterTotient_three_two_pow_mul_odd_prime {p α : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hα : 1 ≤ α) :
    iterTotient 3 (2 ^ α * p) =
      if p = 3 then (if α = 1 then 1 else 2 ^ (α - 2))
      else 2 ^ (α - 1) * iterTotient 2 (p - 1) := by
  have hcop : Nat.Coprime (2 ^ α) p :=
    Nat.Coprime.pow_left α (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      rcases hp_odd with ⟨k, rfl⟩; omega)
  have hphi1 : Nat.totient (2 ^ α * p) = 2 ^ (α - 1) * (p - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega : 0 < α),
      Nat.totient_prime hp]
    simp
  have hphi2 : Nat.totient (Nat.totient (2 ^ α * p)) = 2 ^ (α - 1) * Nat.totient (p - 1) := by
    rw [hphi1, totient_two_pow_mul_of_even (α - 1) (two_dvd_prime_sub_one hp_odd)]
  have h3 : iterTotient 3 (2 ^ α * p) = Nat.totient (2 ^ (α - 1) * Nat.totient (p - 1)) := by
    rw [← hphi2]
    simp only [iterTotient_succ, iterTotient_zero]
  rw [h3]
  by_cases hp3 : p = 3
  · subst hp3
    simp only [↓reduceIte, show 3 - 1 = 2 by decide, Nat.totient_two, mul_one]
    rcases α with _ | _ | α
    · omega
    · simp
    · simp only [show α + 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.totient_prime_pow_succ Nat.prime_two α]
      simp
  · simp only [hp3, ↓reduceIte]
    have hp_gt3 : 3 < p := by
      have := two_lt_of_prime_odd hp hp_odd
      omega
    rw [totient_two_pow_mul_of_even (α - 1) (two_dvd_totient_sub_one_of_gt_three hp_gt3)]
    simp only [iterTotient_succ, iterTotient_zero]

end Helpers

section Section4_2

/-- Global bound for $k = 3$: $\varphi^3(n) \le \Phi^3(n)$ for every positive integer $n > 0$. -/
theorem genTotient_three_le_iterTotient_three {n : ℕ} (hn : 0 < n) :
    genTotient 3 n ≤ iterTotient 3 n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    simpa [genTotient_zero_left] using genTotient_eq_prod_primeFactors 0 hn0
  rw [hprod]
  exact genTotient_three_le_of_finset_prod n.primeFactors n.factorization
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp))

/-- **Lemma (`main.tex:918-928`)**: for $n = 2^\alpha$ ($\alpha > 0$),
$\varphi^3(2^\alpha) = \Phi^3(2^\alpha)$ if and only if $\alpha \in \{1, 2, 3\}$ (i.e.
$n \in \{2, 4, 8\}$). -/
theorem genTotient_three_eq_iterTotient_three_of_two_pow {α : ℕ} (hα : 0 < α) :
    genTotient 3 (2 ^ α) = iterTotient 3 (2 ^ α) ↔ α = 1 ∨ α = 2 ∨ α = 3 := by
  rw [genTotient_three_two_pow, iterTotient_three_two_pow]
  rcases α with _ | _ | _ | _ | _ | _ | α
  · omega
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [show ¬(α + 6 < 6) by omega, ↓reduceIte, show ¬(α + 6 ≤ 2) by omega,
      show α + 6 - 5 = α + 1 by omega, show α + 6 - 3 = α + 3 by omega]
    constructor
    · intro h
      have hlt : 2 ^ (α + 1) < 2 ^ (α + 3) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    · rintro (h | h | h) <;> omega

/-- **Lemma `\label{prime}` (`main.tex:930-945`)**: an odd prime $p$ satisfies
$\varphi^3(p) = \Phi^3(p)$ if and only if $p = 3$, $p = 5$, or $p = 2q^\alpha + 1$ for some odd
prime $q$ and $\alpha \ge 1$. -/
theorem genTotient_three_eq_iterTotient_three_of_odd_prime {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) :
    genTotient 3 p = iterTotient 3 p ↔
      p = 3 ∨ p = 5 ∨ ∃ q α, q.Prime ∧ Odd q ∧ 1 ≤ α ∧ p = 2 * q ^ α + 1 := by
  have hp2 : 2 < p := two_lt_of_prime_odd hp hp_odd
  rw [genTotient_three_odd_prime hp hp_odd, iterTotient_succ_eq, Nat.totient_prime hp,
    genTotient_two_eq_iterTotient_two_iff (by omega : 0 < p - 1)]
  have h2dvd : 2 ∣ p - 1 := two_dvd_prime_sub_one hp_odd
  constructor
  · rintro (h | h | h | ⟨q, α, hq, hq_odd, hα, h | h⟩)
    · omega
    · left; omega
    · right; left; omega
    · exfalso
      have hodd_pow : Odd (q ^ α) := hq_odd.pow
      rw [← h] at hodd_pow
      rcases h2dvd with ⟨k, hk⟩
      rcases hodd_pow with ⟨m, hm⟩
      omega
    · right; right; exact ⟨q, α, hq, hq_odd, hα, by omega⟩
  · rintro (rfl | rfl | ⟨q, α, hq, hq_odd, hα, rfl⟩)
    · right; left; decide
    · right; right; left; decide
    · right; right; right; exact ⟨q, α, hq, hq_odd, hα, Or.inr (by omega)⟩

/-- **Lemma (`main.tex:947-961`)**: for $n = p^2$ with $p$ an odd prime,
$\varphi^3(p^2) = \Phi^3(p^2)$ if and only if $p = 3$. -/
theorem genTotient_three_eq_iterTotient_three_of_odd_prime_sq {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) :
    genTotient 3 (p ^ 2) = iterTotient 3 (p ^ 2) ↔ p = 3 := by
  have hp2 : 2 < p := two_lt_of_prime_odd hp hp_odd
  rw [genTotient_three_odd_prime_sq hp hp_odd, iterTotient_succ_eq,
    Nat.totient_prime_pow hp (by omega : 0 < 2)]
  simp only [Nat.reduceSub, pow_one]
  have hcop : Nat.Coprime p (p - 1) := coprime_prime_sub_one hp
  have hmul : genTotient 2 (p * (p - 1)) = genTotient 2 (p - 1) * Nat.totient (p - 1) := by
    rw [genTotient_mul 2 hcop, genTotient_two_odd_prime hp hp_odd, mul_comm]
  rw [← hmul, genTotient_two_eq_iterTotient_two_iff (Nat.mul_pos hp.pos (by omega))]
  constructor
  · rintro (h | h | h | ⟨q, α, hq, hq_odd, hα, h | h⟩)
    · have : 6 ≤ p * (p - 1) := Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : 2 ≤ p - 1); omega
    · have : 6 ≤ p * (p - 1) := Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : 2 ≤ p - 1); omega
    · have : 6 ≤ p * (p - 1) := Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : 2 ≤ p - 1); omega
    · exfalso
      have heven : 2 ∣ p * (p - 1) := dvd_mul_of_dvd_right (two_dvd_prime_sub_one hp_odd) p
      rw [h] at heven
      rcases hq_odd.pow (n := α) with ⟨m, hm⟩
      rcases heven with ⟨k, hk⟩
      omega
    · have hp_dvd_q : p ∣ q ^ α := by
        have h1 : p ∣ 2 * q ^ α := h ▸ dvd_mul_right p (p - 1)
        exact (hp.coprime_iff_not_dvd.mpr (by
          intro h2; have := Nat.le_of_dvd (by decide) h2; omega)).dvd_of_dvd_mul_left h1
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd_q)
      subst hpq
      have hdiv : p - 1 ∣ 2 * p ^ α := h ▸ dvd_mul_left (p - 1) p
      have hdiv2 : p - 1 ∣ 2 :=
        ((coprime_prime_sub_one hp).symm.pow_right α).dvd_of_dvd_mul_right hdiv
      have hle2 : p - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdiv2
      omega
  · rintro rfl
    right; right; right
    exact ⟨3, 1, by decide, by decide, by decide, Or.inr (by decide)⟩

/-- **Lemma (`main.tex:963-1008`)**: for $n = p^\alpha$ with $p$ an odd prime and $\alpha > 2$,
$\varphi^3(p^\alpha) = \Phi^3(p^\alpha)$ if and only if $p = 3$. -/
theorem genTotient_three_eq_iterTotient_three_of_odd_prime_pow_gt_two {p α : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hα : 2 < α) :
    genTotient 3 (p ^ α) = iterTotient 3 (p ^ α) ↔ p = 3 := by
  have hp2 : 2 < p := two_lt_of_prime_odd hp hp_odd
  rw [genTotient_three_odd_prime_pow_ge_three hp hp_odd (by omega),
    iterTotient_three_odd_prime_pow_ge_three hp (by omega)]
  have hpos1 : p ^ (α - 3) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hpos2 : p - 1 ≠ 0 := by omega
  rw [mul_left_inj' hpos1, mul_left_inj' hpos2]
  constructor
  · intro heq
    have h1 : genTotient 2 (p - 1) ≤ iterTotient 2 (p - 1) :=
      genTotient_two_le_iterTotient_two (by omega)
    have hiter : iterTotient 2 (p - 1) = Nat.totient (Nat.totient (p - 1)) := by
      simp only [iterTotient_succ, iterTotient_zero]
    have h2 : Nat.totient (p - 1) * Nat.totient (Nat.totient (p - 1)) ≤
        Nat.totient ((p - 1) * Nat.totient (p - 1)) :=
      totient_mul_ge_mul (p - 1) (Nat.totient (p - 1))
    have h3 : genTotient 2 (p - 1) * Nat.totient (p - 1) ≤
        Nat.totient (p - 1) * Nat.totient (Nat.totient (p - 1)) := by
      rw [mul_comm (Nat.totient (p - 1)), ← hiter]
      exact Nat.mul_le_mul_right _ h1
    have hmul_eq : Nat.totient ((p - 1) * Nat.totient (p - 1)) =
        Nat.totient (p - 1) * Nat.totient (Nat.totient (p - 1)) := le_antisymm (heq ▸ h3) h2
    have hcop : Nat.Coprime (p - 1) (Nat.totient (p - 1)) :=
      (totient_mul_eq_mul_iff (by omega) (Nat.totient_pos.mpr (by omega))).mp hmul_eq
    by_contra hpne3
    have hp3 : 3 < p := by omega
    have h2g : 2 ∣ Nat.gcd (p - 1) (Nat.totient (p - 1)) :=
      Nat.dvd_gcd (two_dvd_prime_sub_one hp_odd) (two_dvd_totient_sub_one_of_gt_three hp3)
    rw [hcop.gcd_eq_one] at h2g
    omega
  · rintro rfl
    have h22 : genTotient 2 2 = 1 := by
      simpa using genTotient_two_two_pow 1
    simp [h22]

/-- Erratum witness for Lemma (`main.tex:1010-1015`): $n = 12 = 2^2 \cdot 3$ ($\alpha = 2 < 6$,
$p = 3$ odd prime) satisfies $\varphi^3(12) = \Phi^3(12) = 1$, whereas the source lemma asserts
$\alpha = 1$. -/
theorem genTotient_three_twelve_eq_iterTotient_three_twelve :
    genTotient 3 (2 ^ 2 * 3) = iterTotient 3 (2 ^ 2 * 3) := by
  have hcop : Nat.Coprime (2 ^ 2) 3 := by decide
  rw [genTotient_mul 3 hcop, genTotient_three_two_pow 2,
    genTotient_three_odd_prime (by decide) (by decide),
    iterTotient_three_two_pow_mul_odd_prime (by decide) (by decide) (by decide)]
  have h22 : genTotient 2 2 = 1 := by simpa using genTotient_two_two_pow 1
  simp [h22]

/-- **Lemma (repaired, `main.tex:1010-1040`)**: for $n = 2^\alpha p$ with $1 \le \alpha < 6$ and
$p$ an odd prime, $\varphi^3(n) = \Phi^3(n)$ if and only if either $(\alpha = 2, p = 3)$ (i.e.
$n = 12$) or $\alpha = 1$ and $p \in \{3, 5\} \cup \{2q^b + 1 : q \text{ odd prime}, b \ge 1\}$. -/
theorem genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six {p α : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hα1 : 1 ≤ α) (hα6 : α < 6) :
    genTotient 3 (2 ^ α * p) = iterTotient 3 (2 ^ α * p) ↔
      (α = 2 ∧ p = 3) ∨
        (α = 1 ∧ (p = 3 ∨ p = 5 ∨ ∃ q b, q.Prime ∧ Odd q ∧ 1 ≤ b ∧ p = 2 * q ^ b + 1)) := by
  have hcop : Nat.Coprime (2 ^ α) p :=
    Nat.Coprime.pow_left α (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      rcases hp_odd with ⟨k, rfl⟩; omega)
  rw [genTotient_mul 3 hcop, genTotient_three_two_pow,
    genTotient_three_odd_prime hp hp_odd,
    iterTotient_three_two_pow_mul_odd_prime hp hp_odd hα1]
  simp only [hα6, ↓reduceIte, one_mul]
  by_cases hp3 : p = 3
  · subst hp3
    simp only [↓reduceIte]
    have h22 : genTotient 2 (3 - 1) = 1 := by
      simpa using genTotient_two_two_pow 1
    rw [h22]
    interval_cases α <;> simp
  · have hite : (if p = 3 then (if α = 1 then 1 else 2 ^ (α - 2))
        else 2 ^ (α - 1) * iterTotient 2 (p - 1)) = 2 ^ (α - 1) * iterTotient 2 (p - 1) := by
      simp [hp3]
    rw [hite]
    have hp_gt3 : 3 < p := by
      have := two_lt_of_prime_odd hp hp_odd
      omega
    constructor
    · intro heq
      have hle : genTotient 2 (p - 1) ≤ iterTotient 2 (p - 1) :=
        genTotient_two_le_iterTotient_two (by omega)
      have hpos : 0 < iterTotient 2 (p - 1) := iterTotient_pos (by omega) 2
      have hpow_le : 2 ^ (α - 1) ≤ 1 := by
        by_contra hgt
        have h2le : 2 ≤ 2 ^ (α - 1) := by omega
        have hmul : iterTotient 2 (p - 1) < 2 ^ (α - 1) * iterTotient 2 (p - 1) := by
          calc
            iterTotient 2 (p - 1) = 1 * iterTotient 2 (p - 1) := (one_mul _).symm
            _ < 2 ^ (α - 1) * iterTotient 2 (p - 1) :=
                Nat.mul_lt_mul_of_pos_right (by omega) hpos
        omega
      have hαeq : α = 1 := by
        by_contra hne
        have h2le : 2 ≤ 2 ^ (α - 1) := Nat.le_self_pow (by omega) 2
        omega
      subst hαeq
      simp only [Nat.sub_self, pow_zero, one_mul] at heq
      right
      refine ⟨rfl, ?_⟩
      have h3p : genTotient 3 p = iterTotient 3 p := by
        rw [genTotient_three_odd_prime hp hp_odd, iterTotient_succ_eq, Nat.totient_prime hp]
        exact heq
      exact (genTotient_three_eq_iterTotient_three_of_odd_prime hp hp_odd).mp h3p
    · rintro (⟨_, h3⟩ | ⟨rfl, h⟩)
      · exact absurd h3 hp3
      · simp only [Nat.sub_self, pow_zero, one_mul]
        have h3p := (genTotient_three_eq_iterTotient_three_of_odd_prime hp hp_odd).mpr h
        rwa [genTotient_three_odd_prime hp hp_odd, iterTotient_succ_eq, Nat.totient_prime hp] at h3p

/-- **Lemma (`main.tex:1042-1065`)**: for $n = 2^\alpha p$ with $\alpha \ge 6$ and $p$ an odd
prime, $\varphi^3(n) \ne \Phi^3(n)$. -/
theorem genTotient_three_ne_iterTotient_three_of_two_pow_mul_odd_prime_ge_six {p α : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hα : 6 ≤ α) :
    genTotient 3 (2 ^ α * p) ≠ iterTotient 3 (2 ^ α * p) := by
  have hcop : Nat.Coprime (2 ^ α) p :=
    Nat.Coprime.pow_left α (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      rcases hp_odd with ⟨k, rfl⟩; omega)
  rw [genTotient_mul 3 hcop, genTotient_three_two_pow,
    genTotient_three_odd_prime hp hp_odd,
    iterTotient_three_two_pow_mul_odd_prime hp hp_odd (by omega)]
  simp only [show ¬(α < 6) by omega, ↓reduceIte]
  by_cases hp3 : p = 3
  · subst hp3
    simp only [↓reduceIte, show α ≠ 1 by omega]
    have h22 : genTotient 2 (3 - 1) = 1 := by
      simpa using genTotient_two_two_pow 1
    rw [h22, mul_one]
    have hlt : 2 ^ (α - 5) < 2 ^ (α - 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · simp only [hp3, ↓reduceIte]
    have hle : genTotient 2 (p - 1) ≤ iterTotient 2 (p - 1) :=
      genTotient_two_le_iterTotient_two (by have := hp.two_le; omega)
    have hpos : 0 < iterTotient 2 (p - 1) := iterTotient_pos (by have := hp.two_le; omega) 2
    have hpow : 2 ^ (α - 5) < 2 ^ (α - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlt : 2 ^ (α - 5) * genTotient 2 (p - 1) < 2 ^ (α - 1) * iterTotient 2 (p - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) (Nat.mul_lt_mul_of_pos_right hpow hpos)
    omega

/-- **Item 2 (repaired with $\beta \ge 2$, `main.tex:1075-1076`)**: for $n = 2^\alpha p^\beta$
with $p$ an odd prime, $\alpha \ge 1$, and $\beta \ge 2$, $\varphi^3(n) = \Phi^3(n)$ if and only
if $\alpha = 1$ and $p = 3$. -/
theorem genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_pow {p α β : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hα : 1 ≤ α) (hβ : 2 ≤ β) :
    genTotient 3 (2 ^ α * p ^ β) = iterTotient 3 (2 ^ α * p ^ β) ↔ α = 1 ∧ p = 3 := by
  have hcop : Nat.Coprime (2 ^ α) (p ^ β) :=
    Nat.Coprime.pow α β (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      rcases hp_odd with ⟨k, rfl⟩; omega)
  have h2_phi1 : 2 ∣ Nat.totient (p ^ β) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < β)]
    exact dvd_mul_of_dvd_right (two_dvd_prime_sub_one hp_odd) _
  have h2_phi2 : 2 ∣ Nat.totient (Nat.totient (p ^ β)) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < β)]
    have hcop' : Nat.Coprime (p ^ (β - 1)) (p - 1) :=
      Nat.Coprime.pow_left _ (coprime_prime_sub_one hp)
    rw [Nat.totient_mul hcop', Nat.totient_prime_pow hp (by omega : 0 < β - 1)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (two_dvd_prime_sub_one hp_odd) _) _
  have hiter : iterTotient 3 (2 ^ α * p ^ β) = 2 ^ (α - 1) * iterTotient 3 (p ^ β) := by
    have h1 : Nat.totient (2 ^ α * p ^ β) = 2 ^ (α - 1) * Nat.totient (p ^ β) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega : 0 < α)]
      simp
    have h2 : Nat.totient (Nat.totient (2 ^ α * p ^ β)) =
        2 ^ (α - 1) * Nat.totient (Nat.totient (p ^ β)) := by
      rw [h1, totient_two_pow_mul_of_even (α - 1) h2_phi1]
    simp only [iterTotient_succ, iterTotient_zero]
    rw [h2, totient_two_pow_mul_of_even (α - 1) h2_phi2]
  rw [genTotient_mul 3 hcop, hiter]
  have hle_p : genTotient 3 (p ^ β) ≤ iterTotient 3 (p ^ β) :=
    genTotient_three_le_iterTotient_three (pow_pos hp.pos β)
  have hpos_p : 0 < iterTotient 3 (p ^ β) := iterTotient_pos (pow_pos hp.pos β) 3
  have hlt_2 : ∀ _ : α ≠ 1, genTotient 3 (2 ^ α) < 2 ^ (α - 1) := by
    intro hne
    rw [genTotient_three_two_pow]
    split_ifs
    · have : 2 ≤ 2 ^ (α - 1) := Nat.le_self_pow (by omega) 2; omega
    · exact Nat.pow_lt_pow_right (by omega) (by omega)
  constructor
  · intro heq
    have hαeq : α = 1 := by
      by_contra hne
      have hlt : genTotient 3 (2 ^ α) * genTotient 3 (p ^ β) <
          2 ^ (α - 1) * iterTotient 3 (p ^ β) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_p)
          (Nat.mul_lt_mul_of_pos_right (hlt_2 hne) hpos_p)
      omega
    subst hαeq
    simp only [genTotient_three_two_pow, show 1 < 6 by decide, ↓reduceIte, Nat.sub_self,
      pow_zero, one_mul] at heq
    refine ⟨rfl, ?_⟩
    rcases eq_or_lt_of_le hβ with rfl | hgt
    · exact (genTotient_three_eq_iterTotient_three_of_odd_prime_sq hp hp_odd).mp heq
    · exact (genTotient_three_eq_iterTotient_three_of_odd_prime_pow_gt_two hp hp_odd hgt).mp heq
  · rintro ⟨rfl, rfl⟩
    simp only [genTotient_three_two_pow, show 1 < 6 by decide, ↓reduceIte, Nat.sub_self,
      pow_zero, one_mul]
    rcases eq_or_lt_of_le hβ with rfl | hgt
    · exact (genTotient_three_eq_iterTotient_three_of_odd_prime_sq (by decide) (by decide)).mpr rfl
    · exact (genTotient_three_eq_iterTotient_three_of_odd_prime_pow_gt_two (by decide) (by decide)
        hgt).mpr rfl

/-- **Item 1 (`main.tex:1072-1073`)**: for $n = 2^\alpha p^2$ with $\alpha \ge 1$ and $p$ an odd
prime, $\varphi^3(n) = \Phi^3(n)$ if and only if $\alpha = 1$ and $p = 3$. -/
theorem genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_sq {p α : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hα : 1 ≤ α) :
    genTotient 3 (2 ^ α * p ^ 2) = iterTotient 3 (2 ^ α * p ^ 2) ↔ α = 1 ∧ p = 3 :=
  genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_pow hp hp_odd hα le_rfl

/-- Erratum witness for Item 2 (`main.tex:1075-1076`): $n = 10 = 2^1 \cdot 5^1$ ($\alpha = 1,
\beta = 1, p = 5 \ne 3$) satisfies $\varphi^3(10) = \Phi^3(10) = 1$, showing the hypothesis
$\beta \ge 2$ is necessary. -/
theorem genTotient_three_ten_eq_iterTotient_three_ten :
    genTotient 3 (2 ^ 1 * 5 ^ 1) = iterTotient 3 (2 ^ 1 * 5 ^ 1) := by
  simpa using (genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six
    (p := 5) (α := 1) (by decide) (by decide) (by decide) (by decide)).mpr
      (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)

/-- **Item 3 (`main.tex:1078-1079`)**: if $n > 0$ has two or more distinct odd prime factors,
then $\varphi^3(n) \ne \Phi^3(n)$ (in fact $\varphi^3(n) < \Phi^3(n)$). -/
theorem genTotient_three_ne_iterTotient_three_of_two_odd_primes {n p q : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) (hn : 0 < n) :
    genTotient 3 n ≠ iterTotient 3 n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let α := n.factorization 2
  let m := n / 2 ^ α
  have h2dvd : 2 ^ α ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ α * m := (Nat.mul_div_cancel' h2dvd).symm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn_eq; omega
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2m
    have hpow : 2 ^ (α + 1) ∣ n := by
      rw [pow_succ, hn_eq]; exact mul_dvd_mul_left (2 ^ α) h2m
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow
    omega
  have hcop2m : Nat.Coprime (2 ^ α) m :=
    Nat.Coprime.pow_left α (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      rcases hm_odd with ⟨k, hk⟩; omega)
  have hpm : p ∣ m := by
    have hp2 : 2 < p := two_lt_of_prime_odd hp hp_odd
    have hcop2p : Nat.Coprime p (2 ^ α) :=
      Nat.Coprime.pow_right α (hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := Nat.le_of_dvd (by decide) h; omega)
    rw [hn_eq] at hpn
    exact hcop2p.dvd_of_dvd_mul_left hpn
  have hqm : q ∣ m := by
    have hq2 : 2 < q := two_lt_of_prime_odd hq hq_odd
    have hcop2q : Nat.Coprime q (2 ^ α) :=
      Nat.Coprime.pow_right α (hq.coprime_iff_not_dvd.mpr fun h ↦ by
        have := Nat.le_of_dvd (by decide) h; omega)
    rw [hn_eq] at hqn
    exact hcop2q.dvd_of_dvd_mul_left hqn
  -- Split odd m = p^a * m'
  let a := m.factorization p
  let m' := m / p ^ a
  have ha : 0 < a := hp.factorization_pos_of_dvd (Nat.ne_of_gt hm_pos) hpm
  have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hm_eq : m = p ^ a * m' := (Nat.mul_div_cancel' hpa_dvd).symm
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm_eq; omega
  have hcop_pm' : Nat.Coprime (p ^ a) m' := by
    refine Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr fun hpm' ↦ ?_)
    have hpow : p ^ (a + 1) ∣ m := by
      rw [pow_succ, hm_eq]; exact mul_dvd_mul_left (p ^ a) hpm'
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm_pos)).mp hpow
    omega
  have hqm' : q ∣ m' := by
    have hcop_qp : Nat.Coprime q (p ^ a) :=
      Nat.Coprime.pow_right a ((Nat.coprime_primes hq hp).mpr hpq.symm)
    rw [hm_eq] at hqm
    exact hcop_qp.dvd_of_dvd_mul_left hqm
  have hpa_gt1 : 1 < p ^ a := by
    have hge : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  have hm'_gt1 : 1 < m' := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hm'_pos hqm')
  have hm'_odd : Odd m' := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2m'
    have h2m : 2 ∣ m := hm_eq ▸ dvd_mul_of_dvd_right h2m' _
    rcases hm_odd with ⟨k, hk⟩; omega
  -- Strict inequality on m
  have hm_lt : genTotient 3 m < iterTotient 3 m := by
    rw [hm_eq, genTotient_mul 3 hcop_pm']
    calc
      genTotient 3 (p ^ a) * genTotient 3 m'
        ≤ iterTotient 3 (p ^ a) * iterTotient 3 m' :=
          Nat.mul_le_mul (genTotient_three_le_iterTotient_three (pow_pos hp.pos a))
            (genTotient_three_le_iterTotient_three hm'_pos)
      _ < iterTotient 3 (p ^ a * m') :=
          iterTotient_three_mul_lt_of_coprime_odd hp_odd.pow hpa_gt1 hm'_odd hm'_gt1 hcop_pm'
  -- Lift to n = 2^α * m
  have hlt : genTotient 3 n < iterTotient 3 n := by
    rw [hn_eq, genTotient_mul 3 hcop2m]
    rcases eq_or_lt_of_le (Nat.zero_le α) with hzero | hαpos
    · rw [← hzero, pow_zero, one_mul, genTotient_one_right, one_mul]
      exact hm_lt
    · have h4_phi1 : 4 ∣ Nat.totient m := by
        rw [hm_eq, Nat.totient_mul hcop_pm']
        have h2a : 2 ∣ Nat.totient (p ^ a) := by
          rw [Nat.totient_prime_pow hp ha]
          exact dvd_mul_of_dvd_right (two_dvd_prime_sub_one hp_odd) _
        have h2b : 2 ∣ Nat.totient m' := by
          have := Nat.totient_dvd_of_dvd hqm'
          rw [Nat.totient_prime hq] at this
          exact dvd_trans (two_dvd_prime_sub_one hq_odd) this
        rcases h2a with ⟨u, hu⟩; rcases h2b with ⟨v, hv⟩
        exact ⟨u * v, by rw [hu, hv]; ring⟩
      have h2_phi1 : 2 ∣ Nat.totient m := dvd_trans (by decide : 2 ∣ 4) h4_phi1
      have h2_phi2 : 2 ∣ Nat.totient (Nat.totient m) := by
        have := Nat.totient_dvd_of_dvd h4_phi1
        rwa [totient_four] at this
      have hiter_n : iterTotient 3 (2 ^ α * m) = 2 ^ (α - 1) * iterTotient 3 m := by
        have h1 : Nat.totient (2 ^ α * m) = 2 ^ (α - 1) * Nat.totient m := by
          rw [Nat.totient_mul hcop2m, Nat.totient_prime_pow Nat.prime_two hαpos]
          simp
        have h2 : Nat.totient (Nat.totient (2 ^ α * m)) =
            2 ^ (α - 1) * Nat.totient (Nat.totient m) := by
          rw [h1, totient_two_pow_mul_of_even (α - 1) h2_phi1]
        simp only [iterTotient_succ, iterTotient_zero]
        rw [h2, totient_two_pow_mul_of_even (α - 1) h2_phi2]
      have hle2 : genTotient 3 (2 ^ α) ≤ 2 ^ (α - 1) := by
        rw [genTotient_three_two_pow]
        split_ifs
        · exact Nat.one_le_pow _ 2 (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [hiter_n]
      calc
        genTotient 3 (2 ^ α) * genTotient 3 m
          ≤ 2 ^ (α - 1) * genTotient 3 m := Nat.mul_le_mul_right _ hle2
        _ < 2 ^ (α - 1) * iterTotient 3 m :=
            Nat.mul_lt_mul_of_pos_left hm_lt (pow_pos (by decide) _)
  exact Nat.ne_of_lt hlt

/-- Erratum witness for the Main Theorem (`main.tex:1084-1088`): $n = 3$ satisfies
$\varphi^3(3) = \Phi^3(3) = 1$, witnessing the omitted odd family $3^a$. -/
theorem genTotient_three_three_eq_iterTotient_three_three :
    genTotient 3 3 = iterTotient 3 3 :=
  (genTotient_three_eq_iterTotient_three_of_odd_prime (by decide) (by decide)).mpr (Or.inl rfl)

/-- Erratum witness for the Main Theorem (`main.tex:1084-1088`): $n = 9 = 3^2$ satisfies
$\varphi^3(9) = \Phi^3(9) = 1$. -/
theorem genTotient_three_nine_eq_iterTotient_three_nine :
    genTotient 3 9 = iterTotient 3 9 := by
  simpa using (genTotient_three_eq_iterTotient_three_of_odd_prime_sq (p := 3) (by decide)
    (by decide)).mpr rfl

/-- Erratum witness for the Main Theorem (`main.tex:1084-1088`): $n = 7 = 2 \cdot 3^1 + 1$
satisfies $\varphi^3(7) = \Phi^3(7) = 1$, witnessing the omitted odd family $p = 2q^b + 1$. -/
theorem genTotient_three_seven_eq_iterTotient_three_seven :
    genTotient 3 7 = iterTotient 3 7 :=
  (genTotient_three_eq_iterTotient_three_of_odd_prime (by decide) (by decide)).mpr
    (Or.inr (Or.inr ⟨3, 1, by decide, by decide, by decide, by decide⟩))

/-- Erratum witness for the Main Theorem (`main.tex:1084-1088`): neither $n = 3$ nor $n = 7$
belongs to the paper's stated list $\{5, 10, 12\} \cup \{d \mid 8\} \cup \{2 \cdot 3^a\} \cup
\{2p : p = 2q^b + 1\}$. -/
theorem three_and_seven_not_in_eq3_paper_list :
    (¬ ((3 : ℕ) ∣ 8 ∨ (3 : ℕ) = 5 ∨ (3 : ℕ) = 10 ∨ (3 : ℕ) = 12 ∨
        (∃ a : ℕ, (3 : ℕ) = 2 * 3 ^ a) ∨
        (∃ p q b : ℕ, p.Prime ∧ q.Prime ∧ Odd q ∧ 1 ≤ b ∧ p = 2 * q ^ b + 1 ∧ (3 : ℕ) = 2 * p))) ∧
    (¬ ((7 : ℕ) ∣ 8 ∨ (7 : ℕ) = 5 ∨ (7 : ℕ) = 10 ∨ (7 : ℕ) = 12 ∨
        (∃ a : ℕ, (7 : ℕ) = 2 * 3 ^ a) ∨
        (∃ p q b : ℕ, p.Prime ∧ q.Prime ∧ Odd q ∧ 1 ≤ b ∧ p = 2 * q ^ b + 1 ∧
          (7 : ℕ) = 2 * p))) := by
  constructor
  · rintro (h | h | h | h | ⟨a, h⟩ | ⟨p, q, b, _, _, _, _, _, h⟩)
    · revert h; decide
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro (h | h | h | h | ⟨a, h⟩ | ⟨p, q, b, _, _, _, _, _, h⟩)
    · revert h; decide
    · omega
    · omega
    · omega
    · omega
    · omega

/-- **Main Theorem (repaired, `main.tex:1084-1088`)**: for every positive integer $n > 0$,
$\varphi^3(n) = \Phi^3(n)$ if and only if $n$ is a divisor of $8$, $n \in \{5, 10, 12\}$,
$n \in \{3^a, 2 \cdot 3^a\}$ for some $a \ge 1$, or $n \in \{p, 2p\}$ for a prime
$p = 2q^b + 1$ with $q$ an odd prime and $b \ge 1$. -/
theorem genTotient_three_eq_iterTotient_three_iff {n : ℕ} (hn : 0 < n) :
    genTotient 3 n = iterTotient 3 n ↔
      n ∣ 8 ∨ n = 5 ∨ n = 10 ∨ n = 12 ∨
        (∃ a : ℕ, 1 ≤ a ∧ (n = 3 ^ a ∨ n = 2 * 3 ^ a)) ∨
        (∃ p q b : ℕ, p.Prime ∧ q.Prime ∧ Odd q ∧ 1 ≤ b ∧ p = 2 * q ^ b + 1 ∧
          (n = p ∨ n = 2 * p)) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hprod_self : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    simpa [genTotient_zero_left] using genTotient_eq_prod_primeFactors 0 hn0
  constructor
  · intro heq
    let oddP := n.primeFactors.filter (fun p ↦ p ≠ 2)
    by_cases hcard : 2 ≤ oddP.card
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < oddP.card)
      simp only [oddP, Finset.mem_filter] at hp hq
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
      exact absurd heq (genTotient_three_ne_iterTotient_three_of_two_odd_primes hpp
        (hpp.odd_of_ne_two hp.2) hqp (hqp.odd_of_ne_two hq.2) hpq
        (Nat.dvd_of_mem_primeFactors hp.1) (Nat.dvd_of_mem_primeFactors hq.1) hn)
    · have hle : oddP.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · -- Only prime factor (if any) is 2
        have hsub : n.primeFactors ⊆ {2} := by
          intro p hp
          simp only [Finset.mem_singleton]
          by_contra hp2
          have hmem : p ∈ oddP := Finset.mem_filter.mpr ⟨hp, hp2⟩
          exact absurd h0 (Finset.card_pos.mpr ⟨p, hmem⟩).ne'
        have hn_eq : n = 2 ^ n.factorization 2 := by
          conv_lhs => rw [hprod_self]
          by_cases h2 : 2 ∈ n.primeFactors
          · have hpf : n.primeFactors = {2} :=
              Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2)
            simp [hpf]
          · have hpf : n.primeFactors = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp
              have := Finset.mem_singleton.mp (hsub hp)
              subst this; exact h2 hp
            have hv0 : n.factorization 2 = 0 :=
              Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ h2)
            simp [hpf, hv0]
        rcases eq_or_lt_of_le (Nat.zero_le (n.factorization 2)) with hzero | hpos
        · left; rw [hn_eq, ← hzero, pow_zero]; decide
        · rw [hn_eq] at heq
          rcases (genTotient_three_eq_iterTotient_three_of_two_pow hpos).mp heq with
            h1' | h2' | h3'
          · left; rw [hn_eq, h1']; decide
          · left; rw [hn_eq, h2']; decide
          · left; rw [hn_eq, h3']; decide
      · -- Exactly one odd prime factor p
        obtain ⟨p, hoddP⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ oddP := by rw [hoddP]; exact Finset.mem_singleton_self p
        have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp_mem).1
        have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp_mem).2
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_odd : Odd p := hpp.odd_of_ne_two hp2
        set α := n.factorization 2
        set β := n.factorization p
        have hβ : 0 < β := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_pf)
        have hsub : n.primeFactors ⊆ {2, p} := by
          intro q hq
          by_cases hq2 : q = 2
          · simp [hq2]
          · have hqmem : q ∈ oddP := Finset.mem_filter.mpr ⟨hq, hq2⟩
            rw [hoddP, Finset.mem_singleton] at hqmem
            simp [hqmem]
        have hn_eq : n = 2 ^ α * p ^ β := by
          conv_lhs => rw [hprod_self]
          by_cases h2 : 2 ∈ n.primeFactors
          · have hpf : n.primeFactors = {2, p} := by
              refine Finset.Subset.antisymm hsub ?_
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> assumption
            rw [hpf, Finset.prod_pair hp2.symm]
          · have hpf : n.primeFactors = {p} := by
              refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hp_pf)
              intro q hq
              have := hsub hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact absurd hq h2
              · exact Finset.mem_singleton_self q
            have hv0 : α = 0 :=
              Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ h2)
            rw [hpf, Finset.prod_singleton, hv0, pow_zero, one_mul]
        rw [hn_eq] at heq
        rcases eq_or_lt_of_le (Nat.zero_le α) with hα0 | hαpos
        · -- α = 0: n = p^β
          have hα0' : α = 0 := hα0.symm
          simp only [hα0', pow_zero, one_mul] at heq hn_eq
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hβ) with hβ1 | hβgt1
          · have hβ1' : β = 1 := hβ1.symm
            simp only [hβ1', pow_one] at heq hn_eq
            rcases (genTotient_three_eq_iterTotient_three_of_odd_prime hpp hp_odd).mp heq with
              rfl | rfl | ⟨q, b, hq, hq_odd, hb, rfl⟩
            · right; right; right; right; left
              exact ⟨1, le_rfl, Or.inl (by rw [hn_eq]; ring)⟩
            · right; left; exact hn_eq
            · right; right; right; right; right
              exact ⟨2 * q ^ b + 1, q, b, hpp, hq, hq_odd, hb, rfl, Or.inl hn_eq⟩
          · have hp3 : p = 3 := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hβgt1) with hβ2 | hβgt2
              · rw [← hβ2] at heq
                exact (genTotient_three_eq_iterTotient_three_of_odd_prime_sq hpp hp_odd).mp heq
              · exact (genTotient_three_eq_iterTotient_three_of_odd_prime_pow_gt_two hpp hp_odd
                  hβgt2).mp heq
            subst hp3
            right; right; right; right; left
            exact ⟨β, hβ, Or.inl hn_eq⟩
        · -- α ≥ 1: n = 2^α * p^β
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hβ) with hβ1 | hβgt1
          · have hβ1' : β = 1 := hβ1.symm
            simp only [hβ1', pow_one] at heq hn_eq
            by_cases hα6 : α < 6
            · rcases (genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six
                hpp hp_odd hαpos hα6).mp heq with
                ⟨hα2, rfl⟩ | ⟨hα1, rfl | rfl | ⟨q, b, hq, hq_odd, hb, rfl⟩⟩
              · right; right; right; left; rw [hn_eq, hα2]; norm_num
              · right; right; right; right; left
                exact ⟨1, le_rfl, Or.inr (by rw [hn_eq, hα1]; ring)⟩
              · right; right; left; rw [hn_eq, hα1]; norm_num
              · right; right; right; right; right
                exact ⟨2 * q ^ b + 1, q, b, hpp, hq, hq_odd, hb, rfl,
                  Or.inr (by rw [hn_eq, hα1]; ring)⟩
            · exact absurd heq
                (genTotient_three_ne_iterTotient_three_of_two_pow_mul_odd_prime_ge_six
                  hpp hp_odd (by omega))
          · obtain ⟨hα1, rfl⟩ :=
              (genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_pow
                hpp hp_odd hαpos (by omega)).mp heq
            right; right; right; right; left
            exact ⟨β, hβ, Or.inr (by rw [hn_eq, hα1, pow_one])⟩
  · rintro (hdvd8 | rfl | rfl | rfl | ⟨a, ha, rfl | rfl⟩ |
      ⟨p, q, b, hp, hq, hq_odd, hb, rfl, rfl | rfl⟩)
    · have hle8 : n ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
      interval_cases n
      · simp
      · simpa using (genTotient_three_eq_iterTotient_three_of_two_pow (α := 1) (by omega)).mpr
          (Or.inl rfl)
      · exfalso; revert hdvd8; decide
      · simpa using (genTotient_three_eq_iterTotient_three_of_two_pow (α := 2) (by omega)).mpr
          (Or.inr (Or.inl rfl))
      · exfalso; revert hdvd8; decide
      · exfalso; revert hdvd8; decide
      · exfalso; revert hdvd8; decide
      · simpa using (genTotient_three_eq_iterTotient_three_of_two_pow (α := 3) (by omega)).mpr
          (Or.inr (Or.inr rfl))
    · exact (genTotient_three_eq_iterTotient_three_of_odd_prime (by decide) (by decide)).mpr
        (Or.inr (Or.inl rfl))
    · simpa using genTotient_three_ten_eq_iterTotient_three_ten
    · simpa using genTotient_three_twelve_eq_iterTotient_three_twelve
    · rcases eq_or_lt_of_le ha with rfl | hgt1
      · simpa using genTotient_three_three_eq_iterTotient_three_three
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with rfl | hgt2
        · simpa using genTotient_three_nine_eq_iterTotient_three_nine
        · exact (genTotient_three_eq_iterTotient_three_of_odd_prime_pow_gt_two
            (by decide) (by decide) hgt2).mpr rfl
    · rcases eq_or_lt_of_le ha with rfl | hgt1
      · simpa using (genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six
          (p := 3) (α := 1) (by decide) (by decide) (by decide) (by decide)).mpr
            (Or.inr ⟨rfl, Or.inl rfl⟩)
      · simpa only [pow_one] using
          (genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_pow
            (p := 3) (α := 1) (β := a) (by decide) (by decide) le_rfl hgt1).mpr ⟨rfl, rfl⟩
    · have hp_odd : Odd (2 * q ^ b + 1) := ⟨q ^ b, by ring⟩
      exact (genTotient_three_eq_iterTotient_three_of_odd_prime hp hp_odd).mpr
        (Or.inr (Or.inr ⟨q, b, hq, hq_odd, hb, rfl⟩))
    · have hp_odd : Odd (2 * q ^ b + 1) := ⟨q ^ b, by ring⟩
      simpa only [pow_one] using
        (genTotient_three_eq_iterTotient_three_of_two_pow_mul_odd_prime_lt_six
          (p := 2 * q ^ b + 1) (α := 1) hp hp_odd le_rfl (by decide : 1 < 6)).mpr
          (Or.inr ⟨rfl, Or.inr (Or.inr ⟨q, b, hq, hq_odd, hb, rfl⟩)⟩)

/-- **Concluding remark (`main.tex:1090-1102`)**: every positive integer $n$ satisfying
$\varphi^3(n) = \Phi^3(n)$ has cyclic second group of units $U^2(\mathbb{Z}/n\mathbb{Z})$. -/
theorem isCyclic_iteratedUnits_two_of_genTotient_three_eq_iterTotient_three {n : ℕ} [NeZero n]
    (h : genTotient 3 n = iterTotient 3 n) :
    IsCyclic (iteratedUnits 2 (ZMod n)) := by
  rw [isCyclic_iteratedUnits_two_iff]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases (genTotient_three_eq_iterTotient_three_iff hn).mp h with
    hdvd8 | rfl | rfl | rfl | ⟨a, _, rfl | rfl⟩ | ⟨p, q, b, hp, hq, hq_odd, hb, rfl, rfl | rfl⟩
  · right; right; exact dvd_trans hdvd8 (by decide)
  · left; exact ⟨5, by decide, by decide, Or.inl rfl, by decide⟩
  · left; exact ⟨5, by decide, by decide, Or.inl rfl, by decide⟩
  · right; right; decide
  · right; left; exact ⟨a, ⟨8, by ring⟩⟩
  · right; left; exact ⟨a, ⟨4, by ring⟩⟩
  · left
    have hp_odd : Odd (2 * q ^ b + 1) := ⟨q ^ b, by ring⟩
    exact ⟨2 * q ^ b + 1, hp, hp_odd, Or.inr ⟨q, b, hq, hq_odd, hb, rfl⟩, ⟨24, by ring⟩⟩
  · left
    have hp_odd : Odd (2 * q ^ b + 1) := ⟨q ^ b, by ring⟩
    exact ⟨2 * q ^ b + 1, hp, hp_odd, Or.inr ⟨q, b, hq, hq_odd, hb, rfl⟩, ⟨12, by ring⟩⟩

end Section4_2

end Papers.arxiv_2111_13474

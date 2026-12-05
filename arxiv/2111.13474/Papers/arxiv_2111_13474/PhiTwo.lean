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
public import Mathlib.RingTheory.ZMod.UnitsCyclic

import Papers.arxiv_2111_13474.ProductFormula
import Papers.arxiv_2111_13474.Structure
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Equation $\varphi^2(n) = \Phi^2(n)$ and the Bound $\varphi^2(n) \le \Phi^2(n)$

This module formalizes Section 4.1 of El-Hindi--Kadri (`arXiv:2111.13474`), completely solving
the equation $\varphi^2(n) = \Phi^2(n)$ for positive integers $n$, establishing its equivalence
with the cyclicity of $(\mathbb{Z}/n\mathbb{Z})^\times$, and proving the global inequality
$\varphi^2(n) \le \Phi^2(n)$ for all $n > 0$.

## Main declarations

- `genTotient_two_eq_iterTotient_two_of_two_pow`: solutions of the form $n = 2^\alpha$
  ($\alpha > 0$) are $\alpha \in \{1, 2\}$.
- `genTotient_two_eq_iterTotient_two_of_odd_prime_pow`: every odd prime power $n = p^\alpha$
  ($\alpha > 0$) satisfies $\varphi^2(n) = \Phi^2(n)$ (`\label{lem14}`).
- `genTotient_two_eq_iterTotient_two_of_two_pow_mul_odd_prime_pow`: for $n = 2^\alpha p^\beta$
  ($p$ odd prime, $\beta > 0$), $\varphi^2(n) = \Phi^2(n) \iff \alpha \in \{0, 1\}$ (`\label{pr}`).
- `genTotient_two_le_iterTotient_two`: $\varphi^2(n) \le \Phi^2(n)$ for all $n > 0$ (`\label{gr}`).
- `genTotient_two_ne_iterTotient_two_of_two_odd_primes`: no solution has two or more distinct odd
  prime factors.
- `genTotient_two_eq_iterTotient_two_iff`: repaired characterization of $\varphi^2(n) = \Phi^2(n)$
  for all $n > 0$ (including $n = 1$), with witness `genTotient_two_one_eq_iterTotient_two_one` and
  the cyclicity equivalence `genTotient_two_eq_iterTotient_two_iff_isCyclic_units` (`\label{eq1}`).

## Source correspondence

- `main.tex` (`arXiv:2111.13474`), Section 4.1 (`main.tex:660-906`):
  - Lemma (`main.tex:671-681`): `genTotient_two_eq_iterTotient_two_of_two_pow`.
  - Lemma `\label{lem14}` (`main.tex:683-699`):
    `genTotient_two_eq_iterTotient_two_of_odd_prime_pow`.
  - Lemma `\label{pr}` (`main.tex:701-769`):
    `genTotient_two_eq_iterTotient_two_of_two_pow_mul_odd_prime_pow`.
  - Lemma (`main.tex:771-811`): `genTotient_two_ne_iterTotient_two_of_two_odd_primes`.
  - Theorem `\label{eq1}` (`main.tex:815-818`): `genTotient_two_eq_iterTotient_two_iff`,
    `genTotient_two_eq_iterTotient_two_iff_of_two_le`,
    `genTotient_two_one_eq_iterTotient_two_one`.
  - Cyclicity remark (`main.tex:821-828`):
    `genTotient_two_eq_iterTotient_two_iff_isCyclic_units`.
  - Corollary `\label{gr}` (`main.tex:830-906`): `genTotient_two_le_iterTotient_two`.
-/

public section

namespace Papers.arxiv_2111_13474

open scoped BigOperators

section Helpers

private lemma iterTotient_two_two_pow (α : ℕ) :
    iterTotient 2 (2 ^ α) = if α ≤ 1 then 1 else 2 ^ (α - 2) := by
  rcases α with _ | _ | α
  · simp
  · simp
  · simp only [show ¬(α + 2 ≤ 1) by omega, ↓reduceIte,
      iterTotient_succ, iterTotient_zero]
    rw [Nat.totient_prime_pow_succ Nat.prime_two (α + 1), show 2 - 1 = 1 by decide, mul_one,
      Nat.totient_prime_pow_succ Nat.prime_two α, show 2 - 1 = 1 by decide, mul_one]
    congr 1

private lemma iterTotient_two_odd_prime_pow {p α : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hα : 0 < α) :
    iterTotient 2 (p ^ α) =
      if α = 1 then Nat.totient (p - 1)
      else Nat.totient (p - 1) * (p - 1) * p ^ (α - 2) := by
  have hp2 : 2 < p := by
    have := hp.two_le
    rcases eq_or_lt_of_le this with rfl | hgt
    · exact absurd hp_odd (by decide)
    · exact hgt
  rw [iterTotient_succ, iterTotient_succ, iterTotient_zero, Nat.totient_prime_pow hp hα]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hα) with rfl | hgt
  · simp
  · have hne : α ≠ 1 := by omega
    rw [ite_eq_right (by omega : ¬α = 1)]
    have hcop : Nat.Coprime (p ^ (α - 1)) (p - 1) :=
      Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega : 0 < α - 1)]
    have hsub : α - 1 - 1 = α - 2 := by omega
    rw [hsub]
    ring

private lemma two_dvd_totient_of_odd_prime_dvd {n p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hpn : p ∣ n) : 2 ∣ Nat.totient n := by
  have h1 : Nat.totient p ∣ Nat.totient n := Nat.totient_dvd_of_dvd hpn
  rw [Nat.totient_prime hp] at h1
  have h2 : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  exact dvd_trans h2 h1

end Helpers

section Section4_1

/-- **Lemma (`main.tex:671-681`)**: for a positive power of $2$, $n = 2^\alpha$ ($\alpha > 0$),
$\varphi^2(2^\alpha) = \Phi^2(2^\alpha)$ if and only if $\alpha = 1$ or $\alpha = 2$. -/
theorem genTotient_two_eq_iterTotient_two_of_two_pow {α : ℕ} (hα : 0 < α) :
    genTotient 2 (2 ^ α) = iterTotient 2 (2 ^ α) ↔ α = 1 ∨ α = 2 := by
  rw [genTotient_two_two_pow, iterTotient_two_two_pow]
  rcases α with _ | _ | _ | _ | α
  · omega
  · simp
  · simp
  · simp
  · simp only [show ¬(α + 4 < 4) by omega, ↓reduceIte, show ¬(α + 4 ≤ 1) by omega,
      show α + 4 - 3 = α + 1 by omega, show α + 4 - 2 = α + 2 by omega]
    constructor
    · intro h
      have hlt : 2 ^ (α + 1) < 2 ^ (α + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    · rintro (h | h) <;> omega

/-- **Lemma `\label{lem14}` (`main.tex:683-699`)**: for every odd prime $p$ and every $\alpha > 0$,
$\varphi^2(p^\alpha) = \Phi^2(p^\alpha)$. -/
theorem genTotient_two_eq_iterTotient_two_of_odd_prime_pow {p α : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hα : 0 < α) :
    genTotient 2 (p ^ α) = iterTotient 2 (p ^ α) := by
  rw [iterTotient_two_odd_prime_pow hp hp_odd hα]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hα) with rfl | hgt
  · simp [genTotient_two_odd_prime hp hp_odd]
  · rw [ite_eq_right (by omega : ¬α = 1), genTotient_two_odd_prime_pow_ge_two hp hp_odd (by omega)]

/-- **Lemma `\label{pr}` (`main.tex:701-769`)**: for $n = 2^\alpha p^\beta$ with $p$ an odd prime
and $\beta > 0$, $\varphi^2(n) = \Phi^2(n)$ if and only if $\alpha = 0$ or $\alpha = 1$. -/
theorem genTotient_two_eq_iterTotient_two_of_two_pow_mul_odd_prime_pow {p α β : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hβ : 0 < β) :
    genTotient 2 (2 ^ α * p ^ β) = iterTotient 2 (2 ^ α * p ^ β) ↔ α = 0 ∨ α = 1 := by
  have hcop : Nat.Coprime (2 ^ α) (p ^ β) :=
    Nat.Coprime.pow α β (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      rcases hp_odd with ⟨k, rfl⟩; omega)
  rw [genTotient_mul 2 hcop]
  rcases α with _ | α
  · simp [genTotient_two_eq_iterTotient_two_of_odd_prime_pow hp hp_odd hβ]
  · have h2dvd : 2 ∣ Nat.totient (p ^ β) :=
      two_dvd_totient_of_odd_prime_dvd hp hp_odd (dvd_pow_self p (by omega))
    have hphi : iterTotient 2 (2 ^ (α + 1) * p ^ β) = 2 ^ α * iterTotient 2 (p ^ β) := by
      rw [iterTotient_succ, iterTotient_succ, iterTotient_zero, Nat.totient_mul hcop,
        Nat.totient_prime_pow Nat.prime_two (by omega : 0 < α + 1)]
      simp only [Nat.add_sub_cancel, Nat.reduceSub, mul_one]
      rw [totient_two_pow_mul_of_even α h2dvd, iterTotient_succ, iterTotient_succ,
        iterTotient_zero]
    rw [hphi, genTotient_two_eq_iterTotient_two_of_odd_prime_pow hp hp_odd hβ]
    have hpos : 0 < iterTotient 2 (p ^ β) := iterTotient_pos (pow_pos hp.pos β) 2
    rw [mul_left_inj' (Nat.ne_of_gt hpos), genTotient_two_two_pow]
    rcases α with _ | _ | _ | α
    · simp
    · simp
    · simp
    · simp only [show ¬(α + 4 < 4) by omega, ↓reduceIte, show α + 4 - 3 = α + 1 by omega]
      constructor
      · intro h
        have hlt : 2 ^ (α + 1) < 2 ^ (α + 3) := Nat.pow_lt_pow_right (by omega) (by omega)
        have h3 : α + 1 + 1 + 1 = α + 3 := by omega
        rw [h3] at h
        omega
      · rintro (h | h) <;> omega

/-- **Corollary `\label{gr}` (`main.tex:830-906`)**: for every positive integer $n > 0$,
$\varphi^2(n) \le \Phi^2(n)$. -/
theorem genTotient_two_le_iterTotient_two {n : ℕ} (hn : 0 < n) :
    genTotient 2 n ≤ iterTotient 2 n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [genTotient_eq_prod_primeFactors 2 hn0]
  have hprod_tot : Nat.totient n = ∏ p ∈ n.primeFactors, Nat.totient (p ^ n.factorization p) := by
    simpa [genTotient_one_left] using genTotient_eq_prod_primeFactors 1 hn0
  have hstep1 : ∏ p ∈ n.primeFactors, genTotient 2 (p ^ n.factorization p) ≤
      ∏ p ∈ n.primeFactors, Nat.totient (Nat.totient (p ^ n.factorization p)) := by
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hiter : iterTotient 2 (p ^ n.factorization p) =
        Nat.totient (Nat.totient (p ^ n.factorization p)) := by
      simp only [iterTotient_succ, iterTotient_zero]
    rw [← hiter]
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [genTotient_two_two_pow, iterTotient_two_two_pow]
      split_ifs <;> try omega
      · exact Nat.one_le_pow _ 2 (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    · have hp_odd : Odd p := hprime.odd_of_ne_two hp2
      exact le_of_eq (genTotient_two_eq_iterTotient_two_of_odd_prime_pow hprime hp_odd hpos)
  calc
    ∏ p ∈ n.primeFactors, genTotient 2 (p ^ n.factorization p)
      ≤ ∏ p ∈ n.primeFactors, Nat.totient (Nat.totient (p ^ n.factorization p)) := hstep1
    _ ≤ Nat.totient (∏ p ∈ n.primeFactors, Nat.totient (p ^ n.factorization p)) :=
      totient_prod_ge_prod _ _
    _ = iterTotient 2 n := by
      rw [← hprod_tot]
      simp only [iterTotient_succ, iterTotient_zero]

/-- **Lemma (`main.tex:771-811`)**: if $n > 0$ has at least two distinct odd prime factors, then
$\varphi^2(n) \ne \Phi^2(n)$ (in fact $\varphi^2(n) < \Phi^2(n)$). -/
theorem genTotient_two_ne_iterTotient_two_of_two_odd_primes {n p q : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) (hn : 0 < n) :
    genTotient 2 n ≠ iterTotient 2 n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let a := n.factorization p
  let m := n / p ^ a
  have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hpn
  have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' hpa_dvd).symm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn_eq; omega
  have hcop : Nat.Coprime (p ^ a) m := by
    refine Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr fun hpm ↦ ?_)
    have hpow : p ^ (a + 1) ∣ n := by
      rw [pow_succ, hn_eq]
      exact mul_dvd_mul_left (p ^ a) hpm
    have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hpow
    omega
  have hqm : q ∣ m := by
    have hq_cop : Nat.Coprime q (p ^ a) :=
      Nat.Coprime.pow_right a ((Nat.coprime_primes hq hp).mpr hpq.symm)
    rw [hn_eq] at hqn
    exact hq_cop.dvd_of_dvd_mul_left hqn
  have h2p : 2 ∣ Nat.totient (p ^ a) :=
    two_dvd_totient_of_odd_prime_dvd hp hp_odd (dvd_pow_self p (by omega))
  have h2m : 2 ∣ Nat.totient m := two_dvd_totient_of_odd_prime_dvd hq hq_odd hqm
  have hgcd : 1 < Nat.gcd (Nat.totient (p ^ a)) (Nat.totient m) := by
    have h2g : 2 ∣ Nat.gcd (Nat.totient (p ^ a)) (Nat.totient m) := Nat.dvd_gcd h2p h2m
    have hgpos : 0 < Nat.gcd (Nat.totient (p ^ a)) (Nat.totient m) :=
      Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (pow_pos hp.pos a))
    have h2le : 2 ≤ Nat.gcd (Nat.totient (p ^ a)) (Nat.totient m) := Nat.le_of_dvd hgpos h2g
    omega
  have hlt : genTotient 2 n < iterTotient 2 n := by
    rw [hn_eq, genTotient_mul 2 hcop, iterTotient_succ, iterTotient_succ, iterTotient_zero,
      Nat.totient_mul hcop]
    calc
      genTotient 2 (p ^ a) * genTotient 2 m
        ≤ iterTotient 2 (p ^ a) * iterTotient 2 m :=
          Nat.mul_le_mul (genTotient_two_le_iterTotient_two (pow_pos hp.pos a))
            (genTotient_two_le_iterTotient_two hm_pos)
      _ = Nat.totient (Nat.totient (p ^ a)) * Nat.totient (Nat.totient m) := by
          simp only [iterTotient_succ, iterTotient_zero]
      _ < Nat.totient (Nat.totient (p ^ a) * Nat.totient m) :=
          totient_mul_gt_mul_of_one_lt_gcd (Nat.totient_pos.mpr (pow_pos hp.pos a))
            (Nat.totient_pos.mpr hm_pos) hgcd
  exact Nat.ne_of_lt hlt

/-- Erratum witness for Theorem `\label{eq1}` (`main.tex:815-818`): $n = 1$ satisfies
$\varphi^2(1) = \Phi^2(1) = 1$. -/
theorem genTotient_two_one_eq_iterTotient_two_one :
    genTotient 2 1 = iterTotient 2 1 := by
  simp

/-- Erratum witness for Theorem `\label{eq1}` (`main.tex:815-818`): $n = 1$ does not belong to the
paper's listed family $\{2, 4\} \cup \{p^\alpha, 2p^\alpha : p \text{ odd prime}, \alpha \ge 1\}$.
-/
theorem one_not_in_eq1_paper_list :
    ¬ ((1 : ℕ) = 2 ∨ (1 : ℕ) = 4 ∨
      ∃ p α, p.Prime ∧ Odd p ∧ 1 ≤ α ∧ ((1 : ℕ) = p ^ α ∨ (1 : ℕ) = 2 * p ^ α)) := by
  rintro (h | h | ⟨p, α, hp, _, hα, h | h⟩)
  · omega
  · omega
  · have hge : 2 ≤ p ^ α := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  · have hpos : 1 ≤ p ^ α := Nat.one_le_pow α p hp.pos
    omega

/-- **Theorem `\label{eq1}` (repaired, `main.tex:815-818`)**: for every positive integer $n > 0$,
$\varphi^2(n) = \Phi^2(n)$ if and only if $n \in \{1, 2, 4\}$ or $n \in \{p^\alpha, 2p^\alpha\}$
for an odd prime $p$ and $\alpha \ge 1$. -/
theorem genTotient_two_eq_iterTotient_two_iff {n : ℕ} (hn : 0 < n) :
    genTotient 2 n = iterTotient 2 n ↔
      n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p α, p.Prime ∧ Odd p ∧ 1 ≤ α ∧ (n = p ^ α ∨ n = 2 * p ^ α) := by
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
      exact absurd heq (genTotient_two_ne_iterTotient_two_of_two_odd_primes hpp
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
          have : oddP.Nonempty := ⟨p, hmem⟩
          exact absurd h0 (Finset.card_pos.mpr this).ne'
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
        · left; rw [hn_eq, ← hzero, pow_zero]
        · rw [hn_eq] at heq
          rcases (genTotient_two_eq_iterTotient_two_of_two_pow hpos).mp heq with h1' | h2'
          · right; left; rw [hn_eq, h1']; norm_num
          · right; right; left; rw [hn_eq, h2']; norm_num
      · -- Exactly one odd prime factor p
        obtain ⟨p, hoddP⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ oddP := by rw [hoddP]; exact Finset.mem_singleton_self p
        have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp_mem).1
        have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp_mem).2
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_odd : Odd p := hpp.odd_of_ne_two hp2
        have hβ : 0 < n.factorization p :=
          hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_pf)
        have hsub : n.primeFactors ⊆ {2, p} := by
          intro q hq
          by_cases hq2 : q = 2
          · simp [hq2]
          · have hqmem : q ∈ oddP := Finset.mem_filter.mpr ⟨hq, hq2⟩
            rw [hoddP, Finset.mem_singleton] at hqmem
            simp [hqmem]
        have hn_eq : n = 2 ^ n.factorization 2 * p ^ n.factorization p := by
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
            have hv0 : n.factorization 2 = 0 :=
              Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ h2)
            simp [hpf, hv0]
        rw [hn_eq] at heq
        have hα := (genTotient_two_eq_iterTotient_two_of_two_pow_mul_odd_prime_pow hpp
          hp_odd hβ).mp heq
        right; right; right
        refine ⟨p, n.factorization p, hpp, hp_odd, hβ, ?_⟩
        rcases hα with h0' | h1'
        · left; conv_lhs => rw [hn_eq, h0']; simp
        · right; conv_lhs => rw [hn_eq, h1']; simp
  · rintro (rfl | rfl | rfl | ⟨p, α, hp, hp_odd, hα, rfl | rfl⟩)
    · exact genTotient_two_one_eq_iterTotient_two_one
    · exact (genTotient_two_eq_iterTotient_two_of_two_pow (α := 1) (by omega)).mpr (Or.inl rfl)
    · exact (genTotient_two_eq_iterTotient_two_of_two_pow (α := 2) (by omega)).mpr (Or.inr rfl)
    · exact genTotient_two_eq_iterTotient_two_of_odd_prime_pow hp hp_odd hα
    · simpa only [pow_one] using
        (genTotient_two_eq_iterTotient_two_of_two_pow_mul_odd_prime_pow hp hp_odd hα
          (α := 1)).mpr (Or.inr rfl)

/-- **Theorem `\label{eq1}` for $n \ge 2$ (`main.tex:815-818`)**: for $n \ge 2$,
$\varphi^2(n) = \Phi^2(n)$ if and only if $n \in \{2, 4\}$ or $n \in \{p^\alpha, 2p^\alpha\}$ for an
odd prime $p$ and $\alpha \ge 1$. -/
theorem genTotient_two_eq_iterTotient_two_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    genTotient 2 n = iterTotient 2 n ↔
      n = 2 ∨ n = 4 ∨
        ∃ p α, p.Prime ∧ Odd p ∧ 1 ≤ α ∧ (n = p ^ α ∨ n = 2 * p ^ α) := by
  rw [genTotient_two_eq_iterTotient_two_iff (by omega)]
  have h1 : n ≠ 1 := by omega
  simp [h1]

/-- **Cyclicity equivalence (`main.tex:821-828`)**: for every positive integer $n > 0$,
$\varphi^2(n) = \Phi^2(n)$ if and only if $(\mathbb{Z}/n\mathbb{Z})^\times$ is cyclic. -/
theorem genTotient_two_eq_iterTotient_two_iff_isCyclic_units {n : ℕ} (hn : 0 < n) :
    genTotient 2 n = iterTotient 2 n ↔ IsCyclic (ZMod n)ˣ := by
  rw [genTotient_two_eq_iterTotient_two_iff hn, ZMod.isCyclic_units_iff]
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp [hn0]

end Section4_1

end Papers.arxiv_2111_13474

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

public import PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEuler
public import PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEulerSmall

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Product-Form Identities (`arXiv:2112.11725`, Sections 1–2)

This file provides the paper-level statements of Sections 1 and 2 of Yang–Liao–Du–Wang
(`arXiv:2112.11725`) inside `Papers.«arxiv-2112.11725»`, lifting the general theory from
`PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEuler` and `GeneralizedEulerSmall` to the
prime-power product forms used in the paper, together with shared prime-factorization and Möbius
sum helpers for Sections 3–5.

## Main declarations

- `Papers.«arxiv-2112.11725».cast_generalizedTotient_eq_sum_moebius`: Möbius inversion formula
  for $\varphi_e(n)$.
- `Papers.«arxiv-2112.11725».ratCast_div_eight_of_odd`,
  `Papers.«arxiv-2112.11725».ratCast_div_twelve_of_coprime_six`: Jacobi-symbol floor formulas
  for $\lfloor m / 8 \rfloor$ and $\lfloor m / 12 \rfloor$.
- `Papers.«arxiv-2112.11725».sum_moebius_mul_jacobiSym_of_prod`: Euler product for
  $\sum_{d \mid n} \mu(n / d) \left(\frac{a}{d}\right)$.
- `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_three_eq_of_prod`,
  `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_four_eq_of_prod`,
  `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_six_eq_of_prod`: explicit formulas for
  $\varphi_3(n)$, $\varphi_4(n)$, and $\varphi_6(n)$ in prime-power product form.
- `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_eq_totient_div_of_prod`: Liao–Luo
  identity $\varphi_e(n) = \varphi(n) / e$ in prime-power product form.

## Source correspondence

- `main.tex` (`\label{sec:1}`–`\label{sec:2}`: `\label{eq:M}`,
  `\label{lem:2.1}` (`\label{eq:[m/8]}`, `\label{eq:[m/12]}`), `\label{lem:2.2}`
  (`\label{eq:Mh(n)}`), `\label{lem:2.3}`, `\label{lem:2.4}`, `\label{lem:2.5}`,
  `\label{lem:2.6}` (`\label{eq:n/e}`)).
-/

public section

namespace Papers.arxiv_2112_11725

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.omega
open scoped NumberTheorySymbols

section SharedHelpers

/-- For any positive integer $n$, $\sum_{d \mid n} \mu(n / d)\,d = \varphi(n)$. -/
theorem sum_moebius_mul_self {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) = (n.totient : ℤ) := by
  have h := Nat.cast_generalizedTotient_eq_sum_moebius (e := 1) hn
  simpa using h.symm

/-- For every integer $n > 1$, $\sum_{d \mid n} \mu(n / d) = 0$. -/
theorem sum_moebius_div_eq_zero {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, μ (n / d) = 0 := by
  have h1 : ∑ d ∈ n.divisors, μ (n / d) = ∑ d ∈ n.divisors, μ d := by
    rw [← Nat.sum_divisorsAntidiagonal' (fun k _ ↦ μ k),
      Nat.sum_divisorsAntidiagonal (fun k _ ↦ μ k)]
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  simp only [hn.ne', ↓reduceIte] at h2
  exact h2

/-- Distinct prime factor count additivity: $\omega(p^a m) = 1 + \omega(m)$ when $p \nmid m$,
$a > 0$, and $m > 0$. -/
theorem cardDistinctFactors_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hm : 0 < m) (hpm : ¬ p ∣ m) :
    ω (p ^ a * m) = 1 + ω m := by
  have hcop : (p ^ a).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left a
  rw [cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm.ne',
    Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
    Nat.primeFactors_pow p ha.ne', hp.primeFactors, Finset.card_singleton]

/-- Prime factors of $\prod_{p \in P} p^{a(p)}$ equal $P$ when $P$ consists of primes and
$a(p) \ge 1$ on $P$. -/
theorem primeFactors_prod_prime_pow {P : Finset ℕ} {a : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) (ha : ∀ p ∈ P, 1 ≤ a p) :
    (∏ p ∈ P, p ^ a p).primeFactors = P := by
  have hpos : 0 < ∏ p ∈ P, p ^ a p :=
    Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).pos (a p)
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpm, _⟩
    rcases (hp.prime.dvd_finsetProd_iff _).1 hpm with ⟨q, hq, hpq⟩
    have hdvd : p ∣ q := hp.dvd_of_dvd_pow hpq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP q hq)).1 hdvd
    exact heq ▸ hq
  · intro hp
    refine ⟨hP p hp, dvd_trans (dvd_pow_self p (by have := ha p hp; omega))
      (Finset.dvd_prod_of_mem _ hp), hpos.ne'⟩

/-- Prime valuation of $\prod_{q \in P} q^{a(q)}$ at any $p \in \mathbb{N}$. -/
theorem factorization_prod_prime_pow {P : Finset ℕ} {a : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : ℕ) :
    (∏ q ∈ P, q ^ a q).factorization p = if p ∈ P then a p else 0 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    have hq_prime : q.Prime := hP q (Finset.mem_insert_self q S)
    have hS_primes : ∀ r ∈ S, r.Prime := fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)
    have hprod_pos : 0 < ∏ r ∈ S, r ^ a r :=
      Finset.prod_pos fun r hr ↦ pow_pos (hS_primes r hr).pos (a r)
    rw [Finset.prod_insert hqS]
    have hmul := @Nat.factorization_mul (q ^ a q) (∏ r ∈ S, r ^ a r)
      (pow_ne_zero (a q) hq_prime.ne_zero) hprod_pos.ne'
    have hp_val := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hmul
    simp only [Finsupp.coe_add, Pi.add_apply, hq_prime.factorization_pow, ih hS_primes] at hp_val
    rw [hp_val]
    by_cases hpq : p = q
    · subst hpq
      simp [hqS]
    · simp [hpq]

/-- Erasing $2$ from the prime factors of $2^\alpha m$ ($2 \nmid m$, $m > 0$) yields the prime
factors of $m$. -/
theorem primeFactors_erase_two_of_two_pow_mul {a m : ℕ} (hmpos : 0 < m) (hm2 : ¬ 2 ∣ m) :
    (2 ^ a * m).primeFactors.erase 2 = m.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero a (by decide)) hmpos.ne']
  have h2not : 2 ∉ m.primeFactors := fun h ↦ hm2 (Nat.dvd_of_mem_primeFactors h)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Finset.erase_eq_of_notMem h2not]
  · rw [Nat.primeFactors_pow 2 ha.ne', Nat.prime_two.primeFactors]
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hp2, rfl | hpm⟩
      · exact absurd rfl hp2
      · exact hpm
    · intro hpm
      exact ⟨fun h ↦ h2not (h ▸ hpm), Or.inr hpm⟩

/-- Erasing $2$ and $3$ from the prime factors of $2^\alpha 3^\beta m$ ($\gcd(m, 6) = 1$,
$m > 0$) yields the prime factors of $m$. -/
theorem primeFactors_erase_two_three_of_mul {a b m : ℕ} (hmpos : 0 < m)
    (hm2 : ¬ 2 ∣ m) (hm3 : ¬ 3 ∣ m) :
    ((2 ^ a * 3 ^ b * m).primeFactors.erase 2).erase 3 = m.primeFactors := by
  have h3m_pos : 0 < 3 ^ b * m := mul_pos (pow_pos (by decide) b) hmpos
  have h3m_not2 : ¬ 2 ∣ 3 ^ b * m := by
    intro h2
    rcases Nat.prime_two.dvd_mul.1 h2 with h23 | h2m
    · have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h23
      omega
    · exact hm2 h2m
  rw [mul_assoc, primeFactors_erase_two_of_two_pow_mul h3m_pos h3m_not2,
    Nat.primeFactors_mul (pow_ne_zero b (by decide)) hmpos.ne']
  have h3not : 3 ∉ m.primeFactors := fun h ↦ hm3 (Nat.dvd_of_mem_primeFactors h)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Finset.erase_eq_of_notMem h3not]
  · rw [Nat.primeFactors_pow 3 hb.ne', Nat.prime_three.primeFactors]
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hp3, rfl | hpm⟩
      · exact absurd rfl hp3
      · exact hpm
    · intro hpm
      exact ⟨fun h ↦ h3not (h ▸ hpm), Or.inr hpm⟩

end SharedHelpers

section SectionOneAndTwo

/-- Möbius inversion formula for Cai's generalized Euler function:
$\varphi_e(n) = \sum_{d \mid n} \mu(n / d) \lfloor d / e \rfloor$. -/
theorem cast_generalizedTotient_eq_sum_moebius {e n : ℕ} (hn : 0 < n) :
    (Nat.generalizedTotient e n : ℤ) =
      ∑ d ∈ n.divisors, μ (n / d) * ((d / e : ℕ) : ℤ) :=
  Nat.cast_generalizedTotient_eq_sum_moebius hn

/-- Floor formula for $\lfloor m / 8 \rfloor$ for any odd positive integer $m$. -/
theorem ratCast_div_eight_of_odd {m : ℕ} (hm : Odd m) :
    ((m / 8 : ℕ) : ℚ) = ((m : ℚ) - 4 + 2 * (J(-2 | m) : ℚ) + (J(-1 | m) : ℚ)) / 8 :=
  Nat.ratCast_div_eight_of_odd hm

/-- Floor formula for $\lfloor m / 12 \rfloor$ for any integer $m$ coprime to $6$. -/
theorem ratCast_div_twelve_of_coprime_six {m : ℕ} (hm : m.Coprime 6) :
    ((m / 12 : ℕ) : ℚ) = ((m : ℚ) - 6 + 3 * (J(-1 | m) : ℚ) + 2 * (J(-3 | m) : ℚ)) / 12 :=
  Nat.ratCast_div_twelve_of_coprime_six hm

/-- Multiplicative Euler-product identity for $\sum_{d \mid n} \mu(n / d) J(a \mid d)$ when
$n = \prod_{p \in P} p^{e(p)}$ is a product of distinct odd prime powers coprime to $a$
(generalizing the $a \neq 0$ hypothesis). -/
theorem sum_moebius_mul_jacobiSym_of_prod {a : ℤ} {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p.Coprime a.natAbs) (he : ∀ p ∈ P, 1 ≤ e p) :
    let n := ∏ p ∈ P, p ^ e p
    ∑ d ∈ n.divisors, μ (n / d) * J(a | d) =
      ∏ p ∈ P, (J(a | p) ^ (e p) - J(a | p) ^ (e p - 1)) := by
  intro n
  have hn_pos : 0 < n := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos (e p)
  have hpf : n.primeFactors = P :=
    primeFactors_prod_prime_pow (fun p hp ↦ (hP p hp).1) he
  rw [Nat.sum_moebius_mul_jacobiSym a hn_pos.ne', hpf]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [factorization_prod_prime_pow (fun q hq ↦ (hP q hq).1) p, ite_eq_left_iff.mpr fun h ↦
    absurd hp h]

/-- Product-parameterized explicit formula for $\varphi_3(n)$ for
$n = 3^\alpha \prod_{p \in P} p^{a(p)} > 3$ with $\gcd(p, 3) = 1$. -/
theorem ratCast_generalizedTotient_three_eq_of_prod {α : ℕ} {P : Finset ℕ} {a : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime 3) (ha : ∀ p ∈ P, 1 ≤ a p)
    (hn : 3 < 3 ^ α * ∏ p ∈ P, p ^ a p) :
    let n := 3 ^ α * ∏ p ∈ P, p ^ a p
    (Nat.generalizedTotient 3 n : ℚ) =
      if (α = 0 ∨ α = 1) ∧ ∀ p ∈ P, p % 3 = 2 then
        (n.totient : ℚ) / 3 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - α - 1)) / 3
      else
        (n.totient : ℚ) / 3 := by
  intro n
  set m := ∏ p ∈ P, p ^ a p
  have hmpos : 0 < m := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos (a p)
  have hm3 : ¬ 3 ∣ m := by
    intro h3
    rcases (Nat.prime_three.prime.dvd_finsetProd_iff _).1 h3 with ⟨p, hp, h3p⟩
    have h3p' : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow h3p
    exact Nat.prime_three.ne_one
      (Nat.dvd_one.1 ((hP p hp).2 ▸ Nat.dvd_gcd h3p' (dvd_refl 3)))
  have hfac3 : n.factorization 3 = α := by
    have h := @Nat.factorization_mul (3 ^ α) m (pow_ne_zero α (by decide)) hmpos.ne'
    have h3 := congrArg (fun f : ℕ →₀ ℕ ↦ f 3) h
    have hm_fac : m.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hm3
    simpa [n, m, hm_fac, Nat.Prime.factorization_pow Nat.prime_three] using h3
  have hpf_m : m.primeFactors = P := primeFactors_prod_prime_pow (fun p hp ↦ (hP p hp).1) ha
  have hpf_iff : (∀ p ∈ n.primeFactors, p ≠ 3 → p % 3 = 2) ↔ (∀ p ∈ P, p % 3 = 2) := by
    rw [show n = 3 ^ α * m from rfl,
      Nat.primeFactors_mul (pow_ne_zero α (by decide)) hmpos.ne', hpf_m]
    constructor
    · intro h p hp
      have hp3 : p ≠ 3 := by
        rintro rfl
        exact hm3 (Nat.dvd_of_mem_primeFactors (hpf_m.symm ▸ hp))
      exact h p (Finset.mem_union_right _ hp) hp3
    · intro h p hp hp3
      rcases Finset.mem_union.1 hp with h3 | hm
      · have hpr := Nat.prime_of_mem_primeFactors h3
        have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1
          (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h3))
        exact absurd this hp3
      · exact h p hm
  have hmain : (Nat.generalizedTotient 3 n : ℚ) =
      if n.factorization 3 ≤ 1 ∧ ∀ p ∈ n.primeFactors, p ≠ 3 → p % 3 = 2 then
        (n.totient : ℚ) / 3 +
          ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - n.factorization 3 - 1)) / 3
      else
        (n.totient : ℚ) / 3 := Nat.ratCast_generalizedTotient_three_eq hn
  have hle_iff : α ≤ 1 ↔ (α = 0 ∨ α = 1) := by omega
  simp only [hfac3, hpf_iff, hle_iff] at hmain
  exact hmain

/-- Product-parameterized explicit formula for $\varphi_4(n)$ for
$n = 2^\alpha \prod_{p \in P} p^{a(p)} > 4$ with odd primes $p \in P$. -/
theorem ratCast_generalizedTotient_four_eq_of_prod {α : ℕ} {P : Finset ℕ} {a : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : ∀ p ∈ P, 1 ≤ a p)
    (hn : 4 < 2 ^ α * ∏ p ∈ P, p ^ a p) :
    let n := 2 ^ α * ∏ p ∈ P, p ^ a p
    (Nat.generalizedTotient 4 n : ℚ) =
      if (α = 0 ∨ α = 1) ∧ ∀ p ∈ P, p % 4 = 3 then
        (n.totient : ℚ) / 4 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - α)) / 4
      else
        (n.totient : ℚ) / 4 := by
  intro n
  set m := ∏ p ∈ P, p ^ a p
  have hmpos : 0 < m := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos (a p)
  have hm2 : ¬ 2 ∣ m := by
    intro h2
    rcases (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h2 with ⟨p, hp, h2p⟩
    have h2p' : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2p
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).1 h2p').symm
  have hfac2 : n.factorization 2 = α := by
    have h := @Nat.factorization_mul (2 ^ α) m (pow_ne_zero α (by decide)) hmpos.ne'
    have h2 := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h
    have hm_fac : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hm2
    simpa [n, m, hm_fac, Nat.Prime.factorization_pow Nat.prime_two] using h2
  have hpf_m : m.primeFactors = P := primeFactors_prod_prime_pow (fun p hp ↦ (hP p hp).1) ha
  have hpf_iff : (∀ p ∈ n.primeFactors, p ≠ 2 → p % 4 = 3) ↔ (∀ p ∈ P, p % 4 = 3) := by
    rw [show n = 2 ^ α * m from rfl, ← hpf_m,
      ← primeFactors_erase_two_of_two_pow_mul (a := α) hmpos hm2]
    constructor
    · intro h p hp
      exact h p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    · intro h p hp hp2
      exact h p (Finset.mem_erase.2 ⟨hp2, hp⟩)
  have hmain : (Nat.generalizedTotient 4 n : ℚ) =
      if n.factorization 2 ≤ 1 ∧ ∀ p ∈ n.primeFactors, p ≠ 2 → p % 4 = 3 then
        (n.totient : ℚ) / 4 +
          ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - n.factorization 2)) / 4
      else
        (n.totient : ℚ) / 4 := Nat.ratCast_generalizedTotient_four_eq hn
  have hle_iff : α ≤ 1 ↔ (α = 0 ∨ α = 1) := by omega
  simp only [hfac2, hpf_iff, hle_iff] at hmain
  exact hmain

/-- Product-parameterized explicit formula for $\varphi_6(n)$ for
$n = 2^\alpha 3^\beta \prod_{p \in P} p^{a(p)} > 6$ with $\gcd(p, 6) = 1$. -/
theorem ratCast_generalizedTotient_six_eq_of_prod {α β : ℕ} {P : Finset ℕ} {a : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime 6) (ha : ∀ p ∈ P, 1 ≤ a p)
    (hn : 6 < 2 ^ α * 3 ^ β * ∏ p ∈ P, p ^ a p) :
    let n := 2 ^ α * 3 ^ β * ∏ p ∈ P, p ^ a p
    (Nat.generalizedTotient 6 n : ℚ) =
      if (β = 0 ∨ β = 1) ∧ ∀ p ∈ P, p % 6 = 5 then
        if α = 0 then
          (n.totient : ℚ) / 6 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n + 1 - β)) / 6
        else if α = 1 then
          (n.totient : ℚ) / 6 + ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1 - β)) / 6
        else
          (n.totient : ℚ) / 6 - ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - β)) / 6
      else
        (n.totient : ℚ) / 6 := by
  intro n
  set m := ∏ p ∈ P, p ^ a p
  have hmpos : 0 < m := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos (a p)
  have hm_cop6 : m.Coprime 6 := Nat.Coprime.prod_left fun p hp ↦ (hP p hp).2.pow_left (a p)
  have hm2 : ¬ 2 ∣ m :=
    Nat.prime_two.coprime_iff_not_dvd.1 (hm_cop6.coprime_dvd_right (by decide)).symm
  have hm3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.1 (hm_cop6.coprime_dvd_right (by decide)).symm
  have h3m_pos : 0 < 3 ^ β * m := mul_pos (pow_pos (by decide) β) hmpos
  have h3m_not2 : ¬ 2 ∣ 3 ^ β * m := by
    intro h2
    rcases Nat.prime_two.dvd_mul.1 h2 with h23 | h2m
    · have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h23
      omega
    · exact hm2 h2m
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
  have hpf_iff : (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5) ↔ (∀ p ∈ P, p % 6 = 5) := by
    rw [show n = 2 ^ α * 3 ^ β * m from rfl, ← hpf_m,
      ← primeFactors_erase_two_three_of_mul (a := α) (b := β) hmpos hm2 hm3]
    constructor
    · intro h p hp
      have hp3 := Finset.ne_of_mem_erase hp
      have hp2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      exact h p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) hp2 hp3
    · intro h p hp hp2 hp3
      exact h p (Finset.mem_erase.2 ⟨hp3, Finset.mem_erase.2 ⟨hp2, hp⟩⟩)
  have hmain : (Nat.generalizedTotient 6 n : ℚ) =
      if n.factorization 3 ≤ 1 ∧ ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5 then
        if n.factorization 2 = 0 then
          (n.totient : ℚ) / 6 +
            ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n + 1 - n.factorization 3)) / 6
        else if n.factorization 2 = 1 then
          (n.totient : ℚ) / 6 +
            ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1 - n.factorization 3)) / 6
        else
          (n.totient : ℚ) / 6 -
            ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - n.factorization 3)) / 6
      else
        (n.totient : ℚ) / 6 := Nat.ratCast_generalizedTotient_six_eq hn
  have hle_iff : β ≤ 1 ↔ (β = 0 ∨ β = 1) := by omega
  simp only [hfac2, hfac3, hpf_iff, hle_iff] at hmain
  exact hmain

/-- Liao–Luo divisibility formula in prime-power product form: if
$n = \prod_{p \in P} p^{a(p)}$ and $e = \prod_{p \in P} p^{b(p)}$ with $a(p) \ge 1$ and
$0 \le b(p) \le a(p) - 1$ for all $p \in P$, then $\varphi_e(n) = \varphi(n) / e$. -/
theorem ratCast_generalizedTotient_eq_totient_div_of_prod {P : Finset ℕ} {a b : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) (ha : ∀ p ∈ P, 1 ≤ a p) (hb : ∀ p ∈ P, b p ≤ a p - 1) :
    let e := ∏ p ∈ P, p ^ b p
    let n := ∏ p ∈ P, p ^ a p
    (Nat.generalizedTotient e n : ℚ) = (n.totient : ℚ) / (e : ℚ) := by
  intro e n
  have he_pos : 0 < e := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).pos (b p)
  have hn_pos : 0 < n := Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).pos (a p)
  have hdvd : e ∣ n := Finset.prod_dvd_prod_of_dvd (fun p ↦ p ^ b p) (fun p ↦ p ^ a p)
    fun p hp ↦ Nat.pow_dvd_pow p (by have := ha p hp; have := hb p hp; omega)
  have hfac : ∀ p ∈ n.primeFactors, e.factorization p < n.factorization p := by
    intro p hp
    rw [primeFactors_prod_prime_pow hP ha] at hp
    dsimp only [e, n]
    simp only [factorization_prod_prime_pow hP p, hp, ↓reduceIte]
    have := ha p hp
    have := hb p hp
    omega
  exact Nat.ratCast_generalizedTotient_eq_totient_div he_pos hn_pos hdvd hfac

end SectionOneAndTwo

end Papers.arxiv_2112_11725

module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramanujan Srihari,
"Non-Induced Representations of Finite Cyclic Groups", arXiv:2110.07987 (v1),
https://arxiv.org/abs/2110.07987. Original paper copyright (c) 2021 Ramanujan Srihari,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2110_07987.CyclotomicPrelim

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Cyclotomic Generation of the Subgroup-Induction Ideal

This module formalizes the ideal identity and inductive prime-divisor representation from
Ramanujan Srihari, *Non-Induced Representations of Finite Cyclic Groups* (`arXiv:2110.07987v1`),
Sections 3 and 5. For an integer $n \ge 1$, let $P_{n,d}(X) = \sum_{k=0}^{d-1} X^{k(n/d)} \in
\mathbb{Z}[X]$ denote the subgroup-induction polynomial `Polynomial.cyclotomicSubpoly n d`, and let
`Polynomial.cyclotomicSubpolyIdeal n` be the ideal $\langle P_{n,d} : d > 1,\, d \mid n \rangle$
in $\mathbb{Z}[X]$.

We prove:
1. The forward inclusion $\langle P_{n,d} : d > 1,\, d \mid n \rangle \subseteq
   \langle \Phi_n(X) \rangle$ for all $0 < n$.
2. For all $1 < n$, induction on the number of prime divisors of $n$ expresses $\Phi_n(X)$ as a
   $\mathbb{Z}[X]$-linear combination $\sum_{p \in \mathrm{primeFactors}(n)} P_{n,p}(X) f_p(X)$
   (equivalently $\sum_{p} \frac{X^n - 1}{X^{n/p} - 1} f_p(X) = \Phi_n(X)$ in
   $\mathrm{Frac}(\mathbb{Z}[X])$), yielding the ideal equality
   $\langle P_{n,d} : d > 1,\, d \mid n \rangle = \langle \Phi_n(X) \rangle$.
3. At the boundary $n = 1$, there are no divisors $d > 1$ of $1$ (`(1 : ℕ).primeFactors = ∅`), so
   the raw ideal in $\mathbb{Z}[X]$ is $\bot \neq \langle X - 1 \rangle$. Passing to the quotient
   $\mathbb{Z}[X] / \langle X^n - 1 \rangle$ restores $\langle X^n - 1 \rangle \sqcup
   \langle P_{n,d} : d > 1,\, d \mid n \rangle = \langle \Phi_n(X) \rangle$ and the double-quotient
   ring isomorphism $(\mathbb{Z}[X] / \langle X^n - 1 \rangle) / \overline{I}_n \cong
   \mathbb{Z}[X] / \langle \Phi_n(X) \rangle$ for all $0 < n$, including $n = 1$.

## Main declarations

- **Subgroup-induction ideal and forward inclusion**:
  `Polynomial.cyclotomicSubpolyIdeal`, `Polynomial.cyclotomicSubpolyIdeal_def`,
  `Polynomial.cyclotomicSubpoly_mem_cyclotomicSubpolyIdeal`,
  `Polynomial.cyclotomicSubpolyIdeal_one`,
  `Polynomial.cyclotomicSubpolyIdeal_le_span_cyclotomic`.
- **Prime-divisor linear combinations**:
  `Polynomial.not_exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic_one`,
  `Polynomial.not_exists_sum_primeFactors_div_mul_eq_cyclotomic_one`,
  `Polynomial.exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic`,
  `Polynomial.exists_sum_primeFactors_div_mul_eq_cyclotomic`.
- **Principal cyclotomic ideal identity and $n = 1$ boundary behavior**:
  `Polynomial.cyclotomicSubpolyIdeal_one_ne_span_cyclotomic_one`,
  `Polynomial.span_cyclotomicSubpoly_one_ne_span_cyclotomic_one`,
  `Polynomial.cyclotomicSubpolyIdeal_eq_span_cyclotomic`,
  `Polynomial.span_cyclotomicSubpoly_eq_span_cyclotomic`,
  `Polynomial.cyclotomicSubpolyIdeal_eq_span_primeFactors`.
- **Quotient-ring bridge for all $0 < n$**:
  `Polynomial.span_X_pow_sub_one_sup_cyclotomicSubpolyIdeal`,
  `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic`,
  `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic_def`,
  `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic_mk`,
  `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic_symm_mk`.

## Source correspondence

Covers `arXiv:2110.07987v1`, Section 3 (Theorem 3.1) and Section 5:
- Section 5, opening paragraph (`main.tex`, lines 367–371):
  `Polynomial.cyclotomicSubpolyIdeal`, `Polynomial.cyclotomicSubpolyIdeal_le_span_cyclotomic`.
- Section 5, Proposition 5.1 (`main.tex`, lines 377–436):
  `Polynomial.exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic`,
  `Polynomial.exists_sum_primeFactors_div_mul_eq_cyclotomic`, together with the $n = 1$ boundary
  checks `Polynomial.not_exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic_one` and
  `Polynomial.not_exists_sum_primeFactors_div_mul_eq_cyclotomic_one`.
- Section 3, Theorem 3.1 (`main.tex`, lines 208–214) and quotient reformulation
  (`main.tex`, lines 198–206):
  `Polynomial.cyclotomicSubpolyIdeal_eq_span_cyclotomic`,
  `Polynomial.span_cyclotomicSubpoly_eq_span_cyclotomic`,
  `Polynomial.cyclotomicSubpolyIdeal_eq_span_primeFactors`,
  `Polynomial.cyclotomicSubpolyIdeal_one_ne_span_cyclotomic_one`,
  `Polynomial.span_cyclotomicSubpoly_one_ne_span_cyclotomic_one`,
  `Polynomial.span_X_pow_sub_one_sup_cyclotomicSubpolyIdeal`,
  `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic`.

## Formalization notes

- In `arXiv:2110.07987v1`, Theorem 3.1 (`main.tex`, lines 208–214) and
  Proposition 5.1 (`main.tex`, lines 377–382) state $n$ as a positive integer ($n \ge 1$). At the
  boundary case $n = 1$, $1$ has $t = 0$ prime divisors and no divisors $d > 1$, so the empty sum
  and generated ideal in $\mathbb{Z}[X]$ vanish whereas $\Phi_1(X) = X - 1 \neq 0$
  (`Polynomial.cyclotomicSubpolyIdeal_one_ne_span_cyclotomic_one`,
  `Polynomial.not_exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic_one`). Both
  statements hold in $\mathbb{Z}[X]$ under the sharp hypothesis $1 < n$
  (`Polynomial.cyclotomicSubpolyIdeal_eq_span_cyclotomic`,
  `Polynomial.exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic`).
- In Section 3 (`main.tex`, lines 198–206), the isomorphism
  $\varphi : R_K(G) \xrightarrow{\sim} \mathbb{Z}[X] / \langle X^n - 1 \rangle$ maps the sum of
  proper-subgroup induction ideals onto the image of `Polynomial.cyclotomicSubpolyIdeal n` modulo
  $\langle X^n - 1 \rangle$; the preimage ideal in $\mathbb{Z}[X]$ is therefore
  $\langle X^n - 1 \rangle \sqcup \langle P_{n,d} : d > 1,\, d \mid n \rangle$, which equals
  $\langle \Phi_n(X) \rangle$ for all $0 < n$ including $n = 1$
  (`Polynomial.span_X_pow_sub_one_sup_cyclotomicSubpolyIdeal`,
  `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic`).
-/

public section

namespace Papers.arxiv_2110_07987

namespace Polynomial

open _root_.Polynomial

section ForwardInclusion

/-- The ideal $\langle P_{n,d} : d > 1,\, d \mid n \rangle$ in $\mathbb{Z}[X]$ generated by the
subgroup-induction polynomials `Polynomial.cyclotomicSubpoly n d` as $d$ ranges over divisors of
$n$ strictly greater than $1$. -/
noncomputable def cyclotomicSubpolyIdeal (n : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span {P : Polynomial ℤ | ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ P = cyclotomicSubpoly n d}

/-- Definitional unfolding of `Polynomial.cyclotomicSubpolyIdeal`. -/
theorem cyclotomicSubpolyIdeal_def (n : ℕ) :
    cyclotomicSubpolyIdeal n =
      Ideal.span {P : Polynomial ℤ | ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ P = cyclotomicSubpoly n d} := by
  rfl

/-- Every subgroup-induction polynomial $P_{n,d}$ with $1 < d$ and $d \mid n$ belongs to
`Polynomial.cyclotomicSubpolyIdeal n`. -/
theorem cyclotomicSubpoly_mem_cyclotomicSubpolyIdeal {n d : ℕ} (hd : 1 < d) (hdn : d ∣ n) :
    cyclotomicSubpoly n d ∈ cyclotomicSubpolyIdeal n := by
  rw [cyclotomicSubpolyIdeal_def]
  exact Ideal.subset_span ⟨d, hd, hdn, rfl⟩

/-- At $n = 1$, there are no divisors $d > 1$ of $1$, so `Polynomial.cyclotomicSubpolyIdeal 1` is
the zero ideal $\bot$. -/
@[simp, grind =]
theorem cyclotomicSubpolyIdeal_one : cyclotomicSubpolyIdeal 1 = ⊥ := by
  rw [cyclotomicSubpolyIdeal_def, Ideal.span_eq_bot]
  rintro P ⟨d, hd, hd1, rfl⟩
  exact absurd (Nat.le_of_dvd zero_lt_one hd1) (not_le_of_gt hd)

/-- For every positive integer $n$, the ideal generated by $\{P_{n,d} : d > 1,\, d \mid n\}$ in
$\mathbb{Z}[X]$ is contained in the principal ideal $\langle \Phi_n(X) \rangle$. -/
theorem cyclotomicSubpolyIdeal_le_span_cyclotomic {n : ℕ} (hn : 0 < n) :
    cyclotomicSubpolyIdeal n ≤ Ideal.span ({cyclotomic n ℤ} : Set (Polynomial ℤ)) := by
  rw [cyclotomicSubpolyIdeal_def, Ideal.span_le]
  rintro P ⟨d, hd, hdn, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_span_singleton]
  exact cyclotomic_dvd_cyclotomicSubpoly hn hd hdn

end ForwardInclusion

section PrimeFactorRepresentation

/-- At $n = 1$, `(1 : ℕ).primeFactors` is empty whereas $\Phi_1(X) = X - 1 \neq 0$, so no
$\mathbb{Z}[X]$-linear combination of $\{P_{1,p} : p \in \mathrm{primeFactors}(1)\}$ equals
$\Phi_1(X)$. -/
theorem not_exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic_one :
    ¬ ∃ f : ℕ → Polynomial ℤ,
      ∑ p ∈ (1 : ℕ).primeFactors, cyclotomicSubpoly 1 p * f p = cyclotomic 1 ℤ := by
  rintro ⟨f, hf⟩
  rw [Nat.primeFactors_one, Finset.sum_empty] at hf
  exact cyclotomic_ne_zero 1 ℤ hf.symm

/-- Fraction-field form at $n = 1$: since `(1 : ℕ).primeFactors = ∅` and $\Phi_1(X) \neq 0$ in
$\mathrm{Frac}(\mathbb{Z}[X])$, no $\mathbb{Z}[X]$-linear combination of
$\frac{X^1 - 1}{X^{1/p} - 1}$ over $p \in \mathrm{primeFactors}(1)$ equals $\Phi_1(X)$. -/
theorem not_exists_sum_primeFactors_div_mul_eq_cyclotomic_one :
    ¬ ∃ f : ℕ → Polynomial ℤ,
      ∑ p ∈ (1 : ℕ).primeFactors,
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ 1 - 1) /
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ (1 / p) - 1)) *
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (f p) =
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic 1 ℤ) := by
  rintro ⟨f, hf⟩
  rw [Nat.primeFactors_one, Finset.sum_empty] at hf
  exact algebraMap_cyclotomic_ne_zero 1 hf.symm

private lemma padic_decomp_of_mem_primeFactors {q n : ℕ} (hq : q ∈ n.primeFactors) :
    let a := padicValNat q n
    let m := n / q ^ a
    q.Prime ∧ q ∣ n ∧ 0 < n ∧ 0 < m ∧ m * q ^ a = n ∧
      m.primeFactors = n.primeFactors.erase q := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hn_ne : n ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
  set a := padicValNat q n
  set m := n / q ^ a
  have hmul_div : n.divMaxPow q * q ^ a = n := Nat.divMaxPow_mul_pow_padicValNat q n
  have hm_eq : m = n.divMaxPow q := by
    dsimp only [m]
    conv_lhs => rw [← hmul_div]
    exact Nat.mul_div_cancel _ (pow_pos hq_prime.pos a)
  have ha : 1 ≤ a := by
    rw [show a = multiplicity q n from Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd hn_ne hq_dvd
  have hmul : m * q ^ a = n := by rw [hm_eq, hmul_div]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hn_ne (by rw [← hmul, h0, zero_mul])
  have hndvd : ¬q ∣ m := hm_eq ▸ Nat.not_dvd_divMaxPow hq_prime.one_lt hn_ne
  have hq_not_mem : q ∉ m.primeFactors := fun hqm ↦ hndvd (Nat.dvd_of_mem_primeFactors hqm)
  have hpf_n : n.primeFactors = insert q m.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul hm_pos.ne' (pow_ne_zero a hq_prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega) hq_prime, Finset.union_comm, Finset.singleton_union]
  have hpf_m : m.primeFactors = n.primeFactors.erase q := by
    rw [hpf_n, Finset.erase_insert hq_not_mem]
  exact ⟨hq_prime, hq_dvd, hn_pos, hm_pos, hmul, hpf_m⟩

private lemma cyclotomicSubpoly_eq_cyclotomic_of_prime_pow {q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hqn : q ∣ n) (hm1 : n / q ^ padicValNat q n = 1) :
    cyclotomicSubpoly n q = cyclotomic n ℤ := by
  have : Fact q.Prime := ⟨hq⟩
  set a := padicValNat q n
  have hmul_div : n.divMaxPow q * q ^ a = n := Nat.divMaxPow_mul_pow_padicValNat q n
  have hm_eq : n / q ^ a = n.divMaxPow q := by
    conv_lhs => rw [← hmul_div]
    exact Nat.mul_div_cancel _ (pow_pos hq.pos a)
  have ha : 1 ≤ a := by
    rw [show a = multiplicity q n from Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd hn.ne' hqn
  have hn_eq : q ^ a = n := by
    have h1 : (n / q ^ a) * q ^ a = n := by rw [hm_eq, hmul_div]
    rwa [hm1, one_mul] at h1
  have hnq_eq : q ^ (a - 1) = n / q := by
    apply Nat.eq_div_of_mul_eq_left hq.ne_zero
    rw [← pow_succ, Nat.sub_add_cancel ha, hn_eq]
  have hcyc := cyclotomic_mul_comp_padicValNat_sub_one hq hn hqn
  rw [hm1, cyclotomic_one, sub_comp, X_comp, one_comp, sub_comp, X_comp, one_comp,
    hn_eq, hnq_eq] at hcyc
  have hsub := cyclotomicSubpoly_mul_X_pow_sub_one hqn
  have hnq_pos : 0 < n / q := hnq_eq ▸ pow_pos hq.pos (a - 1)
  have hne : (X ^ (n / q) - 1 : Polynomial ℤ) ≠ 0 := (monic_X_pow_sub_one hnq_pos.ne').ne_zero
  exact mul_right_cancel₀ hne (hsub.trans hcyc.symm)

private lemma exists_cyclotomicSubpoly_eq_mul_comp {n q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hpq : p ≠ q) (hn : 0 < n) (hqn : q ∣ n) (hpn : p ∣ n) :
    ∃ u v : Polynomial ℤ,
      cyclotomicSubpoly n p =
        ((cyclotomic (n / q ^ padicValNat q n) ℤ).comp (X ^ q ^ (padicValNat q n - 1))) *
          (cyclotomicSubpoly n q * u + cyclotomicSubpoly n p * v) := by
  set Ψ := (cyclotomic (n / q ^ padicValNat q n) ℤ).comp (X ^ q ^ (padicValNat q n - 1))
  obtain ⟨w, hw⟩ := X_pow_sub_one_mul_cyclotomic_dvd hq hp hpq hn hqn hpn
  have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hpq.symm
  have hqp_dvd : q * p ∣ n := hcop_qp.mul_dvd_of_dvd_of_dvd hqn hpn
  set d₀ := n / (q * p)
  have hd₀ : d₀ * (q * p) = n := Nat.div_mul_cancel hqp_dvd
  have hnp_eq : n / p = d₀ * q := by
    symm
    apply Nat.eq_div_of_mul_eq_left hp.ne_zero
    rw [mul_assoc, hd₀]
  have hnq_eq : n / q = d₀ * p := by
    symm
    apply Nat.eq_div_of_mul_eq_left hq.ne_zero
    calc d₀ * p * q = d₀ * (q * p) := by ring
      _ = n := hd₀
  have hgcd : Nat.gcd (n / p) (n / q) = d₀ := by
    rw [hnp_eq, hnq_eq, Nat.gcd_mul_left, hcop_qp.gcd_eq_one, mul_one]
  have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hnq_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos
  have hmem : (X ^ d₀ - 1 : Polynomial ℤ) ∈
      Ideal.span ({X ^ (n / p) - 1, X ^ (n / q) - 1} : Set (Polynomial ℤ)) := by
    rw [← span_X_pow_gcd_sub_one hnp_pos hnq_pos, hgcd]
    exact Ideal.subset_span rfl
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hmem
  refine ⟨α * w, β * w, ?_⟩
  have hXq_ne : (X ^ (n / q) - 1 : Polynomial ℤ) ≠ 0 :=
    (monic_X_pow_sub_one hnq_pos.ne').ne_zero
  apply mul_right_cancel₀ hXq_ne
  have hP_p := cyclotomicSubpoly_mul_X_pow_sub_one hpn
  have hP_q := cyclotomicSubpoly_mul_X_pow_sub_one hqn
  calc cyclotomicSubpoly n p * (X ^ (n / q) - 1)
      = cyclotomicSubpoly n p * ((X ^ d₀ - 1) * Ψ * w) := by rw [hw]
    _ = cyclotomicSubpoly n p *
          ((α * (X ^ (n / p) - 1) + β * (X ^ (n / q) - 1)) * Ψ * w) := by rw [← hαβ]
    _ = Ψ * ((cyclotomicSubpoly n p * (X ^ (n / p) - 1)) * (α * w) +
          cyclotomicSubpoly n p * (β * w) * (X ^ (n / q) - 1)) := by ring
    _ = Ψ * ((cyclotomicSubpoly n q * (X ^ (n / q) - 1)) * (α * w) +
          cyclotomicSubpoly n p * (β * w) * (X ^ (n / q) - 1)) := by rw [hP_p, ← hP_q]
    _ = Ψ * (cyclotomicSubpoly n q * (α * w) + cyclotomicSubpoly n p * (β * w)) *
          (X ^ (n / q) - 1) := by ring

private lemma exists_sum_primeFactors_aux :
    ∀ k : ℕ, ∀ {n : ℕ}, 1 < n → n.primeFactors.card = k →
      ∃ f : ℕ → Polynomial ℤ,
        ∑ p ∈ n.primeFactors, cyclotomicSubpoly n p * f p = cyclotomic n ℤ
  | 0, n, hn, hk =>
    absurd (Finset.card_eq_zero.mp hk) (Nat.nonempty_primeFactors.mpr hn).ne_empty
  | k + 1, n, hn, hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨q, hq_set⟩ := Finset.card_eq_one.mp hk
      have hq : q ∈ n.primeFactors := by simp [hq_set]
      obtain ⟨hq_prime, hq_dvd, hn_pos, hm_pos, _, hpf_m⟩ :=
        padic_decomp_of_mem_primeFactors hq
      have hm_pf_empty : (n / q ^ padicValNat q n).primeFactors = ∅ := by
        rw [hpf_m, hq_set, Finset.erase_singleton]
      have hm1 : n / q ^ padicValNat q n = 1 := by
        rcases Nat.primeFactors_eq_empty.mp hm_pf_empty with h0 | h1
        · exact absurd h0 hm_pos.ne'
        · exact h1
      refine ⟨fun _ ↦ 1, ?_⟩
      rw [hq_set, Finset.sum_singleton, mul_one]
      exact cyclotomicSubpoly_eq_cyclotomic_of_prime_pow hq_prime hn_pos hq_dvd hm1
    · obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hn
      obtain ⟨hq_prime, hq_dvd, hn_pos, _, hmul, hpf_m⟩ :=
        padic_decomp_of_mem_primeFactors hq
      set a := padicValNat q n
      set m := n / q ^ a
      have hm_card : m.primeFactors.card = k := by
        rw [hpf_m, Finset.card_erase_of_mem hq, hk, Nat.add_sub_cancel]
      have hm_gt1 : 1 < m :=
        Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (hm_card ▸ hk_pos))
      obtain ⟨f₀, hf₀⟩ := exists_sum_primeFactors_aux k hm_gt1 hm_card
      set F : ℕ → Polynomial ℤ := fun p ↦ (f₀ p).comp (X ^ q ^ a)
      set Ψ : Polynomial ℤ := (cyclotomic m ℤ).comp (X ^ q ^ (a - 1))
      have hcomp : ∑ p ∈ m.primeFactors, cyclotomicSubpoly n p * F p = cyclotomic n ℤ * Ψ := by
        have hc := congrArg (fun P : Polynomial ℤ ↦ P.comp (X ^ q ^ a)) hf₀
        rw [sum_comp, ← cyclotomic_mul_comp_padicValNat_sub_one hq_prime hn_pos hq_dvd] at hc
        rw [← hc]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [mul_comp, cyclotomicSubpoly_comp_X_pow (Nat.dvd_of_mem_primeFactors hp), hmul]
      have hdecomp : ∀ p, p ∈ m.primeFactors → ∃ u v : Polynomial ℤ,
          cyclotomicSubpoly n p = Ψ * (cyclotomicSubpoly n q * u + cyclotomicSubpoly n p * v) := by
        intro p hp
        have hp_erase : p ∈ n.primeFactors.erase q := hpf_m ▸ hp
        obtain ⟨hpq, hp_mem⟩ := Finset.mem_erase.mp hp_erase
        exact exists_cyclotomicSubpoly_eq_mul_comp hq_prime
          (Nat.prime_of_mem_primeFactors hp_mem) hpq hn_pos hq_dvd
          (Nat.dvd_of_mem_primeFactors hp_mem)
      classical
      let u : ℕ → Polynomial ℤ := fun p ↦
        if hp : p ∈ m.primeFactors then (hdecomp p hp).choose else 0
      let v : ℕ → Polynomial ℤ := fun p ↦
        if hp : p ∈ m.primeFactors then (hdecomp p hp).choose_spec.choose else 0
      have huv : ∀ p ∈ m.primeFactors,
          cyclotomicSubpoly n p =
            Ψ * (cyclotomicSubpoly n q * u p + cyclotomicSubpoly n p * v p) := by
        intro p hp
        simp only [u, v, hp, ↓reduceDIte]
        exact (hdecomp p hp).choose_spec.choose_spec
      have hsum_Ψ :
          Ψ * (cyclotomicSubpoly n q * (∑ p ∈ m.primeFactors, u p * F p) +
              ∑ p ∈ m.primeFactors, cyclotomicSubpoly n p * (v p * F p)) =
            Ψ * cyclotomic n ℤ := by
        calc Ψ * (cyclotomicSubpoly n q * (∑ p ∈ m.primeFactors, u p * F p) +
                ∑ p ∈ m.primeFactors, cyclotomicSubpoly n p * (v p * F p))
            = ∑ p ∈ m.primeFactors,
                Ψ * (cyclotomicSubpoly n q * u p + cyclotomicSubpoly n p * v p) * F p := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              ring
          _ = ∑ p ∈ m.primeFactors, cyclotomicSubpoly n p * F p := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              rw [← huv p hp]
          _ = cyclotomic n ℤ * Ψ := hcomp
          _ = Ψ * cyclotomic n ℤ := mul_comm _ _
      have hΨ_ne : Ψ ≠ 0 := cyclotomic_comp_padicValNat_sub_one_ne_zero hq_prime
      have hcancel := mul_left_cancel₀ hΨ_ne hsum_Ψ
      refine ⟨fun p ↦ if p = q then ∑ r ∈ m.primeFactors, u r * F r else v p * F p, ?_⟩
      have hpf_ins : n.primeFactors = insert q m.primeFactors := by
        rw [hpf_m, Finset.insert_erase hq]
      have hq_not_mem : q ∉ m.primeFactors := by
        rw [hpf_m]
        exact Finset.notMem_erase q n.primeFactors
      rw [hpf_ins, Finset.sum_insert hq_not_mem]
      simp only [↓reduceIte]
      have hrest :
          ∑ p ∈ m.primeFactors,
              cyclotomicSubpoly n p *
                (if p = q then ∑ r ∈ m.primeFactors, u r * F r else v p * F p) =
            ∑ p ∈ m.primeFactors, cyclotomicSubpoly n p * (v p * F p) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpq : p ≠ q := fun heq ↦ hq_not_mem (heq ▸ hp)
        simp only [hpq, ↓reduceIte]
      rw [hrest, hcancel]

/-- For every integer $n > 1$, there exist polynomials $f_p \in \mathbb{Z}[X]$ indexed by the prime
divisors $p$ of $n$ such that $\sum_{p \in \mathrm{primeFactors}(n)} P_{n,p}(X) f_p(X) =
\Phi_n(X)$. -/
theorem exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic {n : ℕ} (hn : 1 < n) :
    ∃ f : ℕ → Polynomial ℤ,
      ∑ p ∈ n.primeFactors, cyclotomicSubpoly n p * f p = cyclotomic n ℤ :=
  exists_sum_primeFactors_aux n.primeFactors.card hn rfl

/-- Fraction-field form for $n > 1$: there exist polynomials $f_p \in \mathbb{Z}[X]$ indexed by the
prime divisors $p$ of $n$ such that
$\sum_{p \in \mathrm{primeFactors}(n)} \frac{X^n - 1}{X^{n/p} - 1} f_p(X) = \Phi_n(X)$ in
$\mathrm{Frac}(\mathbb{Z}[X])$. -/
theorem exists_sum_primeFactors_div_mul_eq_cyclotomic {n : ℕ} (hn : 1 < n) :
    ∃ f : ℕ → Polynomial ℤ,
      ∑ p ∈ n.primeFactors,
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ n - 1) /
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ (n / p) - 1)) *
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (f p) =
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic n ℤ) := by
  obtain ⟨f, hf⟩ := exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic hn
  refine ⟨f, ?_⟩
  have hn_pos : 0 < n := lt_trans zero_lt_one hn
  rw [← hf, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [map_mul, algebraMap_cyclotomicSubpoly_eq_div hn_pos (Nat.pos_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

end PrimeFactorRepresentation

section CyclotomicIdealIdentity

/-- At $n = 1$, `Polynomial.cyclotomicSubpolyIdeal 1` is $\bot$, which is strictly smaller than the
principal ideal $\langle \Phi_1(X) \rangle = \langle X - 1 \rangle$ in $\mathbb{Z}[X]$. -/
theorem cyclotomicSubpolyIdeal_one_ne_span_cyclotomic_one :
    cyclotomicSubpolyIdeal 1 ≠ Ideal.span ({cyclotomic 1 ℤ} : Set (Polynomial ℤ)) := by
  rw [cyclotomicSubpolyIdeal_one]
  intro h
  exact cyclotomic_ne_zero 1 ℤ (Ideal.span_singleton_eq_bot.mp h.symm)

/-- Explicit `Ideal.span` form of the $n = 1$ non-equality: in $\mathbb{Z}[X]$,
$\langle P_{1,d} : d > 1,\, d \mid 1 \rangle \neq \langle \Phi_1(X) \rangle$. -/
theorem span_cyclotomicSubpoly_one_ne_span_cyclotomic_one :
    Ideal.span {P : Polynomial ℤ | ∃ d : ℕ, 1 < d ∧ d ∣ 1 ∧ P = cyclotomicSubpoly 1 d} ≠
      Ideal.span ({cyclotomic 1 ℤ} : Set (Polynomial ℤ)) := by
  rw [← cyclotomicSubpolyIdeal_def]
  exact cyclotomicSubpolyIdeal_one_ne_span_cyclotomic_one

/-- For every integer $n > 1$, the ideal generated by $\{P_{n,d} : d > 1,\, d \mid n\}$ in
$\mathbb{Z}[X]$ equals the principal ideal $\langle \Phi_n(X) \rangle$. -/
theorem cyclotomicSubpolyIdeal_eq_span_cyclotomic {n : ℕ} (hn : 1 < n) :
    cyclotomicSubpolyIdeal n = Ideal.span ({cyclotomic n ℤ} : Set (Polynomial ℤ)) := by
  refine le_antisymm (cyclotomicSubpolyIdeal_le_span_cyclotomic (lt_trans zero_lt_one hn)) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨f, hf⟩ := exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic hn
  rw [← hf]
  refine Ideal.sum_mem _ fun p hp ↦ ?_
  rw [mul_comm]
  exact Ideal.mul_mem_left _ _
    (cyclotomicSubpoly_mem_cyclotomicSubpolyIdeal
      (Nat.prime_of_mem_primeFactors hp).one_lt (Nat.dvd_of_mem_primeFactors hp))

/-- Explicit `Ideal.span` form for $n > 1$: in $\mathbb{Z}[X]$,
$\langle P_{n,d} : d > 1,\, d \mid n \rangle = \langle \Phi_n(X) \rangle$. -/
theorem span_cyclotomicSubpoly_eq_span_cyclotomic {n : ℕ} (hn : 1 < n) :
    Ideal.span {P : Polynomial ℤ | ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ P = cyclotomicSubpoly n d} =
      Ideal.span ({cyclotomic n ℤ} : Set (Polynomial ℤ)) := by
  rw [← cyclotomicSubpolyIdeal_def]
  exact cyclotomicSubpolyIdeal_eq_span_cyclotomic hn

/-- For every positive integer $n$, `Polynomial.cyclotomicSubpolyIdeal n` is generated already by
the prime-divisor polynomials $\{P_{n,p} : p \in \mathrm{primeFactors}(n)\}$. -/
theorem cyclotomicSubpolyIdeal_eq_span_primeFactors {n : ℕ} (hn : 0 < n) :
    cyclotomicSubpolyIdeal n =
      Ideal.span ((fun p ↦ cyclotomicSubpoly n p) '' (n.primeFactors : Set ℕ)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
  · simp
  · refine le_antisymm ?_ ?_
    · rw [cyclotomicSubpolyIdeal_eq_span_cyclotomic hn1, Ideal.span_singleton_le_iff_mem]
      obtain ⟨f, hf⟩ := exists_sum_primeFactors_cyclotomicSubpoly_mul_eq_cyclotomic hn1
      rw [← hf]
      refine Ideal.sum_mem _ fun p hp ↦ ?_
      rw [mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, Finset.mem_coe.mpr hp, rfl⟩)
    · rw [Ideal.span_le]
      rintro P ⟨p, hp, rfl⟩
      have hp' : p ∈ n.primeFactors := Finset.mem_coe.mp hp
      exact cyclotomicSubpoly_mem_cyclotomicSubpolyIdeal
        (Nat.prime_of_mem_primeFactors hp').one_lt (Nat.dvd_of_mem_primeFactors hp')

end CyclotomicIdealIdentity

section QuotientBridge

/-- For every positive integer $n$ (including $n = 1$), the supremum of $\langle X^n - 1 \rangle$
and `Polynomial.cyclotomicSubpolyIdeal n` in $\mathbb{Z}[X]$ equals $\langle \Phi_n(X) \rangle$. -/
theorem span_X_pow_sub_one_sup_cyclotomicSubpolyIdeal {n : ℕ} (hn : 0 < n) :
    Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ)) ⊔ cyclotomicSubpolyIdeal n =
      Ideal.span ({cyclotomic n ℤ} : Set (Polynomial ℤ)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
  · simp
  · rw [cyclotomicSubpolyIdeal_eq_span_cyclotomic hn1, sup_eq_right,
      Ideal.span_singleton_le_span_singleton]
    exact cyclotomic.dvd_X_pow_sub_one n ℤ

/-- For every positive integer $n$ (including $n = 1$), quotienting $\mathbb{Z}[X] / \langle X^n -
1 \rangle$ by the image of `Polynomial.cyclotomicSubpolyIdeal n` is canonically ring-isomorphic to
$\mathbb{Z}[X] / \langle \Phi_n(X) \rangle$. -/
noncomputable def quotXPowSubOneQuotSubpolyEquivQuotCyclotomic {n : ℕ} (hn : 0 < n) :
    ((Polynomial ℤ ⧸ Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ))) ⧸
      Ideal.map (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ))))
        (cyclotomicSubpolyIdeal n)) ≃+*
      (Polynomial ℤ ⧸ Ideal.span ({cyclotomic n ℤ} : Set (Polynomial ℤ))) :=
  (DoubleQuot.quotQuotEquivQuotSup
    (Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ)))
    (cyclotomicSubpolyIdeal n)).trans
    (Ideal.quotEquivOfEq (span_X_pow_sub_one_sup_cyclotomicSubpolyIdeal hn))

/-- Definitional unfolding of `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic`. -/
theorem quotXPowSubOneQuotSubpolyEquivQuotCyclotomic_def {n : ℕ} (hn : 0 < n) :
    quotXPowSubOneQuotSubpolyEquivQuotCyclotomic hn =
      (DoubleQuot.quotQuotEquivQuotSup
        (Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ)))
        (cyclotomicSubpolyIdeal n)).trans
        (Ideal.quotEquivOfEq (span_X_pow_sub_one_sup_cyclotomicSubpolyIdeal hn)) := by
  rfl

/-- Action of `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic` on double-quotient residue
classes. -/
@[simp, grind =]
theorem quotXPowSubOneQuotSubpolyEquivQuotCyclotomic_mk {n : ℕ} (hn : 0 < n) (P : Polynomial ℤ) :
    quotXPowSubOneQuotSubpolyEquivQuotCyclotomic hn
      (Ideal.Quotient.mk
        (Ideal.map (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ))))
          (cyclotomicSubpolyIdeal n))
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ))) P)) =
      Ideal.Quotient.mk (Ideal.span ({cyclotomic n ℤ} : Set (Polynomial ℤ))) P := by
  rfl

/-- Action of the inverse of `Polynomial.quotXPowSubOneQuotSubpolyEquivQuotCyclotomic` on residue
classes modulo $\Phi_n(X)$. -/
@[simp, grind =]
theorem quotXPowSubOneQuotSubpolyEquivQuotCyclotomic_symm_mk {n : ℕ} (hn : 0 < n)
    (P : Polynomial ℤ) :
    (quotXPowSubOneQuotSubpolyEquivQuotCyclotomic hn).symm
      (Ideal.Quotient.mk (Ideal.span ({cyclotomic n ℤ} : Set (Polynomial ℤ))) P) =
      Ideal.Quotient.mk
        (Ideal.map (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ))))
          (cyclotomicSubpolyIdeal n))
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (Polynomial ℤ))) P) := by
  rfl

end QuotientBridge

end Polynomial

end Papers.arxiv_2110_07987

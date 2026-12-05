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
# Explicit Formula for $\varphi_{12}(2^\alpha 3^\beta)$ (`arXiv:2112.11725`, Section 4, Theorem 4.1)

This file formalizes the small-value remarks and Theorem 4.1 (`\label{thm:4.1}`) of Section 4 of
Yang–Liao–Du–Wang (`arXiv:2112.11725`) under standard Lean axioms, evaluating
$\varphi_{12}(n)$ for $n < 12$, $n \in \{12, 24\}$, and all $n = 2^\alpha 3^\beta > 12$ with
$n \neq 24$.

It also records the compiling counterexample at $\alpha = 2, \beta = 2$ ($n = 36$) showing why the
first branch condition in the paper statement must read $\alpha = 0$ or $(\alpha = 1 \wedge
\beta \ge 2)$ rather than $\alpha \ge 1, \beta \ge 2$.

## Main declarations

- `Papers.«arxiv-2112.11725».generalizedTotient_twelve_eq_zero_of_lt`,
  `Papers.«arxiv-2112.11725».generalizedTotient_twelve_twelve`,
  `Papers.«arxiv-2112.11725».generalizedTotient_twelve_twenty_four`: values of $\varphi_{12}(n)$
  for $n < 12$, $n = 12$, and $n = 24$.
- `Papers.«arxiv-2112.11725».ratCast_generalizedTotient_twelve_two_pow_three_pow`: repaired
  Theorem 4.1 evaluating $\varphi_{12}(2^\alpha 3^\beta)$ for all $2^\alpha 3^\beta > 12$ with
  $2^\alpha 3^\beta \neq 24$.
- `Papers.«arxiv-2112.11725».generalizedTotient_twelve_three_pow`,
  `Papers.«arxiv-2112.11725».generalizedTotient_twelve_two_mul_three_pow`,
  `Papers.«arxiv-2112.11725».generalizedTotient_twelve_two_pow_mul_three_pow_ge`,
  `Papers.«arxiv-2112.11725».generalizedTotient_twelve_two_pow_ge_four`: exact integer/natural
  forms of the branches of Theorem 4.1 for parity analysis.
- `Papers.«arxiv-2112.11725».thm_4_1_literal_first_branch_counterexample`: counterexample showing
  that the unedited first-branch condition $\alpha \ge 1 \wedge \beta \ge 2$ fails at
  $\alpha = 2, \beta = 2$ ($n = 36$).

## Source correspondence

- `main.tex` (`\label{sec:4}`, lines 386–475: `\label{thm:4.1}`,
  `\label{eq:A2}`).
-/

public section

namespace Papers.arxiv_2112_11725

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.omega
open scoped NumberTheorySymbols

section SmallValues

/-- For $n < 12$, $\varphi_{12}(n) = 0$. -/
theorem generalizedTotient_twelve_eq_zero_of_lt {n : ℕ} (hn : n < 12) :
    Nat.generalizedTotient 12 n = 0 :=
  Nat.generalizedTotient_eq_zero_of_lt hn

/-- $\varphi_{12}(12) = 1$. -/
theorem generalizedTotient_twelve_twelve : Nat.generalizedTotient 12 12 = 1 :=
  Nat.generalizedTotient_self (by decide)

/-- $\varphi_{12}(24) = 1$. -/
theorem generalizedTotient_twelve_twenty_four : Nat.generalizedTotient 12 24 = 1 := by
  rw [Nat.generalizedTotient_def]
  decide

end SmallValues

section SmoothCases

private theorem cardFactors_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    Ω (p ^ a * m) = a + Ω m := by
  rw [cardFactors_mul (pow_ne_zero a hp.ne_zero) hm.ne', cardFactors_apply_prime_pow hp]

private theorem three_pow_mod_four (k : ℕ) : 3 ^ k % 4 = if Even k then 1 else 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hnot]
    · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hev]

private theorem jacobiSym_neg_one_three_pow (k : ℕ) :
    J(-1 | (3 ^ k : ℕ)) = (-1 : ℤ) ^ k := by
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  rw [Nat.jacobiSym_neg_one_eq_ite hodd, three_pow_mod_four]
  by_cases hk : Even k
  · simp [hk, hk.neg_one_pow]
  · have hodd_k : Odd k := Nat.not_even_iff_odd.1 hk
    simp [hk, hodd_k.neg_one_pow]

/-- Exact integer identity for $2\varphi_{12}(3^\beta)$ when $\beta \ge 3$:
$2\varphi_{12}(3^\beta) = 3^{\beta - 2} - (-1)^\beta$. -/
theorem generalizedTotient_twelve_three_pow {β : ℕ} (hβ : 3 ≤ β) :
    (2 * Nat.generalizedTotient 12 (3 ^ β) : ℤ) = (3 ^ (β - 2) : ℤ) - (-1 : ℤ) ^ β := by
  have hpos : 0 < 3 ^ β := pow_pos (by decide) β
  rw [Nat.cast_generalizedTotient_eq_sum_moebius hpos,
    Nat.divisors_prime_pow Nat.prime_three]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  obtain ⟨k, rfl⟩ : ∃ k, β = k + 3 := ⟨β - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∀ i ∈ Finset.range (k + 2),
      μ (3 ^ (k + 3) / 3 ^ i) * ((3 ^ i / 12 : ℕ) : ℤ) = 0 := by
    intro i hi
    have hik : i < k + 2 := Finset.mem_range.1 hi
    rw [Nat.pow_div (by omega) (by decide)]
    have hsq : ¬ Squarefree (3 ^ (k + 3 - i)) := by
      rw [Nat.squarefree_pow_iff (by decide) (by omega)]
      omega
    simp [moebius_eq_zero_of_not_squarefree hsq]
  rw [Finset.sum_eq_zero hzero, zero_add]
  have hdiv1 : 3 ^ (k + 3) / 3 ^ (k + 2) = 3 := by
    rw [Nat.pow_div (by omega) (by decide)]
    simp
  have hdiv2 : 3 ^ (k + 3) / 3 ^ (k + 3) = 1 := Nat.div_self (pow_pos (by decide) _)
  rw [hdiv1, hdiv2, moebius_apply_prime Nat.prime_three, moebius_apply_one]
  have hq1 : 3 ^ (k + 2) / 12 = 3 ^ (k + 1) / 4 := by
    rw [show 3 ^ (k + 2) = 3 * 3 ^ (k + 1) by rw [pow_succ'],
      show (12 : ℕ) = 3 * 4 by decide, Nat.mul_div_mul_left _ _ (by decide)]
  have hq2 : 3 ^ (k + 3) / 12 = 3 ^ (k + 2) / 4 := by
    rw [show 3 ^ (k + 3) = 3 * 3 ^ (k + 2) by rw [pow_succ'],
      show (12 : ℕ) = 3 * 4 by decide, Nat.mul_div_mul_left _ _ (by decide)]
  rw [hq1, hq2]
  have h4a := Nat.four_mul_div_four_of_odd (Odd.pow (by decide : Odd 3) (n := k + 1))
  have h4b := Nat.four_mul_div_four_of_odd (Odd.pow (by decide : Odd 3) (n := k + 2))
  rw [jacobiSym_neg_one_three_pow (k + 1)] at h4a
  rw [jacobiSym_neg_one_three_pow (k + 2)] at h4b
  have hpow3 : (3 ^ (k + 2) : ℤ) = 3 * (3 ^ (k + 1) : ℤ) := by
    rw [pow_succ']
  have hneg1 : (-1 : ℤ) ^ (k + 2) = -((-1 : ℤ) ^ (k + 1)) := by
    rw [pow_succ]
    ring
  have hneg2 : (-1 : ℤ) ^ (k + 3) = (-1 : ℤ) ^ (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
    norm_num
  push_cast at h4a h4b ⊢
  linarith

/-- Exact integer identity for $2\varphi_{12}(2 \cdot 3^\beta)$ when $\beta \ge 2$:
$2\varphi_{12}(2 \cdot 3^\beta) = 3^{\beta - 2} + (-1)^\beta$. -/
theorem generalizedTotient_twelve_two_mul_three_pow {β : ℕ} (hβ : 2 ≤ β) :
    (2 * Nat.generalizedTotient 12 (2 * 3 ^ β) : ℤ) = (3 ^ (β - 2) : ℤ) + (-1 : ℤ) ^ β := by
  have h3pos : 0 < 3 ^ β := pow_pos (by decide) β
  have h3not2 : ¬ 2 ∣ 3 ^ β := by
    intro h2
    have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
    omega
  have hrec := Nat.cast_generalizedTotient_mul_prime (e := 12) Nat.prime_two h3pos h3not2
    (by decide)
  rw [show (12 / 2 : ℕ) = 6 by decide] at hrec
  rcases eq_or_lt_of_le hβ with rfl | hβ3
  · have h6 : Nat.generalizedTotient 6 9 = 1 := by
      rw [Nat.generalizedTotient_def]
      decide
    have h12 : Nat.generalizedTotient 12 9 = 0 := Nat.generalizedTotient_eq_zero_of_lt (by decide)
    norm_num [h6, h12] at hrec ⊢
    exact hrec
  · have h3gt6 : 6 < 3 ^ β := by
      calc 6 < 27 := by decide
        _ = 3 ^ 3 := by decide
        _ ≤ 3 ^ β := Nat.pow_le_pow_right (by decide) hβ3
    have h6 := Nat.ratCast_generalizedTotient_six_eq h3gt6
    have hfac3 : (3 ^ β).factorization 3 = β := by
      rw [Nat.Prime.factorization_pow Nat.prime_three]
      simp
    have hnotle : ¬ β ≤ 1 := by omega
    rw [hfac3] at h6
    simp only [hnotle, false_and, ↓reduceIte] at h6
    have htot : (3 ^ β).totient = 2 * 3 ^ (β - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
      ring
    rw [htot] at h6
    have h6' : (Nat.generalizedTotient 6 (3 ^ β) : ℚ) = (3 ^ (β - 2) : ℚ) := by
      rw [h6, show 3 ^ (β - 1) = 3 * 3 ^ (β - 2) by
        conv_lhs => rw [show β - 1 = (β - 2) + 1 by omega, pow_succ']]
      push_cast
      ring
    have h6z : (Nat.generalizedTotient 6 (3 ^ β) : ℤ) = (3 ^ (β - 2) : ℤ) := by
      exact_mod_cast h6'
    have h12 := generalizedTotient_twelve_three_pow hβ3
    linarith

/-- Exact natural-number formula for $\varphi_{12}(2^\alpha 3^\beta)$ when $\alpha \ge 2$ and
$\beta \ge 2$: $\varphi_{12}(2^\alpha 3^\beta) = 2^{\alpha - 2} 3^{\beta - 2}$. -/
theorem generalizedTotient_twelve_two_pow_mul_three_pow_ge {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β) :
    Nat.generalizedTotient 12 (2 ^ α * 3 ^ β) = 2 ^ (α - 2) * 3 ^ (β - 2) := by
  rcases eq_or_lt_of_le hα with rfl | hα3
  · have h3pos : 0 < 3 ^ β := pow_pos (by decide) β
    have h3not2 : ¬ 2 ∣ 3 ^ β := by
      intro h2
      have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
      omega
    have hstep := Nat.generalizedTotient_prime_pow_mul (e := 12) (a := 2) Nat.prime_two
      (le_refl 2) h3pos h3not2 (by decide)
    rw [show (12 / 2 : ℕ) = 6 by decide, show 2 - 1 = 1 by decide, pow_one] at hstep
    have hgt6 : 6 < 2 * 3 ^ β := by
      have h9 : 9 ≤ 3 ^ β := calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ β := Nat.pow_le_pow_right (by decide) hβ
      omega
    have h6 := Nat.ratCast_generalizedTotient_six_eq hgt6
    have hfac3 : (2 * 3 ^ β).factorization 3 = β := by
      rw [Nat.factorization_mul (by decide) h3pos.ne', Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    have hnotle : ¬ β ≤ 1 := by omega
    rw [hfac3] at h6
    simp only [hnotle, false_and, ↓reduceIte] at h6
    have hcop : Nat.Coprime 2 (3 ^ β) :=
      Nat.prime_two.coprime_iff_not_dvd.2 h3not2
    have htot : (2 * 3 ^ β).totient = 2 * 3 ^ (β - 1) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two,
        Nat.totient_prime_pow Nat.prime_three (by omega)]
      ring
    rw [htot] at h6
    have h6' : (Nat.generalizedTotient 6 (2 * 3 ^ β) : ℚ) = (3 ^ (β - 2) : ℚ) := by
      rw [h6, show 3 ^ (β - 1) = 3 * 3 ^ (β - 2) by
        conv_lhs => rw [show β - 1 = (β - 2) + 1 by omega, pow_succ']]
      push_cast
      ring
    have h6nat : Nat.generalizedTotient 6 (2 * 3 ^ β) = 3 ^ (β - 2) := by
      exact_mod_cast h6'
    rw [hstep, h6nat]
    simp
  · have hpos : 0 < 2 ^ α * 3 ^ β := mul_pos (pow_pos (by decide) α) (pow_pos (by decide) β)
    have h12dvd : 12 ∣ 2 ^ α * 3 ^ β := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
    have hcop : (2 ^ α).Coprime (3 ^ β) :=
      (by decide : Nat.Coprime 2 3).pow α β
    have hfac : ∀ p ∈ (2 ^ α * 3 ^ β).primeFactors,
        (12 : ℕ).factorization p < (2 ^ α * 3 ^ β).factorization p := by
      intro p hp
      rw [Nat.primeFactors_mul (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide)),
        Nat.primeFactors_pow 2 (by omega), Nat.primeFactors_pow 3 (by omega),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors] at hp
      have hm := @Nat.factorization_mul (2 ^ α) (3 ^ β)
        (pow_ne_zero α (by decide)) (pow_ne_zero β (by decide))
      have hfp := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hm
      simp only [Finsupp.coe_add, Pi.add_apply] at hfp
      simp only [Finset.mem_union, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · have h12_2 : (12 : ℕ).factorization 2 = 2 := by
          rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have h32 : (3 ^ β).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by
            intro h2
            have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
            omega)
        rw [h12_2, hfp, h32, add_zero, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same]
        omega
      · have h12_3 : (12 : ℕ).factorization 3 = 1 := by
          rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2 ^ 2), zero_add,
            Nat.Prime.factorization_self Nat.prime_three]
        have h23 : (2 ^ α).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by
            intro h3
            have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
            omega)
        rw [h12_3, hfp, h23, zero_add, Nat.Prime.factorization_pow Nat.prime_three,
          Finsupp.single_eq_same]
        omega
    have hmul := Nat.mul_generalizedTotient_eq_totient_of_factorization_lt
      (by decide : 0 < 12) hpos h12dvd hfac
    have htot : (2 ^ α * 3 ^ β).totient = 12 * (2 ^ (α - 2) * 3 ^ (β - 2)) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime_pow Nat.prime_three (by omega),
        show α - 1 = 1 + (α - 2) by omega, show β - 1 = 1 + (β - 2) by omega,
        pow_add, pow_add]
      ring
    rw [htot] at hmul
    omega

/-- Exact integer identity for $3\varphi_{12}(2^\alpha 3^\beta)$ when $\alpha \ge 4$ and
$\beta \in \{0, 1\}$:
$3\varphi_{12}(2^\alpha 3^\beta) = 2^{\alpha + \beta - 3} + (-1)^{\alpha + \beta}$. -/
theorem generalizedTotient_twelve_two_pow_ge_four {α β : ℕ} (hα : 4 ≤ α) (hβ : β = 0 ∨ β = 1) :
    (3 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ β) : ℤ) =
      (2 ^ (α + β - 3) : ℤ) + (-1 : ℤ) ^ (α + β) := by
  have h3pos : 0 < 3 ^ β := pow_pos (by decide) β
  have h3not2 : ¬ 2 ∣ 3 ^ β := by
    intro h2
    have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
    omega
  have hstep := Nat.generalizedTotient_prime_pow_mul (e := 12) (a := α) Nat.prime_two
    (by omega) h3pos h3not2 (by decide)
  rw [show (12 / 2 : ℕ) = 6 by decide] at hstep
  have hgt6 : 6 < 2 ^ (α - 1) * 3 ^ β := by
    have h8 : 8 ≤ 2 ^ (α - 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ 3 ^ β := h3pos
    nlinarith
  have h6 := Nat.ratCast_generalizedTotient_six_eq hgt6
  have hfac2 : (2 ^ (α - 1) * 3 ^ β).factorization 2 = α - 1 := by
    rw [Nat.factorization_mul (pow_ne_zero (α - 1) (by decide)) h3pos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h3not2, add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hfac3 : (2 ^ (α - 1) * 3 ^ β).factorization 3 = β := by
    have h23 : ¬ 3 ∣ 2 ^ (α - 1) := fun h ↦ by
      have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h
      omega
    rw [Nat.factorization_mul (pow_ne_zero (α - 1) (by decide)) h3pos.ne', Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd h23, zero_add,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hpf : ∀ p ∈ (2 ^ (α - 1) * 3 ^ β).primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5 := by
    intro p hp hp2 hp3
    rw [Nat.primeFactors_mul (pow_ne_zero (α - 1) (by decide)) h3pos.ne'] at hp
    rcases Finset.mem_union.1 hp with h2 | h3
    · have hpr := Nat.prime_of_mem_primeFactors h2
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1
        (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h2))
      exact absurd this hp2
    · have hpr := Nat.prime_of_mem_primeFactors h3
      have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1
        (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h3))
      exact absurd this hp3
  have hOm : Ω (2 ^ (α - 1) * 3 ^ β) = α - 1 + β := by
    rw [cardFactors_prime_pow_mul Nat.prime_two h3pos, cardFactors_apply_prime_pow Nat.prime_three]
  have hβ1 : β ≤ 1 := by omega
  have hα0 : α - 1 ≠ 0 := by omega
  have hα1 : α - 1 ≠ 1 := by omega
  have hcond : (2 ^ (α - 1) * 3 ^ β).factorization 3 ≤ 1 ∧
      ∀ p ∈ (2 ^ (α - 1) * 3 ^ β).primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5 := by
    rw [hfac3]
    exact ⟨hβ1, hpf⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at h6
  rw [hfac2, hfac3] at h6
  simp only [hα0, hα1, ↓reduceIte] at h6
  rcases hβ with rfl | rfl
  · have hom : ω (2 ^ (α - 1) * 3 ^ 0) = 1 := by
      simp only [pow_zero, mul_one, cardDistinctFactors_eq_card_primeFactors,
        Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, Finset.card_singleton]
    have htot : (2 ^ (α - 1) * 3 ^ 0).totient = 2 ^ (α - 2) := by
      rw [pow_zero, mul_one, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp [show α - 1 - 1 = α - 2 by omega]
    rw [htot, hOm, hom, show α - 1 + 0 = α - 1 by omega] at h6
    have hpow : (2 : ℚ) ^ (α - 2) = 2 * (2 : ℚ) ^ (α - 3) := by
      conv_lhs => rw [show α - 2 = (α - 3) + 1 by omega, pow_succ']
    have hneg : (-1 : ℚ) ^ (α - 1) = -((-1 : ℚ) ^ α) := by
      conv_rhs => rw [show α = (α - 1) + 1 by omega, pow_succ]
      ring
    rw [← hstep] at h6
    have h6' : (3 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ 0) : ℚ) =
        (2 ^ (α + 0 - 3) : ℚ) + (-1 : ℚ) ^ (α + 0) := by
      rw [show α + 0 - 3 = α - 3 by omega, add_zero, h6]
      push_cast
      rw [hpow, hneg]
      ring
    exact_mod_cast h6'
  · have hom : ω (2 ^ (α - 1) * 3 ^ 1) = 2 := by
      rw [pow_one, cardDistinctFactors_prime_pow_mul Nat.prime_two (by omega)
        (by decide) (by decide), cardDistinctFactors_apply_prime Nat.prime_three]
    have htot : (2 ^ (α - 1) * 3 ^ 1).totient = 2 ^ (α - 1) := by
      rw [pow_one, Nat.totient_mul ((by decide : Nat.Coprime 2 3).pow_left (α - 1)),
        Nat.totient_prime_pow Nat.prime_two (by omega), Nat.totient_prime Nat.prime_three]
      rw [show α - 1 - 1 = α - 2 by omega, show α - 1 = (α - 2) + 1 by omega, pow_succ]
      ring
    rw [htot, hOm, hom] at h6
    have hpow : (2 : ℚ) ^ (α - 1) = 2 * (2 : ℚ) ^ (α - 2) := by
      conv_lhs => rw [show α - 1 = (α - 2) + 1 by omega, pow_succ']
    have hneg : (-1 : ℚ) ^ (α - 1 + 1) = -((-1 : ℤ) ^ (α + 1) : ℚ) := by
      have : α - 1 + 1 = α := by omega
      rw [this, pow_succ']
      push_cast
      ring
    rw [← hstep] at h6
    have h6' : (3 * Nat.generalizedTotient 12 (2 ^ α * 3 ^ 1) : ℚ) =
        (2 ^ (α + 1 - 3) : ℚ) + (-1 : ℚ) ^ (α + 1) := by
      rw [show α + 1 - 3 = α - 2 by omega, h6]
      push_cast
      rw [hpow, hneg]
      ring
    exact_mod_cast h6'

end SmoothCases

section TheoremFourOne

/-- Explicit formula for $\varphi_{12}(2^\alpha 3^\beta)$ (Yang–Liao–Du–Wang,
with the overlapping first-branch condition $\alpha \ge 1, \beta \ge 2$ sharpened to
$\alpha = 1 \wedge \beta \ge 2$). For any $\alpha, \beta \in \mathbb{N}$ with
$n = 2^\alpha 3^\beta > 12$ and $n \neq 24$:
1. if $\alpha = 0$ or ($\alpha = 1$ and $\beta \ge 2$), then
   $\varphi_{12}(n) = \frac{1}{2}(3^{\beta - 2} - (-1)^{\alpha + \beta})$;
2. if $\alpha \ge 2$ and $\beta \ge 2$, then $\varphi_{12}(n) = 2^{\alpha - 2} 3^{\beta - 2}$;
3. if $\alpha \ge 4$ and $\beta \in \{0, 1\}$, then
   $\varphi_{12}(n) = \frac{1}{3}(2^{\alpha + \beta - 3} + (-1)^{\alpha + \beta})$. -/
theorem ratCast_generalizedTotient_twelve_two_pow_three_pow {α β : ℕ}
    (hn : 12 < 2 ^ α * 3 ^ β) (hne : 2 ^ α * 3 ^ β ≠ 24) :
    (Nat.generalizedTotient 12 (2 ^ α * 3 ^ β) : ℚ) =
      if α = 0 ∨ (α = 1 ∧ 2 ≤ β) then
        ((3 : ℚ) ^ (β - 2) - (-1 : ℚ) ^ (α + β)) / 2
      else if 2 ≤ α ∧ 2 ≤ β then
        (2 : ℚ) ^ (α - 2) * (3 : ℚ) ^ (β - 2)
      else
        ((2 : ℚ) ^ (α + β - 3) + (-1 : ℚ) ^ (α + β)) / 3 := by
  rcases Nat.lt_trichotomy α 1 with hα0 | rfl | hα2
  · have hα_eq : α = 0 := by omega
    subst hα_eq
    have hβ3 : 3 ≤ β := by
      by_contra hlt
      have hle : β ≤ 2 := by omega
      have : 3 ^ β ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hle
      norm_num at hn
      omega
    simp only [true_or, ↓reduceIte, zero_add, pow_zero, one_mul]
    have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (generalizedTotient_twelve_three_pow hβ3)
    push_cast at hz ⊢
    linarith
  · have hβ2 : 2 ≤ β := by
      by_contra hlt
      have hle : β ≤ 1 := by omega
      have : 3 ^ β ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hle
      norm_num at hn
      omega
    simp only [hβ2, and_self, or_true, ↓reduceIte, pow_one]
    have hz := congrArg (fun z : ℤ ↦ (z : ℚ)) (generalizedTotient_twelve_two_mul_three_pow hβ2)
    have hneg : (-1 : ℚ) ^ (1 + β) = -((-1 : ℚ) ^ β) := by
      rw [add_comm, pow_succ]
      ring
    push_cast at hz ⊢
    rw [hneg]
    linarith
  · have hα_ge2 : 2 ≤ α := hα2
    have hnot1 : ¬ (α = 0 ∨ (α = 1 ∧ 2 ≤ β)) := by omega
    simp only [hnot1, ↓reduceIte]
    by_cases hβ2 : 2 ≤ β
    · simp only [hα_ge2, hβ2, and_self, ↓reduceIte]
      have hnat := generalizedTotient_twelve_two_pow_mul_three_pow_ge hα_ge2 hβ2
      have hq := congrArg (fun k : ℕ ↦ (k : ℚ)) hnat
      push_cast at hq ⊢
      exact hq
    · have hβ01 : β = 0 ∨ β = 1 := by omega
      have hnot2 : ¬ (2 ≤ α ∧ 2 ≤ β) := by omega
      simp only [hnot2, ↓reduceIte]
      have hα_ge4 : 4 ≤ α := by
        rcases eq_or_lt_of_le hα_ge2 with rfl | hα3
        · rcases hβ01 with rfl | rfl <;> norm_num at hn
        · rcases eq_or_lt_of_le (show 3 ≤ α by omega) with rfl | hα4
          · rcases hβ01 with rfl | rfl
            · norm_num at hn
            · exfalso; apply hne; norm_num
          · exact hα4
      have hz := congrArg (fun z : ℤ ↦ (z : ℚ))
        (generalizedTotient_twelve_two_pow_ge_four hα_ge4 hβ01)
      push_cast at hz ⊢
      linarith

/-- Counterexample showing that replacing $\alpha = 1 \wedge \beta \ge 2$ by $\alpha \ge 1 \wedge
\beta \ge 2$ in the first branch of the $2^\alpha 3^\beta$ formula fails at $\alpha = 2, \beta = 2$
($n = 36 > 12$, $n \neq 24$): the unedited first-branch formula evaluates to $0$, whereas
$\varphi_{12}(36) = 1$. -/
theorem thm_4_1_literal_first_branch_counterexample :
    ∃ α β : ℕ, 12 < 2 ^ α * 3 ^ β ∧ 2 ^ α * 3 ^ β ≠ 24 ∧ 1 ≤ α ∧ 2 ≤ β ∧
      (Nat.generalizedTotient 12 (2 ^ α * 3 ^ β) : ℚ) ≠
        ((3 : ℚ) ^ (β - 2) - (-1 : ℚ) ^ (α + β)) / 2 := by
  refine ⟨2, 2, by decide, by decide, by decide, by decide, ?_⟩
  have hval : Nat.generalizedTotient 12 (2 ^ 2 * 3 ^ 2) = 1 := by
    rw [Nat.generalizedTotient_def]
    decide
  rw [hval]
  norm_num

end TheoremFourOne

end Papers.arxiv_2112_11725

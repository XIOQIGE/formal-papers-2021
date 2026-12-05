/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankar Sitaraman, "Note on Artin's
   Conjecture on Primitive Roots", arXiv:2105.14012, https://arxiv.org/abs/2105.14012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Radical.Basic
public import Papers.arxiv_2105_14012.Defs

import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reduction to Prime-Divisor Sums of $a^j - 1$ (`arXiv:2105.14012`, Section 2a)

Formalizes Section 2a (*Reduction to estimate of $\sum \omega_x(a^j - 1)$*) of Sankar Sitaraman,
*Note on Artin's Conjecture on Primitive Roots* (`main.tex`,
`arXiv:2105.14012`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Elementary radical and logarithmic bounds on $\omega(n)$**: for every nonzero `n : ℕ`,
   $2^{\omega(n)} \le \mathrm{rad}(n) \le n$, hence $\omega(n) \le \lfloor \log_2 n \rfloor$ and
   $\omega(n) \le \log n / \log 2$.
2. **Linear growth $\omega(|a^j - 1|) = O(j)$ and uniform $\omega_x(a^j - 1)$ bounds**: for
   `1 < |a|` and `1 ≤ j`, $a^j - 1 \ne 0$, $|a^j - 1| \le (|a| + 1)^j$, and both
   $\omega(|a^j - 1|)$ and $\omega_x(a^j - 1)$ are bounded by
   $(\log(|a| + 1) / \log 2) \cdot j$ (tightened to $(\log a / \log 2) \cdot j$ when `1 < a`),
   yielding $\omega(|a^j - 1|) = O(j)$ and $\omega_x(a^j - 1) = O(j)$ as $j \to \infty$.
3. **Section 2a reduction chain and $W(x) = O(x)$**: packages the fiberwise identity and
   cyclotomic divisibility reduction
   $$S(x) = \sum_{1 \le j < x} \frac{N(j)}{j}
     \le \sum_{1 \le j < x} \frac{\omega_x(\Phi_j(a))}{j}
     \le \sum_{1 \le j < x} \frac{\omega_x(a^j - 1)}{j} = W(x),$$
   proves the explicit linear bound $W(x) \le (\log(|a| + 1) / \log 2) x$ for `1 < |a|` and
   `0 ≤ x` (hence $W(x) = O(x)$ and $S(x) = O(x)$ as $x \to \infty$), and establishes asymptotic
   transfer from $W(x) = O(x^\varepsilon)$ ($\varepsilon \le 1/4$) to the Murty--Srinivasan
   order-reciprocal growth bound $S(x) = O(x^{1/4})$.
4. **Concrete intended-domain witnesses and boundary sharpness**: verifies $\omega_5(2^3 - 1) = 0$
   on an active summand $1 \le 3 < 5$, instantiates the reduction chain and $W(x) \le x$ on the
   Artin bases $a = 2$ (with $S(4) > 0$) and $a = -2$, and shows that uniform-in-$x$ boundedness
   of $\omega_x(a^j - 1)$ fails at the excluded boundary values $a = 1$ and $a = -1$.

## Main declarations

- `two_pow_cardDistinctFactors_le_radical`, `two_pow_cardDistinctFactors_le`,
  `cardDistinctFactors_le_log`, `cardDistinctFactors_le_real_log`.
- `pow_sub_one_ne_zero`, `natAbs_pow_sub_one_le`, `omegaLe_pow_sub_one_le`,
  `cardDistinctFactors_pow_sub_one_le`, `cardDistinctFactors_pow_sub_one_le_of_one_lt`,
  `omega_pow_sub_one_isBigO`, `omegaLe_pow_sub_one_le_const_mul`,
  `omegaLe_pow_sub_one_le_const_mul_of_one_lt`, `omegaLe_pow_sub_one_isBigO`.
- `section2a_reduction_chain`, `sumOmegaPowSubOneDiv_le_const_mul`,
  `sumOmegaPowSubOneDiv_le_const_mul_of_one_lt`, `sumOmegaPowSubOneDiv_isBigO_id`,
  `sumOmegaCyclotomicDiv_isBigO_id`, `artinOrderRecipSum_isBigO_id`,
  `artinOrderRecipSum_isBigO_of_sumOmegaPowSubOneDiv_isBigO`,
  `artinOrderRecipSum_isBigO_quarter_of_sumOmegaPowSubOneDiv_isBigO_rpow`.
- `omegaLe_two_pow_three_sub_one_five`, `section2a_witness_two`,
  `section2a_witness_neg_two`, `not_bddAbove_omegaLe_one_pow_sub_one`,
  `not_bddAbove_omegaLe_neg_one_sq_sub_one`.

## Source correspondence

- `main.tex`, Section 2a (lines 118--126, 131--147; excluding the
  uncompiled `\begin{comment}...\end{comment}` block on lines 127--130).
-/

@[expose] public section

namespace Papers.arxiv_2105_14012

open Asymptotics Filter Finset

/-! ### 1. Radical and Logarithmic Upper Bounds on `cardDistinctFactors` -/

/-- For every nonzero natural number `n`, each prime factor `p` of `n` satisfies `2 ≤ p`, so
`2 ^ ω(n) ≤ UniqueFactorizationMonoid.radical n ≤ n`. -/
theorem two_pow_cardDistinctFactors_le_radical {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardDistinctFactors n ≤ UniqueFactorizationMonoid.radical n ∧
      UniqueFactorizationMonoid.radical n ≤ n := by
  refine ⟨?_, Nat.radical_le_self_iff.mpr hn⟩
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.radical_eq_prod_primeFactors, ← Finset.prod_const]
  exact Finset.prod_le_prod fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le

/-- Elementary exponential bound `2 ^ ω(n) ≤ n` for every nonzero `n : ℕ`. -/
theorem two_pow_cardDistinctFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardDistinctFactors n ≤ n :=
  (two_pow_cardDistinctFactors_le_radical hn).1.trans (two_pow_cardDistinctFactors_le_radical hn).2

/-- Base-`2` integer logarithm bound `ω(n) ≤ Nat.log 2 n` for nonzero `n : ℕ`. -/
theorem cardDistinctFactors_le_log {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardDistinctFactors n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le one_lt_two (two_pow_cardDistinctFactors_le hn)

/-- Real logarithm bound `(ω(n) : ℝ) ≤ Real.log n / Real.log 2` for nonzero `n : ℕ`. -/
theorem cardDistinctFactors_le_real_log {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : ((2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n) ≤ (n : ℝ) := by
    exact_mod_cast two_pow_cardDistinctFactors_le hn
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog

/-! ### 2. Linear Growth of `ω(|a ^ j - 1|)` and `ω_x(a ^ j - 1)` -/

private lemma two_le_natAbs_of_one_lt_abs {a : ℤ} (ha : 1 < |a|) : 2 ≤ a.natAbs := by
  have habs : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
  omega

private lemma pow_add_one_le_add_one_pow (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    k ^ j + 1 ≤ (k + 1) ^ j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    calc
      k ^ (m + 1) + 1 = k ^ m * k + 1 := by rw [pow_succ]
      _ ≤ k ^ m * k + (k ^ m + k + 1) := by omega
      _ = (k ^ m + 1) * (k + 1) := by ring
      _ ≤ (k + 1) ^ m * (k + 1) := Nat.mul_le_mul_right (k + 1) ih
      _ = (k + 1) ^ (m + 1) := (pow_succ (k + 1) m).symm

/-- For any integer `a` with `1 < |a|` and any exponent `1 ≤ j`, `a ^ j - 1 ≠ 0`. -/
theorem pow_sub_one_ne_zero {a : ℤ} (ha : 1 < |a|) {j : ℕ} (hj : 1 ≤ j) :
    a ^ j - 1 ≠ 0 := by
  have ha2 : 2 ≤ a.natAbs := two_le_natAbs_of_one_lt_abs ha
  have hpow2 : 2 ≤ (a ^ j).natAbs := by
    rw [Int.natAbs_pow]
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ j := Nat.pow_le_pow_right zero_lt_two hj
      _ ≤ a.natAbs ^ j := Nat.pow_le_pow_left ha2 j
  refine sub_ne_zero.mpr fun h1 ↦ ?_
  rw [h1] at hpow2
  norm_num at hpow2

/-- Triangle and binomial upper bound `(a ^ j - 1).natAbs ≤ (a.natAbs + 1) ^ j` for `1 ≤ j`. -/
theorem natAbs_pow_sub_one_le (a : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    (a ^ j - 1).natAbs ≤ (a.natAbs + 1) ^ j := by
  calc
    (a ^ j - 1).natAbs ≤ (a ^ j).natAbs + (1 : ℤ).natAbs := Int.natAbs_sub_le (a ^ j) 1
    _ = a.natAbs ^ j + 1 := by rw [Int.natAbs_pow]; rfl
    _ ≤ (a.natAbs + 1) ^ j := pow_add_one_le_add_one_pow a.natAbs hj

/-- When `1 < |a|` and `1 ≤ j`, `omegaLe (a ^ j - 1) x` is bounded above by both
`ArithmeticFunction.cardDistinctFactors (a ^ j - 1).natAbs` and `Nat.log 2 (a ^ j - 1).natAbs`
uniformly in `x : ℝ`. -/
theorem omegaLe_pow_sub_one_le {a : ℤ} (ha : 1 < |a|) (x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    omegaLe (a ^ j - 1) x ≤ ArithmeticFunction.cardDistinctFactors (a ^ j - 1).natAbs ∧
      omegaLe (a ^ j - 1) x ≤ Nat.log 2 (a ^ j - 1).natAbs := by
  have hne : a ^ j - 1 ≠ 0 := pow_sub_one_ne_zero ha hj
  have hle_card := omegaLe_le_cardDistinctFactors hne x
  exact ⟨hle_card, hle_card.trans (cardDistinctFactors_le_log (Int.natAbs_ne_zero.mpr hne))⟩

/-- Explicit linear bound `ω(|a ^ j - 1|) ≤ (log(|a| + 1) / log 2) * j` for `1 < |a|` and
`1 ≤ j`. -/
theorem cardDistinctFactors_pow_sub_one_le {a : ℤ} (ha : 1 < |a|) {j : ℕ} (hj : 1 ≤ j) :
    (ArithmeticFunction.cardDistinctFactors (a ^ j - 1).natAbs : ℝ) ≤
      (Real.log ((a.natAbs : ℝ) + 1) / Real.log 2) * (j : ℝ) := by
  have hne : (a ^ j - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (pow_sub_one_ne_zero ha hj)
  have hpos : (0 : ℝ) < ((a ^ j - 1).natAbs : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hub : ((a ^ j - 1).natAbs : ℝ) ≤ ((a.natAbs : ℝ) + 1) ^ j := by
    exact_mod_cast natAbs_pow_sub_one_le a hj
  have hlog : Real.log ((a ^ j - 1).natAbs : ℝ) ≤ (j : ℝ) * Real.log ((a.natAbs : ℝ) + 1) := by
    simpa [Real.log_pow] using Real.log_le_log hpos hub
  calc
    (ArithmeticFunction.cardDistinctFactors (a ^ j - 1).natAbs : ℝ)
        ≤ Real.log ((a ^ j - 1).natAbs : ℝ) / Real.log 2 := cardDistinctFactors_le_real_log hne
    _ ≤ ((j : ℝ) * Real.log ((a.natAbs : ℝ) + 1)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
    _ = (Real.log ((a.natAbs : ℝ) + 1) / Real.log 2) * (j : ℝ) := by ring

/-- Sharpened linear bound `ω(|a ^ j - 1|) ≤ (log a / log 2) * j` for positive integers `1 < a`
and `1 ≤ j`. -/
theorem cardDistinctFactors_pow_sub_one_le_of_one_lt {a : ℤ} (ha : 1 < a) {j : ℕ} (hj : 1 ≤ j) :
    (ArithmeticFunction.cardDistinctFactors (a ^ j - 1).natAbs : ℝ) ≤
      (Real.log (a : ℝ) / Real.log 2) * (j : ℝ) := by
  have ha_abs : 1 < |a| := lt_of_lt_of_le ha (le_abs_self a)
  have hne : (a ^ j - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (pow_sub_one_ne_zero ha_abs hj)
  have hpos : (0 : ℝ) < ((a ^ j - 1).natAbs : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hpow_ge : (1 : ℤ) ≤ a ^ j := one_le_pow₀ (by omega : 1 ≤ a)
  have hub : ((a ^ j - 1).natAbs : ℝ) ≤ (a : ℝ) ^ j := by
    have hsub_nn : 0 ≤ a ^ j - 1 := by omega
    have hcast : (((a ^ j - 1).natAbs : ℕ) : ℝ) = (((a ^ j - 1).natAbs : ℤ) : ℝ) :=
      (Int.cast_natCast _).symm
    rw [hcast, Int.natAbs_of_nonneg hsub_nn]
    push_cast
    linarith
  have hlog : Real.log ((a ^ j - 1).natAbs : ℝ) ≤ (j : ℝ) * Real.log (a : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log hpos hub
  calc
    (ArithmeticFunction.cardDistinctFactors (a ^ j - 1).natAbs : ℝ)
        ≤ Real.log ((a ^ j - 1).natAbs : ℝ) / Real.log 2 := cardDistinctFactors_le_real_log hne
    _ ≤ ((j : ℝ) * Real.log (a : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
    _ = (Real.log (a : ℝ) / Real.log 2) * (j : ℝ) := by ring

/-- Asymptotic linear bound `ω(|a ^ j - 1|) = O(j)` as `j → ∞` for every integer `1 < |a|`. -/
theorem omega_pow_sub_one_isBigO {a : ℤ} (ha : 1 < |a|) :
    (fun j : ℕ ↦ (ArithmeticFunction.cardDistinctFactors (a ^ j - 1).natAbs : ℝ)) =O[Filter.atTop]
      (fun j : ℕ ↦ (j : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨Real.log ((a.natAbs : ℝ) + 1) / Real.log 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact cardDistinctFactors_pow_sub_one_le ha hj

/-- Uniform-in-`x` linear bound `(omegaLe (a ^ j - 1) x : ℝ) ≤ (log(|a| + 1) / log 2) * j`
for `1 < |a|` and `1 ≤ j`. -/
theorem omegaLe_pow_sub_one_le_const_mul {a : ℤ} (ha : 1 < |a|) (x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (omegaLe (a ^ j - 1) x : ℝ) ≤ (Real.log ((a.natAbs : ℝ) + 1) / Real.log 2) * (j : ℝ) := by
  exact (Nat.cast_le.mpr (omegaLe_pow_sub_one_le ha x hj).1).trans
    (cardDistinctFactors_pow_sub_one_le ha hj)

/-- Uniform-in-`x` linear bound `(omegaLe (a ^ j - 1) x : ℝ) ≤ (log a / log 2) * j` for
positive integers `1 < a` and `1 ≤ j`. -/
theorem omegaLe_pow_sub_one_le_const_mul_of_one_lt {a : ℤ} (ha : 1 < a) (x : ℝ)
    {j : ℕ} (hj : 1 ≤ j) :
    (omegaLe (a ^ j - 1) x : ℝ) ≤ (Real.log (a : ℝ) / Real.log 2) * (j : ℝ) := by
  have ha_abs : 1 < |a| := lt_of_lt_of_le ha (le_abs_self a)
  exact (Nat.cast_le.mpr (omegaLe_pow_sub_one_le ha_abs x hj).1).trans
    (cardDistinctFactors_pow_sub_one_le_of_one_lt ha hj)

/-- Asymptotic linear bound `ω_x(a ^ j - 1) = O(j)` as `j → ∞` for `1 < |a|` and fixed `x : ℝ`. -/
theorem omegaLe_pow_sub_one_isBigO {a : ℤ} (ha : 1 < |a|) (x : ℝ) :
    (fun j : ℕ ↦ (omegaLe (a ^ j - 1) x : ℝ)) =O[Filter.atTop] (fun j : ℕ ↦ (j : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨Real.log ((a.natAbs : ℝ) + 1) / Real.log 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact omegaLe_pow_sub_one_le_const_mul ha x hj

/-! ### 3. Section 2a Reduction Chain, Trivial `O(x)` Bound, and Murty--Srinivasan Transfer -/

private lemma natCast_ceil_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
  rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | hpos
  · simp [h0, hx]
  · refine le_of_not_gt fun hlt ↦ ?_
    have hle : ⌈x⌉₊ ≤ ⌈x⌉₊ - 1 := Nat.ceil_le.mpr hlt.le
    omega

/-- Complete Section 2a reduction chain (`main.tex`, lines 122--132):
$$S(x) = \sum_{1 \le j < x} \frac{N(j)}{j}
  \le \sum_{1 \le j < x} \frac{\omega_x(\Phi_j(a))}{j}
  \le \sum_{1 \le j < x} \frac{\omega_x(a^j - 1)}{j} = W(x).$$ -/
theorem section2a_reduction_chain (a : ℤ) (x : ℝ) :
    Int.artinOrderRecipSum a x =
        (∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (countPrimesOrder a x j : ℝ) / (j : ℝ)) ∧
      Int.artinOrderRecipSum a x ≤ sumOmegaCyclotomicDiv a x ∧
      sumOmegaCyclotomicDiv a x ≤ sumOmegaPowSubOneDiv a x :=
  ⟨artinOrderRecipSum_eq_sum_countPrimesOrder a x,
    artinOrderRecipSum_le_sumOmegaCyclotomicDiv a x,
    sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv a x⟩

/-- Explicit linear bound `W(x) ≤ (log(|a| + 1) / log 2) * x` for `1 < |a|` and `0 ≤ x`. -/
theorem sumOmegaPowSubOneDiv_le_const_mul {a : ℤ} (ha : 1 < |a|) {x : ℝ} (hx : 0 ≤ x) :
    sumOmegaPowSubOneDiv a x ≤ (Real.log ((a.natAbs : ℝ) + 1) / Real.log 2) * x := by
  set C : ℝ := Real.log ((a.natAbs : ℝ) + 1) / Real.log 2
  have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
  have hC_nn : 0 ≤ C := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
  rw [sumOmegaPowSubOneDiv_def]
  calc
    ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (omegaLe (a ^ j - 1) x : ℝ) / (j : ℝ)
        ≤ ∑ _j ∈ Finset.Ico 1 ⌈x⌉₊, C := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
          exact (div_le_iff₀ hj_pos).mpr (omegaLe_pow_sub_one_le_const_mul ha x hj1)
    _ = ((Finset.Ico 1 ⌈x⌉₊).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by rw [Nat.card_Ico, mul_comm]
    _ ≤ C * x := mul_le_mul_of_nonneg_left (natCast_ceil_sub_one_le hx) hC_nn

/-- Sharpened linear bound `W(x) ≤ (log a / log 2) * x` for positive integers `1 < a` and
`0 ≤ x`. -/
theorem sumOmegaPowSubOneDiv_le_const_mul_of_one_lt {a : ℤ} (ha : 1 < a) {x : ℝ} (hx : 0 ≤ x) :
    sumOmegaPowSubOneDiv a x ≤ (Real.log (a : ℝ) / Real.log 2) * x := by
  set C : ℝ := Real.log (a : ℝ) / Real.log 2
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hC_nn : 0 ≤ C := div_nonneg (Real.log_nonneg ha1) (Real.log_pos one_lt_two).le
  rw [sumOmegaPowSubOneDiv_def]
  calc
    ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (omegaLe (a ^ j - 1) x : ℝ) / (j : ℝ)
        ≤ ∑ _j ∈ Finset.Ico 1 ⌈x⌉₊, C := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
          exact (div_le_iff₀ hj_pos).mpr (omegaLe_pow_sub_one_le_const_mul_of_one_lt ha x hj1)
    _ = ((Finset.Ico 1 ⌈x⌉₊).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by rw [Nat.card_Ico, mul_comm]
    _ ≤ C * x := mul_le_mul_of_nonneg_left (natCast_ceil_sub_one_le hx) hC_nn

/-- Trivial estimate `W(x) = O(x)` as `x → ∞` for `1 < |a|` (`main.tex`, line 143). -/
theorem sumOmegaPowSubOneDiv_isBigO_id {a : ℤ} (ha : 1 < |a|) :
    (fun x : ℝ ↦ sumOmegaPowSubOneDiv a x) =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  refine Asymptotics.isBigO_iff.mpr ⟨Real.log ((a.natAbs : ℝ) + 1) / Real.log 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (sumOmegaPowSubOneDiv_nonneg a x), Real.norm_of_nonneg hx]
  exact sumOmegaPowSubOneDiv_le_const_mul ha hx

/-- Induced trivial estimate `sumOmegaCyclotomicDiv a x = O(x)` as `x → ∞` for `1 < |a|`. -/
theorem sumOmegaCyclotomicDiv_isBigO_id {a : ℤ} (ha : 1 < |a|) :
    (fun x : ℝ ↦ sumOmegaCyclotomicDiv a x) =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  refine Asymptotics.IsBigO.trans ?_ (sumOmegaPowSubOneDiv_isBigO_id ha)
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (sumOmegaCyclotomicDiv_nonneg a x),
    Real.norm_of_nonneg (sumOmegaPowSubOneDiv_nonneg a x), one_mul]
  exact sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv a x

/-- Any asymptotic upper bound `W(x) = O(g(x))` transfers immediately to `S(x) = O(g(x))`. -/
theorem artinOrderRecipSum_isBigO_of_sumOmegaPowSubOneDiv_isBigO (a : ℤ) {g : ℝ → ℝ}
    (hW : (fun x : ℝ ↦ sumOmegaPowSubOneDiv a x) =O[Filter.atTop] g) :
    (fun x : ℝ ↦ Int.artinOrderRecipSum a x) =O[Filter.atTop] g := by
  refine Asymptotics.IsBigO.trans ?_ hW
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (Int.artinOrderRecipSum_nonneg a x),
    Real.norm_of_nonneg (sumOmegaPowSubOneDiv_nonneg a x), one_mul]
  exact artinOrderRecipSum_le_sumOmegaPowSubOneDiv a x

/-- Induced trivial estimate `S(x) = O(x)` as `x → ∞` for `1 < |a|`. -/
theorem artinOrderRecipSum_isBigO_id {a : ℤ} (ha : 1 < |a|) :
    (fun x : ℝ ↦ Int.artinOrderRecipSum a x) =O[Filter.atTop] (fun x : ℝ ↦ x) :=
  artinOrderRecipSum_isBigO_of_sumOmegaPowSubOneDiv_isBigO a (sumOmegaPowSubOneDiv_isBigO_id ha)

/-- If `W(x) = O(x ^ ε)` for some `ε ≤ 1 / 4`, then `S(x) = O(x ^ (1 / 4))`, matching the
Murty--Srinivasan growth condition (`main.tex`, line 143). -/
theorem artinOrderRecipSum_isBigO_quarter_of_sumOmegaPowSubOneDiv_isBigO_rpow (a : ℤ)
    {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hW : (fun x : ℝ ↦ sumOmegaPowSubOneDiv a x) =O[Filter.atTop] (fun x : ℝ ↦ x ^ ε)) :
    (fun x : ℝ ↦ Int.artinOrderRecipSum a x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) := by
  refine (artinOrderRecipSum_isBigO_of_sumOmegaPowSubOneDiv_isBigO a hW).trans ?_
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 ε),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hx1 hε

/-! ### 4. Concrete Witnesses and Boundary Sharpness -/

/-- Concrete witness of `ω_x(a ^ j - 1) = 0` (`main.tex`, line 143) on an active summand
`1 ≤ j < x`: at `a = 2, j = 3, x = 5`, `2 ^ 3 - 1 = 7` has no prime factors `≤ 5`. -/
theorem omegaLe_two_pow_three_sub_one_five : omegaLe ((2 : ℤ) ^ 3 - 1) 5 = 0 := by
  rw [show (2 : ℤ) ^ 3 - 1 = ((7 : ℕ) : ℤ) by norm_num, omegaLe_natCast,
    show ⌊(5 : ℝ)⌋₊ = 5 by norm_num, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hdvd
  have hle : p ≤ 5 := (Nat.mem_primesLE.mp hp).1
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesLE hp).two_le
  interval_cases p <;> exact absurd hdvd (by decide)

/-- Non-vacuity and concrete specialization of Section 2a on the canonical Artin base `a = 2`:
`2` is an Artin base with `1 < |(2 : ℤ)|`, `0 < Int.artinOrderRecipSum 2 4`, and for all
`0 ≤ x` one has `S(x) ≤ sumOmegaCyclotomicDiv 2 x ≤ W(x) ≤ x`. -/
theorem section2a_witness_two :
    IsArtinBase 2 ∧ 1 < |(2 : ℤ)| ∧ 0 < Int.artinOrderRecipSum 2 4 ∧
      ∀ x : ℝ, 0 ≤ x →
        Int.artinOrderRecipSum 2 x ≤ sumOmegaCyclotomicDiv 2 x ∧
          sumOmegaCyclotomicDiv 2 x ≤ sumOmegaPowSubOneDiv 2 x ∧
          sumOmegaPowSubOneDiv 2 x ≤ x := by
  refine ⟨isArtinBase_two, by norm_num, ?_, fun x hx ↦ ?_⟩
  · rw [Int.artinOrderRecipSum_def]
    have hmem : 3 ∈ (Nat.primesBelow ⌈(4 : ℝ)⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ (2 : ℤ)) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by norm_num, Nat.prime_three⟩, by decide⟩
    have hterm : (0 : ℝ) < 1 / (orderOf ((2 : ℤ) : ZMod 3) : ℝ) := by
      have hord : orderOf ((2 : ℤ) : ZMod 3) = 2 := by
        refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hdvd ↦ ?_
        have hq2 := hq.two_le
        have hqle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        interval_cases q
        decide
      rw [hord]
      norm_num
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun p : ℕ ↦ 1 / (orderOf ((2 : ℤ) : ZMod p) : ℝ)) (fun _ _ ↦ by positivity) hmem)
  · refine ⟨artinOrderRecipSum_le_sumOmegaCyclotomicDiv 2 x,
      sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv 2 x, ?_⟩
    have hle := sumOmegaPowSubOneDiv_le_const_mul_of_one_lt (a := 2) (by omega) hx
    simpa [Int.cast_two, div_self (Real.log_pos one_lt_two).ne'] using hle

/-- Concrete specialization of Section 2a on the negative Artin base `a = -2`. -/
theorem section2a_witness_neg_two :
    IsArtinBase (-2) ∧ 1 < |(-2 : ℤ)| ∧
      ∀ x : ℝ, 0 ≤ x →
        Int.artinOrderRecipSum (-2) x ≤ sumOmegaCyclotomicDiv (-2) x ∧
          sumOmegaCyclotomicDiv (-2) x ≤ sumOmegaPowSubOneDiv (-2) x ∧
          sumOmegaPowSubOneDiv (-2) x ≤ (Real.log 3 / Real.log 2) * x := by
  refine ⟨isArtinBase_neg_two, by norm_num, fun x hx ↦
    ⟨artinOrderRecipSum_le_sumOmegaCyclotomicDiv (-2) x,
      sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv (-2) x, ?_⟩⟩
  have hle := sumOmegaPowSubOneDiv_le_const_mul (a := -2) (by norm_num) hx
  have h3 : ((-2 : ℤ).natAbs : ℝ) + 1 = 3 := by norm_num
  rwa [h3] at hle

private lemma not_bddAbove_omegaLe_zero :
    ¬ ∃ C : ℝ, ∀ x : ℝ, (omegaLe 0 x : ℝ) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp
    (Nat.tendsto_primeCounting.eventually_gt_atTop (⌈C⌉₊ + 1)))
  have hspec := hC (N : ℝ)
  rw [omegaLe_zero_left, Nat.floor_natCast] at hspec
  have hgt : (⌈C⌉₊ + 1 : ℕ) < Nat.primeCounting N := hN N le_rfl
  have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hcast : ((⌈C⌉₊ + 1 : ℕ) : ℝ) < (Nat.primeCounting N : ℝ) := by exact_mod_cast hgt
  push_cast at hcast
  linarith

/-- Boundary sharpness at `a = 1`: `1 ^ 1 - 1 = 0`, so `(omegaLe (1 ^ 1 - 1) x : ℝ) = π(⌊x⌋₊)` is
unbounded in `x`, showing that `1 < |a|` cannot be dropped in `omegaLe_pow_sub_one_le_const_mul`. -/
theorem not_bddAbove_omegaLe_one_pow_sub_one :
    ¬ ∃ C : ℝ, ∀ x : ℝ, (omegaLe ((1 : ℤ) ^ 1 - 1) x : ℝ) ≤ C := by
  simpa using not_bddAbove_omegaLe_zero

/-- Boundary sharpness at `a = -1`: `(-1) ^ 2 - 1 = 0`, so `(omegaLe ((-1) ^ 2 - 1) x : ℝ)` is
unbounded in `x`, showing that `a ≠ ±1` (equivalently `1 < |a|` for nonzero `a`) is sharp. -/
theorem not_bddAbove_omegaLe_neg_one_sq_sub_one :
    ¬ ∃ C : ℝ, ∀ x : ℝ, (omegaLe ((-1 : ℤ) ^ 2 - 1) x : ℝ) ≤ C := by
  simpa using not_bddAbove_omegaLe_zero

end Papers.arxiv_2105_14012

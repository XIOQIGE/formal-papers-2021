module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Niu, Rong Ma, Haodong Wang, "On the
   difference between a D. H. Lehmer number and its inverse over short interval",
   arXiv:2104.00216v1, https://arxiv.org/abs/2104.00216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00216.Defs

import Papers.arxiv_2104_00216.TrigLemmas
import Papers.arxiv_2104_00216.PowerMomentLemmas
import Papers.arxiv_2104_00216.MainTheorem
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Compiling Counterexamples to Source-Statement Discrepancies

This module provides compiling Lean counterexamples on genuine carriers satisfying all standing
and local hypotheses of Yana Niu, Rong Ma, and Haodong Wang (`arXiv:2104.00216v1`) for the
compiled-source discrepancies documented in `README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2104_00216.lemma3_proof_missing_divisor_counterexample`: witnesses that the
  intermediate identity written in lines 133 and 153 of `main.tex` (omitting the divisor factor
  `d` inside `e(bd(n - l)/q)`) fails at `q = 4, x = 1, n = 2, l = 1`.
- `Papers.arxiv_2104_00216.incompleteKloostermanSum_one_self_zero`,
  `Papers.arxiv_2104_00216.lemma6_unbounded_gcd_counterexample`,
  `Papers.arxiv_2104_00216.lemma6_unbounded_gcd_counterexample_eventually`,
  `Papers.arxiv_2104_00216.not_lemma6_uniform_bound`: evaluates `S(1, q, 0; q) = φ(q)`,
  witnesses that `S(x, m, n; q) ≪_ε q^{1/2 + ε}` (Lemma 6, lines 224–230) fails when
  `gcd(m, q) > 1` (including for arbitrarily large moduli `q ≥ Q`), and negates the literal
  uniform `∃ C > 0` bound.
- `Papers.arxiv_2104_00216.lemma7_main_term_counterexample`,
  `Papers.arxiv_2104_00216.lemma7_main_term_counterexample_eventually`,
  `Papers.arxiv_2104_00216.lemma7_main_term_counterexample_gt_half`,
  `Papers.arxiv_2104_00216.lemma7_main_term_counterexample_gt_half_eventually`,
  `Papers.arxiv_2104_00216.not_lemma7_linear_main_term`,
  `Papers.arxiv_2104_00216.not_lemma7_linear_main_term_gt_half`: witness that the
  linear-in-`x` main term `x φ(q) q^{r+s} / ((r + 1)(s + 1))` stated in Lemma 7 (lines
  306–313) fails for large odd primes `q` (above any threshold `Q`) at `r = 1, s = 1` both for
  `x = 1 / 2` (where the true main term is `φ(q) q^2 / 16` rather than `φ(q) q^2 / 8`) and for
  `x = 2 / 3 > 1 / 2` (where the true main term is `φ(q) q^2 / 9` rather than `φ(q) q^2 / 6`),
  and negate the literal `∃ C > 0` bounds.
- `Papers.arxiv_2104_00216.theorem_main_term_counterexample`,
  `Papers.arxiv_2104_00216.theorem_main_term_counterexample_eventually`,
  `Papers.arxiv_2104_00216.theorem_main_term_counterexample_gt_half`,
  `Papers.arxiv_2104_00216.theorem_main_term_counterexample_gt_half_eventually`,
  `Papers.arxiv_2104_00216.not_theorem_linear_main_term`,
  `Papers.arxiv_2104_00216.not_theorem_linear_main_term_gt_half`: witness that the
  linear-in-`x` main term `x φ(q) q^{2k} / ((2k + 1)(2k + 2))` stated in the Theorem (lines
  83–87) fails for large odd primes `q` (above any threshold `Q`) at `k = 1` both for
  `x = 1 / 3` (where the true main term is `(11 / 324) φ(q) q^2` rather than
  `(9 / 324) φ(q) q^2`) and for `x = 2 / 3 > 1 / 2` (where the true main term is
  `(8 / 162) φ(q) q^2` rather than `(9 / 162) φ(q) q^2`), and negate the literal `∃ C > 0`
  bounds.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00216v1`):

- Section 2 Lemma 3 proof (lines 133, 153): `lemma3_proof_missing_divisor_counterexample`.
- Section 2 Lemma 6 (lines 224–230): `incompleteKloostermanSum_one_self_zero`,
  `lemma6_unbounded_gcd_counterexample`, `lemma6_unbounded_gcd_counterexample_eventually`,
  `not_lemma6_uniform_bound`.
- Section 2 Lemma 7 (lines 306–313): `lemma7_main_term_counterexample`,
  `lemma7_main_term_counterexample_eventually`, `lemma7_main_term_counterexample_gt_half`,
  `lemma7_main_term_counterexample_gt_half_eventually`, `not_lemma7_linear_main_term`,
  `not_lemma7_linear_main_term_gt_half`.
- Section 1 Theorem (lines 83–87): `theorem_main_term_counterexample`,
  `theorem_main_term_counterexample_eventually`, `theorem_main_term_counterexample_gt_half`,
  `theorem_main_term_counterexample_gt_half_eventually`, `not_theorem_linear_main_term`,
  `not_theorem_linear_main_term_gt_half`.

## Formalization notes

See `README.md` (`## Formalization Notes`)
for full mathematical explanations and repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2104_00216

open Finset ArithmeticFunction
open scoped Moebius

/-! ### Lemma 3 proof step: missing divisor factor `d` in the exponential argument -/

/-- At `q = 4, x = 1, n = 2, l = 1`, `coprimeIntervalExpSum 1 4 (2 - 1) = 0`, whereas omitting
the divisor factor `d` inside `e(b(n - l)/q)` (as written in lines 133 and 153 of `main.tex`)
gives `1 - I ≠ 0`. -/
theorem lemma3_proof_missing_divisor_counterexample :
    coprimeIntervalExpSum 1 4 (2 - 1) ≠
      ∑ d ∈ (4 : ℕ).divisors, (μ d : ℂ) *
        ∑ j ∈ Finset.Icc 1 (⌊(1 : ℝ) * 4⌋₊ / d),
          CircleMethod.stdExp ((j : ℝ) * ((2 : ℤ) - 1) / 4) := by
  have hlhs : coprimeIntervalExpSum 1 4 (2 - 1) = 0 := by
    rw [coprimeIntervalExpSum_def, one_mul, Nat.floor_natCast]
    norm_num [Finset.sum_Icc_succ_top]
    rw [show CircleMethod.stdExp (3 / 4 : ℝ) = CircleMethod.stdExp (1 / 4 + 1 / 2) by
          congr 1; ring,
      CircleMethod.stdExp_add,
      show CircleMethod.stdExp (1 / 2 : ℝ) = -1 by
        rw [CircleMethod.stdExp_def,
          show (2 * Real.pi * Complex.I * (1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
            push_cast; ring,
          Complex.exp_pi_mul_I]]
    ring
  have hrhs : ∑ d ∈ (4 : ℕ).divisors, (μ d : ℂ) *
      ∑ j ∈ Finset.Icc 1 (⌊(1 : ℝ) * 4⌋₊ / d),
        CircleMethod.stdExp ((j : ℝ) * ((2 : ℤ) - 1) / 4) =
      CircleMethod.stdExp (3 / 4 : ℝ) + CircleMethod.stdExp 1 := by
    have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
    have hfl4 : ⌊(1 : ℝ) * 4⌋₊ = 4 := by norm_num
    rw [hdiv4, hfl4]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, false_or,
      Nat.reduceEqDiff, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    have hmu1 : μ 1 = 1 := moebius_apply_one
    have hmu2 : μ 2 = -1 := moebius_apply_prime Nat.prime_two
    have hmu4 : μ 4 = 0 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, moebius_apply_prime_pow Nat.prime_two (by norm_num)]
      simp
    rw [hmu1, hmu2, hmu4]
    norm_num [Finset.sum_Icc_succ_top]
    ring
  rw [hlhs, hrhs]
  intro h0
  have hnorm : ‖CircleMethod.stdExp (3 / 4 : ℝ) + CircleMethod.stdExp 1‖ = 0 := by
    rw [← h0, norm_zero]
  have h1 : CircleMethod.stdExp 1 = 1 := by
    simp
  have h34 : CircleMethod.stdExp (3 / 4 : ℝ) = -Complex.I := by
    rw [CircleMethod.stdExp_def,
      show (2 * Real.pi * Complex.I * (3 / 4 : ℝ) : ℂ) =
        Real.pi * Complex.I + (Real.pi / 2) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  rw [h1, h34] at hnorm
  have hre : (-Complex.I + 1).re = 0 := by
    have := congrArg Complex.re (norm_eq_zero.mp hnorm)
    simp at this
  norm_num at hre

/-! ### Lemma 6: Unboundedness when `gcd(m, q) > 1` -/

/-- Exact evaluation `S(1, q, 0; q) = φ(q)` for every `q ≥ 2`. -/
theorem incompleteKloostermanSum_one_self_zero {q : ℕ} (hq : 2 ≤ q) :
    incompleteKloostermanSum 1 (q : ℤ) 0 q = (q.totient : ℂ) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [incompleteKloostermanSum_one_eq_kloostermanSum hq, Int.kloostermanSum_eq_sum]
  simp [ZMod.card_units_eq_totient]

/-- Threshold-quantified disproof of the unguarded `S(x, m, n; q) ≪_ε q^{1/2 + ε}` claim in
Lemma 6 (`main.tex`, lines 224–230): for any threshold `Q : ℕ`,
`C > 0`, and `0 < ε < 1/2`, there exists an odd prime `q ≥ Q` (`q > 2`) with `m = q, n = 0,
x = 1` and `‖S(1, q, 0; q)‖ > C q^{1/2 + ε}`. -/
theorem lemma6_unbounded_gcd_counterexample_eventually {C ε : ℝ} (Q : ℕ) (hC : 0 < C)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ q : ℕ, Q ≤ q ∧ Odd q ∧ 2 < q ∧
      C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) < ‖incompleteKloostermanSum 1 (q : ℤ) 0 q‖ := by
  have hδ : 0 < 1 / 2 - ε := by linarith
  let N := max Q (max 3 (Nat.ceil ((2 * C + 1) ^ ((1 / 2 - ε)⁻¹)) + 1))
  obtain ⟨q, hqN, hqp⟩ := Nat.exists_infinite_primes N
  have hqQ : Q ≤ q := (le_max_left _ _).trans hqN
  have hq3 : 3 ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans hqN
  have hodd : Odd q := hqp.odd_of_ne_two (by omega)
  refine ⟨q, hqQ, hodd, by omega, ?_⟩
  rw [incompleteKloostermanSum_one_self_zero (by omega), Complex.norm_natCast,
    Nat.totient_prime hqp]
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_sub : (q : ℝ) / 2 ≤ ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hceil_lt : (2 * C + 1) ^ ((1 / 2 - ε)⁻¹) < (q : ℝ) := by
    have h1 : (Nat.ceil ((2 * C + 1) ^ ((1 / 2 - ε)⁻¹)) : ℝ) + 1 ≤ (q : ℝ) := by
      have : Nat.ceil ((2 * C + 1) ^ ((1 / 2 - ε)⁻¹)) + 1 ≤ q :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hqN
      exact_mod_cast this
    linarith [Nat.le_ceil ((2 * C + 1) ^ ((1 / 2 - ε)⁻¹))]
  have hpow : 2 * C + 1 < (q : ℝ) ^ (1 / 2 - ε) := by
    have h1 : ((2 * C + 1) ^ ((1 / 2 - ε)⁻¹)) ^ (1 / 2 - ε) < (q : ℝ) ^ (1 / 2 - ε) :=
      Real.rpow_lt_rpow (by positivity) hceil_lt hδ
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h1
  have hmul : C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) < (q : ℝ) / 2 := by
    have hsplit : (q : ℝ) = (q : ℝ) ^ (1 / 2 - ε) * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hq_pos, show (1 / 2 - ε) + ((1 : ℝ) / 2 + ε) = 1 by ring, Real.rpow_one]
    have hC2 : 2 * C < (q : ℝ) ^ (1 / 2 - ε) := by linarith
    have hpos2 : 0 < (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
    calc C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε)
        = (2 * C) * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) / 2 := by ring
      _ < ((q : ℝ) ^ (1 / 2 - ε) * (q : ℝ) ^ ((1 : ℝ) / 2 + ε)) / 2 := by gcongr
      _ = (q : ℝ) / 2 := by rw [← hsplit]
  exact hmul.trans_le hq_sub

/-- Disproof of the unguarded `S(x, m, n; q) ≪_ε q^{1/2 + ε}` claim in Lemma 6
(`main.tex`, lines 224–230): for any `C > 0` and `0 < ε < 1/2`,
there exists an odd prime `q > 2` and `m = q, n = 0, x = 1` with
`‖S(1, q, 0; q)‖ > C q^{1/2 + ε}`. -/
theorem lemma6_unbounded_gcd_counterexample {C ε : ℝ} (hC : 0 < C) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) :
    ∃ q : ℕ, Odd q ∧ 2 < q ∧
      C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) < ‖incompleteKloostermanSum 1 (q : ℤ) 0 q‖ := by
  obtain ⟨q, -, hodd, hq2, hlt⟩ := lemma6_unbounded_gcd_counterexample_eventually 0 hC hε0 hε1
  exact ⟨q, hodd, hq2, hlt⟩

/-! ### Lemma 7 and Main Theorem: Main-term `x`-dependence counterexamples -/

private lemma exists_large_odd_prime_ge (Q : ℕ) (B : ℝ) :
    ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧ Odd q ∧ 3 ≤ q ∧ B < (q : ℝ) := by
  let N := max Q (max 3 (Nat.ceil (max B 0) + 1))
  obtain ⟨q, hqN, hqp⟩ := Nat.exists_infinite_primes N
  have hqQ : Q ≤ q := (le_max_left _ _).trans hqN
  have hq3 : 3 ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans hqN
  have hodd : Odd q := hqp.odd_of_ne_two (by omega)
  refine ⟨q, hqQ, hqp, hodd, hq3, ?_⟩
  have h1 : (Nat.ceil (max B 0) : ℝ) + 1 ≤ (q : ℝ) := by
    have : Nat.ceil (max B 0) + 1 ≤ q :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hqN
    exact_mod_cast this
  have h2 := Nat.le_ceil (max B 0)
  have h3 : B ≤ max B 0 := le_max_left B 0
  linarith

private lemma log_sq_le_64_mul_rpow_quarter {q : ℕ} (hq : 3 ≤ q) :
    (Real.log q) ^ 2 ≤ 64 * (q : ℝ) ^ ((1 : ℝ) / 4) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hqR
  have hlog := log_le_inv_mul_rpow hqR (show (0 : ℝ) < 1 / 8 by norm_num)
  have h1 : Real.log q ≤ 8 * (q : ℝ) ^ ((1 : ℝ) / 8) := by
    simpa [inv_div] using hlog
  calc (Real.log q) ^ 2
      ≤ (8 * (q : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by gcongr
    _ = 64 * ((q : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
    _ = 64 * (q : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hq_pos.le]
        congr 2
        norm_num

/-- Threshold-quantified disproof of the linear-in-`x` main term
`x φ(q) q^{r+s} / ((r + 1)(s + 1))` stated in Lemma 7 (`main.tex`,
lines 306–313): for any threshold `Q : ℕ` and `C > 0`, there is an odd prime `q ≥ Q` (`q ≥ 3`)
where at `r = 1, s = 1, x = 1 / 2` the discrepancy exceeds `C q^{5/2} (log q)^2`. -/
theorem lemma7_main_term_counterexample_eventually {C : ℝ} (Q : ℕ) (hC : 0 < C) :
    ∃ q : ℕ, Q ≤ q ∧ Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |inversePowerMoment (1 / 2) q 1 1 -
          (1 / 2 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
            (((1 : ℝ) + 1) * ((1 : ℝ) + 1))| := by
  let ε : ℝ := 1 / 4
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_abs_inversePowerMoment_sub_le (show (0 : ℝ) < ε by norm_num) 1 1
  let B := (32 * (64 * C + C₀) + 1) ^ 4
  obtain ⟨q, hqQ, hqp, hodd, hq3, hqB⟩ := exists_large_odd_prime_ge Q B
  refine ⟨q, hqQ, hodd, hq3, ?_⟩
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < q := by positivity
  have htot_lo : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
    rw [Nat.totient_prime hqp, Nat.cast_sub (by omega)]
    push_cast
    linarith
  have htrue := hbound q hq3 (1 / 2) (by norm_num) (by norm_num)
  set M := inversePowerMoment (1 / 2) q 1 1
  set M_true := (1 / 2 : ℝ) ^ (1 + 1) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
    (((1 : ℝ) + 1) * ((1 : ℝ) + 1))
  set M_paper := (1 / 2 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
    (((1 : ℝ) + 1) * ((1 : ℝ) + 1))
  have htrue' : |M - M_true| ≤ C₀ * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
    simpa [M, M_true] using htrue
  have hdiff_main : (q : ℝ) ^ 3 / 32 ≤ |M_true - M_paper| := by
    have heq : M_true - M_paper = -((q.totient : ℝ) * (q : ℝ) ^ 2 / 16) := by
      dsimp [M_true, M_paper]
      ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    nlinarith [sq_pos_of_pos hq_pos]
  have hq_quarter : 32 * (64 * C + C₀) < (q : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((32 * (64 * C + C₀) + 1) ^ 4) ^ ((1 : ℝ) / 4) < (q : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by positivity) hqB (by norm_num)
    rw [← Real.rpow_natCast (32 * (64 * C + C₀) + 1) 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    linarith
  have hq3_eq : (q : ℝ) ^ 3 =
      (q : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
    rw [← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_add hq_pos]
    congr 1
    dsimp [ε]
    norm_num
  have hlog_bd : C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 ≤
      64 * C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
    have hlsq := log_sq_le_64_mul_rpow_quarter hq3
    have hpow_eq : (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4) =
        (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
      rw [← Real.rpow_add hq_pos]
    calc C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2
        ≤ C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (64 * (q : ℝ) ^ ((1 : ℝ) / 4)) := by
          gcongr
      _ = 64 * C * ((q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by rw [hpow_eq]
  have hrev : |M_true - M_paper| - |M - M_true| ≤ |M - M_paper| := by
    have htri := abs_add_le (M - M_paper) (M_true - M)
    have heq : (M - M_paper) + (M_true - M) = M_true - M_paper := by ring
    rw [heq, abs_sub_comm M_true M] at htri
    linarith
  have hpos_rpow : 0 < (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by positivity
  have hstrict : (64 * C + C₀) * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) <
      (q : ℝ) ^ 3 / 32 := by
    rw [hq3_eq]
    nlinarith
  linarith

/-- Disproof of the linear-in-`x` main term `x φ(q) q^{r+s} / ((r + 1)(s + 1))` stated in
Lemma 7 (`main.tex`, lines 306–313): at `r = 1, s = 1, x = 1 / 2`,
the true main term is `(1 / 16) φ(q) q^2` rather than `(1 / 8) φ(q) q^2`, so the discrepancy
grows like `(1 / 16) q^3` and exceeds `C q^{5/2} (log q)^2` for large odd primes `q`. -/
theorem lemma7_main_term_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ q : ℕ, Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |inversePowerMoment (1 / 2) q 1 1 -
          (1 / 2 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
            (((1 : ℝ) + 1) * ((1 : ℝ) + 1))| := by
  obtain ⟨q, -, hodd, hq3, hlt⟩ := lemma7_main_term_counterexample_eventually 0 hC
  exact ⟨q, hodd, hq3, hlt⟩

/-- Threshold-quantified disproof of the linear-in-`x` main term
`x φ(q) q^{2k} / ((2k + 1)(2k + 2))` stated in the Theorem
(`main.tex`, lines 83–87): for any threshold `Q : ℕ` and
`C > 0`, there is an odd prime `q ≥ Q` (`q ≥ 3`) where at `k = 1, x = 1 / 3` the discrepancy
exceeds `C q^{5/2} (log q)^2`. -/
theorem theorem_main_term_counterexample_eventually {C : ℝ} (Q : ℕ) (hC : 0 < C) :
    ∃ q : ℕ, Q ≤ q ∧ Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |lehmerShortIntervalSum (1 / 3) q 1 -
          1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
            (1 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)| := by
  let ε : ℝ := 1 / 4
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_abs_lehmerShortIntervalSum_sub_le (show (0 : ℝ) < ε by norm_num) 1
  let B := (324 * (64 * C + C₀) + 1) ^ 4
  obtain ⟨q, hqQ, hqp, hodd, hq3, hqB⟩ := exists_large_odd_prime_ge Q B
  refine ⟨q, hqQ, hodd, hq3, ?_⟩
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < q := by positivity
  have htot_lo : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
    rw [Nat.totient_prime hqp, Nat.cast_sub (by omega)]
    push_cast
    linarith
  have htrue := hbound q hodd hq3 (1 / 3) (by norm_num) (by norm_num)
  set M := lehmerShortIntervalSum (1 / 3) q 1
  set M_true := (1 - (1 - (1 / 3 : ℝ)) ^ (2 * 1 + 2) + (1 / 3 : ℝ) ^ (2 * 1 + 2)) /
    (2 * ((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
    (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)
  set M_paper := 1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
    (1 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)
  have hdiff_main : (q : ℝ) ^ 3 / 324 ≤ |M_true - M_paper| := by
    have heq : M_true - M_paper = (q.totient : ℝ) * (q : ℝ) ^ 2 / 162 := by
      dsimp [M_true, M_paper]
      norm_num
      ring
    rw [heq, abs_of_pos (by positivity)]
    nlinarith [sq_pos_of_pos hq_pos]
  have hq_quarter : 324 * (64 * C + C₀) < (q : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((324 * (64 * C + C₀) + 1) ^ 4) ^ ((1 : ℝ) / 4) < (q : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by positivity) hqB (by norm_num)
    rw [← Real.rpow_natCast (324 * (64 * C + C₀) + 1) 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    linarith
  have hq3_eq : (q : ℝ) ^ 3 = (q : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by
    rw [← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_add hq_pos]
    congr 1
    dsimp [ε]
    norm_num
  have hlog_bd : C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 ≤
      64 * C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by
    have hlsq := log_sq_le_64_mul_rpow_quarter hq3
    have hpow_eq : (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4) =
        (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by
      rw [← Real.rpow_add hq_pos]
    calc C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2
        ≤ C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (64 * (q : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = 64 * C * ((q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by rw [hpow_eq]
  have hrev : |M_true - M_paper| - |M - M_true| ≤ |M - M_paper| := by
    have htri := abs_add_le (M - M_paper) (M_true - M)
    have heq : (M - M_paper) + (M_true - M) = M_true - M_paper := by ring
    rw [heq, abs_sub_comm M_true M] at htri
    linarith
  have hpos_rpow : 0 < (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by positivity
  have hstrict : (64 * C + C₀) * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) <
      (q : ℝ) ^ 3 / 324 := by
    rw [hq3_eq]
    nlinarith
  linarith

/-- Disproof of the linear-in-`x` main term `x φ(q) q^{2k} / ((2k + 1)(2k + 2))` stated in
the Theorem (`main.tex`, lines 83–87): at `k = 1, x = 1 / 3`,
the true main term is `(11 / 324) φ(q) q^2` rather than `(9 / 324) φ(q) q^2`, so the discrepancy
grows like `(1 / 162) φ(q) q^2` and exceeds `C q^{5/2} (log q)^2` for large odd primes `q`. -/
theorem theorem_main_term_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ q : ℕ, Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |lehmerShortIntervalSum (1 / 3) q 1 -
          1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
            (1 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)| := by
  obtain ⟨q, -, hodd, hq3, hlt⟩ := theorem_main_term_counterexample_eventually 0 hC
  exact ⟨q, hodd, hq3, hlt⟩

/-- Threshold-quantified disproof of the linear-in-`x` main term
`x φ(q) q^{r+s} / ((r + 1)(s + 1))` stated in Lemma 7 (`main.tex`,
lines 306–313) for `x > 1 / 2`: for any threshold `Q : ℕ` and `C > 0`, there is an odd prime
`q ≥ Q` (`q ≥ 3`) where at `r = 1, s = 1, x = 2 / 3` the discrepancy exceeds
`C q^{5/2} (log q)^2`. -/
theorem lemma7_main_term_counterexample_gt_half_eventually {C : ℝ} (Q : ℕ) (hC : 0 < C) :
    ∃ q : ℕ, Q ≤ q ∧ Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |inversePowerMoment (2 / 3) q 1 1 -
          (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
            (((1 : ℝ) + 1) * ((1 : ℝ) + 1))| := by
  let ε : ℝ := 1 / 4
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_abs_inversePowerMoment_sub_le (show (0 : ℝ) < ε by norm_num) 1 1
  let B := (36 * (64 * C + C₀) + 1) ^ 4
  obtain ⟨q, hqQ, hqp, hodd, hq3, hqB⟩ := exists_large_odd_prime_ge Q B
  refine ⟨q, hqQ, hodd, hq3, ?_⟩
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < q := by linarith
  have htot_lo : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
    rw [Nat.totient_prime hqp, Nat.cast_sub (by omega)]
    push_cast
    linarith
  have htrue := hbound q hq3 (2 / 3) (by norm_num) (by norm_num)
  set M := inversePowerMoment (2 / 3) q 1 1
  set M_true := (2 / 3 : ℝ) ^ (1 + 1) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
    (((1 : ℝ) + 1) * ((1 : ℝ) + 1))
  set M_paper := (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
    (((1 : ℝ) + 1) * ((1 : ℝ) + 1))
  have htrue' : |M - M_true| ≤ C₀ * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
    simpa [M, M_true] using htrue
  have hdiff_main : (q : ℝ) ^ 3 / 36 ≤ |M_true - M_paper| := by
    have heq : M_true - M_paper = -((q.totient : ℝ) * (q : ℝ) ^ 2 / 18) := by
      dsimp [M_true, M_paper]
      ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    nlinarith [sq_pos_of_pos hq_pos]
  have hq_quarter : 36 * (64 * C + C₀) < (q : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((36 * (64 * C + C₀) + 1) ^ 4) ^ ((1 : ℝ) / 4) < (q : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by positivity) hqB (by norm_num)
    rw [← Real.rpow_natCast (36 * (64 * C + C₀) + 1) 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    linarith
  have hq3_eq : (q : ℝ) ^ 3 =
      (q : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
    rw [← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_add hq_pos]
    congr 1
    dsimp [ε]
    norm_num
  have hlog_bd : C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 ≤
      64 * C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
    have hlsq := log_sq_le_64_mul_rpow_quarter hq3
    have hpow_eq : (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4) =
        (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by
      rw [← Real.rpow_add hq_pos]
    calc C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2
        ≤ C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (64 * (q : ℝ) ^ ((1 : ℝ) / 4)) := by
          gcongr
      _ = 64 * C * ((q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by rw [hpow_eq]
  have hrev : |M_true - M_paper| - |M - M_true| ≤ |M - M_paper| := by
    have htri := abs_add_le (M - M_paper) (M_true - M)
    have heq : (M - M_paper) + (M_true - M) = M_true - M_paper := by ring
    rw [heq, abs_sub_comm M_true M] at htri
    linarith
  have hpos_rpow : 0 < (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) := by positivity
  have hstrict : (64 * C + C₀) * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2 + ε) <
      (q : ℝ) ^ 3 / 36 := by
    rw [hq3_eq]
    nlinarith
  linarith

/-- Disproof of the linear-in-`x` main term `x φ(q) q^{r+s} / ((r + 1)(s + 1))` stated in
Lemma 7 (`main.tex`, lines 306–313) for `x > 1 / 2`: at
`r = 1, s = 1, x = 2 / 3`, the true main term is `(1 / 9) φ(q) q^2` rather than `(1 / 6) φ(q) q^2`,
so the discrepancy grows like `(1 / 18) φ(q) q^2` and exceeds `C q^{5/2} (log q)^2` for large odd
primes `q`. -/
theorem lemma7_main_term_counterexample_gt_half {C : ℝ} (hC : 0 < C) :
    ∃ q : ℕ, Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |inversePowerMoment (2 / 3) q 1 1 -
          (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
            (((1 : ℝ) + 1) * ((1 : ℝ) + 1))| := by
  obtain ⟨q, -, hodd, hq3, hlt⟩ := lemma7_main_term_counterexample_gt_half_eventually 0 hC
  exact ⟨q, hodd, hq3, hlt⟩

/-- Threshold-quantified disproof of the linear-in-`x` main term
`x φ(q) q^{2k} / ((2k + 1)(2k + 2))` stated in the Theorem
(`main.tex`, lines 83–87) for `x > 1 / 2`: for any threshold
`Q : ℕ` and `C > 0`, there is an odd prime `q ≥ Q` (`q ≥ 3`) where at `k = 1, x = 2 / 3` the
discrepancy exceeds `C q^{5/2} (log q)^2`. -/
theorem theorem_main_term_counterexample_gt_half_eventually {C : ℝ} (Q : ℕ) (hC : 0 < C) :
    ∃ q : ℕ, Q ≤ q ∧ Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |lehmerShortIntervalSum (2 / 3) q 1 -
          1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
            (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)| := by
  let ε : ℝ := 1 / 4
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_abs_lehmerShortIntervalSum_sub_le (show (0 : ℝ) < ε by norm_num) 1
  let B := (324 * (64 * C + C₀) + 1) ^ 4
  obtain ⟨q, hqQ, hqp, hodd, hq3, hqB⟩ := exists_large_odd_prime_ge Q B
  refine ⟨q, hqQ, hodd, hq3, ?_⟩
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < q := by linarith
  have htot_lo : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
    rw [Nat.totient_prime hqp, Nat.cast_sub (by omega)]
    push_cast
    linarith
  have htrue := hbound q hodd hq3 (2 / 3) (by norm_num) (by norm_num)
  set M := lehmerShortIntervalSum (2 / 3) q 1
  set M_true := (1 - (1 - (2 / 3 : ℝ)) ^ (2 * 1 + 2) + (2 / 3 : ℝ) ^ (2 * 1 + 2)) /
    (2 * ((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
    (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)
  set M_paper := 1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
    (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)
  have hdiff_main : (q : ℝ) ^ 3 / 324 ≤ |M_true - M_paper| := by
    have heq : M_true - M_paper = -((q.totient : ℝ) * (q : ℝ) ^ 2 / 162) := by
      dsimp [M_true, M_paper]
      norm_num
      ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    nlinarith [sq_pos_of_pos hq_pos]
  have hq_quarter : 324 * (64 * C + C₀) < (q : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((324 * (64 * C + C₀) + 1) ^ 4) ^ ((1 : ℝ) / 4) < (q : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by positivity) hqB (by norm_num)
    rw [← Real.rpow_natCast (324 * (64 * C + C₀) + 1) 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    linarith
  have hq3_eq : (q : ℝ) ^ 3 = (q : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by
    rw [← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_add hq_pos]
    congr 1
    dsimp [ε]
    norm_num
  have hlog_bd : C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 ≤
      64 * C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by
    have hlsq := log_sq_le_64_mul_rpow_quarter hq3
    have hpow_eq : (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4) =
        (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by
      rw [← Real.rpow_add hq_pos]
    calc C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2
        ≤ C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (64 * (q : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = 64 * C * ((q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (q : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by rw [hpow_eq]
  have hrev : |M_true - M_paper| - |M - M_true| ≤ |M - M_paper| := by
    have htri := abs_add_le (M - M_paper) (M_true - M)
    have heq : (M - M_paper) + (M_true - M) = M_true - M_paper := by ring
    rw [heq, abs_sub_comm M_true M] at htri
    linarith
  have hpos_rpow : 0 < (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by positivity
  have hstrict : (64 * C + C₀) * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) <
      (q : ℝ) ^ 3 / 324 := by
    rw [hq3_eq]
    nlinarith
  linarith

/-- Disproof of the linear-in-`x` main term `x φ(q) q^{2k} / ((2k + 1)(2k + 2))` stated in
the Theorem (`main.tex`, lines 83–87) for `x > 1 / 2`: at
`k = 1, x = 2 / 3`, the true main term is `(8 / 162) φ(q) q^2` rather than `(9 / 162) φ(q) q^2`,
so the discrepancy grows like `(1 / 162) φ(q) q^2` and exceeds `C q^{5/2} (log q)^2` for large odd
primes `q`. -/
theorem theorem_main_term_counterexample_gt_half {C : ℝ} (hC : 0 < C) :
    ∃ q : ℕ, Odd q ∧ 3 ≤ q ∧
      C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 <
        |lehmerShortIntervalSum (2 / 3) q 1 -
          1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
            (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)| := by
  obtain ⟨q, -, hodd, hq3, hlt⟩ := theorem_main_term_counterexample_gt_half_eventually 0 hC
  exact ⟨q, hodd, hq3, hlt⟩

/-! ### Literal-negation disproofs of the unguarded asymptotic bounds -/

/-- Literal negation of the uniform `S(1, m, n; q) ≪_ε q^{1/2 + ε}` claim in Lemma 6
(`main.tex`, lines 224–230) for `0 < ε < 1 / 2`. -/
theorem not_lemma6_uniform_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (m n : ℤ), Odd q → 2 < q →
      ‖incompleteKloostermanSum 1 m n q‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨q, hodd, hq2, hlt⟩ := lemma6_unbounded_gcd_counterexample hC hε0 hε1
  exact not_le_of_gt hlt (hbound q (q : ℤ) 0 hodd hq2)

/-- Literal negation of the linear-in-`x` asymptotic formula stated in Lemma 7
(`main.tex`, lines 306–313) at `r = 1, s = 1, x = 1 / 2`. -/
theorem not_lemma7_linear_main_term :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, Odd q → 3 ≤ q →
      |inversePowerMoment (1 / 2) q 1 1 -
        (1 / 2 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
          (((1 : ℝ) + 1) * ((1 : ℝ) + 1))| ≤
        C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨q, hodd, hq3, hlt⟩ := lemma7_main_term_counterexample hC
  exact not_le_of_gt hlt (hbound q hodd hq3)

/-- Literal negation of the linear-in-`x` asymptotic formula stated in Lemma 7
(`main.tex`, lines 306–313) at `r = 1, s = 1, x = 2 / 3 > 1 / 2`.
-/
theorem not_lemma7_linear_main_term_gt_half :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, Odd q → 3 ≤ q →
      |inversePowerMoment (2 / 3) q 1 1 -
        (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (1 + 1) /
          (((1 : ℝ) + 1) * ((1 : ℝ) + 1))| ≤
        C * (q : ℝ) ^ ((1 : ℝ) + (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨q, hodd, hq3, hlt⟩ := lemma7_main_term_counterexample_gt_half hC
  exact not_le_of_gt hlt (hbound q hodd hq3)

/-- Literal negation of the linear-in-`x` asymptotic formula stated in the Theorem
(`main.tex`, lines 83–87) at `k = 1, x = 1 / 3`. -/
theorem not_theorem_linear_main_term :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, Odd q → 3 ≤ q →
      |lehmerShortIntervalSum (1 / 3) q 1 -
        1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
          (1 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)| ≤
        C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨q, hodd, hq3, hlt⟩ := theorem_main_term_counterexample hC
  exact not_le_of_gt hlt (hbound q hodd hq3)

/-- Literal negation of the linear-in-`x` asymptotic formula stated in the Theorem
(`main.tex`, lines 83–87) at `k = 1, x = 2 / 3 > 1 / 2`. -/
theorem not_theorem_linear_main_term_gt_half :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, Odd q → 3 ≤ q →
      |lehmerShortIntervalSum (2 / 3) q 1 -
        1 / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
          (2 / 3 : ℝ) * (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)| ≤
        C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2) * (Real.log q) ^ 2 := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨q, hodd, hq3, hlt⟩ := theorem_main_term_counterexample_gt_half hC
  exact not_le_of_gt hlt (hbound q hodd hq3)

end Papers.arxiv_2104_00216

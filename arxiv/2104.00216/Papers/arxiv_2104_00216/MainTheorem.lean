module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Niu, Rong Ma, Haodong Wang, "On the
   difference between a D. H. Lehmer number and its inverse over short interval",
   arXiv:2104.00216, https://arxiv.org/abs/2104.00216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00216.Defs

import Papers.arxiv_2104_00216.TrigLemmas
import Papers.arxiv_2104_00216.PowerMomentLemmas
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Main Asymptotic Formula for Short-Interval D. H. Lehmer Power Moments

This module completes Section 3 of Yana Niu, Rong Ma, and Haodong Wang (`arXiv:2104.00216v1`),
proving the explicit and asymptotic formulas for the short-interval `2k`-th power moment
`M(x, q, k)` of D. H. Lehmer numbers modulo an odd integer `q ≥ 3` over `0 ≤ x ≤ 1`.

## Main declarations

- `Papers.arxiv_2104_00216.sum_range_choose_neg_one_mul_pow_div`: exact alternating binomial
  identity `∑_{i=0}^{2k} C(2k, i) (-1)^i x^{i+1} / ((2k - i + 1)(i + 1)) =
  (1 - (1 - x)^{2k+2} + x^{2k+2}) / ((2k + 1)(2k + 2))`.
- `Papers.arxiv_2104_00216.abs_lehmerShortIntervalSum_sub_le`: explicit non-asymptotic main
  theorem bounding `|M(x, q, k) - (1 - (1 - x)^{2k+2} + x^{2k+2}) φ(q) q^{2k} /
  (2(2k + 1)(2k + 2))|` by `6 * 4^k * τ(q)^2 * q^{2k + 1/2} * (log q + 2)^3`.
- `Papers.arxiv_2104_00216.exists_abs_lehmerShortIntervalSum_sub_le`: asymptotic `O_{k,ε}`
  main theorem with error `O_{k,ε}(q^{2k + 1/2 + ε})` for all `Odd q ≥ 3`, `0 ≤ x ≤ 1`, and
  `k : ℕ`.
- `Papers.arxiv_2104_00216.exists_abs_lehmerShortIntervalSum_sub_linear_le_at_one`,
  `Papers.arxiv_2104_00216.abs_lehmerShortIntervalSum_sub_linear_le_at_half`,
  `Papers.arxiv_2104_00216.exists_abs_lehmerShortIntervalSum_sub_linear_le_at_half`,
  `Papers.arxiv_2104_00216.exists_abs_lehmerShortIntervalSum_sub_linear_le_at_half_one`,
  `Papers.arxiv_2104_00216.exists_abs_lehmerShortIntervalSum_sub_linear_le_at_zero`: exact
  specializations (`x = 1` for all `k : ℕ`, `x = 1/2` for all `k : ℕ`, `(k, x) = (1, 1/2)`,
  and `k = 0` for all `0 ≤ x ≤ 1`) where the main term reduces to
  `x φ(q) q^{2k} / ((2k + 1)(2k + 2))`.
- `Papers.arxiv_2104_00216.exists_abs_lehmerFullSum_sub_le`,
  `Papers.arxiv_2104_00216.exists_abs_lehmerCount_sub_le`, and
  `Papers.arxiv_2104_00216.main_theorem_nonvacuous`: full-interval `M(q, k)` and `r(q)`
  corollaries at `x = 1` and joint-hypothesis non-vacuity witness at `(x, q, k) = (1/2, 5, 1)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00216v1`):

- Section 1 Theorem (lines 83–87) and Section 3 (lines 436–480):
  `sum_range_choose_neg_one_mul_pow_div`, `abs_lehmerShortIntervalSum_sub_le`,
  `exists_abs_lehmerShortIntervalSum_sub_le`, `exists_abs_lehmerFullSum_sub_le`,
  `exists_abs_lehmerCount_sub_le`, `main_theorem_nonvacuous`, and the exact specializations.

## Formalization notes

In `main.tex` (`arXiv:2104.00216v1`, lines 83–87 and 466–478), the
Theorem writes `x φ(q) q^{2k} / ((2k + 1)(2k + 2))` as the main term by substituting `x` in place of
`x^{i+1}` from Lemma 7 into the binomial sum (line 471). Evaluating the binomial sum with the
exact `x^{i+1}` dependence from Lemma 7 gives `(1 - (1 - x)^{2k+2} + x^{2k+2}) / 2` in place of
`x`, which coincides with `x` at `x = 0`, `x = 1`, `k = 0`, and `(k, x) = (1, 1/2)` and differs
for `k ≥ 1` and `x ∈ (0, 1) \ {1/2}`. A compiling counterexample is proved in
`Papers/arxiv_2104_00216/Errata.lean`.
-/

public section

namespace Papers.arxiv_2104_00216

open Finset

/-! ### Alternating binomial identity for the short-interval main term -/

private lemma choose_two_mul_add_two_mul_factors {k i : ℕ} (hi : i ≤ 2 * k) :
    Nat.choose (2 * k + 2) (i + 1) * ((2 * k - i + 1) * (i + 1)) =
      (2 * k + 1) * (2 * k + 2) * Nat.choose (2 * k) i := by
  have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) i =
      Nat.choose (2 * k + 2) (i + 1) * (i + 1) :=
    Nat.add_one_mul_choose_eq (2 * k + 1) i
  have hsymm1 : Nat.choose (2 * k + 1) (2 * k - i) = Nat.choose (2 * k + 1) (i + 1) := by
    have hsub : 2 * k + 1 - (i + 1) = 2 * k - i := by omega
    rw [← hsub]
    exact Nat.choose_symm (by omega)
  have h2 : (2 * k + 1) * Nat.choose (2 * k) (2 * k - i) =
      Nat.choose (2 * k + 1) (2 * k - i + 1) * (2 * k - i + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) (2 * k - i)
  have hsymm2 : Nat.choose (2 * k + 1) (2 * k - i + 1) = Nat.choose (2 * k + 1) i := by
    have hsub : 2 * k + 1 - i = 2 * k - i + 1 := by omega
    rw [← hsub]
    exact Nat.choose_symm (by omega)
  rw [Nat.choose_symm hi] at h2
  rw [hsymm2] at h2
  calc Nat.choose (2 * k + 2) (i + 1) * ((2 * k - i + 1) * (i + 1))
      = (Nat.choose (2 * k + 2) (i + 1) * (i + 1)) * (2 * k - i + 1) := by ring
    _ = ((2 * k + 2) * Nat.choose (2 * k + 1) i) * (2 * k - i + 1) := by rw [← h1]
    _ = (2 * k + 2) * (Nat.choose (2 * k + 1) i * (2 * k - i + 1)) := by ring
    _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) i) := by rw [← h2]
    _ = (2 * k + 1) * (2 * k + 2) * Nat.choose (2 * k) i := by ring

/-- Exact alternating binomial sum identity for the short-interval main term:
`∑_{i=0}^{2k} C(2k, i) (-1)^i x^{i+1} / ((2k - i + 1)(i + 1)) =
(1 - (1 - x)^{2k+2} + x^{2k+2}) / ((2k + 1)(2k + 2))`. -/
theorem sum_range_choose_neg_one_mul_pow_div (x : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1),
      (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i * x ^ (i + 1) /
        (((2 * k - i : ℕ) + 1 : ℝ) * ((i : ℝ) + 1)) =
    (1 - (1 - x) ^ (2 * k + 2) + x ^ (2 * k + 2)) /
      (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) := by
  have hk1 : ((2 * k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((2 * k : ℝ) + 2) ≠ 0 := by positivity
  have hterm : ∑ i ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i * x ^ (i + 1) /
          (((2 * k - i : ℕ) + 1 : ℝ) * ((i : ℝ) + 1)) =
      (∑ i ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k + 2) (i + 1) : ℝ) * (-1 : ℝ) ^ i * x ^ (i + 1)) /
        (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hden : (((2 * k - i : ℕ) + 1 : ℝ) * ((i : ℝ) + 1)) ≠ 0 := by positivity
    have hnat : (Nat.choose (2 * k + 2) (i + 1) : ℝ) *
        (((2 * k - i : ℕ) + 1 : ℝ) * ((i : ℝ) + 1)) =
        (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) * (Nat.choose (2 * k) i : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ))
        (choose_two_mul_add_two_mul_factors (by omega : i ≤ 2 * k))
      push_cast at hc ⊢
      exact hc
    rw [div_eq_div_iff hden (mul_ne_zero hk1 hk2)]
    calc (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i * x ^ (i + 1) *
          (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2))
        = ((((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) * (Nat.choose (2 * k) i : ℝ)) *
            ((-1 : ℝ) ^ i * x ^ (i + 1)) := by ring
      _ = ((Nat.choose (2 * k + 2) (i + 1) : ℝ) *
            (((2 * k - i : ℕ) + 1 : ℝ) * ((i : ℝ) + 1))) *
            ((-1 : ℝ) ^ i * x ^ (i + 1)) := by rw [← hnat]
      _ = (Nat.choose (2 * k + 2) (i + 1) : ℝ) * (-1 : ℝ) ^ i * x ^ (i + 1) *
            (((2 * k - i : ℕ) + 1 : ℝ) * ((i : ℝ) + 1)) := by ring
  have hbin : (1 - x) ^ (2 * k + 2) =
      ∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (2 * k + 2) j : ℝ) * (-x) ^ j := by
    have h1 := add_pow (-x) (1 : ℝ) (2 * k + 2)
    rw [neg_add_eq_sub] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsplit_top : ∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (2 * k + 2) j : ℝ) * (-x) ^ j =
      (∑ j ∈ Finset.range (2 * k + 2), (Nat.choose (2 * k + 2) j : ℝ) * (-x) ^ j) +
        x ^ (2 * k + 2) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
    congr 1
    have heven : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [heven, pow_mul, neg_sq, ← pow_mul]
  have hsplit_bot : ∑ j ∈ Finset.range (2 * k + 2), (Nat.choose (2 * k + 2) j : ℝ) * (-x) ^ j =
      1 - ∑ i ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k + 2) (i + 1) : ℝ) * (-1 : ℝ) ^ i * x ^ (i + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_eq_neg_one_mul x, mul_pow, pow_succ]
    ring
  rw [hterm]
  congr 1
  linarith [hbin, hsplit_top, hsplit_bot]

/-! ### Main Theorem: Short-interval D. H. Lehmer `2k`-th power moment -/

/-- Main Theorem (explicit non-asymptotic form): for any `Odd q` with `q ≥ 3`, `0 ≤ x ≤ 1`,
and `k : ℕ`,
`|M(x, q, k) - (1 - (1 - x)^{2k+2} + x^{2k+2}) φ(q) q^{2k} / (2(2k + 1)(2k + 2))| ≤
6 * 4^k * τ(q)^2 * q^{2k + 1/2} * (log q + 2)^3`. -/
theorem abs_lehmerShortIntervalSum_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) (k : ℕ) :
    |lehmerShortIntervalSum x q k -
      (1 - (1 - x) ^ (2 * k + 2) + x ^ (2 * k + 2)) /
        (2 * ((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) *
        (q.totient : ℝ) * (q : ℝ) ^ (2 * k)| ≤
      6 * (4 : ℝ) ^ k * (q.divisors.card : ℝ) ^ 2 *
        (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * (Real.log q + 2) ^ 3 := by
  have hmain_id : (1 - (1 - x) ^ (2 * k + 2) + x ^ (2 * k + 2)) /
        (2 * ((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) *
        (q.totient : ℝ) * (q : ℝ) ^ (2 * k) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
          (x ^ (i + 1) * (q.totient : ℝ) * (q : ℝ) ^ ((2 * k - i) + i) /
            ((((2 * k - i : ℕ) : ℝ) + 1) * ((i : ℝ) + 1))) := by
    have hsum_eq : ∑ i ∈ Finset.range (2 * k + 1),
          (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
            (x ^ (i + 1) * (q.totient : ℝ) * (q : ℝ) ^ ((2 * k - i) + i) /
              ((((2 * k - i : ℕ) : ℝ) + 1) * ((i : ℝ) + 1))) =
        (∑ i ∈ Finset.range (2 * k + 1),
          (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i * x ^ (i + 1) /
            (((2 * k - i : ℕ) + 1 : ℝ) * ((i : ℝ) + 1))) *
          ((q.totient : ℝ) * (q : ℝ) ^ (2 * k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hexp : (2 * k - i) + i = 2 * k := by omega
      rw [hexp]
      ring
    rw [hsum_eq, sum_range_choose_neg_one_mul_pow_div]
    have h2k1 : ((2 * k : ℝ) + 1) ≠ 0 := by positivity
    have h2k2 : ((2 * k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h2k1, h2k2]
  rw [lehmerShortIntervalSum_eq_binomial_sum, hmain_id, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Finset.sum_sub_distrib]
  have hsum_le : |∑ i ∈ Finset.range (2 * k + 1),
        ((Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
          (inversePowerMoment x q (2 * k - i) i - altInversePowerMoment x q (2 * k - i) i) -
         (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
          (x ^ (i + 1) * (q.totient : ℝ) * (q : ℝ) ^ ((2 * k - i) + i) /
            ((((2 * k - i : ℕ) : ℝ) + 1) * ((i : ℝ) + 1))))| ≤
      12 * (4 : ℝ) ^ k * (q.divisors.card : ℝ) ^ 2 *
        (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * (Real.log q + 2) ^ 3 := by
    calc |∑ i ∈ Finset.range (2 * k + 1),
          ((Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
            (inversePowerMoment x q (2 * k - i) i - altInversePowerMoment x q (2 * k - i) i) -
           (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
            (x ^ (i + 1) * (q.totient : ℝ) * (q : ℝ) ^ ((2 * k - i) + i) /
              ((((2 * k - i : ℕ) : ℝ) + 1) * ((i : ℝ) + 1))))|
        ≤ ∑ i ∈ Finset.range (2 * k + 1),
            |(Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
              ((inversePowerMoment x q (2 * k - i) i -
                x ^ (i + 1) * (q.totient : ℝ) * (q : ℝ) ^ ((2 * k - i) + i) /
                  ((((2 * k - i : ℕ) : ℝ) + 1) * ((i : ℝ) + 1))) -
               altInversePowerMoment x q (2 * k - i) i)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          ring
      _ ≤ ∑ i ∈ Finset.range (2 * k + 1),
            (Nat.choose (2 * k) i : ℝ) *
              (12 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) *
                (Real.log q + 2) ^ 3) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one,
            one_pow, mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hexp : (((2 * k - i : ℕ) : ℝ) + (i : ℝ) + 1 / 2) = 2 * (k : ℝ) + 1 / 2 := by
            rw [Nat.cast_sub (by omega : i ≤ 2 * k)]
            push_cast
            ring
          have h1 := abs_inversePowerMoment_sub_le hx0 hx1 hq (2 * k - i) i
          have h2 := abs_altInversePowerMoment_le hx0 hx1 hodd hq (2 * k - i) i
          rw [hexp] at h1 h2
          calc |(inversePowerMoment x q (2 * k - i) i -
                x ^ (i + 1) * (q.totient : ℝ) * (q : ℝ) ^ ((2 * k - i) + i) /
                  ((((2 * k - i : ℕ) : ℝ) + 1) * ((i : ℝ) + 1))) -
                altInversePowerMoment x q (2 * k - i) i|
              ≤ |inversePowerMoment x q (2 * k - i) i -
                  x ^ (i + 1) * (q.totient : ℝ) * (q : ℝ) ^ ((2 * k - i) + i) /
                    ((((2 * k - i : ℕ) : ℝ) + 1) * ((i : ℝ) + 1))| +
                |altInversePowerMoment x q (2 * k - i) i| := abs_sub _ _
            _ ≤ 12 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) *
                  (Real.log q + 2) ^ 3 := by linarith
      _ = 12 * (4 : ℝ) ^ k * (q.divisors.card : ℝ) ^ 2 *
            (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * (Real.log q + 2) ^ 3 := by
          rw [← Finset.sum_mul]
          have hchoose : ∑ i ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) i : ℝ) =
              (4 : ℝ) ^ k := by
            have hc : ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i = 2 ^ (2 * k) :=
              Nat.sum_range_choose (2 * k)
            have hcR : ∑ i ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) i : ℝ) =
                (2 : ℝ) ^ (2 * k) := by exact_mod_cast hc
            rw [hcR, pow_mul]
            norm_num
          rw [hchoose]
          ring
  linarith

/-- Main Theorem (asymptotic `O_{k,ε}(q^{2k + 1/2 + ε})` form): for every `ε > 0` and `k : ℕ`,
there exists `C > 0` such that for all `Odd q` with `q ≥ 3` and `0 ≤ x ≤ 1`,
`|M(x, q, k) - (1 - (1 - x)^{2k+2} + x^{2k+2}) φ(q) q^{2k} / (2(2k + 1)(2k + 2))| ≤
C q^{2k + 1/2 + ε}`. -/
theorem exists_abs_lehmerShortIntervalSum_sub_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lehmerShortIntervalSum x q k -
        (1 - (1 - x) ^ (2 * k + 2) + x ^ (2 * k + 2)) /
          (2 * ((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) *
          (q.totient : ℝ) * (q : ℝ) ^ (2 * k)| ≤
        C * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2 + ε) := by
  let δ := ε / 5
  have hδ : 0 < δ := by positivity
  let C₁ := Nat.divisorRpowBoundConst δ
  have hC₁ : 0 < C₁ := Nat.divisorRpowBoundConst_pos hδ
  refine ⟨6 * (4 : ℝ) ^ k * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3, by positivity, fun q hodd hq x hx0 hx1 ↦ ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hbase := abs_lehmerShortIntervalSum_sub_le hx0 hx1 hodd hq k
  have htau : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ δ :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ q
  have hlog : Real.log q ≤ δ⁻¹ * (q : ℝ) ^ δ := log_le_inv_mul_rpow hqR hδ
  have hq_rpow_ge : (1 : ℝ) ≤ (q : ℝ) ^ δ := Real.one_le_rpow hqR hδ.le
  have hlog2 : Real.log q + 2 ≤ (δ⁻¹ + 2) * (q : ℝ) ^ δ := by
    have : 2 ≤ 2 * (q : ℝ) ^ δ := by linarith
    linarith
  have hmul : 6 * (4 : ℝ) ^ k * (q.divisors.card : ℝ) ^ 2 *
        (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * (Real.log q + 2) ^ 3 ≤
      6 * (4 : ℝ) ^ k * (C₁ * (q : ℝ) ^ δ) ^ 2 *
        (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * ((δ⁻¹ + 2) * (q : ℝ) ^ δ) ^ 3 := by gcongr
  have hrpow : ((q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * ((q : ℝ) ^ δ) ^ 3 =
      (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2 + ε) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ δ) 2, ← Real.rpow_natCast ((q : ℝ) ^ δ) 3,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
    push_cast
    rw [mul_comm ((q : ℝ) ^ (δ * 2)), mul_assoc,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1
    dsimp [δ]
    ring
  refine hbase.trans (hmul.trans_eq ?_)
  calc 6 * (4 : ℝ) ^ k * (C₁ * (q : ℝ) ^ δ) ^ 2 *
          (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * ((δ⁻¹ + 2) * (q : ℝ) ^ δ) ^ 3
      = 6 * (4 : ℝ) ^ k * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3 *
          (((q : ℝ) ^ δ) ^ 2 * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * ((q : ℝ) ^ δ) ^ 3) := by ring
    _ = 6 * (4 : ℝ) ^ k * C₁ ^ 2 * (δ⁻¹ + 2) ^ 3 * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2 + ε) := by
        rw [hrpow]

/-- Exact specialization at `x = 1` (recovering W. Zhang's full-interval power moment formula):
`M(1, q, k) = φ(q) q^{2k} / ((2k + 1)(2k + 2)) + O_{k,ε}(q^{2k + 1/2 + ε})`. -/
theorem exists_abs_lehmerShortIntervalSum_sub_linear_le_at_one {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q →
      |lehmerShortIntervalSum 1 q k -
        1 / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) *
          (q.totient : ℝ) * (q : ℝ) ^ (2 * k)| ≤
        C * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_lehmerShortIntervalSum_sub_le hε k
  refine ⟨C, hC, fun q hodd hq ↦ ?_⟩
  have h1 := hbound q hodd hq 1 zero_le_one le_rfl
  have hcoeff : (1 - (1 - (1 : ℝ)) ^ (2 * k + 2) + (1 : ℝ) ^ (2 * k + 2)) /
      (2 * ((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) =
      1 / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) := by
    rw [sub_self, zero_pow (by omega), sub_zero, one_pow]
    have h2k1 : ((2 * k : ℝ) + 1) ≠ 0 := by positivity
    have h2k2 : ((2 * k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h2k1, h2k2]
    ring
  rwa [hcoeff] at h1

private lemma half_main_coeff_eq (k : ℕ) :
    (1 - (1 - (1 / 2 : ℝ)) ^ (2 * k + 2) + (1 / 2 : ℝ) ^ (2 * k + 2)) /
        (2 * ((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) =
      (1 / 2 : ℝ) / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) := by
  have hhalf : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, sub_add_cancel]
  have h2k1 : ((2 * k : ℝ) + 1) ≠ 0 := by positivity
  have h2k2 : ((2 * k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h2k1, h2k2]

/-- Explicit specialization at `x = 1 / 2` for every `k : ℕ`:
`|M(1/2, q, k) - (1/2) φ(q) q^{2k} / ((2k + 1)(2k + 2))| ≤
6 * 4^k * τ(q)^2 * q^{2k + 1/2} * (log q + 2)^3`. -/
theorem abs_lehmerShortIntervalSum_sub_linear_le_at_half {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q)
    (k : ℕ) :
    |lehmerShortIntervalSum (1 / 2) q k -
      (1 / 2 : ℝ) / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) *
        (q.totient : ℝ) * (q : ℝ) ^ (2 * k)| ≤
      6 * (4 : ℝ) ^ k * (q.divisors.card : ℝ) ^ 2 *
        (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2) * (Real.log q + 2) ^ 3 := by
  have h1 := abs_lehmerShortIntervalSum_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hodd hq k
  rwa [half_main_coeff_eq k] at h1

/-- Exact specialization at `x = 1 / 2` for every `k : ℕ`:
`M(1/2, q, k) = (1/2) φ(q) q^{2k} / ((2k + 1)(2k + 2)) + O_{k,ε}(q^{2k + 1/2 + ε})`. -/
theorem exists_abs_lehmerShortIntervalSum_sub_linear_le_at_half {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q →
      |lehmerShortIntervalSum (1 / 2) q k -
        (1 / 2 : ℝ) / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) *
          (q.totient : ℝ) * (q : ℝ) ^ (2 * k)| ≤
        C * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_lehmerShortIntervalSum_sub_le hε k
  refine ⟨C, hC, fun q hodd hq ↦ ?_⟩
  have h1 := hbound q hodd hq (1 / 2) (by norm_num) (by norm_num)
  rwa [half_main_coeff_eq k] at h1

/-- Exact specialization at `(k, x) = (1, 1/2)`:
`M(1/2, q, 1) = (1/2) φ(q) q^2 / ((2 * 1 + 1)(2 * 1 + 2)) + O_ε(q^{2 + 1/2 + ε})`. -/
theorem exists_abs_lehmerShortIntervalSum_sub_linear_le_at_half_one {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q →
      |lehmerShortIntervalSum (1 / 2) q 1 -
        (1 / 2 : ℝ) / (((2 * (1 : ℕ) : ℝ) + 1) * ((2 * (1 : ℕ) : ℝ) + 2)) *
          (q.totient : ℝ) * (q : ℝ) ^ (2 * 1)| ≤
        C * (q : ℝ) ^ (2 * (1 : ℝ) + 1 / 2 + ε) := by
  simpa using exists_abs_lehmerShortIntervalSum_sub_linear_le_at_half hε 1

/-- Exact specialization at `k = 0` for all `0 ≤ x ≤ 1`:
`M(x, q, 0) = x φ(q) / 2 + O_ε(q^{1/2 + ε})`. -/
theorem exists_abs_lehmerShortIntervalSum_sub_linear_le_at_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lehmerShortIntervalSum x q 0 -
        x / (((2 * (0 : ℕ) : ℝ) + 1) * ((2 * (0 : ℕ) : ℝ) + 2)) *
          (q.totient : ℝ) * (q : ℝ) ^ (2 * 0)| ≤
        C * (q : ℝ) ^ (2 * (0 : ℝ) + 1 / 2 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_lehmerShortIntervalSum_sub_le hε 0
  refine ⟨C, hC, fun q hodd hq x hx0 hx1 ↦ ?_⟩
  have h1 := hbound q hodd hq x hx0 hx1
  have hcoeff : (1 - (1 - x) ^ (2 * 0 + 2) + x ^ (2 * 0 + 2)) /
      (2 * ((2 * (0 : ℕ) : ℝ) + 1) * ((2 * (0 : ℕ) : ℝ) + 2)) =
      x / (((2 * (0 : ℕ) : ℝ) + 1) * ((2 * (0 : ℕ) : ℝ) + 2)) := by
    ring
  rw [hcoeff] at h1
  simpa using h1

/-- Full-interval `lehmerFullSum` asymptotic formula (recovering W. Zhang's `M(q, k)` main term):
`M(q, k) = φ(q) q^{2k} / ((2k + 1)(2k + 2)) + O_{k,ε}(q^{2k + 1/2 + ε})`. -/
theorem exists_abs_lehmerFullSum_sub_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q →
      |lehmerFullSum q k -
        1 / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2)) *
          (q.totient : ℝ) * (q : ℝ) ^ (2 * k)| ≤
        C * (q : ℝ) ^ (2 * (k : ℝ) + 1 / 2 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_lehmerShortIntervalSum_sub_linear_le_at_one hε k
  refine ⟨C, hC, fun q hodd hq ↦ ?_⟩
  rw [← lehmerShortIntervalSum_one_eq_lehmerFullSum (by omega)]
  exact hbound q hodd hq

/-- Full-interval Lehmer count `lehmerCount` asymptotic formula:
`r(q) = φ(q) / 2 + O_ε(q^{1/2 + ε})`. -/
theorem exists_abs_lehmerCount_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ q : ℕ, Odd q → 3 ≤ q →
      |(lehmerCount q : ℝ) - (q.totient : ℝ) / 2| ≤
        C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_lehmerShortIntervalSum_sub_linear_le_at_one hε 0
  refine ⟨C, hC, fun q hodd hq ↦ ?_⟩
  have h1 := hbound q hodd hq
  rw [lehmerShortIntervalSum_one_zero_eq_lehmerCount (by omega)] at h1
  simpa [div_eq_mul_inv, mul_comm] using h1

/-- Joint-hypothesis non-vacuity witness for the main theorem: at `x = 1 / 2`, `q = 5`, `k = 1`,
all hypotheses (`0 ≤ x ≤ 1`, `Odd q`, `3 ≤ q`) hold and `M(1/2, 5, 1) = 1 > 0`. -/
theorem main_theorem_nonvacuous :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ∃ q : ℕ, Odd q ∧ 3 ≤ q ∧ 0 < lehmerShortIntervalSum x q 1 := by
  refine ⟨1 / 2, by norm_num, by norm_num, 5, ⟨2, rfl⟩, by norm_num, ?_⟩
  rw [lehmerShortIntervalSum_five_half]
  norm_num

end Papers.arxiv_2104_00216

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Some Weighted
   Generalized Fibonacci Number Summation Identities, Part 2", arXiv:2106.11838,
   https://arxiv.org/abs/2106.11838. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11838.Identities
public import Papers.arxiv_2106_11838.QuadraticSums
public import Papers.arxiv_2106_11838.CubicSums
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Series and Generating Functions for Generalized Fibonacci Products

This module formalizes under standard Lean axioms Section 9 ("Infinite Series and Generating
Functions") of M. J. Kronenburg's *Some Weighted Generalized Fibonacci Number Summation Identities,
Part 2* (`arXiv:2106.11838`, compiled `main.tex`, lines 706–789),
establishing Binet's formula for bilateral Lucas numbers, denominator factorizations and
nonvanishing on the analytic convergence discs, exponential growth bounds and absolute
summability, all twelve quadratic and cubic generating functions in both `HasSum` and `tsum` forms,
radius sharpness at `Real.goldenRatio ^ (-2 : ℤ)`, and concrete non-degenerate evaluations.

## Main declarations

* Binet and denominator nonvanishing: `coe_intLucas_eq`,
  `one_sub_lucas_mul_add_neg_one_zpow_mul_sq`, `quadDelta1_eq_mul_goldenRatio`,
  `quadDelta2_eq_mul_goldenRatio`, `one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero`,
  `quadDelta1_ne_zero_of_abs_lt`, `quadDelta2_ne_zero_of_abs_lt`, and specialized denominator
  nonvanishing lemmas for `b = 1, d = ±1` and cubic generating functions.
* Growth, tail decay, and absolute summability: `abs_intFib_le_goldenRatio_zpow_abs`,
  `abs_intLucas_le_two_mul_goldenRatio_zpow_abs`, `IsGenFib.abs_le_mul_goldenRatio_zpow_abs`,
  `abs_quadP2_le`, `abs_quadQ2_le`, `tendsto_pow_mul_quadQ2`,
  `summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib`,
  `summable_pow_mul_nat_pow_mul_genFib_mul_genFib`,
  `summable_norm_pow_mul_genFib_mul_genFib_mul_genFib`, and
  `summable_pow_mul_genFib_mul_genFib_mul_genFib`.
* Six general quadratic generating functions (weights `k^p` for `0 ≤ p ≤ 5`, `HasSum` and `tsum`):
  `hasSum_pow_mul_genFib_mul_genFib` / `tsum_pow_mul_genFib_mul_genFib` through
  `hasSum_pow_mul_nat_pow_five_mul_genFib_mul_genFib` /
  `tsum_pow_mul_nat_pow_five_mul_genFib_mul_genFib`.
* Two `b = 1, d = ±1` quadratic generating functions: `hasSum_pow_mul_genFib_add_one` /
  `tsum_pow_mul_genFib_add_one` and `hasSum_pow_mul_genFib_add_sub_one` /
  `tsum_pow_mul_genFib_add_sub_one`.
* Four cubic generating functions: `hasSum_weighted_cubic_add_add_add` /
  `tsum_weighted_cubic_add_add_add`, `hasSum_weighted_cubic_add_add_sub` /
  `tsum_weighted_cubic_add_add_sub`, `hasSum_weighted_cubic_add_sub_sub` /
  `tsum_weighted_cubic_add_sub_sub`, and `hasSum_weighted_cubic_two_mul` /
  `tsum_weighted_cubic_two_mul`.
* Sharpness and concrete benchmarks: `quadDelta1_goldenRatio_neg_two`,
  `tendsto_goldenRatio_neg_two_pow_mul_fib_sq`,
  `not_summable_goldenRatio_neg_two_pow_mul_fib_sq`,
  `tsum_inv_four_pow_mul_fib_mul_lucas_eq_four_fifths`, and
  `tsum_inv_ten_pow_mul_fib_mul_lucas_mul_fib`.

## Source correspondence

From `main.tex`, Section 9 (lines 706–789):
* Lines 708–714: `IsGenFib.abs_le_mul_goldenRatio_zpow_abs`, `abs_quadQ2_le`,
  `tendsto_pow_mul_quadQ2`, and `summable_pow_mul_nat_pow_mul_genFib_mul_genFib`.
* Lines 719–738 (`` and weights `k` through `k^5`):
  `tsum_pow_mul_genFib_mul_genFib` through `tsum_pow_mul_nat_pow_five_mul_genFib_mul_genFib`.
* Lines 740–754: `tsum_pow_mul_genFib_add_one` and `tsum_pow_mul_genFib_add_sub_one`.
* Lines 755–787 (``–``):
  `tsum_weighted_cubic_add_add_add`, `tsum_weighted_cubic_add_add_sub`,
  `tsum_weighted_cubic_add_sub_sub`, and `tsum_weighted_cubic_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_11838

open scoped BigOperators

/-! ### Binet Formula, Factorizations, and Denominator Nonvanishing -/

/-- Bilateral Binet formula for the integer Lucas sequence over `ℝ`:
`(Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n` for all `n : ℤ`. -/
theorem coe_intLucas_eq (n : ℤ) :
    (Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have hL := congrArg (Int.cast (R := ℝ)) (Int.lucas_eq_fib_sub_one_add_fib_add_one n)
  push_cast at hL
  rw [hL, Real.coe_intFib_eq (n - 1), Real.coe_intFib_eq (n + 1)]
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hpsi : Real.goldenConj ≠ 0 := Real.goldenConj_ne_zero
  have hphi_sub : Real.goldenRatio ^ (n - 1) = Real.goldenRatio ^ n * Real.goldenRatio⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hphi, zpow_neg_one]
  have hphi_add : Real.goldenRatio ^ (n + 1) = Real.goldenRatio ^ n * Real.goldenRatio := by
    rw [zpow_add₀ hphi, zpow_one]
  have hpsi_sub : Real.goldenConj ^ (n - 1) = Real.goldenConj ^ n * Real.goldenConj⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hpsi, zpow_neg_one]
  have hpsi_add : Real.goldenConj ^ (n + 1) = Real.goldenConj ^ n * Real.goldenConj := by
    rw [zpow_add₀ hpsi, zpow_one]
  have hsqrt : √(5 : ℝ) ≠ 0 := by positivity
  rw [hphi_sub, hphi_add, hpsi_sub, hpsi_add, Real.inv_goldenRatio, Real.inv_goldenConj]
  have hphi_sum :
      Real.goldenRatio ^ n * -Real.goldenConj + Real.goldenRatio ^ n * Real.goldenRatio =
        Real.goldenRatio ^ n * √(5 : ℝ) := by
    rw [← Real.goldenRatio_sub_goldenConj]; ring
  have hpsi_sum :
      Real.goldenConj ^ n * -Real.goldenRatio + Real.goldenConj ^ n * Real.goldenConj =
        -(Real.goldenConj ^ n * √(5 : ℝ)) := by
    rw [← Real.goldenRatio_sub_goldenConj]; ring
  calc
    (Real.goldenRatio ^ n * -Real.goldenConj - Real.goldenConj ^ n * -Real.goldenRatio) /
          √(5 : ℝ) +
        (Real.goldenRatio ^ n * Real.goldenRatio - Real.goldenConj ^ n * Real.goldenConj) /
          √(5 : ℝ)
        = ((Real.goldenRatio ^ n * -Real.goldenConj + Real.goldenRatio ^ n * Real.goldenRatio) -
            (Real.goldenConj ^ n * -Real.goldenRatio + Real.goldenConj ^ n * Real.goldenConj)) /
            √(5 : ℝ) := by ring
    _ = ((Real.goldenRatio ^ n + Real.goldenConj ^ n) * √(5 : ℝ)) / √(5 : ℝ) := by
          rw [hphi_sum, hpsi_sum]; ring
    _ = Real.goldenRatio ^ n + Real.goldenConj ^ n := mul_div_cancel_right₀ _ hsqrt

private theorem goldenRatio_zpow_mul_goldenConj_zpow (m : ℤ) :
    Real.goldenRatio ^ m * Real.goldenConj ^ m = (-1 : ℝ) ^ m := by
  rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]

/-- Quadratic factorization `1 - L_m x + (-1)^m x² = (1 - φ^m x)(1 - ψ^m x)` over `ℝ` for every
integer `m : ℤ`. -/
theorem one_sub_lucas_mul_add_neg_one_zpow_mul_sq (m : ℤ) (x : ℝ) :
    1 - (Int.lucas m : ℝ) * x + (-1 : ℝ) ^ m * x ^ 2 =
      (1 - Real.goldenRatio ^ m * x) * (1 - Real.goldenConj ^ m * x) := by
  rw [coe_intLucas_eq m, ← goldenRatio_zpow_mul_goldenConj_zpow m]
  ring

/-- Factorization of `quadDelta1 b d x` over `ℝ` in terms of `Real.goldenRatio` and
`Real.goldenConj`. -/
theorem quadDelta1_eq_mul_goldenRatio (b d : ℤ) (x : ℝ) :
    quadDelta1 b d x =
      (1 - Real.goldenRatio ^ (b + d) * x) * (1 - Real.goldenConj ^ (b + d) * x) := by
  rw [quadDelta1_def, one_sub_lucas_mul_add_neg_one_zpow_mul_sq]

private theorem neg_one_zpow_sq_real (d : ℤ) : ((-1 : ℝ) ^ d) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
  norm_num

/-- Factorization of `quadDelta2 b d x` over `ℝ` in terms of `Real.goldenRatio` and
`Real.goldenConj`. -/
theorem quadDelta2_eq_mul_goldenRatio (b d : ℤ) (x : ℝ) :
    quadDelta2 b d x =
      (1 - Real.goldenRatio ^ (b - d) * ((-1 : ℝ) ^ d * x)) *
        (1 - Real.goldenConj ^ (b - d) * ((-1 : ℝ) ^ d * x)) := by
  rw [quadDelta2_def, ← one_sub_lucas_mul_add_neg_one_zpow_mul_sq (b - d) ((-1 : ℝ) ^ d * x),
    mul_pow, neg_one_zpow_sq_real d]
  ring

private theorem abs_goldenConj_eq_inv : |Real.goldenConj| = Real.goldenRatio⁻¹ := by
  rw [show Real.goldenConj = -Real.goldenRatio⁻¹ by linarith [Real.inv_goldenRatio], abs_neg,
    abs_of_pos (inv_pos.mpr Real.goldenRatio_pos)]

private theorem abs_goldenRatio_zpow_le (m : ℤ) :
    |Real.goldenRatio ^ m| ≤ Real.goldenRatio ^ |m| := by
  rw [abs_zpow, abs_of_pos Real.goldenRatio_pos]
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (le_abs_self m)

private theorem abs_goldenConj_zpow_le (m : ℤ) :
    |Real.goldenConj ^ m| ≤ Real.goldenRatio ^ |m| := by
  rw [abs_zpow, abs_goldenConj_eq_inv, inv_zpow, ← zpow_neg]
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (neg_le_abs m)

private theorem one_sub_mul_ne_zero_of_abs_lt {r y : ℝ} {M : ℤ}
    (hr : |r| ≤ Real.goldenRatio ^ M) (hy : |y| < Real.goldenRatio ^ (-M)) :
    1 - r * y ≠ 0 := by
  intro h
  have hry : r * y = 1 := (sub_eq_zero.mp h).symm
  have h1 : |r * y| = 1 := by rw [hry, abs_one]
  have hlt : |r * y| < 1 := by
    rw [abs_mul]
    calc
      |r| * |y| ≤ Real.goldenRatio ^ M * |y| := mul_le_mul_of_nonneg_right hr (abs_nonneg y)
      _ < Real.goldenRatio ^ M * Real.goldenRatio ^ (-M) :=
        mul_lt_mul_of_pos_left hy (zpow_pos Real.goldenRatio_pos M)
      _ = 1 := by rw [← zpow_add₀ Real.goldenRatio_ne_zero, add_neg_cancel, zpow_zero]
  linarith

/-- Nonvanishing of `1 - L_m x + (-1)^m x²` on the disc `|x| < φ ^ (-|m|)`. -/
theorem one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero (m : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|m|)) :
    1 - (Int.lucas m : ℝ) * x + (-1 : ℝ) ^ m * x ^ 2 ≠ 0 := by
  rw [one_sub_lucas_mul_add_neg_one_zpow_mul_sq]
  exact mul_ne_zero
    (one_sub_mul_ne_zero_of_abs_lt (abs_goldenRatio_zpow_le m) hx)
    (one_sub_mul_ne_zero_of_abs_lt (abs_goldenConj_zpow_le m) hx)

/-- Nonvanishing of `quadDelta1 b d x` over `ℝ` for `|x| < Real.goldenRatio ^ (-|b| - |d|)`. -/
theorem quadDelta1_ne_zero_of_abs_lt (b d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) : quadDelta1 b d x ≠ 0 := by
  rw [quadDelta1_def]
  have hle : Real.goldenRatio ^ (-|b| - |d|) ≤ Real.goldenRatio ^ (-|b + d|) :=
    zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by linarith [abs_add_le b d])
  exact one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero (b + d) (hx.trans_le hle)

/-- Nonvanishing of `quadDelta2 b d x` over `ℝ` for `|x| < Real.goldenRatio ^ (-|b| - |d|)`. -/
theorem quadDelta2_ne_zero_of_abs_lt (b d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) : quadDelta2 b d x ≠ 0 := by
  rw [quadDelta2_eq_mul_goldenRatio]
  have hy : |(-1 : ℝ) ^ d * x| < Real.goldenRatio ^ (-|b - d|) := by
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hle : Real.goldenRatio ^ (-|b| - |d|) ≤ Real.goldenRatio ^ (-|b - d|) :=
      zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by linarith [abs_sub b d])
    exact hx.trans_le hle
  exact mul_ne_zero
    (one_sub_mul_ne_zero_of_abs_lt (abs_goldenRatio_zpow_le (b - d)) hy)
    (one_sub_mul_ne_zero_of_abs_lt (abs_goldenConj_zpow_le (b - d)) hy)

private theorem abs_lt_one_of_abs_lt_goldenRatio_neg {m : ℤ} (hm : 0 ≤ m) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-m)) : |x| < 1 := by
  have hle : Real.goldenRatio ^ (-m) ≤ Real.goldenRatio ^ (0 : ℤ) :=
    zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
  rw [zpow_zero] at hle
  exact hx.trans_le hle

private theorem int_lucas_three : Int.lucas 3 = 4 := by
  rw [show (3 : ℤ) = 1 + 2 by rfl, Int.lucas_add_two]
  simp

private theorem int_lucas_six : Int.lucas 6 = 18 := by
  have h3 : Int.lucas 3 = 4 := int_lucas_three
  have h4 : Int.lucas 4 = 7 := by
    rw [show (4 : ℤ) = 2 + 2 by rfl, Int.lucas_add_two, show (2 : ℤ) + 1 = 3 by rfl,
      Int.lucas_two, h3]
    norm_num
  have h5 : Int.lucas 5 = 11 := by
    rw [show (5 : ℤ) = 3 + 2 by rfl, Int.lucas_add_two, show (3 : ℤ) + 1 = 4 by rfl, h3, h4]
    norm_num
  rw [show (6 : ℤ) = 4 + 2 by rfl, Int.lucas_add_two, show (4 : ℤ) + 1 = 5 by rfl, h4, h5]
  norm_num

/-- Nonvanishing of `1 + x` when `|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem one_add_ne_zero_of_abs_lt_goldenRatio_neg_two {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) : 1 + x ≠ 0 := by
  have hx1 := (abs_lt.mp (abs_lt_one_of_abs_lt_goldenRatio_neg (by norm_num) hx)).1
  linarith

/-- Nonvanishing of `1 - x` when `|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem one_sub_ne_zero_of_abs_lt_goldenRatio_neg_two {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) : 1 - x ≠ 0 := by
  have hx1 := (abs_lt.mp (abs_lt_one_of_abs_lt_goldenRatio_neg (by norm_num) hx)).2
  linarith

/-- Nonvanishing of `1 - 3 * x + x ^ 2` when `|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem one_sub_three_mul_add_sq_ne_zero_of_abs_lt {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) : 1 - 3 * x + x ^ 2 ≠ 0 := by
  have h := one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero 2 (by simpa using hx)
  simpa using h

/-- Nonvanishing of `1 + 3 * x + x ^ 2` when `|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem one_add_three_mul_add_sq_ne_zero_of_abs_lt {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) : 1 + 3 * x + x ^ 2 ≠ 0 := by
  have h := one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero 2
    (x := -x) (by simpa [abs_neg] using hx)
  simpa [mul_neg, neg_sq] using h

/-- Nonvanishing of `1 + x - x ^ 2` when `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem one_add_sub_sq_ne_zero_of_abs_lt {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) : 1 + x - x ^ 2 ≠ 0 := by
  have hle : Real.goldenRatio ^ (-3 : ℤ) ≤ Real.goldenRatio ^ (-(|(1 : ℤ)|)) :=
    zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by decide)
  have h := one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero 1
    (x := -x) ((abs_neg x).symm ▸ hx.trans_le hle)
  simpa [sub_eq_add_neg, add_assoc] using h

/-- Nonvanishing of `1 - 4 * x - x ^ 2` when `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem one_sub_four_sub_sq_ne_zero_of_abs_lt {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) : 1 - 4 * x - x ^ 2 ≠ 0 := by
  have h := one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero 3 (by simpa using hx)
  rw [int_lucas_three, show (-1 : ℝ) ^ (3 : ℤ) = -1 by norm_num] at h
  simpa [sub_eq_add_neg, add_assoc] using h

/-- Nonvanishing of `1 - x - x ^ 2` when `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem one_sub_sub_sq_ne_zero_of_abs_lt {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) : 1 - x - x ^ 2 ≠ 0 := by
  have hle : Real.goldenRatio ^ (-3 : ℤ) ≤ Real.goldenRatio ^ (-(|(1 : ℤ)|)) :=
    zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by decide)
  have h := one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero 1 (hx.trans_le hle)
  simpa [sub_eq_add_neg, add_assoc] using h

/-- Nonvanishing of `1 + 4 * x - x ^ 2` when `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem one_add_four_sub_sq_ne_zero_of_abs_lt {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) : 1 + 4 * x - x ^ 2 ≠ 0 := by
  have h := one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero 3
    (x := -x) (by simpa [abs_neg] using hx)
  rw [int_lucas_three, show (-1 : ℝ) ^ (3 : ℤ) = -1 by norm_num] at h
  simpa [sub_eq_add_neg, add_assoc] using h

/-- Nonvanishing of `1 - 18 * x + x ^ 2` when `|x| < Real.goldenRatio ^ (-6 : ℤ)`. -/
theorem one_sub_eighteen_add_sq_ne_zero_of_abs_lt {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-6 : ℤ)) : 1 - 18 * x + x ^ 2 ≠ 0 := by
  have h := one_sub_lucas_mul_add_neg_one_zpow_mul_sq_ne_zero 6 (by simpa using hx)
  rw [int_lucas_six, show (-1 : ℝ) ^ (6 : ℤ) = 1 by norm_num] at h
  simpa using h

/-! ### Growth Bounds, Tail Decay, and Absolute Summability -/

private theorem two_le_sqrt_five : (2 : ℝ) ≤ √(5 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- Exponential bound for bilateral Fibonacci numbers: `|(Int.fib n : ℝ)| ≤ φ ^ |n|` for all
`n : ℤ`. -/
theorem abs_intFib_le_goldenRatio_zpow_abs (n : ℤ) :
    |(Int.fib n : ℝ)| ≤ Real.goldenRatio ^ |n| := by
  rw [Real.coe_intFib_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √(5 : ℝ))]
  have hnum : |Real.goldenRatio ^ n - Real.goldenConj ^ n| ≤ 2 * Real.goldenRatio ^ |n| := by
    calc
      |Real.goldenRatio ^ n - Real.goldenConj ^ n|
          ≤ |Real.goldenRatio ^ n| + |Real.goldenConj ^ n| := abs_sub _ _
      _ ≤ Real.goldenRatio ^ |n| + Real.goldenRatio ^ |n| :=
        add_le_add (abs_goldenRatio_zpow_le n) (abs_goldenConj_zpow_le n)
      _ = 2 * Real.goldenRatio ^ |n| := by ring
  calc
    |Real.goldenRatio ^ n - Real.goldenConj ^ n| / √(5 : ℝ)
        ≤ (2 * Real.goldenRatio ^ |n|) / √(5 : ℝ) := by gcongr
    _ = (2 / √(5 : ℝ)) * Real.goldenRatio ^ |n| := by ring
    _ ≤ 1 * Real.goldenRatio ^ |n| := by
      gcongr
      exact (div_le_one (by positivity)).mpr two_le_sqrt_five
    _ = Real.goldenRatio ^ |n| := one_mul _

/-- Exponential bound for bilateral Lucas numbers: `|(Int.lucas n : ℝ)| ≤ 2 * φ ^ |n|` for all
`n : ℤ`. -/
theorem abs_intLucas_le_two_mul_goldenRatio_zpow_abs (n : ℤ) :
    |(Int.lucas n : ℝ)| ≤ 2 * Real.goldenRatio ^ |n| := by
  rw [coe_intLucas_eq]
  calc
    |Real.goldenRatio ^ n + Real.goldenConj ^ n|
        ≤ |Real.goldenRatio ^ n| + |Real.goldenConj ^ n| := abs_add_le _ _
    _ ≤ Real.goldenRatio ^ |n| + Real.goldenRatio ^ |n| :=
      add_le_add (abs_goldenRatio_zpow_le n) (abs_goldenConj_zpow_le n)
    _ = 2 * Real.goldenRatio ^ |n| := by ring

/-- Exponential growth bound for any real generalized Fibonacci sequence: there exists `C ≥ 0`
such that `|G n| ≤ C * Real.goldenRatio ^ |n|` for all `n : ℤ`. -/
theorem IsGenFib.abs_le_mul_goldenRatio_zpow_abs {G : ℤ → ℝ} (hG : IsGenFib G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, |G n| ≤ C * Real.goldenRatio ^ |n| := by
  refine ⟨|2 * G 1 - G 0| / 2 + |G 0|, by positivity, fun n ↦ ?_⟩
  rw [hG.eq_half_fib_lucas n, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |(2 * G 1 - G 0) * (Int.fib n : ℝ) + G 0 * (Int.lucas n : ℝ)| ≤
      |2 * G 1 - G 0| * Real.goldenRatio ^ |n| + |G 0| * (2 * Real.goldenRatio ^ |n|) := by
    calc
      |(2 * G 1 - G 0) * (Int.fib n : ℝ) + G 0 * (Int.lucas n : ℝ)|
          ≤ |(2 * G 1 - G 0) * (Int.fib n : ℝ)| + |G 0 * (Int.lucas n : ℝ)| := abs_add_le _ _
      _ = |2 * G 1 - G 0| * |(Int.fib n : ℝ)| + |G 0| * |(Int.lucas n : ℝ)| := by
        rw [abs_mul, abs_mul]
      _ ≤ |2 * G 1 - G 0| * Real.goldenRatio ^ |n| + |G 0| * (2 * Real.goldenRatio ^ |n|) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (abs_intFib_le_goldenRatio_zpow_abs n) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_intLucas_le_two_mul_goldenRatio_zpow_abs n)
            (abs_nonneg _))
  calc
    1 / 2 * |(2 * G 1 - G 0) * (Int.fib n : ℝ) + G 0 * (Int.lucas n : ℝ)|
        ≤ 1 / 2 * (|2 * G 1 - G 0| * Real.goldenRatio ^ |n| +
            |G 0| * (2 * Real.goldenRatio ^ |n|)) := by gcongr
    _ = (|2 * G 1 - G 0| / 2 + |G 0|) * Real.goldenRatio ^ |n| := by ring

private theorem goldenRatio_zpow_abs_add_mul_le (a b : ℤ) (k : ℕ) :
    Real.goldenRatio ^ |a + b * (k : ℤ)| ≤
      Real.goldenRatio ^ |a| * (Real.goldenRatio ^ |b|) ^ k := by
  have h1 : |a + b * (k : ℤ)| ≤ |a| + |b| * (k : ℤ) := by
    calc
      |a + b * (k : ℤ)| ≤ |a| + |b * (k : ℤ)| := abs_add_le _ _
      _ = |a| + |b| * (k : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
  calc
    Real.goldenRatio ^ |a + b * (k : ℤ)|
        ≤ Real.goldenRatio ^ (|a| + |b| * (k : ℤ)) :=
      zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le h1
    _ = Real.goldenRatio ^ |a| * (Real.goldenRatio ^ |b|) ^ k := by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_mul, zpow_natCast]

private theorem IsGenFib.exists_abs_add_mul_le {G : ℤ → ℝ} (hG : IsGenFib G) (a b : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |G (a + b * (k : ℤ))| ≤ C * (Real.goldenRatio ^ |b|) ^ k := by
  obtain ⟨C, hC0, hC⟩ := hG.abs_le_mul_goldenRatio_zpow_abs
  refine ⟨C * Real.goldenRatio ^ |a|, mul_nonneg hC0 (zpow_nonneg Real.goldenRatio_pos.le _),
    fun k ↦ ?_⟩
  calc
    |G (a + b * (k : ℤ))| ≤ C * Real.goldenRatio ^ |a + b * (k : ℤ)| := hC _
    _ ≤ C * (Real.goldenRatio ^ |a| * (Real.goldenRatio ^ |b|) ^ k) :=
      mul_le_mul_of_nonneg_left (goldenRatio_zpow_abs_add_mul_le a b k) hC0
    _ = C * Real.goldenRatio ^ |a| * (Real.goldenRatio ^ |b|) ^ k := by ring

private theorem exists_abs_quad_prod_le {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |G (a + b * (k : ℤ)) * H (c + d * (k : ℤ))| ≤
        C * (Real.goldenRatio ^ (|b| + |d|)) ^ k := by
  obtain ⟨CG, hCG0, hCG⟩ := hG.exists_abs_add_mul_le a b
  obtain ⟨CH, hCH0, hCH⟩ := hH.exists_abs_add_mul_le c d
  refine ⟨CG * CH, mul_nonneg hCG0 hCH0, fun k ↦ ?_⟩
  rw [abs_mul, zpow_add₀ Real.goldenRatio_ne_zero, mul_pow]
  calc
    |G (a + b * (k : ℤ))| * |H (c + d * (k : ℤ))|
        ≤ (CG * (Real.goldenRatio ^ |b|) ^ k) * (CH * (Real.goldenRatio ^ |d|) ^ k) :=
      mul_le_mul (hCG k) (hCH k) (abs_nonneg _) (mul_nonneg hCG0 (by positivity))
    _ = CG * CH * ((Real.goldenRatio ^ |b|) ^ k * (Real.goldenRatio ^ |d|) ^ k) := by ring

/-- Exponential growth bound for `quadP2`: for fixed parameters `(a, b, c, d, x, v, w)`, there
exists `M ≥ 0` such that `|quadP2 G H a b c d x v (n + w)| ≤ M * (φ ^ (|b| + |d|)) ^ n` for
all `n : ℕ`. -/
theorem abs_quadP2_le {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) (x : ℝ) (v : ℕ) (w : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      |quadP2 G H a b c d x v ((n : ℤ) + w)| ≤ M * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by
  have hterm : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ n : ℕ,
      |(Nat.choose v k : ℝ) * (-1 : ℝ) ^ ((b + d + 1) * (k : ℤ)) * x ^ k *
          G (a + b * ((n : ℤ) + w) - b * (k : ℤ)) *
          H (c + d * ((n : ℤ) + w) - d * (k : ℤ))| ≤
        Mk * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by
    intro k
    obtain ⟨Ck, hCk0, hCk⟩ :=
      exists_abs_quad_prod_le hG hH (a + b * w - b * (k : ℤ)) b (c + d * w - d * (k : ℤ)) d
    refine ⟨(Nat.choose v k : ℝ) * |x| ^ k * Ck, by positivity, fun n ↦ ?_⟩
    have ha : a + b * ((n : ℤ) + w) - b * (k : ℤ) =
        (a + b * w - b * (k : ℤ)) + b * (n : ℤ) := by ring
    have hc : c + d * ((n : ℤ) + w) - d * (k : ℤ) =
        (c + d * w - d * (k : ℤ)) + d * (n : ℤ) := by ring
    rw [ha, hc, mul_assoc (_ * _ * _), abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_zpow, abs_neg, abs_one, one_zpow, mul_one, abs_pow]
    calc
      (Nat.choose v k : ℝ) * |x| ^ k *
          |G ((a + b * w - b * (k : ℤ)) + b * (n : ℤ)) *
            H ((c + d * w - d * (k : ℤ)) + d * (n : ℤ))|
          ≤ (Nat.choose v k : ℝ) * |x| ^ k * (Ck * (Real.goldenRatio ^ (|b| + |d|)) ^ n) :=
        mul_le_mul_of_nonneg_left (hCk n) (by positivity)
      _ = (Nat.choose v k : ℝ) * |x| ^ k * Ck * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by ring
  choose Mfun hM0 hM using hterm
  refine ⟨∑ k ∈ Finset.range (v + 1), Mfun k,
    Finset.sum_nonneg (fun k _ ↦ hM0 k), fun n ↦ ?_⟩
  rw [quadP2_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hM k n)

/-- Exponential growth bound for `quadQ2`: for fixed parameters `(a, b, c, d, x, v, w)`, there
exists `M ≥ 0` such that `|quadQ2 G H a b c d x v (n + w)| ≤ M * (φ ^ (|b| + |d|)) ^ n` for
all `n : ℕ`. -/
theorem abs_quadQ2_le {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) (x : ℝ) (v : ℕ) (w : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      |quadQ2 G H a b c d x v ((n : ℤ) + w)| ≤ M * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by
  obtain ⟨M0, hM0, hP0⟩ := abs_quadP2_le hG hH a b c d x v w
  obtain ⟨Mm, hMm, hPm⟩ := abs_quadP2_le hG hH (a - 1) b (c - 1) d x v w
  obtain ⟨Mp, hMp, hPp⟩ := abs_quadP2_le hG hH (a + 1) b (c + 1) d x v w
  let c₁ : ℝ := 2 / quadDelta1 b d x ^ v + 3 / quadDelta2 b d x ^ v
  let c₂ : ℝ := 1 / quadDelta1 b d x ^ v - 1 / quadDelta2 b d x ^ v
  refine ⟨1 / 5 * (|c₁| * M0 + |c₂| * (Mm + Mp)), by positivity, fun n ↦ ?_⟩
  rw [quadQ2_def]
  change |1 / 5 * (c₁ * quadP2 G H a b c d x v ((n : ℤ) + w) +
      c₂ * (quadP2 G H (a - 1) b (c - 1) d x v ((n : ℤ) + w) +
        quadP2 G H (a + 1) b (c + 1) d x v ((n : ℤ) + w)))| ≤ _
  have h1 : |c₁ * quadP2 G H a b c d x v ((n : ℤ) + w)| ≤
      |c₁| * M0 * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by
    rw [abs_mul]
    calc
      |c₁| * |quadP2 G H a b c d x v ((n : ℤ) + w)|
          ≤ |c₁| * (M0 * (Real.goldenRatio ^ (|b| + |d|)) ^ n) :=
        mul_le_mul_of_nonneg_left (hP0 n) (abs_nonneg c₁)
      _ = |c₁| * M0 * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by ring
  have h2 : |c₂ * (quadP2 G H (a - 1) b (c - 1) d x v ((n : ℤ) + w) +
        quadP2 G H (a + 1) b (c + 1) d x v ((n : ℤ) + w))| ≤
      |c₂| * (Mm + Mp) * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by
    rw [abs_mul]
    calc
      |c₂| * |quadP2 G H (a - 1) b (c - 1) d x v ((n : ℤ) + w) +
          quadP2 G H (a + 1) b (c + 1) d x v ((n : ℤ) + w)|
          ≤ |c₂| * (|quadP2 G H (a - 1) b (c - 1) d x v ((n : ℤ) + w)| +
              |quadP2 G H (a + 1) b (c + 1) d x v ((n : ℤ) + w)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg c₂)
      _ ≤ |c₂| * (Mm * (Real.goldenRatio ^ (|b| + |d|)) ^ n +
            Mp * (Real.goldenRatio ^ (|b| + |d|)) ^ n) :=
        mul_le_mul_of_nonneg_left (add_le_add (hPm n) (hPp n)) (abs_nonneg c₂)
      _ = |c₂| * (Mm + Mp) * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by ring
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
  calc
    1 / 5 * |c₁ * quadP2 G H a b c d x v ((n : ℤ) + w) +
        c₂ * (quadP2 G H (a - 1) b (c - 1) d x v ((n : ℤ) + w) +
          quadP2 G H (a + 1) b (c + 1) d x v ((n : ℤ) + w))|
        ≤ 1 / 5 * (|c₁ * quadP2 G H a b c d x v ((n : ℤ) + w)| +
            |c₂ * (quadP2 G H (a - 1) b (c - 1) d x v ((n : ℤ) + w) +
              quadP2 G H (a + 1) b (c + 1) d x v ((n : ℤ) + w))|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ 1 / 5 * (|c₁| * M0 * (Real.goldenRatio ^ (|b| + |d|)) ^ n +
          |c₂| * (Mm + Mp) * (Real.goldenRatio ^ (|b| + |d|)) ^ n) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = 1 / 5 * (|c₁| * M0 + |c₂| * (Mm + Mp)) * (Real.goldenRatio ^ (|b| + |d|)) ^ n := by ring

private theorem abs_mul_goldenRatio_lt_one {m : ℤ} {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-m)) : |x| * Real.goldenRatio ^ m < 1 := by
  calc
    |x| * Real.goldenRatio ^ m < Real.goldenRatio ^ (-m) * Real.goldenRatio ^ m :=
      mul_lt_mul_of_pos_right hx (zpow_pos Real.goldenRatio_pos m)
    _ = 1 := by rw [← zpow_add₀ Real.goldenRatio_ne_zero, neg_add_cancel, zpow_zero]

/-- Tail vanishing for the remainder terms in quadratic generating functions: when
`|x| < Real.goldenRatio ^ (-|b| - |d|)`, `x ^ n * (n : ℝ) ^ p * quadQ2 ... v (n + w) → 0`. -/
theorem tendsto_pow_mul_quadQ2 {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-|b| - |d|))
    (p v : ℕ) (w : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦ x ^ n * (n : ℝ) ^ p * quadQ2 G H a b c d x v ((n : ℤ) + w))
      Filter.atTop (nhds 0) := by
  obtain ⟨M, _, hM⟩ := abs_quadQ2_le hG hH a b c d x v w
  let r : ℝ := |x| * Real.goldenRatio ^ (|b| + |d|)
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg x) (zpow_nonneg Real.goldenRatio_pos.le _)
  have hr1 : r < 1 := by
    refine abs_mul_goldenRatio_lt_one ?_
    rw [show -(|b| + |d|) = -|b| - |d| by ring]
    exact hx
  have ht : Filter.Tendsto (fun n : ℕ ↦ M * ((n : ℝ) ^ p * r ^ n)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one p hr0 hr1).const_mul M
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) ht
  have hn0 : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, hn0]
  calc
    |x| ^ n * (n : ℝ) ^ p * |quadQ2 G H a b c d x v ((n : ℤ) + w)|
        ≤ |x| ^ n * (n : ℝ) ^ p * (M * (Real.goldenRatio ^ (|b| + |d|)) ^ n) :=
      mul_le_mul_of_nonneg_left (hM n) (by positivity)
    _ = M * ((n : ℝ) ^ p * r ^ n) := by simp only [r, mul_pow]; ring

/-- Absolute summability of weighted quadratic generalized Fibonacci products for every polynomial
degree `p : ℕ` on the disc `|x| < Real.goldenRatio ^ (-|b| - |d|)`. -/
theorem summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) (p : ℕ) :
    Summable (fun k : ℕ ↦
      ‖x ^ k * (k : ℝ) ^ p * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ))‖) := by
  obtain ⟨C, _, hC⟩ := exists_abs_quad_prod_le hG hH a b c d
  let r : ℝ := |x| * Real.goldenRatio ^ (|b| + |d|)
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg x) (zpow_nonneg Real.goldenRatio_pos.le _)
  have hr1 : r < 1 := by
    refine abs_mul_goldenRatio_lt_one ?_
    rw [show -(|b| + |d|) = -|b| - |d| by ring]
    exact hx
  have hsum_r : Summable (fun k : ℕ ↦ C * ((k : ℝ) ^ p * r ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one p
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)).mul_left C
  refine Summable.of_norm_bounded hsum_r fun k ↦ ?_
  have hk0 : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul,
    abs_pow, abs_pow, hk0]
  calc
    |x| ^ k * (k : ℝ) ^ p * |G (a + b * (k : ℤ)) * H (c + d * (k : ℤ))|
        ≤ |x| ^ k * (k : ℝ) ^ p * (C * (Real.goldenRatio ^ (|b| + |d|)) ^ k) :=
      mul_le_mul_of_nonneg_left (hC k) (by positivity)
    _ = C * ((k : ℝ) ^ p * r ^ k) := by simp only [r, mul_pow]; ring

/-- Unconditional summability of weighted quadratic generalized Fibonacci products for every
polynomial degree `p : ℕ` on the disc `|x| < Real.goldenRatio ^ (-|b| - |d|)`. -/
theorem summable_pow_mul_nat_pow_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) (p : ℕ) :
    Summable (fun k : ℕ ↦
      x ^ k * (k : ℝ) ^ p * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ))) :=
  (summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx p).of_norm

/-- Absolute summability of weighted cubic generalized Fibonacci products on the disc
`|x| < Real.goldenRatio ^ (-|b| - |d| - |f|)`. -/
theorem summable_norm_pow_mul_genFib_mul_genFib_mul_genFib {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K) (a b c d e f : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d| - |f|)) :
    Summable (fun k : ℕ ↦
      ‖x ^ k * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) * K (e + f * (k : ℤ))‖) := by
  obtain ⟨CGH, _, hCGH⟩ := exists_abs_quad_prod_le hG hH a b c d
  obtain ⟨CK, _, hCK⟩ := hK.exists_abs_add_mul_le e f
  let r : ℝ := |x| * Real.goldenRatio ^ (|b| + |d| + |f|)
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg x) (zpow_nonneg Real.goldenRatio_pos.le _)
  have hr1 : r < 1 := by
    refine abs_mul_goldenRatio_lt_one ?_
    rw [show -(|b| + |d| + |f|) = -|b| - |d| - |f| by ring]
    exact hx
  have hsum_r : Summable (fun k : ℕ ↦ (CGH * CK) * ((k : ℝ) ^ 0 * r ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 0
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)).mul_left (CGH * CK)
  refine Summable.of_norm_bounded hsum_r fun k ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, mul_assoc (x ^ k), abs_mul, abs_mul,
    abs_pow, pow_zero, one_mul]
  have hpow : (Real.goldenRatio ^ (|b| + |d| + |f|)) ^ k =
      (Real.goldenRatio ^ (|b| + |d|)) ^ k * (Real.goldenRatio ^ |f|) ^ k := by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, mul_pow]
  calc
    |x| ^ k * |G (a + b * (k : ℤ)) * H (c + d * (k : ℤ))| * |K (e + f * (k : ℤ))|
        ≤ |x| ^ k * (CGH * (Real.goldenRatio ^ (|b| + |d|)) ^ k) *
            (CK * (Real.goldenRatio ^ |f|) ^ k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hCGH k) (by positivity)) (hCK k)
        (abs_nonneg _) (by positivity)
    _ = CGH * CK * r ^ k := by simp only [r, mul_pow, hpow]; ring

/-- Unconditional summability of weighted cubic generalized Fibonacci products on the disc
`|x| < Real.goldenRatio ^ (-|b| - |d| - |f|)`. -/
theorem summable_pow_mul_genFib_mul_genFib_mul_genFib {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K) (a b c d e f : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d| - |f|)) :
    Summable (fun k : ℕ ↦
      x ^ k * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) * K (e + f * (k : ℤ))) :=
  (summable_norm_pow_mul_genFib_mul_genFib_mul_genFib hG hH hK a b c d e f hx).of_norm

/-! ### Private Limit Helpers -/

private lemma hasSum_of_tendsto_partial_sum {f : ℕ → ℝ} {L : ℝ}
    (hnorm : Summable fun k : ℕ ↦ ‖f k‖)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k)
      Filter.atTop (nhds L)) : HasSum f L :=
  (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr
    ((Filter.tendsto_add_atTop_iff_nat 1).mp hlim)

private lemma tendsto_poly5_mul_pow_quadQ2 {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-|b| - |d|))
    (c₅ c₄ c₃ c₂ c₁ c₀ : ℝ) (j v : ℕ) (w : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦
      (c₅ * (n : ℝ) ^ 5 + c₄ * (n : ℝ) ^ 4 + c₃ * (n : ℝ) ^ 3 +
        c₂ * (n : ℝ) ^ 2 + c₁ * (n : ℝ) + c₀) *
        x ^ (n + j) * quadQ2 G H a b c d x v ((n : ℤ) + w))
      Filter.atTop (nhds 0) := by
  have ht (p : ℕ) (cp : ℝ) : Filter.Tendsto
      (fun n : ℕ ↦ cp * x ^ j * (x ^ n * (n : ℝ) ^ p * quadQ2 G H a b c d x v ((n : ℤ) + w)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_mul_quadQ2 hG hH a b c d hx p v w).const_mul (cp * x ^ j)
  have hsum := (((((ht 5 c₅).add (ht 4 c₄)).add (ht 3 c₃)).add (ht 2 c₂)).add (ht 1 c₁)).add
    (ht 0 c₀)
  simp only [add_zero, pow_one, pow_zero, mul_one] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [pow_add]
  ring

private lemma tendsto_pow_succ_mul_quad_prod {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) (m : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
      m * x ^ (n + 1) * G (a + b * (n : ℤ)) * H (c + d * (n : ℤ)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto
      (fun n : ℕ ↦ x ^ n * (n : ℝ) ^ 0 * G (a + b * (n : ℤ)) * H (c + d * (n : ℤ)))
      Filter.atTop (nhds 0) :=
    (summable_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx 0).tendsto_atTop_zero
  simpa only [pow_zero, mul_one, pow_succ, mul_zero] using
    (h0.const_mul (m * x)).congr fun n ↦ by ring

private lemma tendsto_pow_succ_mul_cubic_prod {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (a b c d e f : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-|b| - |d| - |f|)) (m : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
      m * x ^ (n + 1) * G (a + b * (n : ℤ)) * H (c + d * (n : ℤ)) * K (e + f * (n : ℤ)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto
      (fun n : ℕ ↦ x ^ n * G (a + b * (n : ℤ)) * H (c + d * (n : ℤ)) * K (e + f * (n : ℤ)))
      Filter.atTop (nhds 0) :=
    (summable_pow_mul_genFib_mul_genFib_mul_genFib hG hH hK a b c d e f hx).tendsto_atTop_zero
  simpa only [pow_succ, mul_zero] using (h0.const_mul (m * x)).congr fun n ↦ by ring

/-! ### Six General Quadratic Generating Functions -/

/-- General weighted quadratic generating function of polynomial degree `0` in `HasSum` form:
`∑' k, x^k * G (a + b * k) * H (c + d * k) = quadQ2 G H a b c d x 1 0` for
`|x| < Real.goldenRatio ^ (-|b| - |d|)`. -/
theorem hasSum_pow_mul_genFib_mul_genFib {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    HasSum (fun k : ℕ ↦ x ^ k * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)))
      (quadQ2 G H a b c d x 1 0) := by
  have hnorm : Summable fun k : ℕ ↦ ‖x ^ k * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ))‖ := by
    simpa only [pow_zero, mul_one] using
      summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx 0
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hd1 := quadDelta1_ne_zero_of_abs_lt b d hx
  have hd2 := quadDelta2_ne_zero_of_abs_lt b d hx
  have ht := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 0 (-1) 1 1 1
  have hlim : Filter.Tendsto (fun n : ℕ ↦
      -x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) + quadQ2 G H a b c d x 1 0)
      Filter.atTop (nhds (quadQ2 G H a b c d x 1 0)) := by
    simpa only [zero_add] using (ht.congr fun n ↦ by ring).add tendsto_const_nhds
  exact hlim.congr fun n ↦ (sum_pow_mul_genFib_mul_genFib hG hH a b c d hd1 hd2 n).symm

/-- General weighted quadratic generating function of polynomial degree `0` in `tsum` form. -/
theorem tsum_pow_mul_genFib_mul_genFib {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    ∑' k : ℕ, x ^ k * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      quadQ2 G H a b c d x 1 0 :=
  (hasSum_pow_mul_genFib_mul_genFib hG hH a b c d hx).tsum_eq

/-- General weighted quadratic generating function of polynomial degree `1` in `HasSum` form:
`∑' k, x^k * k * G (a + b * k) * H (c + d * k) = x * quadQ2 G H a b c d x 2 1` for
`|x| < Real.goldenRatio ^ (-|b| - |d|)`. -/
theorem hasSum_pow_mul_nat_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    HasSum (fun k : ℕ ↦ x ^ k * (k : ℝ) * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)))
      (x * quadQ2 G H a b c d x 2 1) := by
  have hnorm : Summable fun k : ℕ ↦
      ‖x ^ k * (k : ℝ) * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ))‖ := by
    simpa only [pow_one] using
      summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx 1
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hd1 := quadDelta1_ne_zero_of_abs_lt b d hx
  have hd2 := quadDelta2_ne_zero_of_abs_lt b d hx
  have ht1 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 (-1) (-1) 1 1 1
  have ht2 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 0 1 2 2 2
  have hlim : Filter.Tendsto (fun n : ℕ ↦
      -((n : ℝ) + 1) * x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) -
        (x ^ (n + 2) * quadQ2 G H a b c d x 2 ((n : ℤ) + 2) - x * quadQ2 G H a b c d x 2 1))
      Filter.atTop (nhds (x * quadQ2 G H a b c d x 2 1)) := by
    simpa only [sub_zero, zero_sub, neg_neg] using
      (ht1.congr fun n ↦ by ring).sub ((ht2.congr fun n ↦ by ring).sub tendsto_const_nhds)
  exact hlim.congr fun n ↦ (sum_pow_mul_nat_mul_genFib_mul_genFib hG hH a b c d hd1 hd2 n).symm

/-- General weighted quadratic generating function of polynomial degree `1` in `tsum` form. -/
theorem tsum_pow_mul_nat_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    ∑' k : ℕ, x ^ k * (k : ℝ) * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      x * quadQ2 G H a b c d x 2 1 :=
  (hasSum_pow_mul_nat_mul_genFib_mul_genFib hG hH a b c d hx).tsum_eq

/-- General weighted quadratic generating function of polynomial degree `2` in `HasSum` form. -/
theorem hasSum_pow_mul_nat_sq_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    HasSum (fun k : ℕ ↦ x ^ k * (k : ℝ) ^ 2 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)))
      (x * quadQ2 G H a b c d x 2 1 + 2 * x ^ 2 * quadQ2 G H a b c d x 3 2) := by
  refine hasSum_of_tendsto_partial_sum
    (summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx 2) ?_
  have hd1 := quadDelta1_ne_zero_of_abs_lt b d hx
  have hd2 := quadDelta2_ne_zero_of_abs_lt b d hx
  have ht1 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 (-1) (-2) (-1) 1 1 1
  have ht2 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 2 3 2 2 2
  have ht3 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 0 1 3 3 3
  have hcomb := (ht1.sub (ht2.sub (tendsto_const_nhds (x := x * quadQ2 G H a b c d x 2 1)))).sub
    ((ht3.sub (tendsto_const_nhds (x := x ^ 2 * quadQ2 G H a b c d x 3 2))).const_mul 2)
  rw [show x * quadQ2 G H a b c d x 2 1 + 2 * x ^ 2 * quadQ2 G H a b c d x 3 2 =
      0 - (0 - x * quadQ2 G H a b c d x 2 1) - 2 * (0 - x ^ 2 * quadQ2 G H a b c d x 3 2)
    by ring]
  exact hcomb.congr fun n ↦ by
    rw [sum_pow_mul_nat_sq_mul_genFib_mul_genFib hG hH a b c d hd1 hd2 n]; ring

/-- General weighted quadratic generating function of polynomial degree `2` in `tsum` form. -/
theorem tsum_pow_mul_nat_sq_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    ∑' k : ℕ, x ^ k * (k : ℝ) ^ 2 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      x * quadQ2 G H a b c d x 2 1 + 2 * x ^ 2 * quadQ2 G H a b c d x 3 2 :=
  (hasSum_pow_mul_nat_sq_mul_genFib_mul_genFib hG hH a b c d hx).tsum_eq

/-- General weighted quadratic generating function of polynomial degree `3` in `HasSum` form. -/
theorem hasSum_pow_mul_nat_cube_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    HasSum (fun k : ℕ ↦ x ^ k * (k : ℝ) ^ 3 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)))
      (x * quadQ2 G H a b c d x 2 1 + 6 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
        6 * x ^ 3 * quadQ2 G H a b c d x 4 3) := by
  refine hasSum_of_tendsto_partial_sum
    (summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx 3) ?_
  have hd1 := quadDelta1_ne_zero_of_abs_lt b d hx
  have hd2 := quadDelta2_ne_zero_of_abs_lt b d hx
  have ht1 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 (-1) (-3) (-3) (-1) 1 1 1
  have ht2 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 3 9 7 2 2 2
  have ht3 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 1 2 3 3 3
  have ht4 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 0 1 4 4 4
  have hcomb := ((ht1.sub (ht2.sub (tendsto_const_nhds (x := x * quadQ2 G H a b c d x 2 1)))).sub
    ((ht3.sub (tendsto_const_nhds (x := x ^ 2 * quadQ2 G H a b c d x 3 2))).const_mul 6)).sub
    ((ht4.sub (tendsto_const_nhds (x := x ^ 3 * quadQ2 G H a b c d x 4 3))).const_mul 6)
  rw [show x * quadQ2 G H a b c d x 2 1 + 6 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
      6 * x ^ 3 * quadQ2 G H a b c d x 4 3 =
      0 - (0 - x * quadQ2 G H a b c d x 2 1) - 6 * (0 - x ^ 2 * quadQ2 G H a b c d x 3 2) -
      6 * (0 - x ^ 3 * quadQ2 G H a b c d x 4 3) by ring]
  exact hcomb.congr fun n ↦ by
    rw [sum_pow_mul_nat_cube_mul_genFib_mul_genFib hG hH a b c d hd1 hd2 n]; ring

/-- General weighted quadratic generating function of polynomial degree `3` in `tsum` form. -/
theorem tsum_pow_mul_nat_cube_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    ∑' k : ℕ, x ^ k * (k : ℝ) ^ 3 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      x * quadQ2 G H a b c d x 2 1 + 6 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
        6 * x ^ 3 * quadQ2 G H a b c d x 4 3 :=
  (hasSum_pow_mul_nat_cube_mul_genFib_mul_genFib hG hH a b c d hx).tsum_eq

/-- General weighted quadratic generating function of polynomial degree `4` in `HasSum` form. -/
theorem hasSum_pow_mul_nat_pow_four_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    HasSum (fun k : ℕ ↦ x ^ k * (k : ℝ) ^ 4 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)))
      (x * quadQ2 G H a b c d x 2 1 + 14 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
        36 * x ^ 3 * quadQ2 G H a b c d x 4 3 + 24 * x ^ 4 * quadQ2 G H a b c d x 5 4) := by
  refine hasSum_of_tendsto_partial_sum
    (summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx 4) ?_
  have hd1 := quadDelta1_ne_zero_of_abs_lt b d hx
  have hd2 := quadDelta2_ne_zero_of_abs_lt b d hx
  have ht1 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 (-1) (-4) (-6) (-4) (-1) 1 1 1
  have ht2 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 4 18 28 15 2 2 2
  have ht3 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 6 24 25 3 3 3
  have ht4 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 2 5 4 4 4
  have ht5 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 0 1 5 5 5
  have hcomb := (((ht1.sub (ht2.sub (tendsto_const_nhds (x := x * quadQ2 G H a b c d x 2 1)))).sub
    ((ht3.sub (tendsto_const_nhds (x := 7 * x ^ 2 * quadQ2 G H a b c d x 3 2))).const_mul 2)).sub
    ((ht4.sub (tendsto_const_nhds
      (x := 3 * x ^ 3 * quadQ2 G H a b c d x 4 3))).const_mul 12)).sub
    ((ht5.sub (tendsto_const_nhds (x := x ^ 4 * quadQ2 G H a b c d x 5 4))).const_mul 24)
  rw [show x * quadQ2 G H a b c d x 2 1 + 14 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
      36 * x ^ 3 * quadQ2 G H a b c d x 4 3 + 24 * x ^ 4 * quadQ2 G H a b c d x 5 4 =
      0 - (0 - x * quadQ2 G H a b c d x 2 1) - 2 * (0 - 7 * x ^ 2 * quadQ2 G H a b c d x 3 2) -
      12 * (0 - 3 * x ^ 3 * quadQ2 G H a b c d x 4 3) -
      24 * (0 - x ^ 4 * quadQ2 G H a b c d x 5 4) by ring]
  exact hcomb.congr fun n ↦ by
    rw [sum_pow_mul_nat_pow_four_mul_genFib_mul_genFib hG hH a b c d hd1 hd2 n]; ring

/-- General weighted quadratic generating function of polynomial degree `4` in `tsum` form. -/
theorem tsum_pow_mul_nat_pow_four_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    ∑' k : ℕ, x ^ k * (k : ℝ) ^ 4 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      x * quadQ2 G H a b c d x 2 1 + 14 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
        36 * x ^ 3 * quadQ2 G H a b c d x 4 3 + 24 * x ^ 4 * quadQ2 G H a b c d x 5 4 :=
  (hasSum_pow_mul_nat_pow_four_mul_genFib_mul_genFib hG hH a b c d hx).tsum_eq

/-- General weighted quadratic generating function of polynomial degree `5` in `HasSum` form. -/
theorem hasSum_pow_mul_nat_pow_five_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    HasSum (fun k : ℕ ↦ x ^ k * (k : ℝ) ^ 5 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)))
      (x * quadQ2 G H a b c d x 2 1 + 30 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
        150 * x ^ 3 * quadQ2 G H a b c d x 4 3 + 240 * x ^ 4 * quadQ2 G H a b c d x 5 4 +
        120 * x ^ 5 * quadQ2 G H a b c d x 6 5) := by
  refine hasSum_of_tendsto_partial_sum
    (summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH a b c d hx 5) ?_
  have hd1 := quadDelta1_ne_zero_of_abs_lt b d hx
  have hd2 := quadDelta2_ne_zero_of_abs_lt b d hx
  have ht1 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx (-1) (-5) (-10) (-10) (-5) (-1) 1 1 1
  have ht2 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 5 30 70 75 31 2 2 2
  have ht3 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 2 12 25 18 3 3 3
  have ht4 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 2 10 13 4 4 4
  have ht5 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 1 3 5 5 5
  have ht6 := tendsto_poly5_mul_pow_quadQ2 hG hH a b c d hx 0 0 0 0 0 1 6 6 6
  have hcomb := ((((ht1.sub
    (ht2.sub (tendsto_const_nhds (x := x * quadQ2 G H a b c d x 2 1)))).sub
    ((ht3.sub (tendsto_const_nhds (x := 3 * x ^ 2 * quadQ2 G H a b c d x 3 2))).const_mul 10)).sub
    ((ht4.sub (tendsto_const_nhds (x := 5 * x ^ 3 * quadQ2 G H a b c d x 4 3))).const_mul 30)).sub
    ((ht5.sub
      (tendsto_const_nhds (x := 2 * x ^ 4 * quadQ2 G H a b c d x 5 4))).const_mul 120)).sub
    ((ht6.sub (tendsto_const_nhds (x := x ^ 5 * quadQ2 G H a b c d x 6 5))).const_mul 120)
  rw [show x * quadQ2 G H a b c d x 2 1 + 30 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
      150 * x ^ 3 * quadQ2 G H a b c d x 4 3 + 240 * x ^ 4 * quadQ2 G H a b c d x 5 4 +
      120 * x ^ 5 * quadQ2 G H a b c d x 6 5 =
      0 - (0 - x * quadQ2 G H a b c d x 2 1) - 10 * (0 - 3 * x ^ 2 * quadQ2 G H a b c d x 3 2) -
      30 * (0 - 5 * x ^ 3 * quadQ2 G H a b c d x 4 3) -
      120 * (0 - 2 * x ^ 4 * quadQ2 G H a b c d x 5 4) -
      120 * (0 - x ^ 5 * quadQ2 G H a b c d x 6 5) by ring]
  exact hcomb.congr fun n ↦ by
    rw [sum_pow_mul_nat_pow_five_mul_genFib_mul_genFib hG hH a b c d hd1 hd2 n]; ring

/-- General weighted quadratic generating function of polynomial degree `5` in `tsum` form. -/
theorem tsum_pow_mul_nat_pow_five_mul_genFib_mul_genFib {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : ℝ}
    (hx : |x| < Real.goldenRatio ^ (-|b| - |d|)) :
    ∑' k : ℕ, x ^ k * (k : ℝ) ^ 5 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      x * quadQ2 G H a b c d x 2 1 + 30 * x ^ 2 * quadQ2 G H a b c d x 3 2 +
        150 * x ^ 3 * quadQ2 G H a b c d x 4 3 + 240 * x ^ 4 * quadQ2 G H a b c d x 5 4 +
        120 * x ^ 5 * quadQ2 G H a b c d x 6 5 :=
  (hasSum_pow_mul_nat_pow_five_mul_genFib_mul_genFib hG hH a b c d hx).tsum_eq

/-! ### Two `b = 1, d = ±1` Quadratic Generating Functions -/

/-- Explicit quadratic generating function for `b = 1, d = 1` in `HasSum` form on the disc
`|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem hasSum_pow_mul_genFib_add_one {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (p q : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) :
    HasSum (fun k : ℕ ↦ x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)))
      (1 / (1 - 3 * x + x ^ 2) * (G p * H q - x * G (p - 1) * H (q - 1)) -
        x / ((1 + x) * (1 - 3 * x + x ^ 2)) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))) := by
  have hxbd : |x| < Real.goldenRatio ^ (-|(1 : ℤ)| - |(1 : ℤ)|) := by simpa using hx
  have hnorm : Summable fun k : ℕ ↦ ‖x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ))‖ := by
    simpa only [one_mul, pow_zero, mul_one] using
      summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH p 1 q 1 hxbd 0
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hxne : x ≠ -1 := fun h ↦
    one_add_ne_zero_of_abs_lt_goldenRatio_neg_two hx (by rw [h]; ring)
  have hΔ := one_sub_three_mul_add_sq_ne_zero_of_abs_lt hx
  have ht1 : Filter.Tendsto (fun n : ℕ ↦
      1 / (1 - 3 * x + x ^ 2) *
        (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        G p * H q - x * G (p - 1) * H (q - 1)))
      Filter.atTop (nhds (1 / (1 - 3 * x + x ^ 2) * (G p * H q - x * G (p - 1) * H (q - 1)))) := by
    have ha := tendsto_pow_succ_mul_quad_prod hG hH p 1 q 1 hxbd x
    have hb := tendsto_pow_succ_mul_quad_prod hG hH (p + 1) 1 (q + 1) 1 hxbd 1
    have hpow := (((ha.sub hb).add (tendsto_const_nhds (x := G p * H q))).sub
      (tendsto_const_nhds (x := x * G (p - 1) * H (q - 1)))).const_mul (1 / (1 - 3 * x + x ^ 2))
    simp only [sub_zero, zero_add] at hpow
    exact hpow.congr fun n ↦ by
      simp only [one_mul, show p + (n : ℤ) + 1 = p + 1 + 1 * (n : ℤ) by ring,
        show q + (n : ℤ) + 1 = q + 1 + 1 * (n : ℤ) by ring]
      ring
  have hx1 : |-x| < 1 := by
    rw [abs_neg]
    exact abs_lt_one_of_abs_lt_goldenRatio_neg (by norm_num) hx
  have hneg : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * x ^ (n + 1)) Filter.atTop (nhds 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx1).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_def, ← mul_pow, neg_one_mul]
  have ht2 : Filter.Tendsto (fun n : ℕ ↦
      x * ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) - 1) / ((1 + x) * (1 - 3 * x + x ^ 2)) *
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)))
      Filter.atTop (nhds (-(x / ((1 + x) * (1 - 3 * x + x ^ 2)) *
        (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1))))) := by
    have hlim := (((((hneg.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul x).div_const
      ((1 + x) * (1 - 3 * x + x ^ 2)))).mul_const
      (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)))
    simpa only [zero_sub, mul_neg_one, neg_div, neg_mul] using hlim
  have hsum := ht1.add ht2
  rw [← sub_eq_add_neg] at hsum
  exact hsum.congr fun n ↦ by
    simpa only [one_mul] using (sum_pow_mul_genFib_add_one hG hH p q hxne hΔ n).symm

/-- Explicit quadratic generating function for `b = 1, d = 1` in `tsum` form on the disc
`|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem tsum_pow_mul_genFib_add_one {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (p q : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) :
    ∑' k : ℕ, x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / (1 - 3 * x + x ^ 2) * (G p * H q - x * G (p - 1) * H (q - 1)) -
        x / ((1 + x) * (1 - 3 * x + x ^ 2)) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) :=
  (hasSum_pow_mul_genFib_add_one hG hH p q hx).tsum_eq

/-- Explicit quadratic generating function for `b = 1, d = -1` in `HasSum` form on the disc
`|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem hasSum_pow_mul_genFib_add_sub_one {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (p q : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) :
    HasSum (fun k : ℕ ↦ x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)))
      (1 / (1 + 3 * x + x ^ 2) * (G p * H q - x * G (p - 1) * H (q + 1)) +
        x / ((1 - x) * (1 + 3 * x + x ^ 2)) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1))) := by
  have hxbd : |x| < Real.goldenRatio ^ (-|(1 : ℤ)| - |(-1 : ℤ)|) := by simpa using hx
  have hnorm : Summable fun k : ℕ ↦ ‖x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ))‖ := by
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg, pow_zero, mul_one] using
      summable_norm_pow_mul_nat_pow_mul_genFib_mul_genFib hG hH p 1 q (-1) hxbd 0
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hxne : x ≠ 1 := fun h ↦
    one_sub_ne_zero_of_abs_lt_goldenRatio_neg_two hx (by rw [h]; ring)
  have hΔ := one_add_three_mul_add_sq_ne_zero_of_abs_lt hx
  have ht1 : Filter.Tendsto (fun n : ℕ ↦
      1 / (1 + 3 * x + x ^ 2) *
        (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
          G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) +
        G p * H q - x * G (p - 1) * H (q + 1)))
      Filter.atTop (nhds (1 / (1 + 3 * x + x ^ 2) * (G p * H q - x * G (p - 1) * H (q + 1)))) := by
    have ha := tendsto_pow_succ_mul_quad_prod hG hH p 1 q (-1) hxbd x
    have hb := tendsto_pow_succ_mul_quad_prod hG hH (p + 1) 1 (q - 1) (-1) hxbd 1
    have hpow := (((ha.sub hb).add (tendsto_const_nhds (x := G p * H q))).sub
      (tendsto_const_nhds (x := x * G (p - 1) * H (q + 1)))).const_mul (1 / (1 + 3 * x + x ^ 2))
    simp only [sub_zero, zero_add] at hpow
    exact hpow.congr fun n ↦ by
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg,
        show p + (n : ℤ) + 1 = p + 1 + (n : ℤ) by ring,
        show q - (n : ℤ) - 1 = q - 1 - (n : ℤ) by ring]
      ring
  have hx1 : |x| < 1 := abs_lt_one_of_abs_lt_goldenRatio_neg (by norm_num) hx
  have hpowx : Filter.Tendsto (fun n : ℕ ↦ x ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx1).comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 : Filter.Tendsto (fun n : ℕ ↦
      x * (x ^ (n + 1) - 1) / ((1 - x) * (1 + 3 * x + x ^ 2)) *
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)))
      Filter.atTop (nhds (-(x / ((1 - x) * (1 + 3 * x + x ^ 2)) *
        (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1))))) := by
    have hlim := (((((hpowx.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul x).div_const
      ((1 - x) * (1 + 3 * x + x ^ 2)))).mul_const
      (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)))
    simpa only [zero_sub, mul_neg_one, neg_div, neg_mul] using hlim
  have hsum := ht1.sub ht2
  rw [sub_neg_eq_add] at hsum
  exact hsum.congr fun n ↦ by
    simpa only [one_mul, sub_eq_add_neg, neg_one_mul] using
      (sum_pow_mul_genFib_add_sub_one hG hH p q hxne hΔ n).symm

/-- Explicit quadratic generating function for `b = 1, d = -1` in `tsum` form on the disc
`|x| < Real.goldenRatio ^ (-2 : ℤ)`. -/
theorem tsum_pow_mul_genFib_add_sub_one {G H : ℤ → ℝ} (hG : IsGenFib G) (hH : IsGenFib H)
    (p q : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-2 : ℤ)) :
    ∑' k : ℕ, x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / (1 + 3 * x + x ^ 2) * (G p * H q - x * G (p - 1) * H (q + 1)) +
        x / ((1 - x) * (1 + 3 * x + x ^ 2)) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) :=
  (hasSum_pow_mul_genFib_add_sub_one hG hH p q hx).tsum_eq

/-! ### Four Cubic Generating Functions -/

/-- Weighted cubic generating function with parallel shifts `G (p + k) * H (q + k) * K (r + k)`
in `HasSum` form on the disc `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem hasSum_weighted_cubic_add_add_add {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) :
    HasSum (fun k : ℕ ↦ x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) * K (r + (k : ℤ)))
      (-1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ 2 * (x + 3) * G (p - 1) * H (q - 1) * K (r - 1) +
          (3 * x - 1) * G p * H q * K r +
          x ^ 2 * G (p - 2) * H (q - 2) * K (r - 2) -
          x * G (p + 1) * H (q + 1) * K (r + 1))) := by
  have hxbd : |x| < Real.goldenRatio ^ (-|(1 : ℤ)| - |(1 : ℤ)| - |(1 : ℤ)|) := by simpa using hx
  have hnorm : Summable fun k : ℕ ↦
      ‖x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) * K (r + (k : ℤ))‖ := by
    simpa only [one_mul] using
      summable_norm_pow_mul_genFib_mul_genFib_mul_genFib hG hH hK p 1 q 1 r 1 hxbd
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hden : (1 + x - x ^ 2) * (1 - 4 * x - x ^ 2) ≠ 0 :=
    mul_ne_zero (one_add_sub_sq_ne_zero_of_abs_lt hx) (one_sub_four_sub_sq_ne_zero_of_abs_lt hx)
  have ht1 := tendsto_pow_succ_mul_cubic_prod hG hH hK p 1 q 1 r 1 hxbd (x ^ 2 * (x + 3))
  have ht2 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 1) 1 (q + 1) 1 (r + 1) 1 hxbd
    (3 * x - 1)
  have ht3 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p - 1) 1 (q - 1) 1 (r - 1) 1 hxbd (x ^ 2)
  have ht4 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 2) 1 (q + 2) 1 (r + 2) 1 hxbd x
  have htail : Filter.Tendsto (fun n : ℕ ↦
      x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + (n : ℤ)) * H (q + (n : ℤ)) * K (r + (n : ℤ)) +
        (3 * x - 1) * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) * K (r + (n : ℤ) + 1) +
        x ^ 2 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) * K (r + (n : ℤ) - 1) -
        x * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2) * K (r + (n : ℤ) + 2)))
      Filter.atTop (nhds 0) := by
    have h := ((ht1.add ht2).add ht3).sub ht4
    simp only [add_zero, sub_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [one_mul, show p + 1 + (n : ℤ) = p + (n : ℤ) + 1 by ring,
      show q + 1 + (n : ℤ) = q + (n : ℤ) + 1 by ring,
      show r + 1 + (n : ℤ) = r + (n : ℤ) + 1 by ring,
      show p - 1 + (n : ℤ) = p + (n : ℤ) - 1 by ring,
      show q - 1 + (n : ℤ) = q + (n : ℤ) - 1 by ring,
      show r - 1 + (n : ℤ) = r + (n : ℤ) - 1 by ring,
      show p + 2 + (n : ℤ) = p + (n : ℤ) + 2 by ring,
      show q + 2 + (n : ℤ) = q + (n : ℤ) + 2 by ring,
      show r + 2 + (n : ℤ) = r + (n : ℤ) + 2 by ring]
    ring
  let C : ℝ := x ^ 2 * (x + 3) * G (p - 1) * H (q - 1) * K (r - 1) +
    (3 * x - 1) * G p * H q * K r + x ^ 2 * G (p - 2) * H (q - 2) * K (r - 2) -
    x * G (p + 1) * H (q + 1) * K (r + 1)
  have hlim := (htail.sub (tendsto_const_nhds (x := C))).const_mul
    (1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)))
  rw [show -1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) * C =
      1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) * (0 - C) by ring]
  exact hlim.congr fun n ↦ by
    rw [sum_weighted_cubic_add_add_add hG hH hK p q r hden n]
    simp only [C]
    ring

/-- Weighted cubic generating function with parallel shifts `G (p + k) * H (q + k) * K (r + k)`
in `tsum` form on the disc `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem tsum_weighted_cubic_add_add_add {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) :
    ∑' k : ℕ, x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) * K (r + (k : ℤ)) =
      -1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ 2 * (x + 3) * G (p - 1) * H (q - 1) * K (r - 1) +
          (3 * x - 1) * G p * H q * K r +
          x ^ 2 * G (p - 2) * H (q - 2) * K (r - 2) -
          x * G (p + 1) * H (q + 1) * K (r + 1)) :=
  (hasSum_weighted_cubic_add_add_add hG hH hK p q r hx).tsum_eq

/-- Weighted cubic generating function with mixed shifts `G (p + k) * H (q + k) * K (r - k)`
in `HasSum` form on the disc `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem hasSum_weighted_cubic_add_add_sub {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) :
    HasSum (fun k : ℕ ↦ x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) * K (r - (k : ℤ)))
      (-1 / ((1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)) *
        (x ^ 2 * (x - 3) * G (p - 1) * H (q - 1) * K (r + 1) -
          (3 * x + 1) * G p * H q * K r +
          x ^ 2 * G (p - 2) * H (q - 2) * K (r + 2) -
          x * G (p + 1) * H (q + 1) * K (r - 1))) := by
  have hxbd : |x| < Real.goldenRatio ^ (-|(1 : ℤ)| - |(1 : ℤ)| - |(-1 : ℤ)|) := by
    simpa using hx
  have hnorm : Summable fun k : ℕ ↦
      ‖x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) * K (r - (k : ℤ))‖ := by
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
      summable_norm_pow_mul_genFib_mul_genFib_mul_genFib hG hH hK p 1 q 1 r (-1) hxbd
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hden : (1 - x - x ^ 2) * (1 + 4 * x - x ^ 2) ≠ 0 :=
    mul_ne_zero (one_sub_sub_sq_ne_zero_of_abs_lt hx) (one_add_four_sub_sq_ne_zero_of_abs_lt hx)
  have ht1 := tendsto_pow_succ_mul_cubic_prod hG hH hK p 1 q 1 r (-1) hxbd (x ^ 2 * (x - 3))
  have ht2 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 1) 1 (q + 1) 1 (r - 1) (-1) hxbd
    (3 * x + 1)
  have ht3 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p - 1) 1 (q - 1) 1 (r + 1) (-1) hxbd
    (x ^ 2)
  have ht4 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 2) 1 (q + 2) 1 (r - 2) (-1) hxbd x
  have htail : Filter.Tendsto (fun n : ℕ ↦
      x ^ (n + 1) * (x ^ 2 * (x - 3) * G (p + (n : ℤ)) * H (q + (n : ℤ)) * K (r - (n : ℤ)) -
        (3 * x + 1) * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) * K (r - (n : ℤ) - 1) +
        x ^ 2 * G (p + (n : ℤ) - 1) * H (q + (n : ℤ) - 1) * K (r - (n : ℤ) + 1) -
        x * G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2) * K (r - (n : ℤ) - 2)))
      Filter.atTop (nhds 0) := by
    have h := ((ht1.sub ht2).add ht3).sub ht4
    simp only [sub_zero, add_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [one_mul, neg_one_mul, show r + -(n : ℤ) = r - (n : ℤ) by ring,
      show p + 1 + (n : ℤ) = p + (n : ℤ) + 1 by ring,
      show q + 1 + (n : ℤ) = q + (n : ℤ) + 1 by ring,
      show r - 1 + -(n : ℤ) = r - (n : ℤ) - 1 by ring,
      show p - 1 + (n : ℤ) = p + (n : ℤ) - 1 by ring,
      show q - 1 + (n : ℤ) = q + (n : ℤ) - 1 by ring,
      show r + 1 + -(n : ℤ) = r - (n : ℤ) + 1 by ring,
      show p + 2 + (n : ℤ) = p + (n : ℤ) + 2 by ring,
      show q + 2 + (n : ℤ) = q + (n : ℤ) + 2 by ring,
      show r - 2 + -(n : ℤ) = r - (n : ℤ) - 2 by ring]
    ring
  let C : ℝ := x ^ 2 * (x - 3) * G (p - 1) * H (q - 1) * K (r + 1) -
    (3 * x + 1) * G p * H q * K r + x ^ 2 * G (p - 2) * H (q - 2) * K (r + 2) -
    x * G (p + 1) * H (q + 1) * K (r - 1)
  have hlim := (htail.sub (tendsto_const_nhds (x := C))).const_mul
    (1 / ((1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)))
  rw [show -1 / ((1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)) * C =
      1 / ((1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)) * (0 - C) by ring]
  exact hlim.congr fun n ↦ by
    rw [sum_weighted_cubic_add_add_sub hG hH hK p q r hden n]
    simp only [C]
    ring

/-- Weighted cubic generating function with mixed shifts `G (p + k) * H (q + k) * K (r - k)`
in `tsum` form on the disc `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem tsum_weighted_cubic_add_add_sub {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) :
    ∑' k : ℕ, x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) * K (r - (k : ℤ)) =
      -1 / ((1 - x - x ^ 2) * (1 + 4 * x - x ^ 2)) *
        (x ^ 2 * (x - 3) * G (p - 1) * H (q - 1) * K (r + 1) -
          (3 * x + 1) * G p * H q * K r +
          x ^ 2 * G (p - 2) * H (q - 2) * K (r + 2) -
          x * G (p + 1) * H (q + 1) * K (r - 1)) :=
  (hasSum_weighted_cubic_add_add_sub hG hH hK p q r hx).tsum_eq

/-- Weighted cubic generating function with mixed shifts `G (p + k) * H (q - k) * K (r - k)`
in `HasSum` form on the disc `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem hasSum_weighted_cubic_add_sub_sub {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) :
    HasSum (fun k : ℕ ↦ x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) * K (r - (k : ℤ)))
      (-1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ 2 * (x + 3) * G (p - 1) * H (q + 1) * K (r + 1) +
          (3 * x - 1) * G p * H q * K r +
          x ^ 2 * G (p - 2) * H (q + 2) * K (r + 2) -
          x * G (p + 1) * H (q - 1) * K (r - 1))) := by
  have hxbd : |x| < Real.goldenRatio ^ (-|(1 : ℤ)| - |(-1 : ℤ)| - |(-1 : ℤ)|) := by
    simpa using hx
  have hnorm : Summable fun k : ℕ ↦
      ‖x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) * K (r - (k : ℤ))‖ := by
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
      summable_norm_pow_mul_genFib_mul_genFib_mul_genFib hG hH hK p 1 q (-1) r (-1) hxbd
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hden : (1 + x - x ^ 2) * (1 - 4 * x - x ^ 2) ≠ 0 :=
    mul_ne_zero (one_add_sub_sq_ne_zero_of_abs_lt hx) (one_sub_four_sub_sq_ne_zero_of_abs_lt hx)
  have ht1 := tendsto_pow_succ_mul_cubic_prod hG hH hK p 1 q (-1) r (-1) hxbd (x ^ 2 * (x + 3))
  have ht2 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 1) 1 (q - 1) (-1) (r - 1) (-1) hxbd
    (3 * x - 1)
  have ht3 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p - 1) 1 (q + 1) (-1) (r + 1) (-1) hxbd
    (x ^ 2)
  have ht4 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 2) 1 (q - 2) (-1) (r - 2) (-1) hxbd x
  have htail : Filter.Tendsto (fun n : ℕ ↦
      x ^ (n + 1) * (x ^ 2 * (x + 3) * G (p + (n : ℤ)) * H (q - (n : ℤ)) * K (r - (n : ℤ)) +
        (3 * x - 1) * G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1) * K (r - (n : ℤ) - 1) +
        x ^ 2 * G (p + (n : ℤ) - 1) * H (q - (n : ℤ) + 1) * K (r - (n : ℤ) + 1) -
        x * G (p + (n : ℤ) + 2) * H (q - (n : ℤ) - 2) * K (r - (n : ℤ) - 2)))
      Filter.atTop (nhds 0) := by
    have h := ((ht1.add ht2).add ht3).sub ht4
    simp only [add_zero, sub_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [one_mul, neg_one_mul, show q + -(n : ℤ) = q - (n : ℤ) by ring,
      show r + -(n : ℤ) = r - (n : ℤ) by ring,
      show p + 1 + (n : ℤ) = p + (n : ℤ) + 1 by ring,
      show q - 1 + -(n : ℤ) = q - (n : ℤ) - 1 by ring,
      show r - 1 + -(n : ℤ) = r - (n : ℤ) - 1 by ring,
      show p - 1 + (n : ℤ) = p + (n : ℤ) - 1 by ring,
      show q + 1 + -(n : ℤ) = q - (n : ℤ) + 1 by ring,
      show r + 1 + -(n : ℤ) = r - (n : ℤ) + 1 by ring,
      show p + 2 + (n : ℤ) = p + (n : ℤ) + 2 by ring,
      show q - 2 + -(n : ℤ) = q - (n : ℤ) - 2 by ring,
      show r - 2 + -(n : ℤ) = r - (n : ℤ) - 2 by ring]
    ring
  let C : ℝ := x ^ 2 * (x + 3) * G (p - 1) * H (q + 1) * K (r + 1) +
    (3 * x - 1) * G p * H q * K r + x ^ 2 * G (p - 2) * H (q + 2) * K (r + 2) -
    x * G (p + 1) * H (q - 1) * K (r - 1)
  have hlim := (htail.sub (tendsto_const_nhds (x := C))).const_mul
    (1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)))
  rw [show -1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) * C =
      1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) * (0 - C) by ring]
  exact hlim.congr fun n ↦ by
    rw [sum_weighted_cubic_add_sub_sub hG hH hK p q r hden n]
    simp only [C]
    ring

/-- Weighted cubic generating function with mixed shifts `G (p + k) * H (q - k) * K (r - k)`
in `tsum` form on the disc `|x| < Real.goldenRatio ^ (-3 : ℤ)`. -/
theorem tsum_weighted_cubic_add_sub_sub {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-3 : ℤ)) :
    ∑' k : ℕ, x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) * K (r - (k : ℤ)) =
      -1 / ((1 + x - x ^ 2) * (1 - 4 * x - x ^ 2)) *
        (x ^ 2 * (x + 3) * G (p - 1) * H (q + 1) * K (r + 1) +
          (3 * x - 1) * G p * H q * K r +
          x ^ 2 * G (p - 2) * H (q + 2) * K (r + 2) -
          x * G (p + 1) * H (q - 1) * K (r - 1)) :=
  (hasSum_weighted_cubic_add_sub_sub hG hH hK p q r hx).tsum_eq

/-- Weighted cubic generating function with double-step shifts
`G (p + 2 * k) * H (q + 2 * k) * K (r + 2 * k)` in `HasSum` form on the disc
`|x| < Real.goldenRatio ^ (-6 : ℤ)`. -/
theorem hasSum_weighted_cubic_two_mul {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-6 : ℤ)) :
    HasSum (fun k : ℕ ↦
        x ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) * K (r + 2 * (k : ℤ)))
      (-1 / ((1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)) *
        (x ^ 2 * (x - 21) * G (p - 2) * H (q - 2) * K (r - 2) +
          (21 * x - 1) * G p * H q * K r +
          x ^ 2 * G (p - 4) * H (q - 4) * K (r - 4) -
          x * G (p + 2) * H (q + 2) * K (r + 2))) := by
  have hxbd : |x| < Real.goldenRatio ^ (-|(2 : ℤ)| - |(2 : ℤ)| - |(2 : ℤ)|) := by simpa using hx
  have hnorm : Summable fun k : ℕ ↦
      ‖x ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) * K (r + 2 * (k : ℤ))‖ :=
    summable_norm_pow_mul_genFib_mul_genFib_mul_genFib hG hH hK p 2 q 2 r 2 hxbd
  refine hasSum_of_tendsto_partial_sum hnorm ?_
  have hx2 : |x| < Real.goldenRatio ^ (-2 : ℤ) :=
    hx.trans_le (zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by decide))
  have hden : (1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2) ≠ 0 :=
    mul_ne_zero (one_sub_three_mul_add_sq_ne_zero_of_abs_lt hx2)
      (one_sub_eighteen_add_sq_ne_zero_of_abs_lt hx)
  have ht1 := tendsto_pow_succ_mul_cubic_prod hG hH hK p 2 q 2 r 2 hxbd (x ^ 2 * (x - 21))
  have ht2 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 2) 2 (q + 2) 2 (r + 2) 2 hxbd
    (21 * x - 1)
  have ht3 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p - 2) 2 (q - 2) 2 (r - 2) 2 hxbd (x ^ 2)
  have ht4 := tendsto_pow_succ_mul_cubic_prod hG hH hK (p + 4) 2 (q + 4) 2 (r + 4) 2 hxbd x
  have htail : Filter.Tendsto (fun n : ℕ ↦
      x ^ (n + 1) * (x ^ 2 * (x - 21) *
          G (p + 2 * (n : ℤ)) * H (q + 2 * (n : ℤ)) * K (r + 2 * (n : ℤ)) +
        (21 * x - 1) *
          G (p + 2 * (n : ℤ) + 2) * H (q + 2 * (n : ℤ) + 2) * K (r + 2 * (n : ℤ) + 2) +
        x ^ 2 *
          G (p + 2 * (n : ℤ) - 2) * H (q + 2 * (n : ℤ) - 2) * K (r + 2 * (n : ℤ) - 2) -
        x *
          G (p + 2 * (n : ℤ) + 4) * H (q + 2 * (n : ℤ) + 4) * K (r + 2 * (n : ℤ) + 4)))
      Filter.atTop (nhds 0) := by
    have h := ((ht1.add ht2).add ht3).sub ht4
    simp only [add_zero, sub_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [show p + 2 + 2 * (n : ℤ) = p + 2 * (n : ℤ) + 2 by ring,
      show q + 2 + 2 * (n : ℤ) = q + 2 * (n : ℤ) + 2 by ring,
      show r + 2 + 2 * (n : ℤ) = r + 2 * (n : ℤ) + 2 by ring,
      show p - 2 + 2 * (n : ℤ) = p + 2 * (n : ℤ) - 2 by ring,
      show q - 2 + 2 * (n : ℤ) = q + 2 * (n : ℤ) - 2 by ring,
      show r - 2 + 2 * (n : ℤ) = r + 2 * (n : ℤ) - 2 by ring,
      show p + 4 + 2 * (n : ℤ) = p + 2 * (n : ℤ) + 4 by ring,
      show q + 4 + 2 * (n : ℤ) = q + 2 * (n : ℤ) + 4 by ring,
      show r + 4 + 2 * (n : ℤ) = r + 2 * (n : ℤ) + 4 by ring]
    ring
  let C : ℝ := x ^ 2 * (x - 21) * G (p - 2) * H (q - 2) * K (r - 2) +
    (21 * x - 1) * G p * H q * K r + x ^ 2 * G (p - 4) * H (q - 4) * K (r - 4) -
    x * G (p + 2) * H (q + 2) * K (r + 2)
  have hlim := (htail.sub (tendsto_const_nhds (x := C))).const_mul
    (1 / ((1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)))
  rw [show -1 / ((1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)) * C =
      1 / ((1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)) * (0 - C) by ring]
  exact hlim.congr fun n ↦ by
    rw [sum_weighted_cubic_two_mul hG hH hK p q r hden n]
    simp only [C]
    ring

/-- Weighted cubic generating function with double-step shifts
`G (p + 2 * k) * H (q + 2 * k) * K (r + 2 * k)` in `tsum` form on the disc
`|x| < Real.goldenRatio ^ (-6 : ℤ)`. -/
theorem tsum_weighted_cubic_two_mul {G H K : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (hK : IsGenFib K)
    (p q r : ℤ) {x : ℝ} (hx : |x| < Real.goldenRatio ^ (-6 : ℤ)) :
    ∑' k : ℕ, x ^ k * G (p + 2 * (k : ℤ)) * H (q + 2 * (k : ℤ)) * K (r + 2 * (k : ℤ)) =
      -1 / ((1 - 3 * x + x ^ 2) * (1 - 18 * x + x ^ 2)) *
        (x ^ 2 * (x - 21) * G (p - 2) * H (q - 2) * K (r - 2) +
          (21 * x - 1) * G p * H q * K r +
          x ^ 2 * G (p - 4) * H (q - 4) * K (r - 4) -
          x * G (p + 2) * H (q + 2) * K (r + 2)) :=
  (hasSum_weighted_cubic_two_mul hG hH hK p q r hx).tsum_eq

/-! ### Radius Sharpness and Non-Degenerate Benchmarks -/

/-- At the boundary point `x = Real.goldenRatio ^ (-2 : ℤ)`, the denominator `quadDelta1 1 1 x`
vanishes. -/
theorem quadDelta1_goldenRatio_neg_two :
    quadDelta1 (1 : ℤ) (1 : ℤ) (Real.goldenRatio ^ (-2 : ℤ)) = 0 := by
  rw [quadDelta1_eq_mul_goldenRatio]
  have h : Real.goldenRatio ^ ((1 : ℤ) + 1) * Real.goldenRatio ^ (-2 : ℤ) = 1 := by
    rw [← zpow_add₀ Real.goldenRatio_ne_zero]
    norm_num
  rw [h, sub_self, zero_mul]

/-- Asymptotic limit at the boundary `x = Real.goldenRatio ^ (-2 : ℤ)`:
`x ^ k * F_{k + 1} ^ 2 → Real.goldenRatio ^ 2 / 5` as `k → ∞`. -/
theorem tendsto_goldenRatio_neg_two_pow_mul_fib_sq :
    Filter.Tendsto (fun k : ℕ ↦
        (Real.goldenRatio ^ (-2 : ℤ)) ^ k * (Int.fib (1 + (k : ℤ)) : ℝ) *
          (Int.fib (1 + (k : ℤ)) : ℝ))
      Filter.atTop (nhds (Real.goldenRatio ^ 2 / 5)) := by
  have hterm : ∀ k : ℕ,
      (Real.goldenRatio ^ (-2 : ℤ)) ^ k * (Int.fib (1 + (k : ℤ)) : ℝ) *
          (Int.fib (1 + (k : ℤ)) : ℝ) =
        ((Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ k) /
          √(5 : ℝ)) ^ 2 := by
    intro k
    rw [Real.coe_intFib_eq, show (1 + (k : ℤ)) = ((k + 1 : ℕ) : ℤ) by omega]
    simp only [zpow_natCast]
    have hpow : (Real.goldenRatio ^ (-2 : ℤ)) ^ k = ((Real.goldenRatio ^ k)⁻¹) ^ 2 := by
      rw [zpow_neg, zpow_ofNat, inv_pow, ← pow_mul, mul_comm 2 k, pow_mul, inv_pow]
    have hfk : Real.goldenRatio ^ k ≠ 0 := pow_ne_zero k Real.goldenRatio_ne_zero
    have hdiv :
        (Real.goldenRatio ^ (k + 1) - Real.goldenConj ^ (k + 1)) / Real.goldenRatio ^ k =
          Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ k := by
      rw [sub_div, pow_succ', mul_div_cancel_right₀ _ hfk, pow_succ', mul_div_assoc, ← div_pow]
    rw [hpow]
    calc
      ((Real.goldenRatio ^ k)⁻¹) ^ 2 *
          ((Real.goldenRatio ^ (k + 1) - Real.goldenConj ^ (k + 1)) / √(5 : ℝ)) *
          ((Real.goldenRatio ^ (k + 1) - Real.goldenConj ^ (k + 1)) / √(5 : ℝ))
          = (((Real.goldenRatio ^ (k + 1) - Real.goldenConj ^ (k + 1)) *
              (Real.goldenRatio ^ k)⁻¹) / √(5 : ℝ)) ^ 2 := by ring
      _ = ((Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ k) /
            √(5 : ℝ)) ^ 2 := by rw [← div_eq_mul_inv, hdiv]
  have hrat : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_goldenConj_eq_inv, abs_of_pos Real.goldenRatio_pos,
      div_lt_one Real.goldenRatio_pos]
    exact (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio
  have ht : Filter.Tendsto (fun k : ℕ ↦
      ((Real.goldenRatio - Real.goldenConj * (Real.goldenConj / Real.goldenRatio) ^ k) /
        √(5 : ℝ)) ^ 2)
      Filter.atTop (nhds (((Real.goldenRatio - Real.goldenConj * 0) / √(5 : ℝ)) ^ 2)) :=
    (((tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat).const_mul Real.goldenConj)).div_const
      √(5 : ℝ)).pow 2)
  have hlim : ((Real.goldenRatio - Real.goldenConj * 0) / √(5 : ℝ)) ^ 2 =
      Real.goldenRatio ^ 2 / 5 := by
    rw [mul_zero, sub_zero, div_pow, Real.sq_sqrt (by norm_num)]
  rw [hlim] at ht
  exact ht.congr fun k ↦ (hterm k).symm

/-- Sharpness of the convergence radius `Real.goldenRatio ^ (-|b| - |d|)`: at
`x = Real.goldenRatio ^ (-2 : ℤ)`, the quadratic Fibonacci series
`∑' k, x ^ k * F_{k + 1} ^ 2` is not summable. -/
theorem not_summable_goldenRatio_neg_two_pow_mul_fib_sq :
    ¬ Summable (fun k : ℕ ↦
      (Real.goldenRatio ^ (-2 : ℤ)) ^ k * (Int.fib (1 + (k : ℤ)) : ℝ) *
        (Int.fib (1 + (k : ℤ)) : ℝ)) := by
  intro hsum
  have h0 := hsum.tendsto_atTop_zero
  have hpos : Real.goldenRatio ^ 2 / 5 ≠ 0 := by positivity
  exact hpos (tendsto_nhds_unique tendsto_goldenRatio_neg_two_pow_mul_fib_sq h0)

/-- Concrete non-degenerate evaluation of the general quadratic generating function with
`G = Int.fib`, `H = Int.lucas`, `a = c = 0`, `b = d = 1`, and `x = 1 / 4`:
`∑' k, (1 / 4) ^ k * F_k * L_k = 4 / 5`. -/
theorem tsum_inv_four_pow_mul_fib_mul_lucas_eq_four_fifths :
    ∑' k : ℕ, (1 / 4 : ℝ) ^ k * (Int.fib (k : ℤ) : ℝ) * (Int.lucas (k : ℤ) : ℝ) = 4 / 5 := by
  have hx : |(1 / 4 : ℝ)| < Real.goldenRatio ^ (-|(1 : ℤ)| - |(1 : ℤ)|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      show -|(1 : ℤ)| - |(1 : ℤ)| = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat,
      lt_inv_comm₀ (by norm_num) (pow_pos Real.goldenRatio_pos 2)]
    have hlt := Real.goldenRatio_lt_two
    nlinarith [Real.goldenRatio_pos]
  have h := tsum_pow_mul_genFib_mul_genFib
    (isGenFib_int_fib (R := ℝ)) (isGenFib_int_lucas (R := ℝ)) 0 1 0 1 hx
  simp only [zero_add, one_mul] at h
  rw [h, quadQ2_def, quadDelta1_def, quadDelta2_def, quadP2_def, quadP2_def, quadP2_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

/-- Concrete non-degenerate evaluation of the parallel-shift cubic generating function with
`G = Int.fib`, `H = Int.lucas`, `K = Int.fib`, `p = q = r = 1`, and `x = 1 / 10`:
`∑' k, (1 / 10) ^ k * F_{k + 1} * L_{k + 1} * F_{k + 1} = 10100 / 6431`. -/
theorem tsum_inv_ten_pow_mul_fib_mul_lucas_mul_fib :
    ∑' k : ℕ, (1 / 10 : ℝ) ^ k * (Int.fib (1 + (k : ℤ)) : ℝ) *
        (Int.lucas (1 + (k : ℤ)) : ℝ) * (Int.fib (1 + (k : ℤ)) : ℝ) =
      10100 / 6431 := by
  have hx : |(1 / 10 : ℝ)| < Real.goldenRatio ^ (-3 : ℤ) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), zpow_neg, zpow_ofNat,
      lt_inv_comm₀ (by norm_num) (pow_pos Real.goldenRatio_pos 3)]
    have hlt := Real.goldenRatio_lt_two
    have hpos := Real.goldenRatio_pos
    have hsq : Real.goldenRatio ^ 2 < 4 := by nlinarith
    nlinarith
  have h := tsum_weighted_cubic_add_add_add
    (isGenFib_int_fib (R := ℝ)) (isGenFib_int_lucas (R := ℝ)) (isGenFib_int_fib (R := ℝ))
    1 1 1 hx
  rw [h]
  norm_num [Int.lucas_neg_one]

end Papers.arxiv_2106_11838

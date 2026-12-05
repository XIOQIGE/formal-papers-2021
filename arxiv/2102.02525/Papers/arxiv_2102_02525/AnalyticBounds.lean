module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02525.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Analytic Inequalities, Counterexample, and Non-Vacuity Witnesses

This module proves the logarithmic and exponential bounds used across the quantizer error
estimates, the algebraic improvement factor, a numeric counterexample to the parameter-bound
inequality in step (b) of Section V, a universal non-degenerate witness showing joint
satisfiability of the distance constraints and length-2 improvement regions, and the
singleton base-case mismatch for the unrepaired chain distance recursion, built over
`Papers.arxiv_2102_02525.Defs` using standard Lean axioms.

## Source correspondence

- `final.tex` lines 886, 911–914, 963 (Appendix A), and lines 594–598 (Section V):
  `one_add_three_log_sqrt_div_sqrt_le`, `log_sqrt_div_sqrt_le`, `coeff_base_le_154`,
  `twentyfour_log_sqrt_div_sq_le_one_of`, `chain_B1_lower_bound_of`.
- `final.tex` lines 531–535 (Remark 1 `\label{re}`): `remark1_improved_factor_eq`,
  `remark1_improved_factor_lt`, `remark1_improved_factor`.
- `final.tex` lines 582–587 (`\eqref{bounds}` step `(b)`): `eq14_step_b_counterexample`.
- `final.tex` lines 132–138 (`\eqref{eqDist}`), lines 531–555 (`\eqref{Region2}`):
  `validDistances_chain_nonvacuity`.
- `final.tex` line 499 (`\eqref{imp}`): `rawChainDistSq_singleton_mismatch`.

## Formalization Notes

- `eq14_step_b_counterexample` refutes the step `(b)` parameter inequality claimed in
  `final.tex` lines 586–587 at `n = 2`, `r = 6`, `d = 6`, `b = 3`, `k = 8`, `s = 2`, where
  all standing parameter requirements hold yet `79 * b + 26 = 263 < 388 + ln 2`.
- `rawChainDistSq_singleton_mismatch` verifies that the literal length-1 base case
  $D^i_{i_1} = \Delta_1^2$ (`0`-indexed `Δs 0 ^ 2`) in `final.tex` line 499 differs from the
  intended $\Delta_{i_1}^2$ (`chainDistSq`) at `n = 2`, client index `1`.
-/

public section

namespace Papers.arxiv_2102_02525

open Real Finset

/-! ### Logarithmic and Exponential Bounds -/

/-- For every integer `n ≥ 1`, `(1 + 3 * log (sqrt n)) / sqrt n ≤ 3 / exp (2 / 3)`. -/
theorem one_add_three_log_sqrt_div_sqrt_le {n : ℕ} (hn : 1 ≤ n) :
    (1 + 3 * Real.log (Real.sqrt n)) / Real.sqrt n ≤ 3 / Real.exp (2 / 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have he_pos : 0 < Real.exp ((2 : ℝ) / 3) := Real.exp_pos _
  have harg_pos : 0 < Real.sqrt n * Real.exp (-(2 / 3 : ℝ)) := by positivity
  have hlog := Real.log_le_sub_one_of_pos harg_pos
  rw [Real.log_mul hu_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.exp_neg] at hlog
  have hmul : 1 / 3 + Real.log (Real.sqrt n) ≤ Real.sqrt n / Real.exp ((2 : ℝ) / 3) := by
    linarith [show Real.sqrt n * (Real.exp ((2 : ℝ) / 3))⁻¹ =
      Real.sqrt n / Real.exp ((2 : ℝ) / 3) from div_eq_mul_inv _ _]
  have h3 : 1 + 3 * Real.log (Real.sqrt n) ≤
      3 * (Real.sqrt n / Real.exp ((2 : ℝ) / 3)) := by
    linarith
  rw [div_le_iff₀ hu_pos]
  calc
    1 + 3 * Real.log (Real.sqrt n) ≤ 3 * (Real.sqrt n / Real.exp ((2 : ℝ) / 3)) := h3
    _ = 3 / Real.exp ((2 : ℝ) / 3) * Real.sqrt n := by ring

/-- For every integer `n ≥ 1`, `log (sqrt n) / sqrt n ≤ 1 / exp 1`. -/
theorem log_sqrt_div_sqrt_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Real.sqrt n) / Real.sqrt n ≤ 1 / Real.exp 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have harg_pos : 0 < Real.sqrt n / Real.exp 1 := div_pos hu_pos he_pos
  have hlog := Real.log_le_sub_one_of_pos harg_pos
  rw [Real.log_div hu_pos.ne' he_pos.ne', Real.log_exp] at hlog
  have hle : Real.log (Real.sqrt n) ≤ Real.sqrt n / Real.exp 1 := by linarith
  rw [div_le_iff₀ hu_pos]
  calc
    Real.log (Real.sqrt n) ≤ Real.sqrt n / Real.exp 1 := hle
    _ = 1 / Real.exp 1 * Real.sqrt n := by ring

private theorem exp_one_gt_2718 : (2.718 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

private theorem exp_two_thirds_gt_19 : (1.9 : ℝ) < Real.exp ((2 : ℝ) / 3) := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := exp_one_gt_2718
  have hpow : (Real.exp ((2 : ℝ) / 3)) ^ 3 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    ring_nf
  have hsq : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
  have hcube : (1.9 : ℝ) ^ 3 < (Real.exp ((2 : ℝ) / 3)) ^ 3 := by
    calc
      (1.9 : ℝ) ^ 3 < (2.718 : ℝ) ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := hsq
      _ = (Real.exp ((2 : ℝ) / 3)) ^ 3 := hpow.symm
  have he_pos : 0 < Real.exp ((2 : ℝ) / 3) := Real.exp_pos _
  by_contra hle
  push Not at hle
  have hcube_le : (Real.exp ((2 : ℝ) / 3)) ^ 3 ≤ (1.9 : ℝ) ^ 3 :=
    pow_le_pow_left₀ he_pos.le hle 3
  linarith

/-- Uniform numeric upper bound `(96 / exp 1) * (k / (k - 2)) ^ 2 + 24 / exp (2 / 3) ≤ 154` for
all integers `k ≥ 4`. -/
theorem coeff_base_le_154 {k : ℕ} (hk : 4 ≤ k) :
    96 / Real.exp 1 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 + 24 / Real.exp ((2 : ℝ) / 3) ≤ 154 := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk2_pos : 0 < (k : ℝ) - 2 := by linarith
  have hdiv_le : (k : ℝ) / ((k : ℝ) - 2) ≤ 2 := by
    rw [div_le_iff₀ hk2_pos]
    linarith
  have hdiv_nonneg : 0 ≤ (k : ℝ) / ((k : ℝ) - 2) := div_nonneg (by linarith) hk2_pos.le
  have hsq_le : ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 ≤ 4 := by nlinarith
  have he1 : (2.718 : ℝ) < Real.exp 1 := exp_one_gt_2718
  have he23 : (1.9 : ℝ) < Real.exp ((2 : ℝ) / 3) := exp_two_thirds_gt_19
  have hterm1 : 96 / Real.exp 1 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2 ≤ 384 / 2.718 := by
    calc
      96 / Real.exp 1 * ((k : ℝ) / ((k : ℝ) - 2)) ^ 2
        ≤ 96 / Real.exp 1 * 4 := by
          exact mul_le_mul_of_nonneg_left hsq_le (div_nonneg (by norm_num) (Real.exp_pos 1).le)
      _ = 384 / Real.exp 1 := by ring
      _ ≤ 384 / 2.718 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he1.le
  have hterm2 : 24 / Real.exp ((2 : ℝ) / 3) ≤ 24 / 1.9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) he23.le
  linarith [hterm1, hterm2, show (384 : ℝ) / 2.718 + 24 / 1.9 ≤ 154 by norm_num]

private theorem log_two_gt_0693 : (0.693 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private theorem log_two_lt_0694 : Real.log 2 < (0.694 : ℝ) :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

/-- For `n ≥ 2` and `b ≥ logb 2 (2 + sqrt (12 * log n))`, the ratio
`24 * log (sqrt n) / ((2 ^ b : ℝ) - 2) ^ 2` is at most `1`. -/
theorem twentyfour_log_sqrt_div_sq_le_one_of {n b : ℕ} (hn : 2 ≤ n)
    (hb : Real.logb 2 (2 + Real.sqrt (12 * Real.log n)) ≤ b) :
    24 * Real.log (Real.sqrt n) / (((2 ^ b : ℕ) : ℝ) - 2) ^ 2 ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsqrt_pos : 0 < Real.sqrt (12 * Real.log n) := Real.sqrt_pos.mpr (by positivity)
  have harg_pos : 0 < 2 + Real.sqrt (12 * Real.log n) := by positivity
  have hrpow : 2 + Real.sqrt (12 * Real.log n) ≤ (2 : ℝ) ^ (b : ℝ) :=
    (Real.logb_le_iff_le_rpow one_lt_two harg_pos).mp hb
  have hcast : (2 : ℝ) ^ (b : ℝ) = ((2 ^ b : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast] at hrpow
  have hsub : Real.sqrt (12 * Real.log n) ≤ ((2 ^ b : ℕ) : ℝ) - 2 := by linarith
  have hsub_pos : 0 < ((2 ^ b : ℕ) : ℝ) - 2 := lt_of_lt_of_le hsqrt_pos hsub
  have hsq : 12 * Real.log n ≤ (((2 ^ b : ℕ) : ℝ) - 2) ^ 2 := by
    have hmul : Real.sqrt (12 * Real.log n) ^ 2 ≤ (((2 ^ b : ℕ) : ℝ) - 2) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity)] at hmul
  have hnum : 24 * Real.log (Real.sqrt n) = 12 * Real.log n := by
    rw [Real.log_sqrt hn_pos.le]
    ring
  rw [hnum]
  exact div_le_one_of_le₀ hsq (sq_nonneg _)

/-- Lower bound `(b : ℝ) / 8 ≤ (r / (μ * d)) * (24 * log (sqrt n) / ((2 ^ b : ℝ) - 2) ^ 2)`
whenever `n ≥ 2`, `b ∈ [logb 2 (2 + sqrt (12 * log n)), logb 2 (2 + sqrt (12 * log n)) + 1]`,
and `0 < μ * d ≤ r / b`. -/
theorem chain_B1_lower_bound_of {n b r d : ℕ} {μ : ℝ} (hn : 2 ≤ n)
    (hb_lo : Real.logb 2 (2 + Real.sqrt (12 * Real.log n)) ≤ b)
    (hb_hi : (b : ℝ) ≤ Real.logb 2 (2 + Real.sqrt (12 * Real.log n)) + 1)
    (hμd_pos : 0 < μ * (d : ℝ)) (hμd_le : μ * (d : ℝ) ≤ (r : ℝ) / (b : ℝ)) :
    (b : ℝ) / 8 ≤
      ((r : ℝ) / (μ * (d : ℝ))) *
        (24 * Real.log (Real.sqrt n) / (((2 ^ b : ℕ) : ℝ) - 2) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hlog_ge : (0.693 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le log_two_gt_0693 (Real.log_le_log (by norm_num) hn2)
  set t : ℝ := Real.sqrt (12 * Real.log n)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 12 * Real.log n := Real.sq_sqrt (by linarith)
  have ht_gt : (2.5 : ℝ) < t := by
    have htsq_gt : (2.5 : ℝ) ^ 2 < t ^ 2 := by nlinarith
    nlinarith
  have harg_pos : 0 < 2 + t := by linarith
  have h2_lt : (2 : ℝ) < 2 + t := by linarith
  have hlogb_gt_one : (1 : ℝ) < Real.logb 2 (2 + t) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two harg_pos, Real.rpow_one]
    exact h2_lt
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hcast : ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ (b : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    rfl
  have hrpow_lo : 2 + t ≤ ((2 ^ b : ℕ) : ℝ) := by
    rw [hcast]
    exact (Real.logb_le_iff_le_rpow one_lt_two harg_pos).mp hb_lo
  have hsub_pos : 0 < ((2 ^ b : ℕ) : ℝ) - 2 := by linarith
  have hrpow_hi : ((2 ^ b : ℕ) : ℝ) ≤ 2 * (2 + t) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb_hi
    rw [← hcast] at h
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) harg_pos] at h
    linarith
  have hsub_hi : ((2 ^ b : ℕ) : ℝ) - 2 ≤ 2 * (1 + t) := by linarith
  have hsq_hi : (((2 ^ b : ℕ) : ℝ) - 2) ^ 2 ≤ 4 * (1 + t) ^ 2 := by nlinarith
  have hnum_eq : 24 * Real.log (Real.sqrt n) = t ^ 2 := by
    rw [Real.log_sqrt hn_pos.le, ht_sq]
    ring
  have hfrac_ge : (1 : ℝ) / 8 ≤ 24 * Real.log (Real.sqrt n) / (((2 ^ b : ℕ) : ℝ) - 2) ^ 2 := by
    rw [hnum_eq]
    have hstep1 : t ^ 2 / (4 * (1 + t) ^ 2) ≤ t ^ 2 / (((2 ^ b : ℕ) : ℝ) - 2) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hsub_pos) hsq_hi
    have hpoly : 4 * (1 + t) ^ 2 ≤ 8 * t ^ 2 := by nlinarith
    have hstep2 : (1 : ℝ) / 8 ≤ t ^ 2 / (4 * (1 + t) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact le_trans hstep2 hstep1
  have hr_ge : (b : ℝ) ≤ (r : ℝ) / (μ * (d : ℝ)) := by
    have h1 : (b : ℝ) * (μ * (d : ℝ)) ≤ (r : ℝ) := by
      have h' := mul_le_mul_of_nonneg_left hμd_le hb_pos.le
      rwa [mul_div_cancel₀ _ hb_pos.ne'] at h'
    exact (le_div_iff₀ hμd_pos).mpr h1
  calc
    (b : ℝ) / 8 = (b : ℝ) * (1 / 8) := by ring
    _ ≤ ((r : ℝ) / (μ * (d : ℝ))) *
        (24 * Real.log (Real.sqrt n) / (((2 ^ b : ℕ) : ℝ) - 2) ^ 2) :=
      mul_le_mul hr_ge hfrac_ge (by norm_num) (le_trans hb_pos.le hr_ge)

/-! ### Algebraic Improvement Factor and Numeric Step-(b) Counterexample -/

/-- Exact algebraic factorization of `(79 * lk + 26) * A + (lk / 8) * (D - A)` relative to
`(79 * lk + 26) * A`. -/
theorem remark1_improved_factor_eq {A lk D : ℝ} (hA : A ≠ 0) (hc : 79 * lk + 26 ≠ 0) :
    (79 * lk + 26) * A + (lk / 8) * (D - A) =
      (1 - lk / (8 * (79 * lk + 26)) * (1 - D / A)) * ((79 * lk + 26) * A) := by
  field_simp
  ring

/-- Strict decrease `(79 * lk + 26) * A + (lk / 8) * (D - A) < (79 * lk + 26) * A` whenever
`0 < lk` and `D < A`. -/
theorem remark1_improved_factor_lt {A lk D : ℝ} (hlk : 0 < lk) (hD : D < A) :
    (79 * lk + 26) * A + (lk / 8) * (D - A) < (79 * lk + 26) * A := by
  have hneg : (lk / 8) * (D - A) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- Combined algebraic factorization and strict improvement bound when `0 < A`, `0 < lk`, and
`D < A`. -/
theorem remark1_improved_factor {A lk D : ℝ} (hA : 0 < A) (hlk : 0 < lk) (hD : D < A) :
    ((79 * lk + 26) * A + (lk / 8) * (D - A) =
      (1 - lk / (8 * (79 * lk + 26)) * (1 - D / A)) * ((79 * lk + 26) * A)) ∧
    ((79 * lk + 26) * A + (lk / 8) * (D - A) < (79 * lk + 26) * A) :=
  ⟨remark1_improved_factor_eq hA.ne' (by linarith), remark1_improved_factor_lt hlk hD⟩

/-- Numeric counterexample showing that for `n = 2`, `r = 6`, `d = 6`, `b = 3`, `k = 8`, `s = 2`,
and `μ = 1 / 3`, all standing parameter conditions `r ≤ d` and `2 * b ≤ r` hold, yet
`79 * b + 26 < (r / (μ * d)) * (24 * log (sqrt 2) / (k - 2) ^ 2 + 154 / 2 + 1 + 154 * μ)`. -/
theorem eq14_step_b_counterexample :
    let n : ℕ := 2
    let r : ℕ := 6
    let d : ℕ := 6
    let b : ℕ := Nat.ceil (Real.logb 2 (2 + Real.sqrt (12 * Real.log n)))
    let k : ℕ := 2 ^ b
    let s : ℕ := r / b
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    r ≤ d ∧ 2 * b ≤ r ∧ b = 3 ∧ k = 8 ∧ s = 2 ∧
      79 * (b : ℝ) + 26 <
        ((r : ℝ) / (μ * (d : ℝ))) *
          (24 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
            154 / (n : ℝ) + 1 + 154 * μ) := by
  intro n r d b k s μ
  have hlog_lo : (0.693 : ℝ) < Real.log 2 := log_two_gt_0693
  have hlog_hi : Real.log 2 < (0.694 : ℝ) := log_two_lt_0694
  have h12_lo : (4 : ℝ) < 12 * Real.log 2 := by linarith
  have h12_hi : 12 * Real.log 2 < (36 : ℝ) := by linarith
  have hsqrt_lo : (2 : ℝ) < Real.sqrt (12 * Real.log 2) := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num)
      (show (2 : ℝ) ^ 2 < 12 * Real.log 2 by linarith [show (2 : ℝ) ^ 2 = 4 by norm_num])
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hsqrt_hi : Real.sqrt (12 * Real.log 2) < (6 : ℝ) := by
    have hlt := Real.sqrt_lt_sqrt (by linarith)
      (show 12 * Real.log 2 < (6 : ℝ) ^ 2 by linarith [show (6 : ℝ) ^ 2 = 36 by norm_num])
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have harg_pos : 0 < 2 + Real.sqrt (12 * Real.log 2) := by linarith
  have hlogb_gt : (2 : ℝ) < Real.logb 2 (2 + Real.sqrt (12 * Real.log 2)) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two harg_pos]
    have hpow2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [hpow2]
    linarith
  have hlogb_lt : Real.logb 2 (2 + Real.sqrt (12 * Real.log 2)) < (3 : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two harg_pos]
    have hpow3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [hpow3]
    linarith
  have hb_eq : b = 3 := by
    dsimp [b, n]
    rw [Nat.ceil_eq_iff (by norm_num : 3 ≠ 0)]
    exact ⟨by simpa using hlogb_gt, by simpa using hlogb_lt.le⟩
  have hk_eq : k = 8 := by
    dsimp [k]
    rw [hb_eq]
    norm_num
  have hs_eq : s = 2 := by
    dsimp [s, r]
    rw [hb_eq]
  refine ⟨le_rfl, by rw [hb_eq], hb_eq, hk_eq, hs_eq, ?_⟩
  have hμ_eq : μ = 1 / 3 := by
    dsimp [μ, d]
    rw [hs_eq]
    norm_num
  have hsqrt2 : 24 * Real.log (Real.sqrt (2 : ℝ)) = 12 * Real.log 2 := by
    rw [Real.log_sqrt (by norm_num)]
    ring
  rw [hb_eq, hk_eq, hμ_eq]
  dsimp [n, r, d]
  norm_num
  rw [hsqrt2]
  linarith

/-! ### Non-Vacuity Witnesses and Singleton Base-Case Mismatch -/

private def castChain {n : ℕ} {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    ClientChain n b where
  nodes := L.nodes
  nonempty := L.nonempty
  last_eq := h ▸ L.last_eq
  nodup := L.nodup

private theorem chainDistSq_cast {n : ℕ} (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    chainDistSq n Δs Δc (castChain h L) = chainDistSq n Δs Δc L := by
  rw [chainDistSq_def, chainDistSq_def]
  rfl

private theorem chainCoeffC_two_lt (n : ℕ) : chainCoeffC 2 n < 3 * (n : ℝ) + 1152 := by
  rw [chainCoeffC_def]
  have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) exp_one_gt_2718
  have he23 : (1 : ℝ) < Real.exp ((2 : ℝ) / 3) := lt_trans (by norm_num) exp_two_thirds_gt_19
  have hleft : 576 * (2 : ℝ) ^ 2 / Real.exp 1 < 1152 := by
    have h : 576 * (2 : ℝ) ^ 2 / Real.exp 1 < 576 * (2 : ℝ) ^ 2 / 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) he1
    linarith
  have hright : 3 * (n : ℝ) + 36 / Real.exp ((2 : ℝ) / 3) < 3 * (n : ℝ) + 36 := by
    have h : 36 / Real.exp ((2 : ℝ) / 3) < 36 / 1 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) he23
    linarith
  exact max_lt (by linarith [show (0 : ℝ) ≤ 3 * (n : ℝ) by positivity]) (by linarith)

private theorem pairRegionTwo_one_one (n : ℕ) :
    pairRegionTwo n 1 1 (4 * (n : ℝ) + 60) := by
  rw [pairRegionTwo_def]
  have hc : chainCoeffC 2 n < 3 * (n : ℝ) + 1152 := chainCoeffC_two_lt n
  have h1 : 2 * ((1 : ℝ) ^ 2 + 1 ^ 2) + 3 * 1 ^ 2 < (4 * (n : ℝ) + 60) ^ 2 := by nlinarith
  have h2 : chainCoeffC 2 n * ((1 : ℝ) ^ 2 + 2 * 1 ^ 2) +
      3 * (n : ℝ) * 1 ^ 2 / 154 + 3 * 1 ^ 2 < (4 * (n : ℝ) + 60) ^ 2 := by
    nlinarith
  exact max_lt h1 h2

/-- Universal non-vacuity witness showing that for all `n ≥ 2` and `d ≥ 1`, there exist
vectors `x, y`, strictly positive distance bounds `Δs, Δc`, and a chain family `L` jointly
satisfying `ValidDistances`, `pairRegionTwo`, `sharpPairRegionTwo`, and `improvedRegion`. -/
theorem validDistances_chain_nonvacuity {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (x y : Fin n → EuclideanSpace ℝ (Fin d)) (Δs : Fin n → ℝ)
      (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i),
      ValidDistances x y Δs Δc ∧
      (∀ i, 0 < Δs i) ∧
      (∀ i j, 0 < Δc i j) ∧
      pairRegionTwo n (Δs ⟨0, by omega⟩) (Δc ⟨0, by omega⟩ ⟨1, hn⟩) (Δs ⟨1, hn⟩) ∧
      sharpPairRegionTwo n (Δs ⟨0, by omega⟩) (Δc ⟨0, by omega⟩ ⟨1, hn⟩)
        (Δs ⟨1, hn⟩) ∧
      improvedRegion L Δs Δc := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn⟩
  let j0 : Fin d := ⟨0, hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let M : ℝ := 4 * (n : ℝ) + 60
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ if i = i0 then e0 else (2 : ℝ) • e0
  let y : Fin n → EuclideanSpace ℝ (Fin d) := 0
  let Δs : Fin n → ℝ := fun i ↦ if i = i0 then 1 else M
  let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 1
  let L : ∀ i : Fin n, ClientChain n i := fun i ↦
    if h : i = i0 then castChain h.symm (ClientChain.singleton i0)
    else ClientChain.pair (Ne.symm h)
  have hM : 2 ≤ M := by
    dsimp [M]
    linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hvalid : ValidDistances x y Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun i ↦ ?_, fun _ _ ↦ zero_le_one, fun _ _ ↦ rfl, fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp [Δs]
      split_ifs <;> linarith
    · dsimp [x, y, Δs]
      split_ifs
      · simp [he0_norm]
      · have hnorm : ‖(2 : ℝ) • e0 - 0‖ = 2 := by simp [norm_smul, he0_norm]
        change ‖(2 : ℝ) • e0 - 0‖ ≤ M
        rw [hnorm]
        exact hM
    · dsimp [x, Δc]
      by_cases hi : i = i0 <;> by_cases hj : j = i0 <;> simp only [hi, hj, ↓reduceIte]
      · simp
      · have hsub : e0 - (2 : ℝ) • e0 = -e0 := by module
        rw [hsub, norm_neg, he0_norm]
      · have hsub : (2 : ℝ) • e0 - e0 = e0 := by module
        rw [hsub, he0_norm]
      · simp
  have hΔs_pos : ∀ i, 0 < Δs i := by
    intro i
    dsimp [Δs]
    split_ifs <;> linarith
  have hΔc_pos : ∀ i j, 0 < Δc i j := fun _ _ ↦ zero_lt_one
  have hi1_ne : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i1, i0] at this
  have hpair : pairRegionTwo n (Δs i0) (Δc i0 i1) (Δs i1) := by
    dsimp [Δs, Δc]
    simp only [↓reduceIte, hi1_ne]
    exact pairRegionTwo_one_one n
  have hsharp : sharpPairRegionTwo n (Δs i0) (Δc i0 i1) (Δs i1) :=
    pairRegionTwo_implies_sharp hpair
  have himp : improvedRegion L Δs Δc := by
    rw [improvedRegion_def]
    have hle : ∀ i ∈ Finset.univ, chainDistSq n Δs Δc (L i) ≤ (Δs i) ^ 2 := by
      intro i _
      dsimp [L]
      split_ifs with h
      · subst h
        rw [chainDistSq_cast, chainDistSq_singleton]
      · apply le_of_lt
        rw [← sharpPairRegionTwo_iff_chainDistSq_lt]
        apply pairRegionTwo_implies_sharp
        dsimp [Δs, Δc]
        simp only [↓reduceIte, h]
        exact pairRegionTwo_one_one n
    have hlt_i1 : chainDistSq n Δs Δc (L i1) < (Δs i1) ^ 2 := by
      dsimp [L]
      simp only [hi1_ne, ↓reduceDIte]
      rw [← sharpPairRegionTwo_iff_chainDistSq_lt]
      exact hsharp
    exact Finset.sum_lt_sum hle ⟨i1, Finset.mem_univ i1, hlt_i1⟩
  exact ⟨x, y, Δs, Δc, L, hvalid, hΔs_pos, hΔc_pos, hpair, hsharp, himp⟩

/-- Exact discrepancy between the unrepaired singleton base case (`Δs 0 ^ 2`) and the repaired
singleton base case (`Δs i ^ 2`) at `n = 2`, client index `1`, with `Δs 0 = 0`, `Δs 1 = 10`,
and `Δc = 0`. -/
theorem rawChainDistSq_singleton_mismatch :
    let Δs : Fin 2 → ℝ := ![0, 10]
    let Δc : Fin 2 → Fin 2 → ℝ := 0
    rawChainDistSq 2 Δs Δc (ClientChain.singleton 1) = 0 ∧
      chainDistSq 2 Δs Δc (ClientChain.singleton 1) = 100 ∧
      rawChainDistSq 2 Δs Δc (ClientChain.singleton 1) ≠
        chainDistSq 2 Δs Δc (ClientChain.singleton 1) := by
  intro Δs Δc
  have hraw : rawChainDistSq 2 Δs Δc (ClientChain.singleton 1) = 0 := by
    rw [rawChainDistSq_def, ClientChain.singleton_length]
    simp [Δs]
  have hrep : chainDistSq 2 Δs Δc (ClientChain.singleton 1) = 100 := by
    rw [chainDistSq_singleton]
    norm_num [Δs]
  refine ⟨hraw, hrep, ?_⟩
  rw [hraw, hrep]
  norm_num

end Papers.arxiv_2102_02525

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Herbert, "The Problem with
   Grover-Rudolph State Preparation for Quantum Monte-Carlo", arXiv:2101.02240,
   https://arxiv.org/abs/2101.02240, DOI: https://doi.org/10.1103/PhysRevE.103.063302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2101_02240.MainResult
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Digital Complexity of Classical Monte-Carlo

This module formalizes Appendix A (`\label{app}`, Eqs. `\label{eqn170}`, `\label{eqn50}`–
`\label{eqn81}`, and `\label{eqn200}`–`\label{eqn203}`) of Steven Herbert,
*The Problem with Grover-Rudolph State Preparation for Quantum Monte-Carlo* (`arXiv:2101.02240`),
including compiling counterexamples and sharp repairs for the printed discretization error bound
and strict sampling bound at `x_l = 0`.

## Main definitions

* `Papers.arxiv_2101_02240.gridPoint`: uniform grid points `X_i = x_l + i * Δx / N_d`.
* `Papers.arxiv_2101_02240.discretizedMeanRiemann` and
  `Papers.arxiv_2101_02240.discretizedMeanCell`: repaired left-Riemann discretized mean (with
  bin width `Δx` restored) and exact cell-mass discretized mean.
* `Papers.arxiv_2101_02240.mcGridBits`, `Papers.arxiv_2101_02240.mcSampleTol`, and
  `Papers.arxiv_2101_02240.mcSampleCount`: explicit digital classical Monte-Carlo parameter
  schedule achieving target RMSE `ε`.

## Main results

* `Papers.arxiv_2101_02240.discretization_bound_literal_false`,
  `Papers.arxiv_2101_02240.discretization_literal_missing_dx_false`, and
  `Papers.arxiv_2101_02240.sampling_strict_bound_at_zero_false`: compiling counterexamples to
  literal `\label{eqn60}`/`\label{eqn80}`, literal `\label{eqn70}` for `Δx ≠ 1`, and the strict
  inequality in `\label{eqn190}` at `x_l = 0`.
* `Papers.arxiv_2101_02240.discretization_error_riemann_le` and
  `Papers.arxiv_2101_02240.discretization_error_cell_le`: repaired `O(1 / N_d)` discretization
  error bounds.
* `Papers.arxiv_2101_02240.sampling_error_mean_le` and
  `Papers.arxiv_2101_02240.sampling_error_mean_lt_of_pos`: repaired sampling error bounds.
* `Papers.arxiv_2101_02240.classical_mc_mse_decomp` and
  `Papers.arxiv_2101_02240.classical_mc_mse_bounded_le`: MSE decomposition `\label{eqn200}` for
  i.i.d. biased digital samples.
* `Papers.arxiv_2101_02240.mcGridSize_isBigO`, `Papers.arxiv_2101_02240.mcGridBits_isBigO`,
  and `classical_mc_complexity_softBigO`: polynomial grid size, logarithmic bit complexity, and
  `Õ(1 / ε²)` overall
  classical digital complexity.
-/

public section

namespace Papers.arxiv_2101_02240

open scoped BigOperators ProbabilityTheory
open Asymptotics Filter Finset MeasureTheory ProbabilityTheory

/-! ### Uniform grid discretization and counterexamples (`\label{eqn50}`–`\label{eqn80}`) -/

/-- Uniform grid point `X_i = x_l + i * (x_u - x_l) / N_d`. -/
noncomputable def gridPoint (xL xU : ℝ) (Nd : ℕ) (i : ℕ) : ℝ :=
  xL + (i : ℝ) * ((xU - xL) / (Nd : ℝ))

/-- Left-Riemann discretized mean `((x_u - x_l) / N_d) * ∑ X_i p(X_i)` (repaired `\label{eqn70}`
with the interval width `Δx = x_u - x_l` restored). -/
noncomputable def discretizedMeanRiemann (p : ℝ → ℝ) (xL xU : ℝ) (Nd : ℕ) : ℝ :=
  ((xU - xL) / (Nd : ℝ)) * ∑ i : Fin Nd, gridPoint xL xU Nd i.val * p (gridPoint xL xU Nd i.val)

/-- Literal formula printed in `\label{eqn70}` (`main.tex:408`), omitting the factor `Δx`. -/
noncomputable def discretizedMeanLiteral (p : ℝ → ℝ) (xL xU : ℝ) (Nd : ℕ) : ℝ :=
  (1 / (Nd : ℝ)) * ∑ i : Fin Nd, gridPoint xL xU Nd i.val * p (gridPoint xL xU Nd i.val)

/-- Exact cell-mass discretized mean `∑ X_i ∫_{X_i}^{X_{i+1}} p(x) dx`. -/
noncomputable def discretizedMeanCell (p : ℝ → ℝ) (xL xU : ℝ) (Nd : ℕ) : ℝ :=
  ∑ i : Fin Nd,
    gridPoint xL xU Nd i.val *
      ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1), p x

private theorem sum_fin_nat_cast (Nd : ℕ) :
    ∑ i : Fin Nd, (i.val : ℝ) = (Nd : ℝ) * ((Nd : ℝ) - 1) / 2 := by
  induction Nd with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- **Counterexample to literal `\label{eqn60}` / `\label{eqn80}` (`main.tex:416-421`)**:
for the uniform log-concave density `p(x) = 1` on `[0, 1]` (`Δx = 1`, `|p'(x)| = 0 ≤ 0`), the
literal and width-corrected left-Riemann means coincide and have discretization error exactly
`1 / (2 * N_d) > 0`, strictly exceeding the printed bound `(β / 2) * (Δx / N_d)² = 0` for every
`N_d ≥ 1`. -/
theorem discretization_bound_literal_false (Nd : ℕ) (hNd : 0 < Nd) :
    (∀ x : ℝ, |deriv (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 0) ∧
    (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 ∧
    |(∫ x in (0 : ℝ)..1, x * (1 : ℝ)) - discretizedMeanLiteral (fun _ ↦ 1) 0 1 Nd| =
      1 / (2 * (Nd : ℝ)) ∧
    (0 : ℝ) / 2 * ((1 - 0) / (Nd : ℝ)) ^ 2 <
      |(∫ x in (0 : ℝ)..1, x * (1 : ℝ)) - discretizedMeanLiteral (fun _ ↦ 1) 0 1 Nd| := by
  have hNdpos : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr hNd
  have hNdne : (Nd : ℝ) ≠ 0 := hNdpos.ne'
  have hderiv : ∀ x : ℝ, |deriv (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 0 := by
    intro x
    simp
  have hone : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have hintx : (∫ x in (0 : ℝ)..1, x * (1 : ℝ)) = 1 / 2 := by
    simp only [mul_one, integral_id]
    norm_num
  have hdisc : discretizedMeanLiteral (fun _ ↦ 1) 0 1 Nd = 1 / 2 - 1 / (2 * (Nd : ℝ)) := by
    unfold discretizedMeanLiteral gridPoint
    simp only [zero_add, sub_zero, mul_one]
    rw [← sum_mul, sum_fin_nat_cast]
    field_simp [hNdne]
  have habs :
      |(∫ x in (0 : ℝ)..1, x * (1 : ℝ)) - discretizedMeanLiteral (fun _ ↦ 1) 0 1 Nd| =
        1 / (2 * (Nd : ℝ)) := by
    rw [hintx, hdisc]
    have hsub : (1 / 2 : ℝ) - (1 / 2 - 1 / (2 * (Nd : ℝ))) = 1 / (2 * (Nd : ℝ)) := by ring
    rw [hsub, abs_of_pos (by positivity)]
  refine ⟨hderiv, hone, habs, ?_⟩
  rw [habs]
  simp only [zero_div, zero_mul]
  positivity

/-- **Counterexample to literal `\label{eqn70}` (`main.tex:408`) for `Δx ≠ 1`**:
for the uniform log-concave density `p(x) = 1 / 2` on `[0, 2]` (`Δx = 2`, `μ = 1`), the unscaled
formula `\label{eqn70}` omits `Δx` and stays at distance at least `1 / 2` from `μ` for every
`N_d ≥ 1`. -/
theorem discretization_literal_missing_dx_false (Nd : ℕ) (hNd : 0 < Nd) :
    (∫ _ in (0 : ℝ)..2, (1 / 2 : ℝ)) = 1 ∧
    (∫ x in (0 : ℝ)..2, x * (1 / 2 : ℝ)) = 1 ∧
    (1 / 2 : ℝ) ≤
      |(∫ x in (0 : ℝ)..2, x * (1 / 2 : ℝ)) -
        discretizedMeanLiteral (fun _ ↦ (1 / 2 : ℝ)) 0 2 Nd| := by
  have hNdpos : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr hNd
  have hNdne : (Nd : ℝ) ≠ 0 := hNdpos.ne'
  have hone : (∫ _ in (0 : ℝ)..2, (1 / 2 : ℝ)) = 1 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hmean : (∫ x in (0 : ℝ)..2, x * (1 / 2 : ℝ)) = 1 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  have hdisc : discretizedMeanLiteral (fun _ ↦ (1 / 2 : ℝ)) 0 2 Nd =
      1 / 2 - 1 / (2 * (Nd : ℝ)) := by
    unfold discretizedMeanLiteral gridPoint
    simp only [zero_add, sub_zero]
    have hpull :
        ∑ i : Fin Nd, (i.val : ℝ) * (2 / (Nd : ℝ)) * (1 / 2 : ℝ) =
          (∑ i : Fin Nd, (i.val : ℝ)) * ((2 / (Nd : ℝ)) * (1 / 2 : ℝ)) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpull, sum_fin_nat_cast]
    field_simp [hNdne]
  refine ⟨hone, hmean, ?_⟩
  rw [hmean, hdisc]
  have hval : (1 : ℝ) - (1 / 2 - 1 / (2 * (Nd : ℝ))) = 1 / 2 + 1 / (2 * (Nd : ℝ)) := by ring
  rw [hval, abs_of_pos (by positivity)]
  have hpos : (0 : ℝ) < 1 / (2 * (Nd : ℝ)) := by positivity
  linarith

/-! ### Repaired `O(1 / N_d)` discretization error bounds -/

private theorem gridPoint_mem_Icc {xL xU : ℝ} (hle : xL ≤ xU) {Nd : ℕ} (hNd : 0 < Nd)
    {k : ℕ} (hk : k ≤ Nd) : gridPoint xL xU Nd k ∈ Set.Icc xL xU := by
  have hNdpos : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr hNd
  have hstep : 0 ≤ (xU - xL) / (Nd : ℝ) := div_nonneg (sub_nonneg.mpr hle) hNdpos.le
  refine ⟨?_, ?_⟩
  · unfold gridPoint
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hstep]
  · unfold gridPoint
    have hk' : (k : ℝ) ≤ (Nd : ℝ) := by exact_mod_cast hk
    have hmul : (k : ℝ) * ((xU - xL) / (Nd : ℝ)) ≤ (Nd : ℝ) * ((xU - xL) / (Nd : ℝ)) :=
      mul_le_mul_of_nonneg_right hk' hstep
    rw [mul_div_cancel₀ _ hNdpos.ne'] at hmul
    linarith

private theorem gridPoint_mono {xL xU : ℝ} (hle : xL ≤ xU) {Nd : ℕ} (hNd : 0 < Nd) (k : ℕ) :
    gridPoint xL xU Nd k ≤ gridPoint xL xU Nd (k + 1) := by
  have hNdpos : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr hNd
  have hstep : 0 ≤ (xU - xL) / (Nd : ℝ) := div_nonneg (sub_nonneg.mpr hle) hNdpos.le
  unfold gridPoint
  push_cast
  linarith

private theorem gridPoint_sub_succ (xL xU : ℝ) (Nd k : ℕ) :
    gridPoint xL xU Nd (k + 1) - gridPoint xL xU Nd k = (xU - xL) / (Nd : ℝ) := by
  unfold gridPoint
  push_cast
  ring

private theorem sum_integral_gridPoint {f : ℝ → ℝ} {xL xU : ℝ} (hle : xL ≤ xU)
    {Nd : ℕ} (hNd : 0 < Nd) (hf : IntervalIntegrable f volume xL xU) :
    ∑ i : Fin Nd, ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1), f x =
      ∫ x in xL..xU, f x := by
  have hNdne : (Nd : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNd).ne'
  have hsum :
      (∑ i : Fin Nd, ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1), f x) =
        ∑ k ∈ range Nd, ∫ x in gridPoint xL xU Nd k..gridPoint xL xU Nd (k + 1), f x :=
    Fin.sum_univ_eq_sum_range
      (fun k ↦ ∫ x in gridPoint xL xU Nd k..gridPoint xL xU Nd (k + 1), f x) Nd
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals]
  · have h0 : gridPoint xL xU Nd 0 = xL := by simp [gridPoint]
    have hN : gridPoint xL xU Nd Nd = xU := by
      unfold gridPoint
      rw [mul_div_cancel₀ _ hNdne]
      ring
    rw [h0, hN]
  · intro k hk
    have hk0 := gridPoint_mem_Icc hle hNd (le_of_lt hk)
    have hk1 := gridPoint_mem_Icc hle hNd hk
    rw [← Set.uIcc_of_le hle] at hk0 hk1
    exact hf.mono_set (Set.uIcc_subset_uIcc hk0 hk1)

/-- **Exact cell-mass discretization error bound**: for any nonnegative integrable density `p`
on `[x_l, x_u]` (`x_l ≤ x_u`, `∫ p = 1`), the exact cell-mass mean satisfies
`0 ≤ μ - μ_d^{cell} ≤ (x_u - x_l) / N_d`. -/
theorem discretization_error_cell_le {p : ℝ → ℝ} {xL xU : ℝ} (hle : xL ≤ xU)
    {Nd : ℕ} (hNd : 0 < Nd)
    (hp_nonneg : ∀ x ∈ Set.Icc xL xU, 0 ≤ p x)
    (hp_int : IntervalIntegrable p volume xL xU)
    (hxp_int : IntervalIntegrable (fun x ↦ x * p x) volume xL xU)
    (hp_one : ∫ x in xL..xU, p x = 1) :
    0 ≤ (∫ x in xL..xU, x * p x) - discretizedMeanCell p xL xU Nd ∧
      (∫ x in xL..xU, x * p x) - discretizedMeanCell p xL xU Nd ≤ (xU - xL) / (Nd : ℝ) := by
  have hsplit := sum_integral_gridPoint hle hNd hxp_int
  have hsplit_p := sum_integral_gridPoint hle hNd hp_int
  have hdiff :
      (∫ x in xL..xU, x * p x) - discretizedMeanCell p xL xU Nd =
        ∑ i : Fin Nd,
          ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
            (x - gridPoint xL xU Nd i.val) * p x := by
    rw [← hsplit, discretizedMeanCell, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi0 := gridPoint_mem_Icc hle hNd (le_of_lt i.isLt)
    have hi1 := gridPoint_mem_Icc hle hNd i.isLt
    rw [← Set.uIcc_of_le hle] at hi0 hi1
    have hsub : Set.uIcc (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) ⊆
        Set.uIcc xL xU := Set.uIcc_subset_uIcc hi0 hi1
    have h1 := hxp_int.mono_set hsub
    have h2 := (hp_int.mono_set hsub).const_mul (gridPoint xL xU Nd i.val)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hdiff]
  constructor
  · refine sum_nonneg fun i _ ↦ ?_
    have hi0 := gridPoint_mem_Icc hle hNd (le_of_lt i.isLt)
    have hi1 := gridPoint_mem_Icc hle hNd i.isLt
    refine intervalIntegral.integral_nonneg (gridPoint_mono hle hNd i.val) fun x hx ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr hx.1) (hp_nonneg x ⟨le_trans hi0.1 hx.1, le_trans hx.2 hi1.2⟩)
  · calc ∑ i : Fin Nd,
            ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
              (x - gridPoint xL xU Nd i.val) * p x
        ≤ ∑ i : Fin Nd,
            ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
              ((xU - xL) / (Nd : ℝ)) * p x := by
          refine sum_le_sum fun i _ ↦ ?_
          have hi0 := gridPoint_mem_Icc hle hNd (le_of_lt i.isLt)
          have hi1 := gridPoint_mem_Icc hle hNd i.isLt
          have hsub : Set.uIcc (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) ⊆
              Set.uIcc xL xU := by
            rw [Set.uIcc_of_le hle]
            exact Set.uIcc_subset_Icc hi0 hi1
          have h1 : IntervalIntegrable (fun x ↦ (x - gridPoint xL xU Nd i.val) * p x)
              volume (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) := by
            have heq : (fun x ↦ (x - gridPoint xL xU Nd i.val) * p x) =
                fun x ↦ x * p x - gridPoint xL xU Nd i.val * p x := by funext x; ring
            rw [heq]
            exact (hxp_int.mono_set hsub).sub ((hp_int.mono_set hsub).const_mul _)
          have h2 := (hp_int.mono_set hsub).const_mul ((xU - xL) / (Nd : ℝ))
          refine intervalIntegral.integral_mono_on (gridPoint_mono hle hNd i.val) h1 h2
            fun x hx ↦ ?_
          have hp_x : 0 ≤ p x := hp_nonneg x ⟨le_trans hi0.1 hx.1, le_trans hx.2 hi1.2⟩
          have hx_le : x - gridPoint xL xU Nd i.val ≤ (xU - xL) / (Nd : ℝ) := by
            linarith [hx.2, gridPoint_sub_succ xL xU Nd i.val]
          exact mul_le_mul_of_nonneg_right hx_le hp_x
      _ = ((xU - xL) / (Nd : ℝ)) *
            ∑ i : Fin Nd, ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1), p x := by
          simp_rw [intervalIntegral.integral_const_mul]
          rw [← mul_sum]
      _ = (xU - xL) / (Nd : ℝ) := by rw [hsplit_p, hp_one, mul_one]

/-- **Repaired left-Riemann discretization error bound**:
for a nonnegative differentiable density `p` on `[x_l, x_u]` (`0 ≤ x_l ≤ x_u`, `∫ p = 1`) with
`|p'(x)| ≤ β` on `[x_l, x_u]`, the width-corrected left-Riemann mean satisfies
`|μ - μ_d| ≤ (x_u - x_l) / N_d + x_u * β * (x_u - x_l)² / (2 * N_d)`. -/
theorem discretization_error_riemann_le {p : ℝ → ℝ} {xL xU β : ℝ}
    (hxL : 0 ≤ xL) (hle : xL ≤ xU) {Nd : ℕ} (hNd : 0 < Nd)
    (hp_nonneg : ∀ x ∈ Set.Icc xL xU, 0 ≤ p x)
    (hp_diff : ∀ x ∈ Set.Icc xL xU, DifferentiableAt ℝ p x)
    (hp_deriv : ∀ x ∈ Set.Icc xL xU, |deriv p x| ≤ β)
    (hp_one : ∫ x in xL..xU, p x = 1) :
    |(∫ x in xL..xU, x * p x) - discretizedMeanRiemann p xL xU Nd| ≤
      (xU - xL) / (Nd : ℝ) + xU * β * (xU - xL) ^ 2 / (2 * (Nd : ℝ)) := by
  have hNdpos : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr hNd
  have hNdne : (Nd : ℝ) ≠ 0 := hNdpos.ne'
  have hp_cont : ContinuousOn p (Set.Icc xL xU) :=
    fun x hx ↦ (hp_diff x hx).continuousAt.continuousWithinAt
  have hp_int : IntervalIntegrable p volume xL xU := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact hp_cont.integrableOn_Icc
  have hxp_int : IntervalIntegrable (fun x ↦ x * p x) volume xL xU := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact (continuousOn_id.mul hp_cont).integrableOn_Icc
  have hcell := discretization_error_cell_le hle hNd hp_nonneg hp_int hxp_int hp_one
  have hlip : ∀ x ∈ Set.Icc xL xU, ∀ y ∈ Set.Icc xL xU, |p y - p x| ≤ β * |y - x| := by
    intro x hx y hy
    simpa [Real.norm_eq_abs] using
      (convex_Icc xL xU).norm_image_sub_le_of_norm_deriv_le hp_diff
        (fun z hz ↦ by simpa [Real.norm_eq_abs] using hp_deriv z hz) hx hy
  have hstep_diff :
      |discretizedMeanCell p xL xU Nd - discretizedMeanRiemann p xL xU Nd| ≤
        xU * β * (xU - xL) ^ 2 / (2 * (Nd : ℝ)) := by
    have hrew :
        discretizedMeanCell p xL xU Nd - discretizedMeanRiemann p xL xU Nd =
          ∑ i : Fin Nd,
            gridPoint xL xU Nd i.val *
              ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
                (p x - p (gridPoint xL xU Nd i.val)) := by
      unfold discretizedMeanCell discretizedMeanRiemann
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have hi0 := gridPoint_mem_Icc hle hNd (le_of_lt i.isLt)
      have hi1 := gridPoint_mem_Icc hle hNd i.isLt
      have hsub : Set.uIcc (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) ⊆
          Set.uIcc xL xU := by
        rw [Set.uIcc_of_le hle]
        exact Set.uIcc_subset_Icc hi0 hi1
      rw [intervalIntegral.integral_sub (hp_int.mono_set hsub) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, gridPoint_sub_succ]
      ring
    rw [hrew]
    have hterm_le : ∀ i : Fin Nd,
        |gridPoint xL xU Nd i.val *
            ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
              (p x - p (gridPoint xL xU Nd i.val))| ≤
          xU * (β / 2 * ((xU - xL) / (Nd : ℝ)) ^ 2) := by
      intro i
      have hi0 := gridPoint_mem_Icc hle hNd (le_of_lt i.isLt)
      have hi1 := gridPoint_mem_Icc hle hNd i.isLt
      have hmono := gridPoint_mono hle hNd i.val
      have hXi_nonneg : 0 ≤ gridPoint xL xU Nd i.val := le_trans hxL hi0.1
      have hXi_le : gridPoint xL xU Nd i.val ≤ xU := hi0.2
      rw [abs_mul, abs_of_nonneg hXi_nonneg]
      have hint_bound :
          |∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
              (p x - p (gridPoint xL xU Nd i.val))| ≤
            β / 2 * ((xU - xL) / (Nd : ℝ)) ^ 2 := by
        have hsub : Set.uIcc (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) ⊆
            Set.uIcc xL xU := by
          rw [Set.uIcc_of_le hle]
          exact Set.uIcc_subset_Icc hi0 hi1
        have hnorm := intervalIntegral.norm_integral_le_integral_norm hmono
          (μ := volume) (f := fun x ↦ p x - p (gridPoint xL xU Nd i.val))
        have hcont_abs :
            IntervalIntegrable (fun x ↦ |p x - p (gridPoint xL xU Nd i.val)|) volume
              (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) := by
          have hIcc : ContinuousOn (fun x ↦ |p x - p (gridPoint xL xU Nd i.val)|)
              (Set.Icc (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1))) :=
            ((hp_cont.mono (Set.Icc_subset_Icc hi0.1 hi1.2)).sub continuousOn_const).abs
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hmono]
          exact hIcc.integrableOn_Icc
        have hid_int : IntervalIntegrable (fun x : ℝ ↦ x) volume
            (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) :=
          continuous_id.intervalIntegrable _ _
        have hlin_int :
            IntervalIntegrable (fun x ↦ β * (x - gridPoint xL xU Nd i.val)) volume
              (gridPoint xL xU Nd i.val) (gridPoint xL xU Nd (i.val + 1)) :=
          (hid_int.sub intervalIntegrable_const).const_mul β
        have hlin_val :
            ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
                β * (x - gridPoint xL xU Nd i.val) =
              β / 2 * ((xU - xL) / (Nd : ℝ)) ^ 2 := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_sub hid_int intervalIntegrable_const,
            integral_id, intervalIntegral.integral_const, smul_eq_mul]
          have hsub_eq := gridPoint_sub_succ xL xU Nd i.val
          have hsq :
              (gridPoint xL xU Nd (i.val + 1) ^ 2 - gridPoint xL xU Nd i.val ^ 2) / 2 -
                  (gridPoint xL xU Nd (i.val + 1) - gridPoint xL xU Nd i.val) *
                    gridPoint xL xU Nd i.val =
                (gridPoint xL xU Nd (i.val + 1) - gridPoint xL xU Nd i.val) ^ 2 / 2 := by ring
          rw [hsq, hsub_eq]
          ring
        calc |∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
                (p x - p (gridPoint xL xU Nd i.val))|
            ≤ ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
                |p x - p (gridPoint xL xU Nd i.val)| := by
              simpa [Real.norm_eq_abs] using hnorm
          _ ≤ ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
                β * (x - gridPoint xL xU Nd i.val) := by
              refine intervalIntegral.integral_mono_on hmono hcont_abs hlin_int fun x hx ↦ ?_
              have hx_mem : x ∈ Set.Icc xL xU := ⟨le_trans hi0.1 hx.1, le_trans hx.2 hi1.2⟩
              simpa [abs_of_nonneg (sub_nonneg.mpr hx.1)] using hlip _ hi0 x hx_mem
          _ = β / 2 * ((xU - xL) / (Nd : ℝ)) ^ 2 := hlin_val
      exact mul_le_mul hXi_le hint_bound (abs_nonneg _) (le_trans hxL hle)
    calc |∑ i : Fin Nd,
            gridPoint xL xU Nd i.val *
              ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
                (p x - p (gridPoint xL xU Nd i.val))|
        ≤ ∑ i : Fin Nd,
            |gridPoint xL xU Nd i.val *
              ∫ x in gridPoint xL xU Nd i.val..gridPoint xL xU Nd (i.val + 1),
                (p x - p (gridPoint xL xU Nd i.val))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin Nd, xU * (β / 2 * ((xU - xL) / (Nd : ℝ)) ^ 2) :=
          sum_le_sum fun i _ ↦ hterm_le i
      _ = (Nd : ℝ) * (xU * (β / 2 * ((xU - xL) / (Nd : ℝ)) ^ 2)) := by
          simp
      _ = xU * β * (xU - xL) ^ 2 / (2 * (Nd : ℝ)) := by
          field_simp [hNdne]
  have htri :
      |(∫ x in xL..xU, x * p x) - discretizedMeanRiemann p xL xU Nd| ≤
        |(∫ x in xL..xU, x * p x) - discretizedMeanCell p xL xU Nd| +
          |discretizedMeanCell p xL xU Nd - discretizedMeanRiemann p xL xU Nd| := by
    have hsplit :
        (∫ x in xL..xU, x * p x) - discretizedMeanRiemann p xL xU Nd =
          ((∫ x in xL..xU, x * p x) - discretizedMeanCell p xL xU Nd) +
            (discretizedMeanCell p xL xU Nd - discretizedMeanRiemann p xL xU Nd) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  have hcell_abs :
      |(∫ x in xL..xU, x * p x) - discretizedMeanCell p xL xU Nd| ≤ (xU - xL) / (Nd : ℝ) := by
    rw [abs_of_nonneg hcell.1]
    exact hcell.2
  linarith

/-! ### Sampling error bounds -/

/-- **Counterexample to strict inequality in `\label{eqn190}` (`main.tex:439-441`) when `x_l = 0`**:
on `{0, 1}` with `P = (1/2, 1/2)`, `Q = (1/4, 3/4)`, and `ε_s = 1/2`, both distributions sum to
`1` and satisfy `(1 - ε_s) P_i ≤ Q_i ≤ (1 + ε_s) P_i`, yet the upper bound is saturated:
`μ_s = (1 + ε_s) μ_d`. -/
theorem sampling_strict_bound_at_zero_false :
    let X : Fin 2 → ℝ := ![0, 1]
    let P : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Q : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let εs : ℝ := 1 / 2
    0 < εs ∧
    (∀ i, 0 ≤ X i) ∧
    (∑ i, P i = 1) ∧
    (∑ i, Q i = 1) ∧
    (∀ i, (1 - εs) * P i ≤ Q i ∧ Q i ≤ (1 + εs) * P i) ∧
    (∑ i, X i * Q i = (1 + εs) * ∑ i, X i * P i) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num

/-- **Repaired sampling error bound for all `x_l ≥ 0`**:
relative probability error `|Q_i - P_i| ≤ ε_s P_i` implies `(1 - ε_s) μ_d ≤ μ_s ≤ (1 + ε_s) μ_d`
and `|μ_s - μ_d| ≤ ε_s μ_d`. -/
theorem sampling_error_mean_le {Nd : ℕ} {X P Q : Fin Nd → ℝ} {εs : ℝ}
    (hX : ∀ i, 0 ≤ X i)
    (hrel : ∀ i, (1 - εs) * P i ≤ Q i ∧ Q i ≤ (1 + εs) * P i) :
    (1 - εs) * (∑ i, X i * P i) ≤ ∑ i, X i * Q i ∧
      ∑ i, X i * Q i ≤ (1 + εs) * (∑ i, X i * P i) ∧
      |(∑ i, X i * Q i) - (∑ i, X i * P i)| ≤ εs * (∑ i, X i * P i) := by
  have hlo : (1 - εs) * (∑ i, X i * P i) ≤ ∑ i, X i * Q i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    calc (1 - εs) * (X i * P i) = X i * ((1 - εs) * P i) := by ring
      _ ≤ X i * Q i := mul_le_mul_of_nonneg_left (hrel i).1 (hX i)
  have hhi : ∑ i, X i * Q i ≤ (1 + εs) * (∑ i, X i * P i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    calc X i * Q i ≤ X i * ((1 + εs) * P i) := mul_le_mul_of_nonneg_left (hrel i).2 (hX i)
      _ = (1 + εs) * (X i * P i) := by ring
  have habs : |(∑ i, X i * Q i) - (∑ i, X i * P i)| ≤ εs * (∑ i, X i * P i) := by
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hlo, hhi, habs⟩

/-- **Strict sampling error bound when `x_l > 0`**:
if every grid point is strictly positive (`0 < X_i`), `0 < ε_s`, and both `P` and `Q` sum to `1`,
neither bound can be saturated: `(1 - ε_s) μ_d < μ_s < (1 + ε_s) μ_d`. -/
theorem sampling_error_mean_lt_of_pos {Nd : ℕ} {X P Q : Fin Nd → ℝ} {εs : ℝ}
    (hε : 0 < εs) (hX : ∀ i, 0 < X i)
    (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1)
    (hrel : ∀ i, (1 - εs) * P i ≤ Q i ∧ Q i ≤ (1 + εs) * P i) :
    (1 - εs) * (∑ i, X i * P i) < ∑ i, X i * Q i ∧
      ∑ i, X i * Q i < (1 + εs) * (∑ i, X i * P i) := by
  have hle := sampling_error_mean_le (fun i ↦ (hX i).le) hrel
  constructor
  · refine lt_of_le_of_ne hle.1 fun heq ↦ ?_
    have hsum0 : ∑ i, X i * (Q i - (1 - εs) * P i) = 0 := by
      have : ∑ i, X i * (Q i - (1 - εs) * P i) =
          (∑ i, X i * Q i) - (1 - εs) * (∑ i, X i * P i) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    have hall : ∀ i : Fin Nd, X i * (Q i - (1 - εs) * P i) = 0 := fun i ↦
      (sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hX j).le (sub_nonneg.mpr (hrel j).1)).mp hsum0 i (mem_univ i)
    have hQP : ∀ i : Fin Nd, Q i = (1 - εs) * P i := by
      intro i
      rcases mul_eq_zero.mp (hall i) with h | h
      · exact absurd h (hX i).ne'
      · linarith
    have hsum_eq : ∑ i, Q i = (1 - εs) * ∑ i, P i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ hQP i
    rw [hQ, hP, mul_one] at hsum_eq
    linarith
  · refine lt_of_le_of_ne hle.2.1 fun heq ↦ ?_
    have hsum0 : ∑ i, X i * ((1 + εs) * P i - Q i) = 0 := by
      have : ∑ i, X i * ((1 + εs) * P i - Q i) =
          (1 + εs) * (∑ i, X i * P i) - (∑ i, X i * Q i) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    have hall : ∀ i : Fin Nd, X i * ((1 + εs) * P i - Q i) = 0 := fun i ↦
      (sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hX j).le (sub_nonneg.mpr (hrel j).2)).mp hsum0 i (mem_univ i)
    have hQP : ∀ i : Fin Nd, Q i = (1 + εs) * P i := by
      intro i
      rcases mul_eq_zero.mp (hall i) with h | h
      · exact absurd h (hX i).ne'
      · linarith
    have hsum_eq : ∑ i, Q i = (1 + εs) * ∑ i, P i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ hQP i
    rw [hQ, hP, mul_one] at hsum_eq
    linarith

/-! ### Classical Monte-Carlo MSE decomposition -/

/-- **Classical Monte-Carlo MSE decomposition**:
for `N_s > 0` mutually independent samples `X_1, ..., X_{N_s}` in `L²(P)` with common mean
`μ' = μ + ε_d + ε_s` and common variance `σ²`, the sample mean `(1 / N_s) ∑ X_j` satisfies
`𝔼[(μ - X̄)²] = σ² / N_s + (ε_d + ε_s)²`. -/
theorem classical_mc_mse_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Ns : ℕ} (hNs : 0 < Ns) {X : Fin Ns → Ω → ℝ} {μ εd εs σ2 : ℝ}
    (hindep : iIndepFun X P)
    (hL2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, P[X j] = μ + εd + εs)
    (hvar : ∀ j, Var[X j; P] = σ2) :
    mse μ (fun ω ↦ (1 / (Ns : ℝ)) * ∑ j : Fin Ns, X j ω) P =
      σ2 / (Ns : ℝ) + (εd + εs) ^ 2 := by
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.mpr hNs
  have hNs_ne : (Ns : ℝ) ≠ 0 := hNs_pos.ne'
  let μ' : ℝ := μ + εd + εs
  let Xbar : Ω → ℝ := fun ω ↦ (1 / (Ns : ℝ)) * ∑ j : Fin Ns, X j ω
  have hXbar_L2 : MemLp Xbar 2 P :=
    (memLp_finsetSum univ fun j _ ↦ hL2 j).const_mul (1 / (Ns : ℝ))
  have hXbar_int : Integrable Xbar P := hXbar_L2.integrable one_le_two
  have hXbar_mean : P[Xbar] = μ' := by
    have hsum_int : ∫ ω, (∑ j : Fin Ns, X j ω) ∂P = ∑ j : Fin Ns, P[X j] :=
      integral_finsetSum univ fun j _ ↦ (hL2 j).integrable one_le_two
    calc P[Xbar]
        = (1 / (Ns : ℝ)) * ∫ ω, (∑ j : Fin Ns, X j ω) ∂P := integral_const_mul _ _
      _ = (1 / (Ns : ℝ)) * ∑ j : Fin Ns, P[X j] := by rw [hsum_int]
      _ = (1 / (Ns : ℝ)) * ((Ns : ℝ) * μ') := by
          simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ']
      _ = μ' := by field_simp [hNs_ne]
  have hvar_Xbar : Var[Xbar; P] = σ2 / (Ns : ℝ) := by
    have hsum_var : Var[fun ω ↦ ∑ j : Fin Ns, X j ω; P] = ∑ j : Fin Ns, Var[X j; P] := by
      rw [variance_fun_sum hL2]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · exact covariance_self (hL2 i).aestronglyMeasurable.aemeasurable
      · intro j _ hji
        exact (hindep.indepFun hji.symm).covariance_eq_zero (hL2 i) (hL2 j)
      · intro habs; exact absurd (mem_univ _) habs
    have hsmul : Xbar = (1 / (Ns : ℝ)) • fun ω ↦ ∑ j : Fin Ns, X j ω := by
      funext ω; simp [Xbar]
    rw [hsmul, variance_smul, hsum_var]
    simp only [hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNs_ne]
  have hvar_eq : ∫ ω, (μ' - Xbar ω) ^ 2 ∂P = σ2 / (Ns : ℝ) := by
    have hsymm : ∀ ω, (μ' - Xbar ω) ^ 2 = (Xbar ω - P[Xbar]) ^ 2 := fun ω ↦ by
      rw [hXbar_mean]; ring
    simp_rw [hsymm]
    rw [← variance_eq_integral hXbar_L2.aestronglyMeasurable.aemeasurable, hvar_Xbar]
  have hdiff_L2 : MemLp (fun ω ↦ μ' - Xbar ω) 2 P := (memLp_const μ').sub hXbar_L2
  have hdiff_sq_int : Integrable (fun ω ↦ (μ' - Xbar ω) ^ 2) P := hdiff_L2.integrable_sq
  have hdiff_int : Integrable (fun ω ↦ μ' - Xbar ω) P := hdiff_L2.integrable one_le_two
  have hcross_zero : ∫ ω, (μ' - Xbar ω) ∂P = 0 := by
    rw [integral_sub (integrable_const μ') hXbar_int, integral_const, probReal_univ, one_smul,
      hXbar_mean, sub_self]
  have hexpand : ∀ ω, (μ - Xbar ω) ^ 2 =
      ((μ' - Xbar ω) ^ 2 + (εd + εs) ^ 2) - 2 * (εd + εs) * (μ' - Xbar ω) := by
    intro ω
    dsimp only [μ']
    ring
  have hsum_int : Integrable (fun ω ↦ (μ' - Xbar ω) ^ 2 + (εd + εs) ^ 2) P :=
    hdiff_sq_int.add (integrable_const _)
  rw [mse_eq_integral]
  change ∫ ω, (μ - Xbar ω) ^ 2 ∂P = σ2 / (Ns : ℝ) + (εd + εs) ^ 2
  simp_rw [hexpand]
  rw [integral_sub hsum_int (hdiff_int.const_mul _),
    integral_add hdiff_sq_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul, hcross_zero, mul_zero, sub_zero, hvar_eq]

/-- **Bounded-support classical Monte-Carlo MSE upper bound (`\label{eqn200}` + Popoviciu)**:
if each sample lies in `[x_l, x_u]` almost surely, `|ε_d| ≤ ε_{d,max}`, and `|ε_s| ≤ ε_{s,max}`,
then `𝔼[(μ - X̄)²] ≤ ((x_u - x_l) / 2)² / N_s + (ε_{d,max} + ε_{s,max})²`. -/
theorem classical_mc_mse_bounded_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Ns : ℕ} (hNs : 0 < Ns) {X : Fin Ns → Ω → ℝ} {μ εd εs εdMax εsMax xL xU σ2 : ℝ}
    (hindep : iIndepFun X P)
    (hL2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, P[X j] = μ + εd + εs)
    (hvar : ∀ j, Var[X j; P] = σ2)
    (hbdd : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc xL xU)
    (hεd : |εd| ≤ εdMax) (hεs : |εs| ≤ εsMax) :
    mse μ (fun ω ↦ (1 / (Ns : ℝ)) * ∑ j : Fin Ns, X j ω) P ≤
      ((xU - xL) / 2) ^ 2 / (Ns : ℝ) + (εdMax + εsMax) ^ 2 := by
  rw [classical_mc_mse_decomp hNs hindep hL2 hmean hvar]
  have hσ2 : σ2 ≤ ((xU - xL) / 2) ^ 2 := by
    let j0 : Fin Ns := ⟨0, hNs⟩
    rw [← hvar j0]
    exact variance_le_sq_of_bounded (hbdd j0) (hL2 j0).aestronglyMeasurable.aemeasurable
  have hbias : (εd + εs) ^ 2 ≤ (εdMax + εsMax) ^ 2 := by
    have habs : |εd + εs| ≤ εdMax + εsMax := le_trans (abs_add_le εd εs) (add_le_add hεd hεs)
    have hnonneg : 0 ≤ εdMax + εsMax := le_trans (abs_nonneg _) habs
    nlinarith [sq_abs (εd + εs), abs_nonneg (εd + εs)]
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.mpr hNs
  have hdiv : σ2 / (Ns : ℝ) ≤ ((xU - xL) / 2) ^ 2 / (Ns : ℝ) :=
    div_le_div_of_nonneg_right hσ2 hNs_pos.le
  linarith

/-! ### Digital parameter schedule & `Õ(1 / ε²)` complexity (`\label{eqn201}`–`\label{eqn203}`) -/

/-- Number of bits `n = ⌈log₂(⌈4 C_d / ε⌉ + 1)⌉` determining the power-of-two grid size
`N_d = 2 ^ n` (`\label{eqn201}`–`\label{eqn202}`). -/
noncomputable def mcGridBits (Cd ε : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (4 * Cd / ε) + 1)

/-- Relative sampling error tolerance `ε_{s,max} = ε / (4 M)` for distributions with mean bound
`μ_d ≤ M`. -/
noncomputable def mcSampleTol (M ε : ℝ) : ℝ :=
  ε / (4 * M)

/-- Classical Monte-Carlo sample count `N_s = ⌈Δx² / (2 ε²)⌉ + 1`. -/
noncomputable def mcSampleCount (Δx ε : ℝ) : ℕ :=
  Nat.ceil (Δx ^ 2 / (2 * ε ^ 2)) + 1

/-- The parameter schedule `(mcGridBits, mcSampleTol, mcSampleCount)` guarantees overall
`RMSE ≤ ε` for every `ε > 0`. -/
theorem classical_mc_schedule_achieves_rmse {Δx Cd M ε : ℝ}
    (hCd : 0 < Cd) (hM : 0 < M) (hε : 0 < ε) :
    let Nd : ℕ := 2 ^ mcGridBits Cd ε
    let Ns : ℕ := mcSampleCount Δx ε
    let εdMax : ℝ := Cd / (Nd : ℝ)
    let εsMax : ℝ := mcSampleTol M ε * M
    0 < Nd ∧ 0 < Ns ∧
      Real.sqrt (((Δx / 2) ^ 2) / (Ns : ℝ) + (εdMax + εsMax) ^ 2) ≤ ε := by
  intro Nd Ns εdMax εsMax
  have hNd_pos : 0 < Nd := Nat.pos_of_ne_zero (by positivity)
  have hNs_pos : 0 < Ns := Nat.succ_pos _
  have hNd_ge : 4 * Cd / ε ≤ (Nd : ℝ) := by
    have hclog : Nat.ceil (4 * Cd / ε) + 1 ≤ Nd :=
      Nat.le_pow_clog (by norm_num : 1 < 2) _
    have hcast : (Nat.ceil (4 * Cd / ε) : ℝ) ≤ (Nd : ℝ) := by
      have : Nat.ceil (4 * Cd / ε) ≤ Nd := by omega
      exact_mod_cast this
    exact le_trans (Nat.le_ceil _) hcast
  have hεd_le : εdMax ≤ ε / 4 := by
    have hNdR : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr hNd_pos
    rw [show εdMax = Cd / (Nd : ℝ) from rfl, div_le_iff₀ hNdR]
    have hmul : 4 * Cd ≤ (Nd : ℝ) * ε := by
      have := (div_le_iff₀ hε).mp hNd_ge
      linarith
    linarith
  have hεs_eq : εsMax = ε / 4 := by
    dsimp only [εsMax, mcSampleTol]
    field_simp [hM.ne']
  have hNs_ge : Δx ^ 2 / (2 * ε ^ 2) ≤ (Ns : ℝ) := by
    have hcast : (Nat.ceil (Δx ^ 2 / (2 * ε ^ 2)) : ℝ) ≤ (Ns : ℝ) := by
      dsimp only [Ns, mcSampleCount]
      push_cast
      linarith
    exact le_trans (Nat.le_ceil _) hcast
  have hvar_le : (Δx / 2) ^ 2 / (Ns : ℝ) ≤ ε ^ 2 / 2 := by
    have hNsR : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.mpr hNs_pos
    rw [div_le_iff₀ hNsR]
    have hmul : Δx ^ 2 ≤ (Ns : ℝ) * (2 * ε ^ 2) := (div_le_iff₀ (by positivity)).mp hNs_ge
    nlinarith
  have hsq_le : (Δx / 2) ^ 2 / (Ns : ℝ) + (εdMax + εsMax) ^ 2 ≤ ε ^ 2 := by
    have hεd_nonneg : 0 ≤ εdMax := div_nonneg hCd.le (Nat.cast_nonneg _)
    have hsum_le : εdMax + εsMax ≤ ε / 2 := by linarith
    have hsum_sq : (εdMax + εsMax) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
    nlinarith
  refine ⟨hNd_pos, hNs_pos, ?_⟩
  exact Real.sqrt_le_iff.mpr ⟨hε.le, hsq_le⟩

private theorem eventually_lt_nhdsWithin_Ioi {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < a := by
  have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < a :=
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  exact h1.and h2

private theorem pow_clog_two_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  by_cases hk1 : k = 1
  · subst hk1
    norm_num [Nat.clog_one_right]
  · have hlt1 : 1 < k := lt_of_le_of_ne hk (Ne.symm hk1)
    have hpred : 2 ^ (Nat.clog 2 k).pred < k := Nat.pow_pred_clog_lt_self 2 hlt1
    have hclog_pos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) hlt1
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k).pred := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hclog_pos, pow_succ']
    omega

/-- **Polynomial grid size**: the power-of-two grid size `N_d = 2 ^ n` satisfies
`N_d = O(1 / ε)` (in particular `Poly(1 / ε)`) as `ε → 0⁺`. -/
theorem mcGridSize_isBigO {Cd : ℝ} (hCd : 0 < Cd) :
    (fun ε : ℝ ↦ ((2 ^ mcGridBits Cd ε : ℕ) : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ 1 / ε) := by
  rw [isBigO_iff]
  refine ⟨8 * Cd + 4, ?_⟩
  filter_upwards [eventually_lt_nhdsWithin_Ioi (a := 1) zero_lt_one] with ε ⟨hεpos, hεlt1⟩
  have hpow_le : 2 ^ mcGridBits Cd ε ≤ 2 * (Nat.ceil (4 * Cd / ε) + 1) :=
    pow_clog_two_le (Nat.succ_pos _)
  have hceil_le : (Nat.ceil (4 * Cd / ε) : ℝ) < 4 * Cd / ε + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hεpos.le)
  have hcast : ((2 ^ mcGridBits Cd ε : ℕ) : ℝ) ≤ 2 * ((Nat.ceil (4 * Cd / ε) : ℝ) + 1) := by
    have hcast0 :
        ((2 ^ mcGridBits Cd ε : ℕ) : ℝ) ≤ ((2 * (Nat.ceil (4 * Cd / ε) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow_le
    simpa [Nat.cast_mul, Nat.cast_add] using hcast0
  have h1le : (1 : ℝ) ≤ 1 / ε := by
    rw [one_le_div hεpos]
    exact hεlt1.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hbound : 2 * ((Nat.ceil (4 * Cd / ε) : ℝ) + 1) ≤ (8 * Cd + 4) * (1 / ε) := by
    have h4 : 4 * Cd / ε = 4 * Cd * (1 / ε) := by ring
    linarith
  linarith

/-- **Logarithmic bit count**: the number of bits `n = mcGridBits Cd ε`
satisfies `n = O(|log (1 / ε)|)` as `ε → 0⁺`. -/
theorem mcGridBits_isBigO {Cd : ℝ} (hCd : 0 < Cd) :
    (fun ε : ℝ ↦ (mcGridBits Cd ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ |Real.log (1 / ε)|) := by
  have hδ : 0 < min (Real.exp (-1)) (1 / (8 * Cd + 4)) := by positivity
  rw [isBigO_iff]
  refine ⟨4 / Real.log 2, ?_⟩
  filter_upwards [eventually_lt_nhdsWithin_Ioi hδ] with ε ⟨hεpos, hεlt⟩
  have hε_exp : ε < Real.exp (-1) := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε_C : ε < 1 / (8 * Cd + 4) := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hε_lt1 : ε < 1 := lt_trans hε_exp (by rw [Real.exp_lt_one_iff]; norm_num)
  have hlog_ge1 : 1 ≤ Real.log (1 / ε) := by
    have hexp_le : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hεpos]
      have h1 : ε * Real.exp 1 < Real.exp (-1) * Real.exp 1 :=
        mul_lt_mul_of_pos_right hε_exp (Real.exp_pos 1)
      rw [← Real.exp_add] at h1
      simpa [mul_comm] using h1.le
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hpow_le : ((2 ^ mcGridBits Cd ε : ℕ) : ℝ) ≤ (8 * Cd + 4) * (1 / ε) := by
    have h1 : 2 ^ mcGridBits Cd ε ≤ 2 * (Nat.ceil (4 * Cd / ε) + 1) :=
      pow_clog_two_le (Nat.succ_pos _)
    have hceil_le : (Nat.ceil (4 * Cd / ε) : ℝ) < 4 * Cd / ε + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hεpos.le)
    have hcast : ((2 ^ mcGridBits Cd ε : ℕ) : ℝ) ≤ 2 * ((Nat.ceil (4 * Cd / ε) : ℝ) + 1) := by
      have hcast0 :
          ((2 ^ mcGridBits Cd ε : ℕ) : ℝ) ≤ ((2 * (Nat.ceil (4 * Cd / ε) + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      simpa [Nat.cast_mul, Nat.cast_add] using hcast0
    have h1le : (1 : ℝ) ≤ 1 / ε := by rw [one_le_div hεpos]; exact hε_lt1.le
    have h4 : 4 * Cd / ε = 4 * Cd * (1 / ε) := by ring
    linarith
  have hsq_le : ((2 ^ mcGridBits Cd ε : ℕ) : ℝ) ≤ (1 / ε) ^ 2 := by
    have hC_le : 8 * Cd + 4 ≤ 1 / ε := by
      rw [le_div_iff₀ hεpos]
      have hposC : 0 < 8 * Cd + 4 := by positivity
      have := (lt_div_iff₀ hposC).mp hε_C
      linarith
    have hmul : (8 * Cd + 4) * (1 / ε) ≤ (1 / ε) * (1 / ε) :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    linarith [show (1 / ε) * (1 / ε) = (1 / ε) ^ 2 by ring]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbits_le : (mcGridBits Cd ε : ℝ) * Real.log 2 ≤ 2 * Real.log (1 / ε) := by
    have hpow_pos : (0 : ℝ) < ((2 ^ mcGridBits Cd ε : ℕ) : ℝ) := by positivity
    have hlog_mono := Real.log_le_log hpow_pos hsq_le
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog_mono
    simpa using hlog_mono
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (abs_nonneg _),
    abs_of_pos hlog_pos]
  have hdiv : (mcGridBits Cd ε : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / ε) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith
  have h2le4 : (2 / Real.log 2) * Real.log (1 / ε) ≤ (4 / Real.log 2) * Real.log (1 / ε) := by
    have : 2 / Real.log 2 ≤ 4 / Real.log 2 := div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le
    exact mul_le_mul_of_nonneg_right this hlog_pos.le
  linarith

/-- Sample count `mcSampleCount Δx ε` satisfies `N_s = O(1 / ε²)` as `ε → 0⁺`. -/
theorem mcSampleCount_isBigO (Δx : ℝ) :
    (fun ε : ℝ ↦ (mcSampleCount Δx ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ 1 / ε ^ 2) := by
  rw [isBigO_iff]
  refine ⟨Δx ^ 2 / 2 + 2, ?_⟩
  filter_upwards [eventually_lt_nhdsWithin_Ioi (a := 1) zero_lt_one] with ε ⟨hεpos, hεlt1⟩
  have hceil_le : (Nat.ceil (Δx ^ 2 / (2 * ε ^ 2)) : ℝ) < Δx ^ 2 / (2 * ε ^ 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h1le : (1 : ℝ) ≤ 1 / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hεpos)]
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  unfold mcSampleCount
  push_cast
  have hrew : Δx ^ 2 / (2 * ε ^ 2) = (Δx ^ 2 / 2) * (1 / ε ^ 2) := by ring
  linarith

/-- **Digital Classical Monte-Carlo Complexity**:
combining `N_s = O(1 / ε²)` samples with Applegate–Kannan sampling complexity
`O(log(1 / ε_{s,max}) + log N_d)` and `Poly(n)` bit arithmetic
yields overall digital computational complexity `Õ(1 / ε²)`. -/
theorem classical_mc_complexity_softBigO {Δx Cd M Cop : ℝ} {d : ℕ}
    (hCd : 0 < Cd) (hM : 0 < M) (hCop : 0 < Cop)
    {ops : ℝ → ℝ} (hops_nonneg : ∀ ε > 0, 0 ≤ ops ε)
    (hops_le : ∀ ε > 0,
      ops ε ≤ (mcSampleCount Δx ε : ℝ) *
        (Cop * (1 + |Real.log (1 / mcSampleTol M ε)| +
          |Real.log ((2 ^ mcGridBits Cd ε : ℕ) : ℝ)| + (mcGridBits Cd ε : ℝ)) ^ d)) :
    IsSoftBigO ops (fun ε ↦ 1 / ε ^ 2) := by
  refine isSoftBigO_of_isBigO d ?_
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : (fun ε : ℝ ↦ (mcGridBits Cd ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ |Real.log (1 / ε)|) := mcGridBits_isBigO hCd
  have hNs : (fun ε : ℝ ↦ (mcSampleCount Δx ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ 1 / ε ^ 2) := mcSampleCount_isBigO Δx
  rw [isBigO_iff] at hC1 hNs
  rcases hC1 with ⟨Kbits, hKbits⟩
  rcases hNs with ⟨KNs, hKNs⟩
  have hKbits_nn : 0 ≤ Kbits := by
    have h0 := (eventually_lt_nhdsWithin_Ioi (a := Real.exp (-1)) (Real.exp_pos _)).and hKbits
    rcases h0.exists with ⟨ε, ⟨hεpos, hεlt⟩, hle⟩
    have hlog_pos : 0 < |Real.log (1 / ε)| := by
      have : 1 < 1 / ε := by
        rw [one_lt_div hεpos]
        exact lt_trans hεlt (by rw [Real.exp_lt_one_iff]; norm_num)
      exact abs_pos.mpr (Real.log_pos this).ne'
    have hnn : 0 ≤ Kbits * |Real.log (1 / ε)| := by
      have := le_trans (norm_nonneg _) hle
      simpa [Real.norm_of_nonneg (abs_nonneg _)] using this
    exact nonneg_of_mul_nonneg_left hnn hlog_pos
  have hKNs_nn : 0 ≤ KNs := by
    have h0 := (eventually_lt_nhdsWithin_Ioi (a := 1) zero_lt_one).and hKNs
    rcases h0.exists with ⟨ε, ⟨hεpos, _⟩, hle⟩
    have hpos : 0 < 1 / ε ^ 2 := by positivity
    have hnn : 0 ≤ KNs * (1 / ε ^ 2) := by
      have := le_trans (norm_nonneg _) hle
      simpa [Real.norm_of_nonneg hpos.le] using this
    exact nonneg_of_mul_nonneg_left hnn hpos
  let Klog : ℝ := 1 + (1 + |Real.log (4 * M)|) + (Real.log 2 + 1) * Kbits
  have hKlog_nn : 0 ≤ Klog := by positivity
  rw [isBigO_iff]
  refine ⟨KNs * (Cop * Klog ^ d), ?_⟩
  have hδ : 0 < Real.exp (-1) := Real.exp_pos (-1)
  filter_upwards [eventually_lt_nhdsWithin_Ioi hδ, hKbits, hKNs] with ε ⟨hεpos, hεlt⟩ hbits hns
  have hlog_ge1 : 1 ≤ Real.log (1 / ε) := by
    have hexp_le : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hεpos]
      have h1 : ε * Real.exp 1 < Real.exp (-1) * Real.exp 1 :=
        mul_lt_mul_of_pos_right hεlt (Real.exp_pos 1)
      rw [← Real.exp_add] at h1
      simpa [mul_comm] using h1.le
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have habs_log : |Real.log (1 / ε)| = Real.log (1 / ε) := abs_of_pos hlog_pos
  have hbits_bound : (mcGridBits Cd ε : ℝ) ≤ Kbits * |Real.log (1 / ε)| := by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (abs_nonneg _)] using hbits
  have hns_bound : (mcSampleCount Δx ε : ℝ) ≤ KNs * (1 / ε ^ 2) := by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ε ^ 2)] using hns
  have htol_log :
      |Real.log (1 / mcSampleTol M ε)| ≤ (1 + |Real.log (4 * M)|) * |Real.log (1 / ε)| := by
    have heq : 1 / mcSampleTol M ε = (4 * M) * (1 / ε) := by
      unfold mcSampleTol
      field_simp [hM.ne', hεpos.ne']
    rw [heq, Real.log_mul (by positivity) (by positivity)]
    calc |Real.log (4 * M) + Real.log (1 / ε)|
        ≤ |Real.log (4 * M)| + |Real.log (1 / ε)| := abs_add_le _ _
      _ ≤ |Real.log (4 * M)| * |Real.log (1 / ε)| + |Real.log (1 / ε)| := by
          have : |Real.log (4 * M)| ≤ |Real.log (4 * M)| * |Real.log (1 / ε)| := by
            nlinarith [abs_nonneg (Real.log (4 * M)), habs_log, hlog_ge1]
          linarith
      _ = (1 + |Real.log (4 * M)|) * |Real.log (1 / ε)| := by ring
  have hgrid_log :
      |Real.log ((2 ^ mcGridBits Cd ε : ℕ) : ℝ)| ≤ Real.log 2 * (mcGridBits Cd ε : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2_pos.le)]
    ring_nf
    rfl
  have hbase_le :
      1 + |Real.log (1 / mcSampleTol M ε)| + |Real.log ((2 ^ mcGridBits Cd ε : ℕ) : ℝ)| +
          (mcGridBits Cd ε : ℝ) ≤
        Klog * |Real.log (1 / ε)| := by
    have h1_le : (1 : ℝ) ≤ |Real.log (1 / ε)| := by rw [habs_log]; exact hlog_ge1
    have hgrid_le' :
        Real.log 2 * (mcGridBits Cd ε : ℝ) ≤ Real.log 2 * (Kbits * |Real.log (1 / ε)|) :=
      mul_le_mul_of_nonneg_left hbits_bound hlog2_pos.le
    dsimp only [Klog]
    linarith
  have hpow_bound :
      (1 + |Real.log (1 / mcSampleTol M ε)| + |Real.log ((2 ^ mcGridBits Cd ε : ℕ) : ℝ)| +
          (mcGridBits Cd ε : ℝ)) ^ d ≤
        Klog ^ d * |Real.log (1 / ε)| ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase_le d
  rw [Real.norm_of_nonneg (hops_nonneg ε hεpos),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ε ^ 2 * |Real.log (1 / ε)| ^ d)]
  calc ops ε
      ≤ (mcSampleCount Δx ε : ℝ) *
          (Cop * (1 + |Real.log (1 / mcSampleTol M ε)| +
            |Real.log ((2 ^ mcGridBits Cd ε : ℕ) : ℝ)| + (mcGridBits Cd ε : ℝ)) ^ d) :=
        hops_le ε hεpos
    _ ≤ (KNs * (1 / ε ^ 2)) * (Cop * (Klog ^ d * |Real.log (1 / ε)| ^ d)) := by
        refine mul_le_mul hns_bound ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow_bound hCop.le
    _ = KNs * (Cop * Klog ^ d) * (1 / ε ^ 2 * |Real.log (1 / ε)| ^ d) := by ring

end Papers.arxiv_2101_02240

end

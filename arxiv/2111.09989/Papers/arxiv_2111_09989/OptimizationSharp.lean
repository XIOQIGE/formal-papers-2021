module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.OptimizationMaxMin

import Mathlib.Tactic.Positivity

/-!
# Slope Counterexamples and Sharp Repaired Optimization Parameters

This module establishes concrete counterexamples showing where equations `(35)`–`(36)` and
`(38)`–`(39)` in `arxiv.tex` require additional slope
conditions, and defines the sharp repaired scaling parameters `xOptSharp`, `yOptSharp`,
`cStarSharp`, `fullSamplingThresholdSharp`, and `asympDenomSharp` that agree with `xOpt` and
`yOpt` under the slope conditions while attaining the Appendix C max-min unconditionally.

## Main declarations

- **Slope counterexamples**: `lowerMax_counterexample_case34`, `lowerMax_counterexample_case35`,
  `upperMax_counterexample_case37a`, and `upperMax_counterexample_case37b`.
- **Sharp repaired parameters**: `xOptSharp`, `yOptSharp`, `cStarSharp`,
  `fullSamplingThresholdSharp`, and `asympDenomSharp`.
- **Agreement with source formulas**: `xOptSharp_eq_xOpt_of_eq`, `yOptSharp_eq_yOpt_of_eq`,
  `xOptSharp_eq_xOpt_of_lt_lt`, `yOptSharp_eq_yOpt_of_lt_lt`,
  `xyOptSharp_eq_xyOpt_of_card_eq_l`, `xyOptSharp_eq_xyOpt_of_card_eq_u`,
  `xOptSharp_eq_xOpt_of_slope`, and `yOptSharp_eq_yOpt_of_slope`.
- **Bounds, threshold characterization, and unconditional attainment**: `xOptSharp_mem_Icc`,
  `yOptSharp_mem_Icc`, `cStarSharp_mem_Icc`, `xOptSharp_pos_of_l_lt_card`,
  `yOptSharp_pos_of_card_lt_u`, `xOptSharp_pos_or_yOptSharp_pos`, `xOptSharp_mono_K`,
  `yOptSharp_mono_K`, `xOptSharp_M_eq_one_or_yOptSharp_M_eq_one`, `sum_cStarSharp_eq`,
  `xOptSharp_mul_add_yOptSharp_mul_eq_min_threshold`, `xOptSharp_mul_add_yOptSharp_mul_le_K`,
  `sum_cStarSharp_le_K`, `cStarSharp_mem_budgetSimplex`, `one_le_fullSamplingThresholdSharp`,
  `fullSamplingThresholdSharp_le_M`, `xOptSharp_mul_add_yOptSharp_mul_eq_K_iff`,
  `xOptSharp_eq_M_and_yOptSharp_eq_M_iff`, `fullSamplingThresholdSharp_eq_sInf`,
  `asympDenomSharp_eq_M_iff`, `lowerMax_attained_sharp`, `upperMax_attained_sharp`, and
  `intOptVal_eq_r_mul_asympDenom`.

## Source correspondence

Covers `arxiv.tex` Theorem 5.1 (`\label{LB_gap_int_1}`–
`\label{LB_gap_int_12}`, equations `(35)`–`(39)`, lines 529–598), Proposition 5.2
(`\label{propo:prob_ao2}`, lines 795–812), equation `(50)` (`\label{Q2}`, line 774), and
Appendix C (lines 1796–1845).

## Formalization Notes

In `arxiv.tex` (arXiv:2111.09989), equations `(35)`–`(36)`
(`\label{LB_gap_int_1}`, $|A| = \ell > 0, r > 1$) and `(38)`–`(39)`
(`\label{LB_gap_int_11}`, $|A| = u < M, r < 1$) omit the slope
conditions $\hat{K}_A \le \theta_A \check{K}_A$ (or $z_A \ge 1$ and
$K \ge \check{K}_A + \hat{K}_A / z_A$) and $\theta_A \check{K}_A \le \hat{K}_A$ (or
$w_A \ge 1$ and $K \ge \hat{K}_A + \check{K}_A / w_A$). The four counterexamples in
`SlopeCounterexamples` show strict suboptimality of `(xOpt, yOpt)` when these conditions fail,
while `xOptSharp` and `yOptSharp` restore universal max-min attainment and preserve every
Remark and Proposition 5.2.
-/

@[expose] public section

namespace Papers.arxiv_2111_09989

section SlopeCounterexamples

/-- Counterexample for `(35)` (`\label{LB_gap_int_1}`, $|A| = \ell > 0, r > 1, z_A \ge 1,
K \le \hat{K}_A + z_A \check{K}_A$): with `I = (1, 10, 1)`, `J = (1, 1, 1)`, `A = {0, 1}`,
`l = 2, u = 3, r = 2, K = 1`, `(xOpt, yOpt) = (10/21, 10/21)` gives `20/21 < 1`. -/
theorem lowerMax_counterexample_case34 :
    let I : Fin 3 → ℝ := fun i ↦ if i = 1 then 10 else 1
    let J : Fin 3 → ℝ := fun _ ↦ 1
    let A : Finset (Fin 3) := {0, 1}
    (∀ i, 0 < I i ∧ 0 < J i) ∧
      2 ≤ A.card ∧ A.card ≤ 3 ∧ A.card = 2 ∧
      1 ≤ klRatio I J A / (2 - 1) ∧
      1 ≤ anomBudget I A + (klRatio I J A / (2 - 1)) * nullBudget J A ∧
      (xOpt 2 3 I J A 2 1, yOpt 2 3 I J A 2 1) ∈
        reducedBudget (anomBudget I A) (nullBudget J A) 1 ∧
      (0, 1) ∈ reducedBudget (anomBudget I A) (nullBudget J A) 1 ∧
      liftSampling I J A 0 1 ∈ budgetSimplex 3 1 ∧
      lowerObj (minAnomKL I A) (minNullKL J A) 2
        (xOpt 2 3 I J A 2 1, yOpt 2 3 I J A 2 1) <
        lowerObj (minAnomKL I A) (minNullKL J A) 2 (0, 1) := by
  intro I J A
  have hI : ∀ i, 0 < I i := fun i ↦ by dsimp [I]; split_ifs <;> norm_num
  have hJ : ∀ i, 0 < J i := fun _ ↦ zero_lt_one
  have hAcard : A.card = 2 := by decide
  have hAc : Aᶜ = ({2} : Finset (Fin 3)) := by decide
  have hIa : minAnomKL I A = 1 := by
    rw [minAnomKL_of_nonempty I A (by decide)]
    exact le_antisymm (Finset.inf'_le I (by decide : (0 : Fin 3) ∈ A))
      (Finset.le_inf' (by decide) I fun i _ ↦ by dsimp [I]; split_ifs <;> norm_num)
  have hJa : minNullKL J A = 1 := by
    rw [minNullKL_def, minAnomKL_of_nonempty J Aᶜ (by decide)]
    exact le_antisymm (Finset.inf'_le J (by decide : (2 : Fin 3) ∈ Aᶜ))
      (Finset.le_inf' (by decide) J fun _ _ ↦ by norm_num [J])
  have hKa : anomBudget I A = 11 / 10 := by
    rw [anomBudget_def, hIa]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hsum : ∑ i ∈ A, 1 / I i = 1 / I 0 + 1 / I 1 := Finset.sum_pair h01
    rw [hsum]
    norm_num [I]
  have hKc : nullBudget J A = 1 := by
    rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hJa, hAc, Finset.sum_singleton]
    norm_num [J]
  have hθ : klRatio I J A = 1 := by rw [klRatio_def, hIa, hJa, div_one]
  have hx : xOpt 2 3 I J A 2 1 = 10 / 21 := by
    rw [xOpt_eq_of_card_eq_l_gt_le (by omega) hAcard (by omega) (by norm_num)
      (Or.inl (by rw [hθ]; norm_num)), hKa, hKc, hθ]
    norm_num
  have hy : yOpt 2 3 I J A 2 1 = 10 / 21 := by
    rw [yOpt_eq_of_card_eq_l_gt_le (by omega) hAcard (by omega) (by norm_num)
      (Or.inl (by rw [hθ]; norm_num)), hKa, hKc, hθ]
    norm_num
  have hp01 : (0, 1) ∈ reducedBudget (anomBudget I A) (nullBudget J A) 1 := by
    rw [mem_reducedBudget_iff, hKa, hKc]; norm_num
  refine ⟨fun i ↦ ⟨hI i, hJ i⟩, by omega, by omega, hAcard, ?_, ?_, ?_, hp01,
    liftSampling_mem_budgetSimplex hI hJ hp01, ?_⟩
  · rw [hθ]; norm_num
  · rw [hKa, hKc, hθ]; norm_num
  · rw [mem_reducedBudget_iff, hx, hy, hKa, hKc]; norm_num
  · rw [hx, hy, hIa, hJa, lowerObj_def, lowerObj_def]; norm_num

/-- Counterexample for `(36)` (`\label{LB_gap_int_2}`, $|A| = \ell > 0, r > 1, z_A < 1,
K > \hat{K}_A + z_A \check{K}_A$): with `I = (1, 1)`, `J = (10, 10)`, `A = {0}`,
`l = 1, u = 2, r = 2, K = 3/2`, `(xOpt, yOpt) = (1, 1/2)` achieves `6 < 21/2`. -/
theorem lowerMax_counterexample_case35 :
    let I : Fin 2 → ℝ := fun _ ↦ 1
    let J : Fin 2 → ℝ := fun _ ↦ 10
    let A : Finset (Fin 2) := {0}
    (∀ i, 0 < I i ∧ 0 < J i) ∧
      1 ≤ A.card ∧ A.card ≤ 2 ∧ A.card = 1 ∧
      klRatio I J A / (2 - 1) < 1 ∧
      anomBudget I A + (klRatio I J A / (2 - 1)) * nullBudget J A < 3 / 2 ∧
      (xOpt 1 2 I J A 2 (3 / 2), yOpt 1 2 I J A 2 (3 / 2)) ∈
        reducedBudget (anomBudget I A) (nullBudget J A) (3 / 2) ∧
      (1 / 2, 1) ∈ reducedBudget (anomBudget I A) (nullBudget J A) (3 / 2) ∧
      liftSampling I J A (1 / 2) 1 ∈ budgetSimplex 2 (3 / 2) ∧
      lowerObj (minAnomKL I A) (minNullKL J A) 2
        (xOpt 1 2 I J A 2 (3 / 2), yOpt 1 2 I J A 2 (3 / 2)) <
        lowerObj (minAnomKL I A) (minNullKL J A) 2 (1 / 2, 1) := by
  intro I J A
  have hI : ∀ i, 0 < I i := fun _ ↦ zero_lt_one
  have hJ : ∀ i, 0 < J i := fun _ ↦ by norm_num [J]
  have hAcard : A.card = 1 := by decide
  have hAc : Aᶜ = ({1} : Finset (Fin 2)) := by decide
  have hIa : minAnomKL I A = 1 := by
    rw [minAnomKL_of_nonempty I A (by decide)]
    exact le_antisymm (Finset.inf'_le I (by decide : (0 : Fin 2) ∈ A))
      (Finset.le_inf' (by decide) I fun _ _ ↦ by norm_num [I])
  have hJa : minNullKL J A = 10 := by
    rw [minNullKL_def, minAnomKL_of_nonempty J Aᶜ (by decide)]
    exact le_antisymm (Finset.inf'_le J (by decide : (1 : Fin 2) ∈ Aᶜ))
      (Finset.le_inf' (by decide) J fun _ _ ↦ by norm_num [J])
  have hKa : anomBudget I A = 1 := by
    rw [anomBudget_def, hIa, Finset.sum_singleton]; norm_num [I]
  have hKc : nullBudget J A = 1 := by
    rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hJa, hAc, Finset.sum_singleton]
    norm_num [J]
  have hθ : klRatio I J A = 1 / 10 := by rw [klRatio_def, hIa, hJa]
  have hz : klRatio I J A / (2 - 1) < 1 := by rw [hθ]; norm_num
  have hKbd : anomBudget I A + (klRatio I J A / (2 - 1)) * nullBudget J A < 3 / 2 := by
    rw [hKa, hKc, hθ]; norm_num
  have hx : xOpt 1 2 I J A 2 (3 / 2) = 1 :=
    xOpt_eq_of_card_eq_l_gt_gt (by omega) hAcard (by omega) (by norm_num) hz hKbd
  have hy : yOpt 1 2 I J A 2 (3 / 2) = 1 / 2 := by
    rw [yOpt_eq_of_card_eq_l_gt_gt (by omega) hAcard (by omega) (by norm_num) hz hKbd, hKa, hKc]
    norm_num
  have hp : (1 / 2, 1) ∈ reducedBudget (anomBudget I A) (nullBudget J A) (3 / 2) := by
    rw [mem_reducedBudget_iff, hKa, hKc]; norm_num
  refine ⟨fun i ↦ ⟨hI i, hJ i⟩, by omega, by omega, hAcard, hz, hKbd, ?_, hp,
    liftSampling_mem_budgetSimplex hI hJ hp, ?_⟩
  · rw [mem_reducedBudget_iff, hx, hy, hKa, hKc]; norm_num
  · rw [hx, hy, hIa, hJa, lowerObj_def, lowerObj_def]; norm_num

/-- Counterexample for `(38)` (`\label{LB_gap_int_11}`, $|A| = u < M, r < 1, w_A \ge 1,
K \le \check{K}_A + w_A \hat{K}_A$): with `I = (1, 1, 1)`, `J = (1, 1, 10)`, `A = {0}`,
`l = 0, u = 1, r = 2/3, K = 1`, `(xOpt, yOpt) = (20/31, 10/31)` gives `20/31 < 2/3`. -/
theorem upperMax_counterexample_case37a :
    let I : Fin 3 → ℝ := fun _ ↦ 1
    let J : Fin 3 → ℝ := fun i ↦ if i = 2 then 10 else 1
    let A : Finset (Fin 3) := {0}
    (∀ i, 0 < I i ∧ 0 < J i) ∧
      0 ≤ A.card ∧ A.card ≤ 1 ∧ A.card = 1 ∧ 1 < 3 ∧
      1 ≤ (1 / klRatio I J A) / (1 / (2 / 3) - 1) ∧
      1 ≤ nullBudget J A + ((1 / klRatio I J A) / (1 / (2 / 3) - 1)) * anomBudget I A ∧
      (xOpt 0 1 I J A (2 / 3) 1, yOpt 0 1 I J A (2 / 3) 1) ∈
        reducedBudget (anomBudget I A) (nullBudget J A) 1 ∧
      (1, 0) ∈ reducedBudget (anomBudget I A) (nullBudget J A) 1 ∧
      liftSampling I J A 1 0 ∈ budgetSimplex 3 1 ∧
      upperObj (minAnomKL I A) (minNullKL J A) (2 / 3)
        (xOpt 0 1 I J A (2 / 3) 1, yOpt 0 1 I J A (2 / 3) 1) <
        upperObj (minAnomKL I A) (minNullKL J A) (2 / 3) (1, 0) := by
  intro I J A
  have hI : ∀ i, 0 < I i := fun _ ↦ zero_lt_one
  have hJ : ∀ i, 0 < J i := fun i ↦ by dsimp [J]; split_ifs <;> norm_num
  have hAcard : A.card = 1 := by decide
  have hAc : Aᶜ = ({1, 2} : Finset (Fin 3)) := by decide
  have hIa : minAnomKL I A = 1 := by
    rw [minAnomKL_of_nonempty I A (by decide)]
    exact le_antisymm (Finset.inf'_le I (by decide : (0 : Fin 3) ∈ A))
      (Finset.le_inf' (by decide) I fun _ _ ↦ by norm_num [I])
  have hJa : minNullKL J A = 1 := by
    rw [minNullKL_def, minAnomKL_of_nonempty J Aᶜ (by decide)]
    exact le_antisymm (Finset.inf'_le J (by decide : (1 : Fin 3) ∈ Aᶜ))
      (Finset.le_inf' (by decide) J fun j _ ↦ by dsimp [J]; split_ifs <;> norm_num)
  have hKa : anomBudget I A = 1 := by
    rw [anomBudget_def, hIa, Finset.sum_singleton]; norm_num [I]
  have hKc : nullBudget J A = 11 / 10 := by
    rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hJa, hAc]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [Finset.sum_pair h12]
    norm_num [J]
  have hθ : klRatio I J A = 1 := by rw [klRatio_def, hIa, hJa, div_one]
  have hw : 1 ≤ (1 / klRatio I J A) / (1 / (2 / 3) - 1) := by rw [hθ]; norm_num
  have hKbd : 1 ≤ nullBudget J A + ((1 / klRatio I J A) / (1 / (2 / 3) - 1)) * anomBudget I A := by
    rw [hKa, hKc, hθ]; norm_num
  have hx : xOpt 0 1 I J A (2 / 3) 1 = 20 / 31 := by
    rw [xOpt_eq_of_card_eq_u_lt_ge (by omega) hAcard (by omega) (by norm_num) (Or.inl hw),
      hKa, hKc, hθ]
    norm_num
  have hy : yOpt 0 1 I J A (2 / 3) 1 = 10 / 31 := by
    rw [yOpt_eq_of_card_eq_u_lt_ge (by omega) hAcard (by omega) (by norm_num) (Or.inl hw),
      hKa, hKc, hθ]
    norm_num
  have hp : (1, 0) ∈ reducedBudget (anomBudget I A) (nullBudget J A) 1 := by
    rw [mem_reducedBudget_iff, hKa, hKc]; norm_num
  refine ⟨fun i ↦ ⟨hI i, hJ i⟩, by omega, by omega, hAcard, by omega, hw, hKbd, ?_, hp,
    liftSampling_mem_budgetSimplex hI hJ hp, ?_⟩
  · rw [mem_reducedBudget_iff, hx, hy, hKa, hKc]; norm_num
  · rw [hx, hy, hIa, hJa, upperObj_def, upperObj_def]; norm_num

/-- Counterexample for `(39)` (`\label{LB_gap_int_12}`, $|A| = u < M, r < 1, w_A < 1,
K > \check{K}_A + w_A \hat{K}_A$): with `I = (10, 10)`, `J = (1, 1)`, `A = {0}`,
`l = 0, u = 1, r = 1/2, K = 3/2`, `(xOpt, yOpt) = (1/2, 1)` achieves `3 < 21/4`. -/
theorem upperMax_counterexample_case37b :
    let I : Fin 2 → ℝ := fun _ ↦ 10
    let J : Fin 2 → ℝ := fun _ ↦ 1
    let A : Finset (Fin 2) := {0}
    (∀ i, 0 < I i ∧ 0 < J i) ∧
      0 ≤ A.card ∧ A.card ≤ 1 ∧ A.card = 1 ∧ 1 < 2 ∧
      (1 / klRatio I J A) / (1 / (1 / 2) - 1) < 1 ∧
      nullBudget J A + ((1 / klRatio I J A) / (1 / (1 / 2) - 1)) * anomBudget I A < 3 / 2 ∧
      (xOpt 0 1 I J A (1 / 2) (3 / 2), yOpt 0 1 I J A (1 / 2) (3 / 2)) ∈
        reducedBudget (anomBudget I A) (nullBudget J A) (3 / 2) ∧
      (1, 1 / 2) ∈ reducedBudget (anomBudget I A) (nullBudget J A) (3 / 2) ∧
      liftSampling I J A 1 (1 / 2) ∈ budgetSimplex 2 (3 / 2) ∧
      upperObj (minAnomKL I A) (minNullKL J A) (1 / 2)
        (xOpt 0 1 I J A (1 / 2) (3 / 2), yOpt 0 1 I J A (1 / 2) (3 / 2)) <
        upperObj (minAnomKL I A) (minNullKL J A) (1 / 2) (1, 1 / 2) := by
  intro I J A
  have hI : ∀ i, 0 < I i := fun _ ↦ by norm_num [I]
  have hJ : ∀ i, 0 < J i := fun _ ↦ zero_lt_one
  have hAcard : A.card = 1 := by decide
  have hAc : Aᶜ = ({1} : Finset (Fin 2)) := by decide
  have hIa : minAnomKL I A = 10 := by
    rw [minAnomKL_of_nonempty I A (by decide)]
    exact le_antisymm (Finset.inf'_le I (by decide : (0 : Fin 2) ∈ A))
      (Finset.le_inf' (by decide) I fun _ _ ↦ by norm_num [I])
  have hJa : minNullKL J A = 1 := by
    rw [minNullKL_def, minAnomKL_of_nonempty J Aᶜ (by decide)]
    exact le_antisymm (Finset.inf'_le J (by decide : (1 : Fin 2) ∈ Aᶜ))
      (Finset.le_inf' (by decide) J fun _ _ ↦ by norm_num [J])
  have hKa : anomBudget I A = 1 := by
    rw [anomBudget_def, hIa, Finset.sum_singleton]; norm_num [I]
  have hKc : nullBudget J A = 1 := by
    rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hJa, hAc, Finset.sum_singleton]
    norm_num [J]
  have hθ : klRatio I J A = 10 := by rw [klRatio_def, hIa, hJa, div_one]
  have hw : (1 / klRatio I J A) / (1 / (1 / 2) - 1) < 1 := by rw [hθ]; norm_num
  have hKbd : nullBudget J A + ((1 / klRatio I J A) / (1 / (1 / 2) - 1)) * anomBudget I A <
      3 / 2 := by
    rw [hKa, hKc, hθ]; norm_num
  have hx : xOpt 0 1 I J A (1 / 2) (3 / 2) = 1 / 2 := by
    rw [xOpt_eq_of_card_eq_u_lt_lt (by omega) hAcard (by omega) (by norm_num) hw hKbd, hKa, hKc]
    norm_num
  have hy : yOpt 0 1 I J A (1 / 2) (3 / 2) = 1 :=
    yOpt_eq_of_card_eq_u_lt_lt (by omega) hAcard (by omega) (by norm_num) hw hKbd
  have hp : (1, 1 / 2) ∈ reducedBudget (anomBudget I A) (nullBudget J A) (3 / 2) := by
    rw [mem_reducedBudget_iff, hKa, hKc]; norm_num
  refine ⟨fun i ↦ ⟨hI i, hJ i⟩, by omega, by omega, hAcard, by omega, hw, hKbd, ?_, hp,
    liftSampling_mem_budgetSimplex hI hJ hp, ?_⟩
  · rw [mem_reducedBudget_iff, hx, hy, hKa, hKc]; norm_num
  · rw [hx, hy, hIa, hJa, upperObj_def, upperObj_def]; norm_num

end SlopeCounterexamples

section SharpParameters

/-- Sharp repaired anomalous sampling scaling parameter `x_A^*(r, ℓ, u, K)` agreeing with
`xOpt` under the paper's slope conditions and attaining the unconditional Appendix C max-min. -/
noncomputable def xOptSharp (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) : ℝ :=
  if l = u then xOpt l u I J A r K
  else if l < A.card ∧ A.card < u then xOpt l u I J A r K
  else if A.card = l then
    if l = 0 ∨ r ≤ 1 then 0
    else (lowerMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).1
  else if A.card = u then
    if u = M ∨ 1 ≤ r then min (K / anomBudget I A) 1
    else (upperMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).1
  else 0

/-- Sharp repaired null sampling scaling parameter `y_A^*(r, ℓ, u, K)` agreeing with `yOpt` under
the paper's slope conditions and attaining the unconditional Appendix C max-min. -/
noncomputable def yOptSharp (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) : ℝ :=
  if l = u then yOpt l u I J A r K
  else if l < A.card ∧ A.card < u then yOpt l u I J A r K
  else if A.card = l then
    if l = 0 ∨ r ≤ 1 then min (K / nullBudget J A) 1
    else (lowerMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).2
  else if A.card = u then
    if u = M ∨ 1 ≤ r then 0
    else (upperMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).2
  else 0

theorem xOptSharp_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (r K : ℝ) :
    xOptSharp l u I J A r K =
      if l = u then xOpt l u I J A r K
      else if l < A.card ∧ A.card < u then xOpt l u I J A r K
      else if A.card = l then
        if l = 0 ∨ r ≤ 1 then 0
        else (lowerMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).1
      else if A.card = u then
        if u = M ∨ 1 ≤ r then min (K / anomBudget I A) 1
        else (upperMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).1
      else 0 := rfl

theorem yOptSharp_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (r K : ℝ) :
    yOptSharp l u I J A r K =
      if l = u then yOpt l u I J A r K
      else if l < A.card ∧ A.card < u then yOpt l u I J A r K
      else if A.card = l then
        if l = 0 ∨ r ≤ 1 then min (K / nullBudget J A) 1
        else (lowerMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).2
      else if A.card = u then
        if u = M ∨ 1 ≤ r then 0
        else (upperMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).2
      else 0 := rfl

/-- Sharp repaired minimal sampling frequency `c_i^{*,\mathrm{sharp}}(A)` via `liftSampling`. -/
noncomputable def cStarSharp (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) (i : Fin M) : ℝ :=
  liftSampling I J A (xOptSharp l u I J A r K) (yOptSharp l u I J A r K) i

theorem cStarSharp_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) (i : Fin M) :
    cStarSharp l u I J A r K i =
      liftSampling I J A (xOptSharp l u I J A r K) (yOptSharp l u I J A r K) i := rfl

@[simp]
theorem cStarSharp_of_mem (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) {A : Finset (Fin M)}
    {r K : ℝ} {i : Fin M} (hi : i ∈ A) :
    cStarSharp l u I J A r K i = xOptSharp l u I J A r K * minAnomKL I A / I i := by
  rw [cStarSharp_def, liftSampling_of_mem I J hi]

@[simp]
theorem cStarSharp_of_notMem (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) {A : Finset (Fin M)}
    {r K : ℝ} {i : Fin M} (hi : i ∉ A) :
    cStarSharp l u I J A r K i = yOptSharp l u I J A r K * minNullKL J A / J i := by
  rw [cStarSharp_def, liftSampling_of_notMem I J hi]

/-- Sharp repaired full-sampling threshold `Q_A^*`. -/
noncomputable def fullSamplingThresholdSharp (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ)
    (A : Finset (Fin M)) (r : ℝ) : ℝ :=
  xOptSharp l u I J A r M * anomBudget I A + yOptSharp l u I J A r M * nullBudget J A

theorem fullSamplingThresholdSharp_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ)
    (A : Finset (Fin M)) (r : ℝ) :
    fullSamplingThresholdSharp l u I J A r =
      xOptSharp l u I J A r M * anomBudget I A + yOptSharp l u I J A r M * nullBudget J A := rfl

/-- Sharp repaired normalized asymptotic optimality denominator. -/
noncomputable def asympDenomSharp (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) : ℝ :=
  let x := xOptSharp l u I J A r K
  let y := yOptSharp l u I J A r K
  if l = u then x * minAnomKL I A + y * minNullKL J A
  else if l < A.card ∧ A.card < u then y * minNullKL J A
  else if A.card = l then
    if l = 0 ∨ r ≤ 1 then y * minNullKL J A
    else (x * minAnomKL I A + y * minNullKL J A) / r
  else if A.card = u then
    if u = M ∨ 1 ≤ r then (x * minAnomKL I A) / r
    else x * minAnomKL I A + y * minNullKL J A
  else 0

theorem asympDenomSharp_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) :
    asympDenomSharp l u I J A r K =
      let x := xOptSharp l u I J A r K
      let y := yOptSharp l u I J A r K
      if l = u then x * minAnomKL I A + y * minNullKL J A
      else if l < A.card ∧ A.card < u then y * minNullKL J A
      else if A.card = l then
        if l = 0 ∨ r ≤ 1 then y * minNullKL J A
        else (x * minAnomKL I A + y * minNullKL J A) / r
      else if A.card = u then
        if u = M ∨ 1 ≤ r then (x * minAnomKL I A) / r
        else x * minAnomKL I A + y * minNullKL J A
      else 0 := rfl

section Agreement

variable {l u M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)} {r K : ℝ}

/-- Agreement of `xOptSharp` with `xOpt` when `l = u`. -/
theorem xOptSharp_eq_xOpt_of_eq (hlu : l = u) :
    xOptSharp l u I J A r K = xOpt l u I J A r K := by
  rw [xOptSharp_def, ite_eq_left hlu]

/-- Agreement of `yOptSharp` with `yOpt` when `l = u`. -/
theorem yOptSharp_eq_yOpt_of_eq (hlu : l = u) :
    yOptSharp l u I J A r K = yOpt l u I J A r K := by
  rw [yOptSharp_def, ite_eq_left hlu]

/-- Agreement of `xOptSharp` with `xOpt` in the interior regime `l < A.card < u`. -/
theorem xOptSharp_eq_xOpt_of_lt_lt (hlu : l < u) (hlA : l < A.card) (hAu : A.card < u) :
    xOptSharp l u I J A r K = xOpt l u I J A r K := by
  rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_left ⟨hlA, hAu⟩]

/-- Agreement of `yOptSharp` with `yOpt` in the interior regime `l < A.card < u`. -/
theorem yOptSharp_eq_yOpt_of_lt_lt (hlu : l < u) (hlA : l < A.card) (hAu : A.card < u) :
    yOptSharp l u I J A r K = yOpt l u I J A r K := by
  rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_left ⟨hlA, hAu⟩]

/-- Agreement of `(xOptSharp, yOptSharp)` with `(xOpt, yOpt)` when `A.card = l` under the
paper's slope or boundary regime. -/
theorem xyOptSharp_eq_xyOpt_of_card_eq_l (hu_le : u ≤ M) (hlu : l < u) (hAl : A.card = l)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hcond : l = 0 ∨ r ≤ 1 ∨ anomBudget I A ≤ klRatio I J A * nullBudget J A ∨
      (1 ≤ klRatio I J A / (r - 1) ∧
        nullBudget J A + (1 / (klRatio I J A / (r - 1))) * anomBudget I A ≤ K)) :
    xOptSharp l u I J A r K = xOpt l u I J A r K ∧
      yOptSharp l u I J A r K = yOpt l u I J A r K := by
  have hnot : ¬ (l < A.card ∧ A.card < u) := by omega
  rw [xOptSharp_def, yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
    ite_eq_right hnot, ite_eq_right hnot, ite_eq_left hAl, ite_eq_left hAl]
  by_cases h0r : l = 0 ∨ r ≤ 1
  · rw [ite_eq_left h0r, ite_eq_left h0r,
      xOpt_eq_of_card_eq_l_le hlu hAl h0r, yOpt_eq_of_card_eq_l_le hlu hAl h0r]
    exact ⟨rfl, rfl⟩
  · push Not at h0r
    have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
    rw [ite_eq_right (not_or.2 ⟨h0r.1, not_le.2 h0r.2⟩),
      ite_eq_right (not_or.2 ⟨h0r.1, not_le.2 h0r.2⟩)]
    have hrest := hcond.resolve_left h0r.1 |>.resolve_left (not_le.2 h0r.2)
    have hcard : A.card + Aᶜ.card = M := by
      rw [Finset.card_compl, Fintype.card_fin,
        Nat.add_sub_cancel' (by simpa using Finset.card_le_univ A)]
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
    have hKa0 := anomBudget_pos hAne hI
    have hKc0 := nullBudget_pos hAc hJ
    have hθ0 := klRatio_pos hAne hAc hI hJ
    rcases hrest with hslope | ⟨hz1, hKbd⟩
    · have hslope' : anomBudget I A ≤ (minAnomKL I A / minNullKL J A) * nullBudget J A := by
        rwa [← klRatio_def]
      by_cases hsub : 1 ≤ klRatio I J A / (r - 1) ∨
          K ≤ anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A
      · have hsub' : 1 ≤ (minAnomKL I A / minNullKL J A) / (r - 1) ∨
            K ≤ anomBudget I A +
              ((minAnomKL I A / minNullKL J A) / (r - 1)) * nullBudget J A := by
          rwa [← klRatio_def]
        rw [lowerMaxPair_eq_of_gt_slope_le_int h0r.2 hslope' hsub',
          xOpt_eq_of_card_eq_l_gt_le hlu hAl hl0 h0r.2 hsub,
          yOpt_eq_of_card_eq_l_gt_le hlu hAl hl0 h0r.2 hsub]
        simp [intMaxPair_def, ← klRatio_def, one_div]
      · push Not at hsub
        have hz' : (minAnomKL I A / minNullKL J A) / (r - 1) < 1 := by
          rw [← klRatio_def]; exact hsub.1
        have hK' : anomBudget I A +
            ((minAnomKL I A / minNullKL J A) / (r - 1)) * nullBudget J A < K := by
          rw [← klRatio_def]; exact hsub.2
        rw [lowerMaxPair_eq_of_gt_slope_le_bdry h0r.2 hslope' hz' hK',
          xOpt_eq_of_card_eq_l_gt_gt hlu hAl hl0 h0r.2 hsub.1 hsub.2,
          yOpt_eq_of_card_eq_l_gt_gt hlu hAl hl0 h0r.2 hsub.1 hsub.2]
        exact ⟨rfl, rfl⟩
    · have hx := xOpt_eq_of_card_eq_l_gt_le hlu hAl hl0 h0r.2 (Or.inl hz1) (K := K)
      have hy := yOpt_eq_of_card_eq_l_gt_le hlu hAl hl0 h0r.2 (Or.inl hz1) (K := K)
      have hzpos : 0 < klRatio I J A / (r - 1) := zero_lt_one.trans_le hz1
      by_cases hslope : anomBudget I A ≤ klRatio I J A * nullBudget J A
      · have hslope' : anomBudget I A ≤ (minAnomKL I A / minNullKL J A) * nullBudget J A := by
          rwa [← klRatio_def]
        have hsub' : 1 ≤ (minAnomKL I A / minNullKL J A) / (r - 1) ∨
            K ≤ anomBudget I A +
              ((minAnomKL I A / minNullKL J A) / (r - 1)) * nullBudget J A := by
          rw [← klRatio_def]; exact Or.inl hz1
        rw [lowerMaxPair_eq_of_gt_slope_le_int h0r.2 hslope' hsub', hx, hy]
        simp [intMaxPair_def, ← klRatio_def, one_div]
      · have hslope' : (minAnomKL I A / minNullKL J A) * nullBudget J A < anomBudget I A := by
          rw [← klRatio_def]; exact lt_of_not_ge hslope
        have hz1' : 1 ≤ (minAnomKL I A / minNullKL J A) / (r - 1) := by
          rwa [← klRatio_def]
        have hKbd' : nullBudget J A +
            ((minAnomKL I A / minNullKL J A) / (r - 1))⁻¹ * anomBudget I A ≤ K := by
          simpa only [← klRatio_def, one_div] using hKbd
        rw [lowerMaxPair_eq_of_gt_slope_gt_bdry h0r.2 hslope' hz1' hKbd', hx, hy]
        have hden1 : 0 < anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A := by
          positivity
        have hden2 : 0 < nullBudget J A + (1 / (klRatio I J A / (r - 1))) * anomBudget I A := by
          positivity
        have hle1 : (klRatio I J A / (r - 1))⁻¹ ≤
            K / (anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A) := by
          rw [le_div_iff₀ hden1]
          calc (klRatio I J A / (r - 1))⁻¹ *
                (anomBudget I A + (klRatio I J A / (r - 1)) * nullBudget J A)
              = nullBudget J A + (1 / (klRatio I J A / (r - 1))) * anomBudget I A := by
                  field_simp [hzpos.ne', (sub_pos.2 h0r.2).ne']; ring
            _ ≤ K := hKbd
        have hle2 : 1 ≤ K / (nullBudget J A + (1 / (klRatio I J A / (r - 1))) * anomBudget I A) :=
          (one_le_div hden2).2 hKbd
        simp only [← klRatio_def, one_div] at hle1 hle2 ⊢
        exact ⟨by rw [min_eq_right hle1, min_eq_left (inv_le_one_of_one_le₀ hz1)],
          (min_eq_right (le_min hle2 hz1)).symm⟩

/-- Agreement of `(xOptSharp, yOptSharp)` with `(xOpt, yOpt)` when `A.card = u` under the
paper's slope or boundary regime. -/
theorem xyOptSharp_eq_xyOpt_of_card_eq_u (hu_le : u ≤ M) (hlu : l < u) (hAu : A.card = u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r)
    (hcond : u = M ∨ 1 ≤ r ∨ klRatio I J A * nullBudget J A ≤ anomBudget I A ∨
      (1 ≤ (1 / klRatio I J A) / (1 / r - 1) ∧
        anomBudget I A + (1 / ((1 / klRatio I J A) / (1 / r - 1))) * nullBudget J A ≤ K)) :
    xOptSharp l u I J A r K = xOpt l u I J A r K ∧
      yOptSharp l u I J A r K = yOpt l u I J A r K := by
  have hnot1 : ¬ (l < A.card ∧ A.card < u) := by omega
  have hnot2 : A.card ≠ l := by omega
  rw [xOptSharp_def, yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
    ite_eq_right hnot1, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot2,
    ite_eq_left hAu, ite_eq_left hAu]
  by_cases huMr : u = M ∨ 1 ≤ r
  · rw [ite_eq_left huMr, ite_eq_left huMr,
      xOpt_eq_of_card_eq_u_ge hlu hAu huMr, yOpt_eq_of_card_eq_u_ge hlu hAu huMr]
    exact ⟨rfl, rfl⟩
  · push Not at huMr
    have huM : u < M := lt_of_le_of_ne hu_le huMr.1
    rw [ite_eq_right (not_or.2 ⟨huMr.1, not_le.2 huMr.2⟩),
      ite_eq_right (not_or.2 ⟨huMr.1, not_le.2 huMr.2⟩), upperMaxPair_def]
    have hrest := hcond.resolve_left huMr.1 |>.resolve_left (not_le.2 huMr.2)
    have hr1 : 1 < 1 / r := one_lt_one_div hr huMr.2
    have hθinv : minNullKL J A / minAnomKL I A = 1 / klRatio I J A := by
      rw [klRatio_def, one_div, inv_div]
    have hcard : A.card + Aᶜ.card = M := by
      rw [Finset.card_compl, Fintype.card_fin,
        Nat.add_sub_cancel' (by simpa using Finset.card_le_univ A)]
    have hAne : A.Nonempty := Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))
    have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
    have hKa0 := anomBudget_pos hAne hI
    have hKc0 := nullBudget_pos hAc hJ
    have hθ0 := klRatio_pos hAne hAc hI hJ
    have hslope_iff : nullBudget J A ≤ (minNullKL J A / minAnomKL I A) * anomBudget I A ↔
        klRatio I J A * nullBudget J A ≤ anomBudget I A := by
      rw [hθinv, one_div_mul_eq_div, le_div_iff₀ hθ0, mul_comm]
    rcases hrest with hslope | ⟨hw1, hKbd⟩
    · have hslope' := hslope_iff.2 hslope
      by_cases hsub : 1 ≤ (1 / klRatio I J A) / (1 / r - 1) ∨
          K ≤ nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A
      · have hsub' : 1 ≤ (minNullKL J A / minAnomKL I A) / (1 / r - 1) ∨
            K ≤ nullBudget J A +
              ((minNullKL J A / minAnomKL I A) / (1 / r - 1)) * anomBudget I A := by
          rwa [hθinv]
        rw [lowerMaxPair_eq_of_gt_slope_le_int hr1 hslope' hsub',
          xOpt_eq_of_card_eq_u_lt_ge hlu hAu huM huMr.2 hsub,
          yOpt_eq_of_card_eq_u_lt_ge hlu hAu huM huMr.2 hsub]
        simp [intMaxPair_def, hθinv, div_eq_mul_inv]
      · push Not at hsub
        have hw' : (minNullKL J A / minAnomKL I A) / (1 / r - 1) < 1 := by
          rw [hθinv]; exact hsub.1
        have hK' : nullBudget J A +
            ((minNullKL J A / minAnomKL I A) / (1 / r - 1)) * anomBudget I A < K := by
          rw [hθinv]; exact hsub.2
        rw [lowerMaxPair_eq_of_gt_slope_le_bdry hr1 hslope' hw' hK',
          xOpt_eq_of_card_eq_u_lt_lt hlu hAu huM huMr.2 hsub.1 hsub.2,
          yOpt_eq_of_card_eq_u_lt_lt hlu hAu huM huMr.2 hsub.1 hsub.2]
        exact ⟨rfl, rfl⟩
    · have hx := xOpt_eq_of_card_eq_u_lt_ge hlu hAu huM huMr.2 (Or.inl hw1) (K := K)
      have hy := yOpt_eq_of_card_eq_u_lt_ge hlu hAu huM huMr.2 (Or.inl hw1) (K := K)
      have hwpos : 0 < (1 / klRatio I J A) / (1 / r - 1) := zero_lt_one.trans_le hw1
      by_cases hslope : nullBudget J A ≤ (minNullKL J A / minAnomKL I A) * anomBudget I A
      · have hsub' : 1 ≤ (minNullKL J A / minAnomKL I A) / (1 / r - 1) ∨
            K ≤ nullBudget J A +
              ((minNullKL J A / minAnomKL I A) / (1 / r - 1)) * anomBudget I A := by
          rw [hθinv]; exact Or.inl hw1
        rw [lowerMaxPair_eq_of_gt_slope_le_int hr1 hslope hsub', hx, hy]
        simp [intMaxPair_def, hθinv, div_eq_mul_inv]
      · have hslope' := lt_of_not_ge hslope
        have hw1' : 1 ≤ (minNullKL J A / minAnomKL I A) / (1 / r - 1) := by rwa [hθinv]
        have hKbd' : anomBudget I A +
            ((minNullKL J A / minAnomKL I A) / (1 / r - 1))⁻¹ * nullBudget J A ≤ K := by
          simpa only [hθinv, one_div] using hKbd
        rw [lowerMaxPair_eq_of_gt_slope_gt_bdry hr1 hslope' hw1' hKbd',
          Prod.fst_swap, Prod.snd_swap, hx, hy]
        have hden1 : 0 < anomBudget I A + (1 / ((1 / klRatio I J A) / (1 / r - 1))) *
            nullBudget J A := by positivity
        have hden2 : 0 < nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) *
            anomBudget I A := by positivity
        have hle1 : 1 ≤ K / (anomBudget I A + (1 / ((1 / klRatio I J A) / (1 / r - 1))) *
            nullBudget J A) := (one_le_div hden1).2 hKbd
        have hle2 : ((1 / klRatio I J A) / (1 / r - 1))⁻¹ ≤
            K / (nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A) := by
          rw [le_div_iff₀ hden2]
          calc ((1 / klRatio I J A) / (1 / r - 1))⁻¹ *
                (nullBudget J A + ((1 / klRatio I J A) / (1 / r - 1)) * anomBudget I A)
              = anomBudget I A + (1 / ((1 / klRatio I J A) / (1 / r - 1))) * nullBudget J A := by
                  field_simp [hwpos.ne', hr.ne', (sub_pos.2 hr1).ne',
                    (sub_pos.2 huMr.2).ne']; ring
            _ ≤ K := hKbd
        simp only [hθinv, one_div] at hle1 hle2 hw1 ⊢
        exact ⟨(min_eq_right (le_min hle1 hw1)).symm,
          by rw [min_eq_right hle2, min_eq_left (inv_le_one_of_one_le₀ hw1)]⟩

/-- Global agreement of `xOptSharp` with `xOpt` when the paper's slope conditions hold. -/
theorem xOptSharp_eq_xOpt_of_slope (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r)
    (hlow : A.card = l → 0 < l → 1 < r → anomBudget I A ≤ klRatio I J A * nullBudget J A)
    (hup : A.card = u → u < M → r < 1 → klRatio I J A * nullBudget J A ≤ anomBudget I A) :
    xOptSharp l u I J A r K = xOpt l u I J A r K := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · exact xOptSharp_eq_xOpt_of_eq hlu
  · by_cases hmid : l < A.card ∧ A.card < u
    · exact xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2
    · by_cases hAl : A.card = l
      · refine (xyOptSharp_eq_xyOpt_of_card_eq_l hu_le hlu hAl hI hJ ?_).1
        by_cases h0 : l = 0
        · exact Or.inl h0
        · by_cases hr1 : r ≤ 1
          · exact Or.inr (Or.inl hr1)
          · exact Or.inr (Or.inr (Or.inl (hlow hAl (Nat.pos_of_ne_zero h0) (lt_of_not_ge hr1))))
      · by_cases hAu : A.card = u
        · refine (xyOptSharp_eq_xyOpt_of_card_eq_u hu_le hlu hAu hI hJ hr ?_).1
          by_cases huM : u = M
          · exact Or.inl huM
          · by_cases hr1 : 1 ≤ r
            · exact Or.inr (Or.inl hr1)
            · exact Or.inr (Or.inr (Or.inl
                (hup hAu (lt_of_le_of_ne hu_le huM) (lt_of_not_ge hr1))))
        · rw [xOptSharp_def, xOpt_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_right hAl,
            ite_eq_right hAu, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_right hAl,
            ite_eq_right hAu]

/-- Global agreement of `yOptSharp` with `yOpt` when the paper's slope conditions hold. -/
theorem yOptSharp_eq_yOpt_of_slope (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r)
    (hlow : A.card = l → 0 < l → 1 < r → anomBudget I A ≤ klRatio I J A * nullBudget J A)
    (hup : A.card = u → u < M → r < 1 → klRatio I J A * nullBudget J A ≤ anomBudget I A) :
    yOptSharp l u I J A r K = yOpt l u I J A r K := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · exact yOptSharp_eq_yOpt_of_eq hlu
  · by_cases hmid : l < A.card ∧ A.card < u
    · exact yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2
    · by_cases hAl : A.card = l
      · refine (xyOptSharp_eq_xyOpt_of_card_eq_l hu_le hlu hAl hI hJ ?_).2
        by_cases h0 : l = 0
        · exact Or.inl h0
        · by_cases hr1 : r ≤ 1
          · exact Or.inr (Or.inl hr1)
          · exact Or.inr (Or.inr (Or.inl (hlow hAl (Nat.pos_of_ne_zero h0) (lt_of_not_ge hr1))))
      · by_cases hAu : A.card = u
        · refine (xyOptSharp_eq_xyOpt_of_card_eq_u hu_le hlu hAu hI hJ hr ?_).2
          by_cases huM : u = M
          · exact Or.inl huM
          · by_cases hr1 : 1 ≤ r
            · exact Or.inr (Or.inl hr1)
            · exact Or.inr (Or.inr (Or.inl
                (hup hAu (lt_of_le_of_ne hu_le huM) (lt_of_not_ge hr1))))
        · rw [yOptSharp_def, yOpt_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_right hAl,
            ite_eq_right hAu, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_right hAl,
            ite_eq_right hAu]

end Agreement

section SharpProperties

variable {l u M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)} {r K : ℝ}

private lemma card_compl_add'' {M : ℕ} (A : Finset (Fin M)) : A.card + Aᶜ.card = M := by
  rw [Finset.card_compl, Fintype.card_fin,
    Nat.add_sub_cancel' (by simpa using Finset.card_le_univ A)]

private lemma compl_ne_of_card_eq_l' (hlu : l < u) (hu_le : u ≤ M) (hAl : A.card = l) :
    Aᶜ.Nonempty := by
  have hc := card_compl_add'' A; exact Finset.card_pos.1 (by omega)

private lemma eq_fst_of_pair_eq' {a b : ℝ} {p : ℝ × ℝ} (h : (a, b) = p) : a = p.1 :=
  congrArg Prod.fst h

private lemma eq_snd_of_pair_eq' {a b : ℝ} {p : ℝ × ℝ} (h : (a, b) = p) : b = p.2 :=
  congrArg Prod.snd h

private lemma xyOptSharp_eq_lowerMaxPair (hlu : l < u) (hAl : A.card = l) (hl0 : 0 < l)
    (hr : 1 < r) :
    (xOptSharp l u I J A r K, yOptSharp l u I J A r K) =
      lowerMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K := by
  have hnot0r : ¬ (l = 0 ∨ r ≤ 1) := not_or.2 ⟨hl0.ne', not_le.2 hr⟩
  ext <;> simp [xOptSharp_def, yOptSharp_def, hlu.ne, hAl, hnot0r]

private lemma xyOptSharp_eq_upperMaxPair (hlu : l < u) (hAu : A.card = u) (huM : u < M)
    (hr : r < 1) :
    (xOptSharp l u I J A r K, yOptSharp l u I J A r K) =
      upperMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K := by
  have hnot1 : ¬ (l < A.card ∧ A.card < u) := by omega
  have hnot2 : A.card ≠ l := by omega
  have hnotu : ¬ (u = M ∨ 1 ≤ r) := not_or.2 ⟨huM.ne, not_le.2 hr⟩
  ext
  · rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hAu, ite_eq_right hnotu]
  · rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hAu, ite_eq_right hnotu]

private lemma lowerMaxPair_ctx (hlu : l < u) (hu_le : u ≤ M) (hAl : A.card = l) (hl0 : 0 < l)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) :
    0 < anomBudget I A ∧ 0 < nullBudget J A ∧ 0 < minAnomKL I A ∧ 0 < minNullKL J A := by
  have hc := card_compl_add'' A
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨anomBudget_pos hAne hI, nullBudget_pos hAc hJ, minAnomKL_pos hAne hI,
    minNullKL_pos hAc hJ⟩

private lemma upperMaxPair_ctx (hlu : l < u) (hAu : A.card = u) (huM : u < M)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) :
    0 < anomBudget I A ∧ 0 < nullBudget J A ∧ 0 < minAnomKL I A ∧ 0 < minNullKL J A := by
  have hc := card_compl_add'' A
  have hAne : A.Nonempty := Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))
  have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨anomBudget_pos hAne hI, nullBudget_pos hAc hJ, minAnomKL_pos hAne hI,
    minNullKL_pos hAc hJ⟩

private lemma xOptSharp_eq_zero_of_not_nonempty (hl_le : l ≤ u) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hAe : ¬ A.Nonempty) :
    xOptSharp l u I J A r K = 0 := by
  have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAe)
  have hlu : l < u := by
    rcases eq_or_lt_of_le hl_le with h | h
    · exact ((hl_eq h).1.ne' (by omega)).elim
    · exact h
  have hnot : ¬ (l < A.card ∧ A.card < u) := by omega
  rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot,
    ite_eq_left (by omega : A.card = l), ite_eq_left (Or.inl (by omega : l = 0) : l = 0 ∨ r ≤ 1)]

private lemma yOptSharp_eq_zero_of_compl_not_nonempty (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u) (hAce : ¬ Aᶜ.Nonempty) :
    yOptSharp l u I J A r K = 0 := by
  have hc0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hAce)
  have hc := card_compl_add'' A
  have hlu : l < u := by
    rcases eq_or_lt_of_le hl_le with h | h
    · exact ((hl_eq h).2.ne (by omega)).elim
    · exact h
  have hnot1 : ¬ (l < A.card ∧ A.card < u) := by omega
  have hnot2 : A.card ≠ l := by omega
  rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot1, ite_eq_right hnot2,
    ite_eq_left (by omega : A.card = u), ite_eq_left (Or.inl (by omega : u = M) : u = M ∨ 1 ≤ r)]

private lemma xyOptSharp_mem_Icc_pair (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 ≤ K) :
    xOptSharp l u I J A r K ∈ Set.Icc (0 : ℝ) 1 ∧
      yOptSharp l u I J A r K ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · rw [xOptSharp_eq_xOpt_of_eq hlu, yOptSharp_eq_yOpt_of_eq hlu]
    exact ⟨xOpt_mem_Icc hl_le hu_le hl_eq hA hI hJ hr hK,
      yOpt_mem_Icc hl_le hu_le hl_eq hA hI hJ hr hK⟩
  · by_cases hmid : l < A.card ∧ A.card < u
    · rw [xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2,
        yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2]
      exact ⟨xOpt_mem_Icc hl_le hu_le hl_eq hA hI hJ hr hK,
        yOpt_mem_Icc hl_le hu_le hl_eq hA hI hJ hr hK⟩
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l' hlu hu_le hAl) hJ
          have hx0 : xOptSharp l u I J A r K = 0 := by
            rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_left hAl,
              ite_eq_left h0r]
          have hy0 : yOptSharp l u I J A r K = min (K / nullBudget J A) 1 := by
            rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_left hAl,
              ite_eq_left h0r]
          rw [hx0, hy0]
          exact ⟨⟨le_rfl, zero_le_one⟩,
            ⟨le_min (div_nonneg hK hKc.le) zero_le_one, min_le_right _ _⟩⟩
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := lowerMaxPair_ctx hlu hu_le hAl hl0 hI hJ
          have hm := lowerMaxPair_mem_reducedBudget (r' := r) hKa hKc hIa hJa hK
          rw [← xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2] at hm
          exact ⟨⟨hm.1, hm.2.1⟩, ⟨hm.2.2.1, hm.2.2.2.1⟩⟩
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hAne : A.Nonempty :=
            Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))
          have hKa := anomBudget_pos hAne hI
          have hnot2 : A.card ≠ l := by omega
          have hx0 : xOptSharp l u I J A r K = min (K / anomBudget I A) 1 := by
            rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_right hnot2,
              ite_eq_left hAu, ite_eq_left huMr]
          have hy0 : yOptSharp l u I J A r K = 0 := by
            rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_right hnot2,
              ite_eq_left hAu, ite_eq_left huMr]
          rw [hx0, hy0]
          exact ⟨⟨le_min (div_nonneg hK hKa.le) zero_le_one, min_le_right _ _⟩,
            ⟨le_rfl, zero_le_one⟩⟩
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := upperMaxPair_ctx hlu hAu huM hI hJ
          have hm := upperMaxPair_mem_reducedBudget (r' := r) hKa hKc hIa hJa hK
          rw [← xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2] at hm
          exact ⟨⟨hm.1, hm.2.1⟩, ⟨hm.2.2.1, hm.2.2.2.1⟩⟩

/-- Unit-interval membership `xOptSharp ∈ [0, 1]`. -/
theorem xOptSharp_mem_Icc (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 ≤ K) : xOptSharp l u I J A r K ∈ Set.Icc (0 : ℝ) 1 :=
  (xyOptSharp_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr hK).1

/-- Unit-interval membership `yOptSharp ∈ [0, 1]`. -/
theorem yOptSharp_mem_Icc (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 ≤ K) : yOptSharp l u I J A r K ∈ Set.Icc (0 : ℝ) 1 :=
  (xyOptSharp_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr hK).2

/-- Unit-interval membership `cStarSharp ... i ∈ [0, 1]`. -/
theorem cStarSharp_mem_Icc (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) (hK : 0 ≤ K) (i : Fin M) :
    cStarSharp l u I J A r K i ∈ Set.Icc (0 : ℝ) 1 := by
  have hxy := xyOptSharp_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr hK
  by_cases hi : i ∈ A
  · rw [cStarSharp_of_mem l u I J hi]
    refine ⟨div_nonneg (mul_nonneg hxy.1.1 (minAnomKL_nonneg fun k ↦ (hI k).le)) (hI i).le, ?_⟩
    rw [div_le_one (hI i)]
    calc xOptSharp l u I J A r K * minAnomKL I A ≤ 1 * I i :=
        mul_le_mul hxy.1.2 (minAnomKL_le hi) (minAnomKL_nonneg fun k ↦ (hI k).le) zero_le_one
      _ = I i := one_mul _
  · rw [cStarSharp_of_notMem l u I J hi]
    refine ⟨div_nonneg (mul_nonneg hxy.2.1 (minNullKL_nonneg fun k ↦ (hJ k).le)) (hJ i).le, ?_⟩
    rw [div_le_one (hJ i)]
    calc yOptSharp l u I J A r K * minNullKL J A ≤ 1 * J i :=
        mul_le_mul hxy.2.2 (minNullKL_le hi) (minNullKL_nonneg fun k ↦ (hJ k).le) zero_le_one
      _ = J i := one_mul _

/-- Strict positivity `0 < xOptSharp` whenever `l < |A|`. -/
theorem xOptSharp_pos_of_l_lt_card (hu_le : u ≤ M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 < K)
    (hlA : l < A.card) : 0 < xOptSharp l u I J A r K := by
  have hlu : l < u := lt_of_lt_of_le hlA hA.2
  by_cases hAu : A.card < u
  · rw [xOptSharp_eq_xOpt_of_lt_lt hlu hlA hAu]
    exact xOpt_pos_of_l_lt_card hu_le hA hI hJ hr hK hlA
  · have hcard : A.card = u := by omega
    have hnot1 : ¬ (l < A.card ∧ A.card < u) := by omega
    have hnot2 : A.card ≠ l := by omega
    by_cases huMr : u = M ∨ 1 ≤ r
    · have hAne : A.Nonempty :=
        Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hcard ▸ hlu))
      have hKa := anomBudget_pos hAne hI
      rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot1, ite_eq_right hnot2,
        ite_eq_left hcard, ite_eq_left huMr]
      positivity
    · push Not at huMr
      have huM : u < M := lt_of_le_of_ne hu_le huMr.1
      obtain ⟨hKa, hKc, hIa, hJa⟩ := upperMaxPair_ctx hlu hcard huM hI hJ
      have hp := congrArg Prod.fst (xyOptSharp_eq_upperMaxPair hlu hcard huM huMr.2 (I := I)
        (J := J) (K := K))
      dsimp at hp
      rw [hp]
      exact upperMaxPair_pos_fst hKa hKc hIa hJa hr huMr.2 hK

/-- Strict positivity `0 < yOptSharp` whenever `|A| < u`. -/
theorem yOptSharp_pos_of_card_lt_u (hu_le : u ≤ M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 < K)
    (hAu : A.card < u) : 0 < yOptSharp l u I J A r K := by
  have hlu : l < u := lt_of_le_of_lt hA.1 hAu
  by_cases hlA : l < A.card
  · rw [yOptSharp_eq_yOpt_of_lt_lt hlu hlA hAu]
    exact yOpt_pos_of_card_lt_u hu_le hA hI hJ hr hK hAu
  · have hAl : A.card = l := by omega
    have hnot : ¬ (l < A.card ∧ A.card < u) := by omega
    by_cases h0r : l = 0 ∨ r ≤ 1
    · have hKc := nullBudget_pos (compl_ne_of_card_eq_l' hlu hu_le hAl) hJ
      rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot, ite_eq_left hAl, ite_eq_left h0r]
      positivity
    · push Not at h0r
      have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
      obtain ⟨hKa, hKc, hIa, hJa⟩ := lowerMaxPair_ctx hlu hu_le hAl hl0 hI hJ
      have hp := congrArg Prod.snd (xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (I := I)
        (J := J) (K := K))
      dsimp at hp
      rw [hp]
      exact lowerMaxPair_pos_snd hKa hKc hIa hJa h0r.2 hK

/-- At least one of `xOptSharp` and `yOptSharp` is strictly positive for `K > 0`. -/
theorem xOptSharp_pos_or_yOptSharp_pos (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 < K) :
    0 < xOptSharp l u I J A r K ∨ 0 < yOptSharp l u I J A r K := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · rw [xOptSharp_eq_xOpt_of_eq hlu, yOptSharp_eq_yOpt_of_eq hlu]
    exact xOpt_pos_or_yOpt_pos hl_le hu_le hl_eq hA hI hJ hr hK
  · rcases lt_or_eq_of_le hA.1 with hlA | hAl
    · exact Or.inl (xOptSharp_pos_of_l_lt_card hu_le hA hI hJ hr hK hlA)
    · exact Or.inr (yOptSharp_pos_of_card_lt_u hu_le hA hI hJ hr hK (by omega))

private lemma xyOptSharp_mono_K_pair (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    xOptSharp l u I J A r K₁ ≤ xOptSharp l u I J A r K₂ ∧
      yOptSharp l u I J A r K₁ ≤ yOptSharp l u I J A r K₂ := by
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · rw [xOptSharp_eq_xOpt_of_eq hlu, xOptSharp_eq_xOpt_of_eq hlu,
      yOptSharp_eq_yOpt_of_eq hlu, yOptSharp_eq_yOpt_of_eq hlu]
    exact ⟨xOpt_mono_K hl_le hu_le hl_eq hA hI hJ hr hK,
      yOpt_mono_K hl_le hu_le hl_eq hA hI hJ hr hK⟩
  · by_cases hmid : l < A.card ∧ A.card < u
    · rw [xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2,
        xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2,
        yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2,
        yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2]
      exact ⟨xOpt_mono_K hl_le hu_le hl_eq hA hI hJ hr hK,
        yOpt_mono_K hl_le hu_le hl_eq hA hI hJ hr hK⟩
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l' hlu hu_le hAl) hJ
          simp only [xOptSharp_def, yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid,
            ite_eq_left hAl, ite_eq_left h0r]
          exact ⟨le_rfl, by gcongr⟩
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := lowerMaxPair_ctx hlu hu_le hAl hl0 hI hJ
          rw [eq_fst_of_pair_eq' (xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (K := K₁)),
            eq_fst_of_pair_eq' (xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (K := K₂)),
            eq_snd_of_pair_eq' (xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (K := K₁)),
            eq_snd_of_pair_eq' (xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (K := K₂))]
          exact lowerMaxPair_mono hKa hKc hIa hJa h0r.2 hK
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hAne : A.Nonempty :=
            Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))
          have hKa := anomBudget_pos hAne hI
          have hnot2 : A.card ≠ l := by omega
          simp only [xOptSharp_def, yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid,
            ite_eq_right hnot2, ite_eq_left hAu, ite_eq_left huMr]
          exact ⟨by gcongr, le_rfl⟩
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := upperMaxPair_ctx hlu hAu huM hI hJ
          rw [eq_fst_of_pair_eq' (xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2 (K := K₁)),
            eq_fst_of_pair_eq' (xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2 (K := K₂)),
            eq_snd_of_pair_eq' (xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2 (K := K₁)),
            eq_snd_of_pair_eq' (xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2 (K := K₂))]
          exact upperMaxPair_mono hKa hKc hIa hJa hr huMr.2 hK

/-- Monotonicity of `xOptSharp` in the sampling budget `K`. -/
theorem xOptSharp_mono_K (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    xOptSharp l u I J A r K₁ ≤ xOptSharp l u I J A r K₂ :=
  (xyOptSharp_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hK).1

/-- Monotonicity of `yOptSharp` in the sampling budget `K`. -/
theorem yOptSharp_mono_K (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hr : 0 < r) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    yOptSharp l u I J A r K₁ ≤ yOptSharp l u I J A r K₂ :=
  (xyOptSharp_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hK).2

/-- Under full sampling `K = M`, at least one of `xOptSharp` or `yOptSharp` equals `1`. -/
theorem xOptSharp_M_eq_one_or_yOptSharp_M_eq_one (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOptSharp l u I J A r M = 1 ∨ yOptSharp l u I J A r M = 1 := by
  have hsum := anomBudget_add_nullBudget_le (A := A) hI hJ
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · rw [xOptSharp_eq_xOpt_of_eq hlu, yOptSharp_eq_yOpt_of_eq hlu]
    exact xOpt_M_eq_one_or_yOpt_M_eq_one hl_le hu_le hl_eq hA hI hJ hr
  · by_cases hmid : l < A.card ∧ A.card < u
    · rw [xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2,
        yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2]
      exact xOpt_M_eq_one_or_yOpt_M_eq_one hl_le hu_le hl_eq hA hI hJ hr
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l' hlu hu_le hAl) hJ
          right
          rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_left hAl,
            ite_eq_left h0r, min_eq_right_iff, one_le_div hKc]
          linarith [anomBudget_nonneg (A := A) hI]
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := lowerMaxPair_ctx hlu hu_le hAl hl0 hI hJ
          have h1 := xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_pair_eq' h1, eq_snd_of_pair_eq' h1]
          exact lowerMaxPair_at_M hKa hKc hIa hJa h0r.2 hsum
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hAne : A.Nonempty :=
            Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))
          have hKa := anomBudget_pos hAne hI
          have hnot2 : A.card ≠ l := by omega
          left
          rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid, ite_eq_right hnot2,
            ite_eq_left hAu, ite_eq_left huMr, min_eq_right_iff, one_le_div hKa]
          linarith [nullBudget_nonneg (A := A) hJ]
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := upperMaxPair_ctx hlu hAu huM hI hJ
          have h1 := xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_pair_eq' h1, eq_snd_of_pair_eq' h1]
          exact upperMaxPair_at_M hKa hKc hIa hJa hr huMr.2 hsum

/-- Total sharp sampling budget identity
`∑ i, cStarSharp ... i = xOptSharp * K̂_A + yOptSharp * Ǩ_A`. -/
theorem sum_cStarSharp_eq :
    ∑ i, cStarSharp l u I J A r K i =
      xOptSharp l u I J A r K * anomBudget I A + yOptSharp l u I J A r K * nullBudget J A :=
  sum_liftSampling_eq I J A _ _

/-- Sharp effective budget identity `xOptSharp * K̂_A + yOptSharp * Ǩ_A = min K Q_A^*`. -/
theorem xOptSharp_mul_add_yOptSharp_mul_eq_min_threshold (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOptSharp l u I J A r K * anomBudget I A + yOptSharp l u I J A r K * nullBudget J A =
      min K (fullSamplingThresholdSharp l u I J A r) := by
  have hsum := anomBudget_add_nullBudget_le (A := A) hI hJ
  rw [fullSamplingThresholdSharp_def]
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · simp only [xOptSharp_eq_xOpt_of_eq hlu, yOptSharp_eq_yOpt_of_eq hlu]
    rw [← fullSamplingThreshold_def]
    exact xOpt_mul_add_yOpt_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr
  · by_cases hmid : l < A.card ∧ A.card < u
    · simp only [xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2,
        yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2]
      rw [← fullSamplingThreshold_def]
      exact xOpt_mul_add_yOpt_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · by_cases h0r : l = 0 ∨ r ≤ 1
        · have hKc := nullBudget_pos (compl_ne_of_card_eq_l' hlu hu_le hAl) hJ
          have hKcM : nullBudget J A ≤ M := by linarith [anomBudget_nonneg (A := A) hI]
          simp only [xOptSharp_def, yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid,
            ite_eq_left hAl, ite_eq_left h0r, zero_mul, zero_add]
          rw [min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne', one_mul,
            min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne', one_mul, min_eq_right hKcM]
        · push Not at h0r
          have hl0 : 0 < l := Nat.pos_of_ne_zero h0r.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := lowerMaxPair_ctx hlu hu_le hAl hl0 hI hJ
          have hK1 := xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := K)
          have hM1 := xyOptSharp_eq_lowerMaxPair hlu hAl hl0 h0r.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_pair_eq' hK1, eq_snd_of_pair_eq' hK1,
            eq_fst_of_pair_eq' hM1, eq_snd_of_pair_eq' hM1]
          exact lowerMaxPair_budget hKa hKc hIa hJa h0r.2 hsum
      · by_cases huMr : u = M ∨ 1 ≤ r
        · have hAne : A.Nonempty :=
            Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))
          have hKa := anomBudget_pos hAne hI
          have hKaM : anomBudget I A ≤ M := by linarith [nullBudget_nonneg (A := A) hJ]
          have hnot2 : A.card ≠ l := by omega
          simp only [xOptSharp_def, yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hmid,
            ite_eq_right hnot2, ite_eq_left hAu, ite_eq_left huMr, zero_mul, add_zero]
          rw [min_mul_of_nonneg _ _ hKa.le, div_mul_cancel₀ _ hKa.ne', one_mul,
            min_mul_of_nonneg _ _ hKa.le, div_mul_cancel₀ _ hKa.ne', one_mul, min_eq_right hKaM]
        · push Not at huMr
          have huM : u < M := lt_of_le_of_ne hu_le huMr.1
          obtain ⟨hKa, hKc, hIa, hJa⟩ := upperMaxPair_ctx hlu hAu huM hI hJ
          have hK1 := xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2 (I := I) (J := J) (K := K)
          have hM1 := xyOptSharp_eq_upperMaxPair hlu hAu huM huMr.2 (I := I) (J := J) (K := M)
          rw [eq_fst_of_pair_eq' hK1, eq_snd_of_pair_eq' hK1,
            eq_fst_of_pair_eq' hM1, eq_snd_of_pair_eq' hM1]
          exact upperMaxPair_budget hKa hKc hIa hJa hr huMr.2 hsum

/-- Sampling budget feasibility `xOptSharp * K̂_A + yOptSharp * Ǩ_A ≤ K`. -/
theorem xOptSharp_mul_add_yOptSharp_mul_le_K (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOptSharp l u I J A r K * anomBudget I A + yOptSharp l u I J A r K * nullBudget J A ≤ K := by
  rw [xOptSharp_mul_add_yOptSharp_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr]
  exact min_le_left _ _

/-- Total sharp sampling frequency bound `∑ i, cStarSharp ... i ≤ K`. -/
theorem sum_cStarSharp_le_K (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
    (hA : l ≤ A.card ∧ A.card ≤ u) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    ∑ i, cStarSharp l u I J A r K i ≤ K := by
  rw [sum_cStarSharp_eq]; exact xOptSharp_mul_add_yOptSharp_mul_le_K hl_le hu_le hl_eq hA hI hJ hr

/-- Feasibility of `cStarSharp` in `budgetSimplex M K`. -/
theorem cStarSharp_mem_budgetSimplex (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hK : 0 ≤ K) :
    cStarSharp l u I J A r K ∈ budgetSimplex M K := by
  rw [mem_budgetSimplex_iff]
  exact ⟨fun i ↦ cStarSharp_mem_Icc hl_le hu_le hl_eq hA hI hJ hr hK i,
    sum_cStarSharp_le_K hl_le hu_le hl_eq hA hI hJ hr⟩

/-- Lower bound `1 ≤ Q_A^*` for the sharp full-sampling threshold. -/
theorem one_le_fullSamplingThresholdSharp (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    1 ≤ fullSamplingThresholdSharp l u I J A r := by
  rw [fullSamplingThresholdSharp_def]
  have hxy := xyOptSharp_mem_Icc_pair hl_le hu_le hl_eq hA hI hJ hr (Nat.cast_nonneg M) (K := M)
  rcases xOptSharp_M_eq_one_or_yOptSharp_M_eq_one hl_le hu_le hl_eq hA hI hJ hr with hx1 | hy1
  · have hAne : A.Nonempty := by
      by_contra hAe
      have h0 := xOptSharp_eq_zero_of_not_nonempty hl_le hl_eq hA hAe
        (I := I) (J := J) (r := r) (K := (M : ℝ))
      linarith
    rw [hx1, one_mul]
    linarith [one_le_anomBudget hAne hI, mul_nonneg hxy.2.1 (nullBudget_nonneg (A := A) hJ)]
  · have hAc : Aᶜ.Nonempty := by
      by_contra hAce
      have h0 := yOptSharp_eq_zero_of_compl_not_nonempty hl_le hu_le hl_eq hA hAce
        (I := I) (J := J) (r := r) (K := (M : ℝ))
      linarith
    rw [hy1, one_mul]
    linarith [one_le_nullBudget hAc hJ, mul_nonneg hxy.1.1 (anomBudget_nonneg (A := A) hI)]

/-- Upper bound `Q_A^* ≤ M` for the sharp full-sampling threshold. -/
theorem fullSamplingThresholdSharp_le_M (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    fullSamplingThresholdSharp l u I J A r ≤ M := by
  rw [fullSamplingThresholdSharp_def]
  exact xOptSharp_mul_add_yOptSharp_mul_le_K hl_le hu_le hl_eq hA hI hJ hr

/-- Sharp Proposition 5.2 budget-saturation equivalence. -/
theorem xOptSharp_mul_add_yOptSharp_mul_eq_K_iff (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    xOptSharp l u I J A r K * anomBudget I A + yOptSharp l u I J A r K * nullBudget J A = K ↔
      K ≤ fullSamplingThresholdSharp l u I J A r := by
  rw [xOptSharp_mul_add_yOptSharp_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr,
    min_eq_left_iff]

/-- Equivalence `(xOptSharp K = xOptSharp M ∧ yOptSharp K = yOptSharp M) ↔ Q_A^* ≤ K`. -/
theorem xOptSharp_eq_M_and_yOptSharp_eq_M_iff (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hKM : K ≤ M) :
    (xOptSharp l u I J A r K = xOptSharp l u I J A r M ∧
        yOptSharp l u I J A r K = yOptSharp l u I J A r M) ↔
      fullSamplingThresholdSharp l u I J A r ≤ K := by
  have hm := xyOptSharp_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hKM
  have hcomb := xOptSharp_mul_add_yOptSharp_mul_eq_min_threshold hl_le hu_le hl_eq hA hI hJ hr
    (K := K)
  constructor
  · rintro ⟨hx, hy⟩; rw [hx, hy, ← fullSamplingThresholdSharp_def] at hcomb
    exact min_eq_right_iff.1 hcomb.symm
  · intro hQK
    have heq : xOptSharp l u I J A r K * anomBudget I A +
        yOptSharp l u I J A r K * nullBudget J A =
        xOptSharp l u I J A r M * anomBudget I A +
          yOptSharp l u I J A r M * nullBudget J A := by
      rw [hcomb, min_eq_right hQK, fullSamplingThresholdSharp_def]
    have h1pos : 0 ≤ (xOptSharp l u I J A r M - xOptSharp l u I J A r K) * anomBudget I A :=
      mul_nonneg (sub_nonneg.2 hm.1) (anomBudget_nonneg (A := A) hI)
    have h2pos : 0 ≤ (yOptSharp l u I J A r M - yOptSharp l u I J A r K) * nullBudget J A :=
      mul_nonneg (sub_nonneg.2 hm.2) (nullBudget_nonneg (A := A) hJ)
    have hexp :
        (xOptSharp l u I J A r M - xOptSharp l u I J A r K) * anomBudget I A +
          (yOptSharp l u I J A r M - yOptSharp l u I J A r K) * nullBudget J A =
        (xOptSharp l u I J A r M * anomBudget I A + yOptSharp l u I J A r M * nullBudget J A) -
          (xOptSharp l u I J A r K * anomBudget I A +
            yOptSharp l u I J A r K * nullBudget J A) := by ring
    have h1 : (xOptSharp l u I J A r M - xOptSharp l u I J A r K) * anomBudget I A = 0 := by
      linarith
    have h2 : (yOptSharp l u I J A r M - yOptSharp l u I J A r K) * nullBudget J A = 0 := by
      linarith
    constructor
    · by_cases hKa : anomBudget I A = 0
      · have hAe : ¬ A.Nonempty := fun hne ↦ (anomBudget_pos hne hI).ne' hKa
        rw [xOptSharp_eq_zero_of_not_nonempty hl_le hl_eq hA hAe,
          xOptSharp_eq_zero_of_not_nonempty hl_le hl_eq hA hAe]
      · exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hKa)).symm
    · by_cases hKc : nullBudget J A = 0
      · have hAc : ¬ Aᶜ.Nonempty := fun hne ↦ (nullBudget_pos hne hJ).ne' hKc
        rw [yOptSharp_eq_zero_of_compl_not_nonempty hl_le hu_le hl_eq hA hAc,
          yOptSharp_eq_zero_of_compl_not_nonempty hl_le hu_le hl_eq hA hAc]
      · exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hKc)).symm

/-- Infimum characterization of `Q_A^*` over `(0, M]` matching `(50)`. -/
theorem fullSamplingThresholdSharp_eq_sInf (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) :
    fullSamplingThresholdSharp l u I J A r =
      sInf { K ∈ Set.Ioc (0 : ℝ) M |
        xOptSharp l u I J A r K = xOptSharp l u I J A r M ∧
          yOptSharp l u I J A r K = yOptSharp l u I J A r M } := by
  symm; apply IsLeast.csInf_eq
  have h1Q := one_le_fullSamplingThresholdSharp hl_le hu_le hl_eq hA hI hJ hr
  have hQM := fullSamplingThresholdSharp_le_M hl_le hu_le hl_eq hA hI hJ hr
  refine ⟨⟨⟨by linarith, hQM⟩,
    (xOptSharp_eq_M_and_yOptSharp_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hQM).2 le_rfl⟩, ?_⟩
  rintro K ⟨⟨_, hKM⟩, hEq⟩
  exact (xOptSharp_eq_M_and_yOptSharp_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM).1 hEq

/-- Equivalence between `asympDenomSharp K = asympDenomSharp M` and `Q_A^* ≤ K`. -/
theorem asympDenomSharp_eq_M_iff (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (hA : l ≤ A.card ∧ A.card ≤ u)
    (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hr : 0 < r) (hKM : K ≤ M) :
    asympDenomSharp l u I J A r K = asympDenomSharp l u I J A r M ↔
      fullSamplingThresholdSharp l u I J A r ≤ K := by
  have hm := xyOptSharp_mono_K_pair hl_le hu_le hl_eq hA hI hJ hr hKM
  have hminKL :
      (xOptSharp l u I J A r K * minAnomKL I A + yOptSharp l u I J A r K * minNullKL J A =
        xOptSharp l u I J A r M * minAnomKL I A + yOptSharp l u I J A r M * minNullKL J A) ↔
      (xOptSharp l u I J A r K = xOptSharp l u I J A r M ∧
        yOptSharp l u I J A r K = yOptSharp l u I J A r M) := by
    constructor
    · intro heq
      have h1pos : 0 ≤ (xOptSharp l u I J A r M - xOptSharp l u I J A r K) * minAnomKL I A :=
        mul_nonneg (sub_nonneg.2 hm.1) (minAnomKL_nonneg (A := A) fun k ↦ (hI k).le)
      have h2pos : 0 ≤ (yOptSharp l u I J A r M - yOptSharp l u I J A r K) * minNullKL J A :=
        mul_nonneg (sub_nonneg.2 hm.2) (minNullKL_nonneg (A := A) fun k ↦ (hJ k).le)
      have hexp :
          (xOptSharp l u I J A r M - xOptSharp l u I J A r K) * minAnomKL I A +
            (yOptSharp l u I J A r M - yOptSharp l u I J A r K) * minNullKL J A =
          (xOptSharp l u I J A r M * minAnomKL I A + yOptSharp l u I J A r M * minNullKL J A) -
            (xOptSharp l u I J A r K * minAnomKL I A +
              yOptSharp l u I J A r K * minNullKL J A) := by ring
      have h1 : (xOptSharp l u I J A r M - xOptSharp l u I J A r K) * minAnomKL I A = 0 := by
        linarith
      have h2 : (yOptSharp l u I J A r M - yOptSharp l u I J A r K) * minNullKL J A = 0 := by
        linarith
      constructor
      · by_cases hAne : A.Nonempty
        · exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (minAnomKL_pos hAne hI).ne')).symm
        · rw [xOptSharp_eq_zero_of_not_nonempty hl_le hl_eq hA hAne,
            xOptSharp_eq_zero_of_not_nonempty hl_le hl_eq hA hAne]
      · by_cases hAc : Aᶜ.Nonempty
        · exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (minNullKL_pos hAc hJ).ne')).symm
        · rw [yOptSharp_eq_zero_of_compl_not_nonempty hl_le hu_le hl_eq hA hAc,
            yOptSharp_eq_zero_of_compl_not_nonempty hl_le hu_le hl_eq hA hAc]
    · rintro ⟨hx, hy⟩; rw [hx, hy]
  rw [← xOptSharp_eq_M_and_yOptSharp_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM]
  rcases eq_or_lt_of_le hl_le with hlu | hlu
  · rw [asympDenomSharp_def, asympDenomSharp_def, ite_eq_left hlu, ite_eq_left hlu]
    exact hminKL
  · by_cases hmid : l < A.card ∧ A.card < u
    · rw [asympDenomSharp_def, asympDenomSharp_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
        ite_eq_left hmid, ite_eq_left hmid, xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2,
        xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2, yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2,
        yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2]
      have hd : asympDenom l u I J A r K = yOpt l u I J A r K * minNullKL J A := by
        rw [asympDenom_def, ite_eq_right hlu.ne, ite_eq_left hmid]
      have hdM : asympDenom l u I J A r M = yOpt l u I J A r M * minNullKL J A := by
        rw [asympDenom_def, ite_eq_right hlu.ne, ite_eq_left hmid]
      rw [← hd, ← hdM, asympDenom_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM,
        ← xOpt_eq_M_and_yOpt_eq_M_iff hl_le hu_le hl_eq hA hI hJ hr hKM]
    · rcases (by omega : A.card = l ∨ A.card = u) with hAl | hAu
      · have hnot : ¬ (l < A.card ∧ A.card < u) := by omega
        rw [asympDenomSharp_def, asympDenomSharp_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
          ite_eq_right hnot, ite_eq_right hnot, ite_eq_left hAl, ite_eq_left hAl]
        by_cases h0r : l = 0 ∨ r ≤ 1
        · have hJpos := minNullKL_pos (compl_ne_of_card_eq_l' hlu hu_le hAl) hJ
          rw [ite_eq_left h0r, ite_eq_left h0r]
          have hx0 : ∀ t, xOptSharp l u I J A r t = 0 := fun t ↦ by
            rw [xOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot, ite_eq_left hAl,
              ite_eq_left h0r]
          rw [hx0 K, hx0 M]
          exact ⟨fun hyEq ↦ ⟨rfl, mul_right_cancel₀ hJpos.ne' hyEq⟩, fun h ↦ by rw [h.2]⟩
        · push Not at h0r
          have hnot0r : ¬ (l = 0 ∨ r ≤ 1) := not_or.2 ⟨h0r.1, not_le.2 h0r.2⟩
          rw [ite_eq_right hnot0r, ite_eq_right hnot0r, div_left_inj₀ hr.ne']
          exact hminKL
      · have hnot1 : ¬ (l < A.card ∧ A.card < u) := by omega
        have hnot2 : A.card ≠ l := by omega
        rw [asympDenomSharp_def, asympDenomSharp_def, ite_eq_right hlu.ne, ite_eq_right hlu.ne,
          ite_eq_right hnot1, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot2,
          ite_eq_left hAu, ite_eq_left hAu]
        by_cases huMr : u = M ∨ 1 ≤ r
        · have hAne : A.Nonempty :=
            Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le l) (hAu ▸ hlu))
          have hIpos := minAnomKL_pos hAne hI
          rw [ite_eq_left huMr, ite_eq_left huMr, div_left_inj₀ hr.ne']
          have hy0 : ∀ t, yOptSharp l u I J A r t = 0 := fun t ↦ by
            rw [yOptSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot1, ite_eq_right hnot2,
              ite_eq_left hAu, ite_eq_left huMr]
          rw [hy0 K, hy0 M]
          exact ⟨fun hxEq ↦ ⟨mul_right_cancel₀ hIpos.ne' hxEq, rfl⟩, fun h ↦ by rw [h.1]⟩
        · push Not at huMr
          have hnotuMr : ¬ (u = M ∨ 1 ≤ r) := not_or.2 ⟨huMr.1, not_le.2 huMr.2⟩
          rw [ite_eq_right hnotuMr, ite_eq_right hnotuMr]
          exact hminKL

/-- Unrestricted Appendix C max-min attainment for `(xOptSharp, yOptSharp)` when
`|A| = ℓ > 0` and `1 < r`, without any extra slope hypothesis. -/
theorem lowerMax_attained_sharp (hlu : l < u) (hu_le : u ≤ M) (hAl : A.card = l) (hl0 : 0 < l)
    (hr : 1 < r) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hK : 0 ≤ K) :
    (xOptSharp l u I J A r K, yOptSharp l u I J A r K) ∈
        reducedBudget (anomBudget I A) (nullBudget J A) K ∧
      (∀ p ∈ reducedBudget (anomBudget I A) (nullBudget J A) K,
        lowerObj (minAnomKL I A) (minNullKL J A) r p ≤
          lowerObj (minAnomKL I A) (minNullKL J A) r
            (xOptSharp l u I J A r K, yOptSharp l u I J A r K)) ∧
      lowerOptVal (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K =
        r * asympDenomSharp l u I J A r K := by
  obtain ⟨hKa, hKc, hIa, hJa⟩ := lowerMaxPair_ctx hlu hu_le hAl hl0 hI hJ
  have hmax := lowerMaxPair_attained hKa hKc hIa hJa (zero_lt_one.trans hr) hK
  have hxy := xyOptSharp_eq_lowerMaxPair hlu hAl hl0 hr (I := I) (J := J) (K := K)
  have hnot : ¬ (l < A.card ∧ A.card < u) := by omega
  have hnot0r : ¬ (l = 0 ∨ r ≤ 1) := not_or.2 ⟨hl0.ne', not_le.2 hr⟩
  have hden : asympDenomSharp l u I J A r K =
      (xOptSharp l u I J A r K * minAnomKL I A + yOptSharp l u I J A r K * minNullKL J A) / r := by
    rw [asympDenomSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot, ite_eq_left hAl,
      ite_eq_right hnot0r]
  have hval := lowerObj_lowerMaxPair_eq_sum hKa hKc hIa hJa hr hK
  rw [← hxy] at hmax hval
  refine ⟨hmax.1, hmax.2, ?_⟩
  rw [lowerOptVal_def, ← hxy, hval, hden]
  have hrpos : 0 < r := zero_lt_one.trans hr
  field_simp [hrpos.ne']

/-- Unrestricted Appendix C max-min attainment for `(xOptSharp, yOptSharp)` when
`|A| = u < M` and `0 < r < 1`, without any extra slope hypothesis. -/
theorem upperMax_attained_sharp (hlu : l < u) (hAu : A.card = u) (huM : u < M)
    (hr0 : 0 < r) (hr1 : r < 1) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hK : 0 ≤ K) :
    (xOptSharp l u I J A r K, yOptSharp l u I J A r K) ∈
        reducedBudget (anomBudget I A) (nullBudget J A) K ∧
      (∀ p ∈ reducedBudget (anomBudget I A) (nullBudget J A) K,
        upperObj (minAnomKL I A) (minNullKL J A) r p ≤
          upperObj (minAnomKL I A) (minNullKL J A) r
            (xOptSharp l u I J A r K, yOptSharp l u I J A r K)) ∧
      upperOptVal (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K =
        r * asympDenomSharp l u I J A r K := by
  obtain ⟨hKa, hKc, hIa, hJa⟩ := upperMaxPair_ctx hlu hAu huM hI hJ
  have hmax := upperMaxPair_attained hKa hKc hIa hJa hr0 hK
  have hxy := xyOptSharp_eq_upperMaxPair hlu hAu huM hr1 (I := I) (J := J) (K := K)
  have hnot1 : ¬ (l < A.card ∧ A.card < u) := by omega
  have hnot2 : A.card ≠ l := by omega
  have hnotu : ¬ (u = M ∨ 1 ≤ r) := not_or.2 ⟨huM.ne, not_le.2 hr1⟩
  have hden : asympDenomSharp l u I J A r K =
      xOptSharp l u I J A r K * minAnomKL I A + yOptSharp l u I J A r K * minNullKL J A := by
    rw [asympDenomSharp_def, ite_eq_right hlu.ne, ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hAu, ite_eq_right hnotu]
  have hlow := lowerMax_attained_sharp (l := M - u) (u := M - l) (M := M) (I := J) (J := I)
    (A := Aᶜ) (r := 1 / r) (K := K) (by omega) (by omega)
    (by have := card_compl_add'' A; omega) (by omega) (one_lt_one_div hr0 hr1) hJ hI hK
  have hswap_xy : (xOptSharp (M - u) (M - l) J I Aᶜ (1 / r) K,
      yOptSharp (M - u) (M - l) J I Aᶜ (1 / r) K) =
      (xOptSharp l u I J A r K, yOptSharp l u I J A r K).swap := by
    have h1 := xyOptSharp_eq_lowerMaxPair (l := M - u) (u := M - l) (M := M) (I := J) (J := I)
      (A := Aᶜ) (r := 1 / r) (K := K) (by omega) (by have := card_compl_add'' A; omega)
      (by omega) (one_lt_one_div hr0 hr1)
    rw [h1, hxy, upperMaxPair_def, Prod.swap_swap]
    have hKc_eq : anomBudget J Aᶜ = nullBudget J A := (nullBudget_def J A).symm
    have hKa_eq : nullBudget I Aᶜ = anomBudget I A := by rw [nullBudget_def, compl_compl]
    have hJa_eq : minAnomKL J Aᶜ = minNullKL J A := (minNullKL_def J A).symm
    have hIa_eq : minNullKL I Aᶜ = minAnomKL I A := by rw [minNullKL_def, compl_compl]
    rw [hKc_eq, hKa_eq, hJa_eq, hIa_eq]
  rw [← hxy] at hmax
  refine ⟨hmax.1, hmax.2, ?_⟩
  rw [upperOptVal_def, ← hxy, upperObj_eq_mul_lowerObj hr0, ← hswap_xy]
  have hval := hlow.2.2
  rw [lowerOptVal_def] at hval
  have hKc_eq : anomBudget J Aᶜ = nullBudget J A := (nullBudget_def J A).symm
  have hKa_eq : nullBudget I Aᶜ = anomBudget I A := by rw [nullBudget_def, compl_compl]
  have hJa_eq : minAnomKL J Aᶜ = minNullKL J A := (minNullKL_def J A).symm
  have hIa_eq : minNullKL I Aᶜ = minAnomKL I A := by rw [minNullKL_def, compl_compl]
  have hsub := (xyOptSharp_eq_lowerMaxPair (l := M - u) (u := M - l) (M := M) (I := J) (J := I)
    (A := Aᶜ) (r := 1 / r) (K := K) (by omega) (by have := card_compl_add'' A; omega)
    (by omega) (one_lt_one_div hr0 hr1)).symm
  rw [hsub, hJa_eq, hIa_eq] at hval
  have hnot' : ¬ (M - u < Aᶜ.card ∧ Aᶜ.card < M - l) := by
    have := card_compl_add'' A; omega
  have hAc' : Aᶜ.card = M - u := by have := card_compl_add'' A; omega
  rw [hval, asympDenomSharp_def, ite_eq_right (by omega : M - u ≠ M - l),
    ite_eq_right hnot', ite_eq_left hAc',
    ite_eq_right (not_or.2 ⟨by omega, not_le.2 (one_lt_one_div hr0 hr1)⟩)]
  have hswap1 : xOptSharp (M - u) (M - l) J I Aᶜ (1 / r) K = yOptSharp l u I J A r K :=
    eq_fst_of_pair_eq' hswap_xy
  have hswap2 : yOptSharp (M - u) (M - l) J I Aᶜ (1 / r) K = xOptSharp l u I J A r K :=
    eq_snd_of_pair_eq' hswap_xy
  rw [hswap1, hswap2, hJa_eq, hIa_eq, hden]
  field_simp [hr0.ne']
  ring

/-- Relation between `intOptVal` and `asympDenom` in the interior regime `ℓ < |A| < u`. -/
theorem intOptVal_eq_r_mul_asympDenom (hlu : l < u) (hu_le : u ≤ M) (hlA : l < A.card)
    (hAu : A.card < u) (hr : 0 < r) (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) :
    intOptVal (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K =
      r * asympDenom l u I J A r K := by
  have hc := card_compl_add'' A
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
  have hIa := minAnomKL_pos hAne hI
  have hJa := minNullKL_pos hAc hJ
  rw [intOptVal_def, intObj_def, ← intMaxPair_ratio_eq hIa hJa hr, min_self,
    intMaxPair_ratio_eq hIa hJa hr, asympDenom_def, ite_eq_right hlu.ne,
    ite_eq_left ⟨hlA, hAu⟩, yOpt_eq_of_lt_lt hlu hlA hAu]
  have hy_eq :
      (intMaxPair (anomBudget I A) (nullBudget J A) (minAnomKL I A) (minNullKL J A) r K).2 =
      min (min (K / (nullBudget J A + (r / klRatio I J A) * anomBudget I A))
        (klRatio I J A / r)) 1 := by
    simp only [intMaxPair_def, ← klRatio_def, inv_div]
  rw [hy_eq]

end SharpProperties

end SharpParameters

end Papers.arxiv_2111_09989

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Matthew Maat, "A better
   lower bound for Lower-Left Anchored Rectangle Packing", arXiv:2102.05747,
   https://arxiv.org/abs/2102.05747. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05747.ApproxFamily

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio Upper Bound (`≤ 3/4`) and Theorem 4.1

This module derives Theorem 4.1 (``, `main.tex:744-748`) from the
Section 4 family analysis in `Papers.arxiv_2102_05747.ApproxFamily` and records unconditional
non-degenerate joint-hypothesis non-vacuity witnesses for Theorems 3.6 and 4.1.

## Main results

- `theorem_approx_func_family`: universal-order, universal-greedy upper bound `< 3 / 4 + δ`.
- `theorem_approx_func`: **Theorem 4.1** (``, `main.tex:744-748`):
  `worstCaseApproxRatio g ≤ 3 / 4` for any symmetric `g` strictly increasing in both `x` and `y`.
- `nonvacuity_theorem_lowerbound`, `nonvacuity_theorem_approx_func`: joint non-vacuity witnesses.
-/

namespace Papers.arxiv_2102_05747

public section

/-- Strong family version of **Theorem 4.1** (``, `main.tex:744-748`):
for any symmetric scoring function `g` strictly increasing in both `x` and `y` on `U` and any
`δ > 0`, there exists a finite point set `S` (with a unique `g`-compatible ordering) such that
every `GreedyPacking` solution along any `g`-compatible ordering of `S` has approximation ratio
strictly less than `3 / 4 + δ`. -/
theorem theorem_approx_func_family {g : ℝ × ℝ → ℝ}
    (hsym : IsSymmetricOnU g) (hx : IsStrictMonoXOnU g) (hy : IsStrictMonoYOnU g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : PointSet),
      (∃ order, IsCompatibleOrder g S order) ∧
      ∀ (order : List (ℝ × ℝ)) (hord : IsCompatibleOrder g S order) (R : LLARP S),
        IsGreedyPacking S order hord.isPointOrder R →
        R.totalArea / optArea S < 3 / 4 + δ := by
  set ε : ℝ := min (1 / 8) (δ / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le : ε ≤ δ / 4 := min_le_right _ _
  have hbase_pos : 0 < 1 - 2 * ε := by linarith
  have hbase_lt : 1 - 2 * ε < 1 := by linarith
  have htarget_pos : 0 < min (1 : ℝ) (δ / 4) := lt_min zero_lt_one (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one htarget_pos hbase_lt
  set s : ℝ := (1 - 2 * ε) ^ n
  have hsn_lt1 : s < 1 := lt_of_lt_of_le hn (min_le_left _ _)
  have hsn_lt : s < δ / 4 := lt_of_lt_of_le hn (min_le_right _ _)
  have hsn_nn : 0 ≤ s := pow_nonneg hbase_pos.le n
  have hsn_sq : s ^ 2 < δ / 4 := by nlinarith
  refine ⟨approxPointSet n ε hε0 hε1,
    ⟨approxOrder n ε, isCompatibleOrder_approxOrder hsym hx hy n hε0 hε1⟩, ?_⟩
  intro order hord R hG
  have hord_eq : order = approxOrder n ε :=
    compatibleOrder_eq_approxOrder hsym hx hy n hε0 hε1 hord
  subst hord_eq
  have hG_area := greedyPacking_approxOrder_totalArea hε0 hε1 hG
  obtain ⟨R_alt, hAlt_area⟩ := exists_altPacking_totalArea (n := n) hε0 hε1
  have hopt_ge : R_alt.totalArea ≤ optArea (approxPointSet n ε hε0 hε1) :=
    R_alt.totalArea_le_optArea
  set A : ℝ := (3 - 2 * ε) / (4 - 4 * ε)
  set B : ℝ := (4 - 4 * ε - ε ^ 2 + 2 * ε ^ 3) / (4 - 4 * ε)
  have hden : 0 < 4 - 4 * ε := by linarith
  have hA_le1 : A ≤ 1 := by dsimp [A]; rw [div_le_one hden]; linarith
  have hA_nn : 0 ≤ A := by dsimp [A]; exact div_nonneg (by linarith) hden.le
  have hc3 : 0 < ε ^ 3 := by positivity
  have hB_le1 : B ≤ 1 := by
    dsimp [B]; rw [div_le_one hden]
    have hcube : ε ^ 3 = ε * ε ^ 2 := by ring
    nlinarith
  have hB_ge : (1 : ℝ) / 2 ≤ B := by
    dsimp [B]; rw [div_le_div_iff₀ (by norm_num) hden]; nlinarith [sq_nonneg ε]
  have h4A_3B : 4 * A - 3 * B ≤ 2 * ε := by
    dsimp [A, B]
    have hEq : 4 * ((3 - 2 * ε) / (4 - 4 * ε)) -
        3 * ((4 - 4 * ε - ε ^ 2 + 2 * ε ^ 3) / (4 - 4 * ε)) =
        (4 * ε + 3 * ε ^ 2 - 6 * ε ^ 3) / (4 - 4 * ε) := by field_simp; ring
    rw [hEq, div_le_iff₀ hden]
    nlinarith [sq_nonneg ε]
  have hG_le : R.totalArea ≤ A + s ^ 2 := by
    rw [hG_area]; nlinarith [sq_nonneg s]
  have hAlt_ge : B ≤ R_alt.totalArea := by
    rw [hAlt_area]; nlinarith [sq_nonneg s]
  have hopt_ge_half : (1 : ℝ) / 2 ≤ optArea (approxPointSet n ε hε0 hε1) := by linarith
  have hopt_pos : 0 < optArea (approxPointSet n ε hε0 hε1) := by linarith
  rw [div_lt_iff₀ hopt_pos]
  nlinarith

/-- **Theorem 4.1** (``, `main.tex:744-748`):
for any symmetric function `g` strictly increasing in both `x` and `y` on `U`, the worst-case
approximation ratio of `GreedyPacking` with orderings from `≻_g` is at most `3 / 4`. -/
theorem theorem_approx_func {g : ℝ × ℝ → ℝ}
    (hsym : IsSymmetricOnU g) (hx : IsStrictMonoXOnU g) (hy : IsStrictMonoYOnU g) :
    worstCaseApproxRatio g ≤ 3 / 4 := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨S, ⟨order, hord⟩, hall⟩ := theorem_approx_func_family hsym hx hy hδ
  obtain ⟨R, hG⟩ := exists_greedyPacking S order hord.isPointOrder
  exact le_trans (worstCaseApproxRatio_le S order hord R hG) (hall order hord R hG).le

/-- Joint non-vacuity witness for **Theorem 3.6** (`theorem_lowerbound`): there exists a
non-degenerate 5-point set `S ⊂ U` (`S.points.card = 5`), a coordinate-sum ordering `order`, and
a `GreedyPacking` LLARP `R` satisfying all hypotheses of `theorem_lowerbound` and achieving
`1039 / 10000 ≤ R.totalArea`. -/
theorem nonvacuity_theorem_lowerbound :
    ∃ (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsSumOrder S order) (R : LLARP S),
      S.points.card = 5 ∧ IsGreedyPacking S order hord.isPointOrder R ∧
        (1039 : ℝ) / 10000 ≤ R.totalArea := by
  have hε0 : (0 : ℝ) < 1 / 8 := by norm_num
  have hε1 : (1 : ℝ) / 8 < 1 / 4 := by norm_num
  set S := approxPointSet 1 (1 / 8) hε0 hε1
  set order := approxOrder 1 (1 / 8)
  have hord : IsSumOrder S order :=
    isSumOrder_iff.mpr (isCompatibleOrder_approxOrder sumCoord_symmetric_strictMono.1
      sumCoord_symmetric_strictMono.2.1 sumCoord_symmetric_strictMono.2.2 1 hε0 hε1)
  obtain ⟨R, hG⟩ := exists_greedyPacking S order hord.isPointOrder
  refine ⟨S, order, hord, R, ?_, hG, theorem_lowerbound S order hord R hG⟩
  rw [← hord.isPointOrder.length_eq_card, approxOrder_length]

/-- Joint non-vacuity witness for **Theorem 4.1** (`theorem_approx_func`): `sumCoord` satisfies all
hypotheses of `theorem_approx_func`, yielding
`1039 / 10000 ≤ worstCaseApproxRatio sumCoord ≤ 3 / 4`. -/
theorem nonvacuity_theorem_approx_func :
    IsSymmetricOnU sumCoord ∧ IsStrictMonoXOnU sumCoord ∧ IsStrictMonoYOnU sumCoord ∧
      (1039 : ℝ) / 10000 ≤ worstCaseApproxRatio sumCoord ∧
      worstCaseApproxRatio sumCoord ≤ 3 / 4 := by
  refine ⟨sumCoord_symmetric_strictMono.1, sumCoord_symmetric_strictMono.2.1,
    sumCoord_symmetric_strictMono.2.2, ?_,
    theorem_approx_func sumCoord_symmetric_strictMono.1
      sumCoord_symmetric_strictMono.2.1 sumCoord_symmetric_strictMono.2.2⟩
  refine le_worstCaseApproxRatio ?_ ?_
  · obtain ⟨S, order, hord, R, _, hG, _⟩ := nonvacuity_theorem_lowerbound
    exact ⟨S, order, hord.isCompatibleOrder, R, hG⟩
  · intro S order hord R hG
    exact greedyPacking_approxRatio_ge S order ((isSumOrder_iff).mpr hord) R hG

end

end Papers.arxiv_2102_05747

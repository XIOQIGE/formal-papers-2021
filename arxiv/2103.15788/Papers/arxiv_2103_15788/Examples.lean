module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kübra Tanınmış, Markus Sinnl, "A branch-and-cut algorithm for submodular interdiction games",
arXiv:2103.15788, https://arxiv.org/abs/2103.15788 (DOI: 10.1287/ijoc.2022.1196). Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2103_15788.Applications
public import Papers.arxiv_2103_15788.FractionalSeparation

import Mathlib.Tactic.Linarith

/-!
# Worked Examples and Intended-Domain Non-Vacuity Checks

This module formalizes the worked illustrative examples of submodular interdiction cuts from
Section 3 of Tanınmış and Sinnl (arXiv:2103.15788) together with intended-domain non-vacuity
checks covering the MIBLP reformulation, `(SEP)` separation formulation, exact and fractional
separation heuristics, acyclic dominance inequalities, and incremental pair-selection procedures
across Sections 3, 4, and Appendix A:

* **Bipartite inference interdiction example**: `example1Targets`, `example1Prob`, `example1Obj`,
  exact evaluations of the objective and marginal returns, explicit formulas for the basic,
  improved, and lifted submodular interdiction cuts, verification of `LiftingExchangeCond`,
  a non-vacuous single-level feasibility check for `liftedSIC_valid`, and a worked
  `heuristicLiftPairs` non-vacuity check (`example1_heuristicLiftPairs_nonvacuity`).
* **Weighted maximal coverage interdiction examples**: `example2Covers`, `example2Profit`,
  `example2Obj`, exact evaluations, the basic cut, both ordering-dependent improved cuts, both
  special lifted cuts, the alternative cut, the strict separation witnesses at `![0, 0, 1]` and
  `![1, 0, 0]`, joint non-vacuity checks instantiating `specialLiftedSIC_valid`,
  `alternativeSIC_valid`, and `dominance_ineq_preserves_optimal`, and intended-domain non-vacuity
  checks for the compact MIBLP model (`example2_miblp_nonvacuity`), `(SEP)` and
  `enhancedIntSeparation`/`sepFracHeur` (`example2_sepMip_nonvacuity`), acyclic dominance sets
  (`example2_acyclic_dominance_nonvacuity`), fractional separation heuristics `S1`--`S3`
  (`example2_fracSep_nonvacuity`), and `heuristicAltPairs`
  (`example2_heuristicAltPairs_nonvacuity`).

## Main declarations

* `Papers.arxiv_2103_15788.example1Targets`,
  `Papers.arxiv_2103_15788.example1Prob`,
  `Papers.arxiv_2103_15788.example1Obj`,
  `Papers.arxiv_2103_15788.example1Obj_monotone`,
  `Papers.arxiv_2103_15788.example1Obj_submodular`,
  `Papers.arxiv_2103_15788.example1_basicSICRhs`,
  `Papers.arxiv_2103_15788.example1_improvedSICRhs`,
  `Papers.arxiv_2103_15788.example1_liftingExchangeCond`,
  `Papers.arxiv_2103_15788.example1_liftedSICRhs`,
  `Papers.arxiv_2103_15788.example1_liftedSIC_valid`,
  `Papers.arxiv_2103_15788.example1_nonvacuity`,
  `Papers.arxiv_2103_15788.example1_heuristicLiftPairs_nonvacuity`: BIIG lifting example,
  non-vacuity, and `heuristicLiftPairs` check.
* `Papers.arxiv_2103_15788.example2Covers`,
  `Papers.arxiv_2103_15788.example2Profit`,
  `Papers.arxiv_2103_15788.example2Obj`,
  `Papers.arxiv_2103_15788.example2Obj_monotone`,
  `Papers.arxiv_2103_15788.example2Obj_submodular`,
  `Papers.arxiv_2103_15788.example2_basicSICRhs`,
  `Papers.arxiv_2103_15788.example2_improvedSICRhs_zero_one`,
  `Papers.arxiv_2103_15788.example2_improvedSICRhs_one_zero`,
  `Papers.arxiv_2103_15788.example2_specialLiftedSICRhs_zero_one`,
  `Papers.arxiv_2103_15788.example2_specialLiftedSICRhs_one_zero`,
  `Papers.arxiv_2103_15788.example3_alternativeSICRhs`,
  `Papers.arxiv_2103_15788.example3_alt_lt_improved_at_x1`,
  `Papers.arxiv_2103_15788.example3_improved_lt_alt_at_x2`,
  `Papers.arxiv_2103_15788.example2_itemDominates_two_zero`,
  `Papers.arxiv_2103_15788.example2_cuts_valid`,
  `Papers.arxiv_2103_15788.example2_nonvacuity`,
  `Papers.arxiv_2103_15788.example2_miblp_nonvacuity`,
  `Papers.arxiv_2103_15788.example2_sepMip_nonvacuity`,
  `Papers.arxiv_2103_15788.example2_acyclic_dominance_nonvacuity`,
  `Papers.arxiv_2103_15788.example2_fracSep_nonvacuity`,
  `Papers.arxiv_2103_15788.example2_heuristicAltPairs_nonvacuity`: WMCIG worked examples and
  intended-domain non-vacuity checks.

## Source correspondence

Formalizes the illustrative examples in Section 3 and intended-domain non-vacuity checks for
Sections 3, 4, and Appendix A of Tanınmış and Sinnl (arXiv:2103.15788):

* Section 3, first illustrative example (BIIG lifting) and ``:
  `example1Targets`, `example1Prob`, `example1Obj`, `example1Obj_monotone`,
  `example1Obj_submodular`, `example1Obj_empty`, `example1_marginalReturn_zero_empty`,
  `example1_marginalReturn_one_empty`, `example1_marginalReturn_two_empty`,
  `example1Obj_zero_one`, `example1_marginalReturn_zero_two`,
  `example1_marginalReturn_zero_two_ne_zero`, `example1_marginalReturn_one_two`,
  `example1_marginalReturn_one_zero`, `example1Obj_one_two`, `example1_lifting_coeff`,
  `example1_basicSICRhs`, `example1_improvedSICRhs`, `example1_liftingExchangeCond`,
  `example1_liftedSICRhs`, `example1_liftedSIC_valid`, `example1_nonvacuity`,
  `example1_heuristicLiftPairs_nonvacuity`.
* `` (WMCIG improved and special lifted cuts): `example2Covers`,
  `example2Profit`, `example2Obj`, `example2Obj_monotone`, `example2Obj_submodular`,
  `example2Obj_zero_one`, `example2_marginalReturn_zero_empty`,
  `example2_marginalReturn_one_empty`, `example2_marginalReturn_zero_two`,
  `example2_marginalReturn_two_zero_one`, `example2_marginalReturn_two_one`,
  `example2_basicSICRhs`, `example2_improvedSICRhs_zero_one`,
  `example2_improvedSICRhs_one_zero`, `example2_specialLiftedSICRhs_zero_one`,
  `example2_specialLiftedSICRhs_one_zero`, `example2_itemDominates_two_zero`,
  `example2_cuts_valid`, `example2_nonvacuity`.
* Section 3, third illustrative example (WMCIG alternative cut): `example3_alternativeSICRhs`,
  `example3_alt_lt_improved_at_x1`, `example3_improved_lt_alt_at_x2`.
* ``: `example2_miblp_nonvacuity`.
* ``: `example2_sepMip_nonvacuity`.
* ``: `example2_acyclic_dominance_nonvacuity`.
* ``, ``, ``: `example2_fracSep_nonvacuity`.
* ``: `example2_heuristicAltPairs_nonvacuity`.

## Formalization Notes

None (hypothesis-sharpness counterexamples for compiled-source discrepancies are formalized in
`Papers.arxiv_2103_15788.Counterexamples`).
-/

public section

namespace Papers.arxiv_2103_15788

/-! ### Example 1: BIIG lifting -/

section Example1

/-- Target incidence map for the three-item, four-target BIIG example. -/
def example1Targets : Fin 3 → Finset (Fin 4) :=
  ![({0} : Finset (Fin 4)), {0, 1}, {0, 2}]

/-- Definitional formula for `example1Targets`. -/
theorem example1Targets_def :
    example1Targets = ![({0} : Finset (Fin 4)), {0, 1}, {0, 2}] := by rfl

@[simp] theorem example1Targets_zero : example1Targets 0 = {0} := by rfl

@[simp] theorem example1Targets_one : example1Targets 1 = {0, 1} := by rfl

@[simp] theorem example1Targets_two : example1Targets 2 = {0, 2} := by rfl

/-- Activation probabilities for the three-item BIIG example (`0.3`, `0.5`, `0.4`). -/
noncomputable def example1Prob : Fin 3 → ℝ :=
  ![3 / 10, 1 / 2, 2 / 5]

/-- Definitional formula for `example1Prob`. -/
theorem example1Prob_def : example1Prob = ![3 / 10, 1 / 2, 2 / 5] := by rfl

@[simp] theorem example1Prob_zero : example1Prob 0 = 3 / 10 := by rfl

@[simp] theorem example1Prob_one : example1Prob 1 = 1 / 2 := by rfl

@[simp] theorem example1Prob_two : example1Prob 2 = 2 / 5 := by rfl

/-- Every activation probability in `example1Prob` lies in `[0, 1]`. -/
theorem example1Prob_mem_Icc (i : Fin 3) : 0 ≤ example1Prob i ∧ example1Prob i ≤ 1 := by
  fin_cases i <;> simp <;> norm_num

/-- Expected target-activation objective `biigObj example1Targets example1Prob`. -/
noncomputable def example1Obj : Finset (Fin 3) → ℝ :=
  biigObj example1Targets example1Prob

/-- Definitional formula for `example1Obj`. -/
theorem example1Obj_def : example1Obj = biigObj example1Targets example1Prob := by rfl

/-- Monotonicity of `example1Obj`. -/
theorem example1Obj_monotone : Monotone example1Obj := by
  rw [example1Obj_def]
  exact biigObj_monotone example1Prob_mem_Icc

/-- Submodularity of `example1Obj`. -/
theorem example1Obj_submodular : TauCeti.IsSubmodular example1Obj := by
  rw [example1Obj_def]
  exact biigObj_submodular example1Prob_mem_Icc

private lemma example1Obj_eval (S : Finset (Fin 3)) :
    example1Obj S =
      (1 - (if (0 : Fin 3) ∈ S then 7 / 10 else 1) *
          (if (1 : Fin 3) ∈ S then 1 / 2 else 1) *
          (if (2 : Fin 3) ∈ S then 3 / 5 else 1)) +
        (if (1 : Fin 3) ∈ S then 1 / 2 else 0) +
        (if (2 : Fin 3) ∈ S then 2 / 5 else 0) := by
  rw [example1Obj_def, biigObj_def, Fin.sum_univ_four]
  have h0f : S.filter (fun i ↦ (0 : Fin 4) ∈ example1Targets i) = S := by
    refine Finset.filter_eq_self.mpr fun i _ ↦ ?_
    fin_cases i <;> simp
  have h1f : S.filter (fun i ↦ (1 : Fin 4) ∈ example1Targets i) =
      if (1 : Fin 3) ∈ S then {1} else ∅ := by
    by_cases h1 : (1 : Fin 3) ∈ S
    · simp only [h1, ↓reduceIte]
      ext i; fin_cases i <;> simp [h1]
    · simp only [h1, ↓reduceIte]
      ext i; fin_cases i <;> simp [h1]
  have h2f : S.filter (fun i ↦ (2 : Fin 4) ∈ example1Targets i) =
      if (2 : Fin 3) ∈ S then {2} else ∅ := by
    by_cases h2 : (2 : Fin 3) ∈ S
    · simp only [h2, ↓reduceIte]
      ext i; fin_cases i <;> simp [h2]
    · simp only [h2, ↓reduceIte]
      ext i; fin_cases i <;> simp [h2]
  have h3f : S.filter (fun i ↦ (3 : Fin 4) ∈ example1Targets i) = ∅ := by
    ext i; fin_cases i <;> simp
  have hprod :
      ∏ i ∈ S, (1 - example1Prob i) =
        (if (0 : Fin 3) ∈ S then 7 / 10 else 1) *
          (if (1 : Fin 3) ∈ S then 1 / 2 else 1) *
          (if (2 : Fin 3) ∈ S then 3 / 5 else 1) := by
    rw [← Finset.univ_inter S, ← Finset.prod_ite_mem, Fin.prod_univ_three]
    by_cases h0 : (0 : Fin 3) ∈ S <;>
      by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp [h0, h1, h2] <;> norm_num
  rw [biigActivation_def, biigActivation_def, biigActivation_def, biigActivation_def]
  rw [h0f, h1f, h2f, h3f, hprod]
  by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S <;>
    simp only [h1, h2, ↓reduceIte, Finset.prod_singleton, Finset.prod_empty,
      example1Prob_one, example1Prob_two] <;> ring

/-- Empty-set evaluation `example1Obj ∅ = 0`. -/
theorem example1Obj_empty : example1Obj ∅ = 0 := by
  rw [example1Obj_eval]
  simp

/-- Marginal return `marginalReturn example1Obj 0 ∅ = 3 / 10`. -/
theorem example1_marginalReturn_zero_empty : marginalReturn example1Obj 0 ∅ = 3 / 10 := by
  rw [marginalReturn_def, example1Obj_eval, example1Obj_eval]
  simp; norm_num

/-- Marginal return `marginalReturn example1Obj 1 ∅ = 1`. -/
theorem example1_marginalReturn_one_empty : marginalReturn example1Obj 1 ∅ = 1 := by
  rw [marginalReturn_def, example1Obj_eval, example1Obj_eval]
  simp

/-- Marginal return `marginalReturn example1Obj 2 ∅ = 4 / 5`. -/
theorem example1_marginalReturn_two_empty : marginalReturn example1Obj 2 ∅ = 4 / 5 := by
  rw [marginalReturn_def, example1Obj_eval, example1Obj_eval]
  simp; norm_num

/-- Objective evaluation `example1Obj {0, 1} = 23 / 20`. -/
theorem example1Obj_zero_one : example1Obj {0, 1} = 23 / 20 := by
  rw [example1Obj_eval]
  simp; norm_num

/-- Marginal return `marginalReturn example1Obj 0 {2} = 9 / 50`. -/
theorem example1_marginalReturn_zero_two : marginalReturn example1Obj 0 {2} = 9 / 50 := by
  rw [marginalReturn_def, example1Obj_eval, example1Obj_eval]
  simp; norm_num

/-- Non-vanishing of `marginalReturn example1Obj 0 {2}` (showing the special lifting condition
fails while the general exchange condition still holds). -/
theorem example1_marginalReturn_zero_two_ne_zero : marginalReturn example1Obj 0 {2} ≠ 0 := by
  rw [example1_marginalReturn_zero_two]
  norm_num

/-- Marginal return `marginalReturn example1Obj 1 {2} = 4 / 5`. -/
theorem example1_marginalReturn_one_two : marginalReturn example1Obj 1 {2} = 4 / 5 := by
  rw [marginalReturn_def, example1Obj_eval, example1Obj_eval]
  simp; norm_num

/-- Marginal return `marginalReturn example1Obj 1 {0} = 17 / 20`. -/
theorem example1_marginalReturn_one_zero : marginalReturn example1Obj 1 {0} = 17 / 20 := by
  rw [marginalReturn_def, example1Obj_eval, example1Obj_eval]
  simp; norm_num

/-- Objective evaluation `example1Obj {1, 2} = 8 / 5`. -/
theorem example1Obj_one_two : example1Obj {1, 2} = 8 / 5 := by
  rw [example1Obj_eval]
  simp; norm_num

/-- Exact lifting coefficient `9 / 20` for replacing item `0` with `2` relative to `{0, 1}`. -/
theorem example1_lifting_coeff :
    marginalReturn example1Obj 2 {0, 1} - marginalReturn example1Obj 0 {1, 2} = 9 / 20 := by
  have h1 : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h2 : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [marginalReturn_def, marginalReturn_def, h1, h2, example1Obj_eval, example1Obj_eval,
    example1Obj_eval]
  simp; norm_num

/-- Explicit formula for the basic SIC right-hand side on `{0, 1}` in the BIIG instance. -/
theorem example1_basicSICRhs (x : Fin 3 → ℝ) :
    basicSICRhs example1Obj {0, 1} x = 23 / 20 - (3 / 10) * x 0 - x 1 := by
  rw [basicSICRhs_def, example1Obj_zero_one, Finset.sum_pair (by decide),
    example1_marginalReturn_zero_empty, example1_marginalReturn_one_empty]
  ring

/-- Explicit formula for the improved SIC right-hand side along `![0, 1]` in the BIIG instance. -/
theorem example1_improvedSICRhs (x : Fin 3 → ℝ) :
    improvedSICRhs example1Obj ![0, 1] x = 23 / 20 - (3 / 10) * x 0 - (17 / 20) * x 1 := by
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hp1 : orderedPrefix (![0, 1] : Fin 2 → Fin 3) 1 = {0} := by
    ext i; rw [mem_orderedPrefix_iff]; fin_cases i <;> simp
  rw [improvedSICRhs_def, himg, example1Obj_zero_one, Fin.sum_univ_two, orderedPrefix_zero, hp1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, example1_marginalReturn_zero_empty,
    example1_marginalReturn_one_zero]
  ring

/-- The replacement pair `(0, 2)` satisfies `LiftingExchangeCond` on `{0, 1}` in `example1Obj`. -/
theorem example1_liftingExchangeCond : LiftingExchangeCond example1Obj {0, 1} ![0] ![2] := by
  rw [liftingExchangeCond_iff]
  intro k U hakU hbkU _ i hiU
  rcases Fin.eq_zero k with rfl
  simp only [Matrix.cons_val_zero] at hakU hbkU ⊢
  rw [Finset.mem_sdiff] at hiU
  have hib : i ≠ 2 := by
    intro hEq
    subst hEq
    simp at hiU
  have hi_not : i ∉ insert (2 : Fin 3) U := by
    simp [hib, hiU.2]
  rw [example1Obj_def]
  exact biig_exchange_marginalReturn_le example1Prob_mem_Icc
    (by simp [Finset.subset_iff]) (by simp; norm_num) hakU hbkU hi_not

/-- Explicit formula for the lifted improved SIC right-hand side in the BIIG instance. -/
theorem example1_liftedSICRhs (x : Fin 3 → ℝ) :
    liftedSICRhs example1Obj ![0, 1] ![0] ![2] x =
      23 / 20 - (3 / 10) * x 0 - (17 / 20) * x 1 + (9 / 20) * (1 - x 2) := by
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have herase : insert (2 : Fin 3) (({0, 1} : Finset (Fin 3)).erase 0) = {1, 2} := by decide
  rw [liftedSICRhs_def, example1_improvedSICRhs, Fin.sum_univ_one, orderedPrefix_zero, himg,
    Finset.union_empty]
  simp only [Matrix.cons_val_zero]
  rw [herase, example1_lifting_coeff]

/-- Every single-level feasible solution `(w, x)` of the BIIG instance with follower budget
`B = 2` and leader budget `k = 1` satisfies the lifted SIC. -/
theorem example1_liftedSIC_valid {w : ℝ} {x : Fin 3 → ℝ}
    (hfeas : IsSingleLevelFeasible example1Obj unitCost (cardBudget 2) cardLeaderMatrix
      (cardBudget 1) w x) :
    liftedSICRhs example1Obj ![0, 1] ![0] ![2] x ≤ w := by
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hσ : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have hS : IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
      (Finset.univ.image ![0, 1]) := by
    rw [himg, isKnapsackFeasible_unitCost_iff]
    decide
  have ha_inj : Function.Injective (![0] : Fin 1 → Fin 3) := fun _ _ _ ↦ Subsingleton.elim _ _
  have hb_inj : Function.Injective (![2] : Fin 1 → Fin 3) := fun _ _ _ ↦ Subsingleton.elim _ _
  have hexch : LiftingExchangeCond example1Obj (Finset.univ.image ![0, 1]) ![0] ![2] := by
    rw [himg]
    exact example1_liftingExchangeCond
  exact liftedSIC_valid example1Obj_monotone example1Obj_submodular (fun _ _ ↦ by simp) hσ hS
    ha_inj hb_inj (fun k ↦ by fin_cases k; simp [himg]) (fun k ↦ by fin_cases k; simp [himg])
    (fun _ _ ↦ by simp) hexch hfeas

/-- Non-vacuity witness for the BIIG instance (`B = 2`, `k = 1`): single-level feasibility is
inhabited with `followerValue = 8 / 5` at `x = 0`, where the lifted SIC is tight
(`8 / 5 ≤ 8 / 5`). -/
theorem example1_nonvacuity :
    ∃ (w : ℝ) (x : Fin 3 → ℝ),
      IsSingleLevelFeasible example1Obj unitCost (cardBudget 2) cardLeaderMatrix
        (cardBudget 1) w x ∧
        followerValue example1Obj unitCost (cardBudget 2) x = 8 / 5 ∧
        liftedSICRhs example1Obj ![0, 1] ![0] ![2] x ≤ w := by
  let x : Fin 3 → ℝ := 0
  let w : ℝ := followerValue example1Obj unitCost (cardBudget 2) x
  have hleader : IsLeaderFeasible (cardLeaderMatrix (N := Fin 3)) (cardBudget 1) x := by
    rw [isLeaderFeasible_card_iff]
    exact ⟨isBinaryVec_zero, by simp [x]⟩
  have hfeas : IsSingleLevelFeasible example1Obj unitCost (cardBudget 2) cardLeaderMatrix
      (cardBudget 1) w x :=
    isSingleLevelFeasible_iff.mpr ⟨hleader, le_rfl⟩
  have h12 : IsFollowerFeasible (unitCost (N := Fin 3)) (cardBudget 2) x {1, 2} := by
    rw [isFollowerFeasible_iff, isKnapsackFeasible_unitCost_iff]
    exact ⟨by simp [x], by decide⟩
  have hne : (followerFeasibleFinset (unitCost (N := Fin 3)) (cardBudget 2) x).Nonempty :=
    followerFeasibleFinset_nonempty_of_nonneg (fun _ ↦ by simp) x
  have hle : w ≤ 8 / 5 := by
    rw [show w = followerValue example1Obj unitCost (cardBudget 2) x from rfl,
      followerValue_le_iff hne]
    intro S hS
    have hcard : S.card ≤ 2 := isKnapsackFeasible_unitCost_iff.mp hS.isKnapsackFeasible
    by_cases h0 : (0 : Fin 3) ∈ S
    · by_cases h1 : (1 : Fin 3) ∈ S
      · by_cases h2 : (2 : Fin 3) ∈ S
        · have huniv : Finset.univ ⊆ S := fun i _ ↦ by fin_cases i <;> assumption
          have h3 : 3 ≤ S.card := by simpa using Finset.card_le_card huniv
          omega
        · have hsub : S ⊆ {0, 1} := fun i hi ↦ by
            fin_cases i <;> simp_all
          exact (example1Obj_monotone hsub).trans (by rw [example1Obj_zero_one]; norm_num)
      · have hsub : S ⊆ {0, 2} := fun i hi ↦ by
          fin_cases i <;> simp_all
        have h02 : example1Obj {0, 2} = 49 / 50 := by rw [example1Obj_eval]; simp; norm_num
        exact (example1Obj_monotone hsub).trans (by rw [h02]; norm_num)
    · have hsub : S ⊆ {1, 2} := fun i hi ↦ by
        fin_cases i <;> simp_all
      exact (example1Obj_monotone hsub).trans (by rw [example1Obj_one_two])
  have hge : 8 / 5 ≤ w := by
    rw [← example1Obj_one_two]
    exact le_followerValue h12
  exact ⟨w, x, hfeas, le_antisymm hle hge, example1_liftedSIC_valid hfeas⟩

end Example1

/-! ### Examples 2 and 3: WMCIG improved, special lifted, and alternative cuts -/

section Example2And3

/-- Customer coverage sets for the three-facility, four-customer WMCIG example. -/
def example2Covers : Fin 3 → Finset (Fin 4) :=
  ![({0, 2} : Finset (Fin 4)), {0, 1}, {0, 2, 3}]

/-- Definitional formula for `example2Covers`. -/
theorem example2Covers_def :
    example2Covers = ![({0, 2} : Finset (Fin 4)), {0, 1}, {0, 2, 3}] := by rfl

@[simp] theorem example2Covers_zero : example2Covers 0 = {0, 2} := by rfl

@[simp] theorem example2Covers_one : example2Covers 1 = {0, 1} := by rfl

@[simp] theorem example2Covers_two : example2Covers 2 = {0, 2, 3} := by rfl

/-- Customer profits for the four-customer WMCIG example (`5`, `9`, `6`, `4`). -/
def example2Profit : Fin 4 → ℝ :=
  ![5, 9, 6, 4]

/-- Definitional formula for `example2Profit`. -/
theorem example2Profit_def : example2Profit = ![5, 9, 6, 4] := by rfl

@[simp] theorem example2Profit_zero : example2Profit 0 = 5 := by rfl

@[simp] theorem example2Profit_one : example2Profit 1 = 9 := by rfl

@[simp] theorem example2Profit_two : example2Profit 2 = 6 := by rfl

@[simp] theorem example2Profit_three : example2Profit 3 = 4 := by rfl

/-- Every customer profit in `example2Profit` is nonnegative. -/
theorem example2Profit_nonneg (j : Fin 4) : 0 ≤ example2Profit j := by
  fin_cases j <;> simp

/-- Coverage-profit objective `wmcigObj example2Covers example2Profit`. -/
def example2Obj : Finset (Fin 3) → ℝ :=
  wmcigObj example2Covers example2Profit

/-- Definitional formula for `example2Obj`. -/
theorem example2Obj_def : example2Obj = wmcigObj example2Covers example2Profit := by rfl

/-- Monotonicity of `example2Obj`. -/
theorem example2Obj_monotone : Monotone example2Obj := by
  rw [example2Obj_def]
  exact wmcigObj_monotone example2Profit_nonneg

/-- Submodularity of `example2Obj`. -/
theorem example2Obj_submodular : TauCeti.IsSubmodular example2Obj := by
  rw [example2Obj_def]
  exact wmcigObj_submodular example2Profit_nonneg

private lemma example2Obj_eval (S : Finset (Fin 3)) :
    example2Obj S =
      (if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 5 else 0) +
        (if (1 : Fin 3) ∈ S then 9 else 0) +
        (if (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then 6 else 0) +
        (if (2 : Fin 3) ∈ S then 4 else 0) := by
  rw [example2Obj_def, wmcigObj_def, ← Finset.univ_inter (wmcigCovered example2Covers S),
    ← Finset.sum_ite_mem, Fin.sum_univ_four]
  have h0 : (0 : Fin 4) ∈ wmcigCovered example2Covers S ↔
      (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, _⟩
      fin_cases i <;> simp_all
    · rintro (h | h | h) <;> exact ⟨_, h, by simp⟩
  have h1 : (1 : Fin 4) ∈ wmcigCovered example2Covers S ↔ (1 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi1⟩
      fin_cases i <;> simp_all
    · intro h
      exact ⟨1, h, by simp⟩
  have h2 : (2 : Fin 4) ∈ wmcigCovered example2Covers S ↔ (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi2⟩
      fin_cases i <;> simp_all
    · rintro (h | h) <;> exact ⟨_, h, by simp⟩
  have h3 : (3 : Fin 4) ∈ wmcigCovered example2Covers S ↔ (2 : Fin 3) ∈ S := by
    rw [mem_wmcigCovered_iff]
    constructor
    · rintro ⟨i, hiS, hi3⟩
      fin_cases i <;> simp_all
    · intro h
      exact ⟨2, h, by simp⟩
  simp [h0, h1, h2, h3]

/-- Objective evaluation `example2Obj {0, 1} = 20`. -/
theorem example2Obj_zero_one : example2Obj {0, 1} = 20 := by
  rw [example2Obj_eval]
  simp; norm_num

/-- Marginal return `marginalReturn example2Obj 0 ∅ = 11`. -/
theorem example2_marginalReturn_zero_empty : marginalReturn example2Obj 0 ∅ = 11 := by
  rw [marginalReturn_def, example2Obj_eval, example2Obj_eval]
  simp; norm_num

/-- Marginal return `marginalReturn example2Obj 1 ∅ = 14`. -/
theorem example2_marginalReturn_one_empty : marginalReturn example2Obj 1 ∅ = 14 := by
  rw [marginalReturn_def, example2Obj_eval, example2Obj_eval]
  simp; norm_num

/-- Vanishing singleton marginal return `marginalReturn example2Obj 0 {2} = 0`. -/
theorem example2_marginalReturn_zero_two : marginalReturn example2Obj 0 {2} = 0 := by
  rw [example2Obj_def]
  exact wmcig_marginalReturn_singleton_eq_zero_of_subset example2Profit
    (by simp [Finset.subset_iff])

/-- Marginal return `marginalReturn example2Obj 2 {0, 1} = 4`. -/
theorem example2_marginalReturn_two_zero_one : marginalReturn example2Obj 2 {0, 1} = 4 := by
  rw [marginalReturn_def, example2Obj_eval, example2Obj_eval]
  simp

/-- Marginal return `marginalReturn example2Obj 2 {1} = 10`. -/
theorem example2_marginalReturn_two_one : marginalReturn example2Obj 2 {1} = 10 := by
  rw [marginalReturn_def, example2Obj_eval, example2Obj_eval]
  simp; norm_num

private lemma example2_marginalReturn_one_zero : marginalReturn example2Obj 1 {0} = 9 := by
  rw [marginalReturn_def, example2Obj_eval, example2Obj_eval]
  simp

private lemma example2_marginalReturn_zero_one : marginalReturn example2Obj 0 {1} = 6 := by
  rw [marginalReturn_def, example2Obj_eval, example2Obj_eval]
  simp

/-- Explicit formula for the basic SIC right-hand side on `{0, 1}` in the WMCIG instance. -/
theorem example2_basicSICRhs (x : Fin 3 → ℝ) :
    basicSICRhs example2Obj {0, 1} x = 20 - 11 * x 0 - 14 * x 1 := by
  rw [basicSICRhs_def, example2Obj_zero_one, Finset.sum_pair (by decide),
    example2_marginalReturn_zero_empty, example2_marginalReturn_one_empty]
  ring

/-- Explicit formula for the improved SIC right-hand side along `![0, 1]` in the WMCIG
instance. -/
theorem example2_improvedSICRhs_zero_one (x : Fin 3 → ℝ) :
    improvedSICRhs example2Obj ![0, 1] x = 20 - 11 * x 0 - 9 * x 1 := by
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hp1 : orderedPrefix (![0, 1] : Fin 2 → Fin 3) 1 = {0} := by
    ext i; rw [mem_orderedPrefix_iff]; fin_cases i <;> simp
  rw [improvedSICRhs_def, himg, example2Obj_zero_one, Fin.sum_univ_two, orderedPrefix_zero, hp1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, example2_marginalReturn_zero_empty,
    example2_marginalReturn_one_zero]
  ring

/-- Explicit formula for the improved SIC right-hand side along `![1, 0]` in the WMCIG
instance. -/
theorem example2_improvedSICRhs_one_zero (x : Fin 3 → ℝ) :
    improvedSICRhs example2Obj ![1, 0] x = 20 - 6 * x 0 - 14 * x 1 := by
  have himg : Finset.univ.image (![1, 0] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hp1 : orderedPrefix (![1, 0] : Fin 2 → Fin 3) 1 = {1} := by
    ext i; rw [mem_orderedPrefix_iff]; fin_cases i <;> simp
  rw [improvedSICRhs_def, himg, example2Obj_zero_one, Fin.sum_univ_two, orderedPrefix_zero, hp1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, example2_marginalReturn_one_empty,
    example2_marginalReturn_zero_one]
  ring

/-- Explicit formula for the special lifted SIC along `![0, 1]` with replacement `![2]`. -/
theorem example2_specialLiftedSICRhs_zero_one (x : Fin 3 → ℝ) :
    specialLiftedSICRhs example2Obj ![0, 1] ![2] x =
      20 - 11 * x 0 - 9 * x 1 + 4 * (1 - x 2) := by
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [specialLiftedSICRhs_def, example2_improvedSICRhs_zero_one, Fin.sum_univ_one,
    orderedPrefix_zero, himg, Finset.union_empty]
  simp only [Matrix.cons_val_zero, example2_marginalReturn_two_zero_one]

/-- Explicit formula for the special lifted SIC along `![1, 0]` with replacement `![2]`. -/
theorem example2_specialLiftedSICRhs_one_zero (x : Fin 3 → ℝ) :
    specialLiftedSICRhs example2Obj ![1, 0] ![2] x =
      20 - 6 * x 0 - 14 * x 1 + 4 * (1 - x 2) := by
  have himg : Finset.univ.image (![1, 0] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [specialLiftedSICRhs_def, example2_improvedSICRhs_one_zero, Fin.sum_univ_one,
    orderedPrefix_zero, himg, Finset.union_empty]
  simp only [Matrix.cons_val_zero, example2_marginalReturn_two_zero_one]

/-- Explicit formula for the alternative SIC along `![0, 1]` with pair `a = ![0]`, `b = ![2]`. -/
theorem example3_alternativeSICRhs (x : Fin 3 → ℝ) :
    alternativeSICRhs example2Obj ![0, 1] ![0] ![2] x =
      20 - 11 * x 0 - 9 * x 1 + 10 * (x 0 - x 2) := by
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have herase : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  rw [alternativeSICRhs_def, example2_improvedSICRhs_zero_one, Fin.sum_univ_one,
    orderedPrefix_zero, himg, Finset.union_empty]
  simp only [Matrix.cons_val_zero]
  rw [herase, example2_marginalReturn_two_one]

/-- At `x₁ = ![0, 0, 1]`, the alternative SIC evaluates to `10 < 20`, weaker than the improved
SIC. -/
theorem example3_alt_lt_improved_at_x1 :
    alternativeSICRhs example2Obj ![0, 1] ![0] ![2] ![0, 0, 1] = 10 ∧
      improvedSICRhs example2Obj ![0, 1] ![0, 0, 1] = 20 ∧
      alternativeSICRhs example2Obj ![0, 1] ![0] ![2] ![0, 0, 1] <
        improvedSICRhs example2Obj ![0, 1] ![0, 0, 1] := by
  rw [example3_alternativeSICRhs, example2_improvedSICRhs_zero_one]
  norm_num

/-- At `x₂ = ![1, 0, 0]`, the alternative SIC evaluates to `19 > 9`, stronger than the improved
SIC. -/
theorem example3_improved_lt_alt_at_x2 :
    alternativeSICRhs example2Obj ![0, 1] ![0] ![2] ![1, 0, 0] = 19 ∧
      improvedSICRhs example2Obj ![0, 1] ![1, 0, 0] = 9 ∧
      improvedSICRhs example2Obj ![0, 1] ![1, 0, 0] <
        alternativeSICRhs example2Obj ![0, 1] ![0] ![2] ![1, 0, 0] := by
  rw [example3_alternativeSICRhs, example2_improvedSICRhs_zero_one]
  norm_num

/-- Item `2` dominates item `0` in `example2Obj` under unit knapsack weights and leader
cardinality budget. -/
theorem example2_itemDominates_two_zero :
    ItemDominates example2Obj unitCost cardLeaderMatrix 2 0 := by
  rw [itemDominates_iff]
  refine ⟨fun _ ↦ by simp, fun S _ _ ↦ ?_, fun _ ↦ by simp⟩
  exact marginalReturn_ge_of_marginalReturn_singleton_eq_zero example2Obj_monotone
    example2Obj_submodular example2_marginalReturn_zero_two S

/-- Validity of both special lifted SICs and the alternative SIC for every single-level feasible
solution `(w, x)` of the WMCIG instance (`B = 2`, `k = 1`). -/
theorem example2_cuts_valid {w : ℝ} {x : Fin 3 → ℝ}
    (hfeas : IsSingleLevelFeasible example2Obj unitCost (cardBudget 2) cardLeaderMatrix
      (cardBudget 1) w x) :
    specialLiftedSICRhs example2Obj ![0, 1] ![2] x ≤ w ∧
      specialLiftedSICRhs example2Obj ![1, 0] ![2] x ≤ w ∧
      alternativeSICRhs example2Obj ![0, 1] ![0] ![2] x ≤ w := by
  have himg01 : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have himg10 : Finset.univ.image (![1, 0] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hσ01 : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have hσ10 : Function.Injective (![1, 0] : Fin 2 → Fin 3) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have hS01 : IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
      (Finset.univ.image ![0, 1]) := by
    rw [himg01, isKnapsackFeasible_unitCost_iff]
    decide
  have hS10 : IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
      (Finset.univ.image ![1, 0]) := by
    rw [himg10, isKnapsackFeasible_unitCost_iff]
    decide
  have ha_inj : Function.Injective (![0] : Fin 1 → Fin 3) := fun _ _ _ ↦ Subsingleton.elim _ _
  have hb_inj : Function.Injective (![2] : Fin 1 → Fin 3) := fun _ _ _ ↦ Subsingleton.elim _ _
  have hzero : ∀ k : Fin 1, marginalReturn example2Obj ((![0] : Fin 1 → Fin 3) k)
      {(![2] : Fin 1 → Fin 3) k} = 0 := fun k ↦ by
    fin_cases k
    exact example2_marginalReturn_zero_two
  refine ⟨?_, ?_, ?_⟩
  · exact specialLiftedSIC_valid example2Obj_monotone example2Obj_submodular (fun _ _ ↦ by simp)
      hσ01 hS01 ha_inj hb_inj (fun k ↦ by fin_cases k; simp [himg01])
      (fun k ↦ by fin_cases k; simp [himg01]) (fun _ _ ↦ by simp) hzero hfeas
  · exact specialLiftedSIC_valid example2Obj_monotone example2Obj_submodular (fun _ _ ↦ by simp)
      hσ10 hS10 ha_inj hb_inj (fun k ↦ by fin_cases k; simp [himg10])
      (fun k ↦ by fin_cases k; simp [himg10]) (fun _ _ ↦ by simp) hzero hfeas
  · exact alternativeSIC_valid example2Obj_monotone example2Obj_submodular (fun _ _ ↦ by simp)
      hS01 ha_inj (fun k ↦ by fin_cases k; simp [himg01])
      (fun k ↦ by fin_cases k; simp [himg01]) (fun _ _ ↦ by simp) hfeas

/-- Joint non-vacuity check on the WMCIG instance (`B = 2`, `k = 1`): single-level feasibility is
inhabited at a nontrivial interdiction strategy satisfying the special lifted and alternative
cuts, and an optimal leader strategy satisfies the dominance inequality `x' 0 ≤ x' 2`. -/
theorem example2_nonvacuity :
    (∃ (w : ℝ) (x : Fin 3 → ℝ),
      IsSingleLevelFeasible example2Obj unitCost (cardBudget 2) cardLeaderMatrix
        (cardBudget 1) w x ∧
        specialLiftedSICRhs example2Obj ![0, 1] ![2] x ≤ w ∧
        alternativeSICRhs example2Obj ![0, 1] ![0] ![2] x ≤ w) ∧
      (∃ x' : Fin 3 → ℝ,
        IsLeaderOptimal example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1) x' ∧
          x' 0 ≤ x' 2) := by
  let x : Fin 3 → ℝ := ![1, 0, 0]
  let w : ℝ := followerValue example2Obj unitCost (cardBudget 2) x
  have hbin : IsBinaryVec x := by
    rw [isBinaryVec_iff]
    intro i
    fin_cases i <;> simp [x]
  have hxcard : (interdictedSet x).card ≤ 1 := by
    have hset : interdictedSet x = {0} := by
      ext i
      rw [mem_interdictedSet_iff]
      fin_cases i <;> simp [x]
    rw [hset]
    simp
  have hleader : IsLeaderFeasible (cardLeaderMatrix (N := Fin 3)) (cardBudget 1) x :=
    isLeaderFeasible_card_iff.mpr ⟨hbin, hxcard⟩
  have hfeas : IsSingleLevelFeasible example2Obj unitCost (cardBudget 2) cardLeaderMatrix
      (cardBudget 1) w x :=
    isSingleLevelFeasible_iff.mpr ⟨hleader, le_rfl⟩
  have hcuts := example2_cuts_valid hfeas
  have h0feas : IsLeaderFeasible (cardLeaderMatrix (N := Fin 3)) (cardBudget 1) 0 :=
    isLeaderFeasible_card_iff.mpr ⟨isBinaryVec_zero, by simp⟩
  have hopt : ∃ x₀, IsLeaderOptimal example2Obj unitCost (cardBudget 2) cardLeaderMatrix
      (cardBudget 1) x₀ :=
    exists_isLeaderOptimal example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1)
      ⟨0, h0feas⟩
  have hSne : ∃ S : Finset (Fin 3), IsKnapsackFeasible unitCost (cardBudget 2) S :=
    ⟨∅, isKnapsackFeasible_unitCost_iff.mpr (Nat.zero_le 2)⟩
  have hdom := dominance_ineq_preserves_optimal example2_itemDominates_two_zero
    (fun _ _ ↦ by simp) hSne hopt
  exact ⟨⟨w, x, hfeas, hcuts.1, hcuts.2.2⟩, hdom⟩

end Example2And3

/-! ### Intended-domain non-vacuity checks -/

section IntendedDomainNonVacuity

private lemma example2Obj_zero_two : example2Obj {0, 2} = 15 := by
  rw [example2Obj_eval]
  simp
  norm_num

private lemma example2Obj_one_two : example2Obj {1, 2} = 24 := by
  rw [example2Obj_eval]
  simp
  norm_num

private lemma example2_followerValue_010 :
    followerValue example2Obj unitCost (cardBudget 2) ![0, 1, 0] = 15 := by
  have hne :
      (followerFeasibleFinset (unitCost (N := Fin 3)) (cardBudget 2) ![0, 1, 0]).Nonempty :=
    followerFeasibleFinset_nonempty_of_nonneg (fun _ ↦ by simp) ![0, 1, 0]
  have hfeas02 :
      IsFollowerFeasible (unitCost (N := Fin 3)) (cardBudget 2) ![0, 1, 0] {0, 2} := by
    rw [isFollowerFeasible_iff, isKnapsackFeasible_unitCost_iff, Finset.disjoint_left]
    refine ⟨fun i hi hi_int ↦ ?_, by decide⟩
    rw [mem_interdictedSet_iff] at hi_int
    fin_cases i <;> simp_all
  have hle : followerValue example2Obj unitCost (cardBudget 2) ![0, 1, 0] ≤ 15 := by
    rw [followerValue_le_iff hne]
    intro S hS
    have h1 : (1 : Fin 3) ∉ S := fun h1mem ↦
      Finset.disjoint_left.mp hS.disjoint h1mem (mem_interdictedSet_iff.mpr (by simp))
    have hsub : S ⊆ {0, 2} := fun i hi ↦ by fin_cases i <;> simp_all
    exact (example2Obj_monotone hsub).trans (by rw [example2Obj_zero_two])
  have hge : 15 ≤ followerValue example2Obj unitCost (cardBudget 2) ![0, 1, 0] := by
    rw [← example2Obj_zero_two]
    exact le_followerValue hfeas02
  exact le_antisymm hle hge

private lemma example2_leaderOptimal_010 :
    IsLeaderOptimal example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1)
      ![0, 1, 0] := by
  have hbin : IsBinaryVec (![0, 1, 0] : Fin 3 → ℝ) := by
    rw [isBinaryVec_iff]
    intro i
    fin_cases i <;> simp
  have hsum : ∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ℝ) i ≤ (1 : ℕ) := by
    rw [Fin.sum_univ_three]
    simp
  refine isLeaderOptimal_iff.mpr
    ⟨isLeaderFeasible_card_iff_sum_le.mpr ⟨hbin, hsum⟩, fun x' hx' ↦ ?_⟩
  rcases isLeaderFeasible_card_iff_sum_le.mp hx' with ⟨hx'bin, hx'sum⟩
  rw [Fin.sum_univ_three] at hx'sum
  simp only [Nat.cast_one] at hx'sum
  rw [example2_followerValue_010]
  by_cases h1 : x' 1 = 1
  · have hx'0 : x' 0 = 0 := by
      linarith [IsBinaryVec.nonneg hx'bin 0, IsBinaryVec.nonneg hx'bin 2]
    have hx'2 : x' 2 = 0 := by
      linarith [IsBinaryVec.nonneg hx'bin 0, IsBinaryVec.nonneg hx'bin 2]
    have hfeas02 : IsFollowerFeasible (unitCost (N := Fin 3)) (cardBudget 2) x' {0, 2} := by
      rw [isFollowerFeasible_iff, isKnapsackFeasible_unitCost_iff, Finset.disjoint_left]
      refine ⟨fun i hi hi_int ↦ ?_, by decide⟩
      rw [mem_interdictedSet_iff] at hi_int
      fin_cases i <;> simp_all
    calc
      (15 : ℝ) = example2Obj {0, 2} := example2Obj_zero_two.symm
      _ ≤ followerValue example2Obj unitCost (cardBudget 2) x' := le_followerValue hfeas02
  · have hx'1 : x' 1 = 0 := IsBinaryVec.eq_zero_of_ne_one hx'bin h1
    by_cases h2 : x' 2 = 1
    · have hx'0 : x' 0 = 0 := by linarith [IsBinaryVec.nonneg hx'bin 0]
      have hfeas01 : IsFollowerFeasible (unitCost (N := Fin 3)) (cardBudget 2) x' {0, 1} := by
        rw [isFollowerFeasible_iff, isKnapsackFeasible_unitCost_iff, Finset.disjoint_left]
        refine ⟨fun i hi hi_int ↦ ?_, by decide⟩
        rw [mem_interdictedSet_iff] at hi_int
        fin_cases i <;> simp_all
      calc
        (15 : ℝ) ≤ 20 := by norm_num
        _ = example2Obj {0, 1} := example2Obj_zero_one.symm
        _ ≤ followerValue example2Obj unitCost (cardBudget 2) x' := le_followerValue hfeas01
    · have hx'2 : x' 2 = 0 := IsBinaryVec.eq_zero_of_ne_one hx'bin h2
      have hfeas12 : IsFollowerFeasible (unitCost (N := Fin 3)) (cardBudget 2) x' {1, 2} := by
        rw [isFollowerFeasible_iff, isKnapsackFeasible_unitCost_iff, Finset.disjoint_left]
        refine ⟨fun i hi hi_int ↦ ?_, by decide⟩
        rw [mem_interdictedSet_iff] at hi_int
        fin_cases i <;> simp_all
      calc
        (15 : ℝ) ≤ 24 := by norm_num
        _ = example2Obj {1, 2} := example2Obj_one_two.symm
        _ ≤ followerValue example2Obj unitCost (cardBudget 2) x' := le_followerValue hfeas12

/-- Intended-domain non-vacuity check for the compact MIBLP formulation of `example2Covers` and
`example2Profit` (`k = 1`, `B = 2`): verifies an explicit follower witness at `x = ![0, 1, 0]`
attaining `15`, evaluates `wmcigMiblpFollowerValue` and `wmcigMiblpValue` to `15`, and proves
leader optimality in both the MIBLP and set-function formulations. -/
theorem example2_miblp_nonvacuity :
    IsWmcigMiblpFollowerFeasible example2Covers 2 ![0, 1, 0] ![1, 0, 1] ![1, 0, 1, 1] ∧
      wmcigMiblpObj example2Profit ![1, 0, 1, 1] = 15 ∧
      wmcigMiblpFollowerValue example2Covers example2Profit 2 ![0, 1, 0] = 15 ∧
      wmcigMiblpValue example2Covers example2Profit 1 2 = 15 ∧
      IsWmcigMiblpLeaderOptimal example2Covers example2Profit 1 2 ![0, 1, 0] ∧
      IsLeaderOptimal example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1)
        ![0, 1, 0] := by
  have hbin010 : IsBinaryVec (![0, 1, 0] : Fin 3 → ℝ) := by
    rw [isBinaryVec_iff]
    intro i
    fin_cases i <;> simp
  have hfol :
      IsWmcigMiblpFollowerFeasible example2Covers 2 ![0, 1, 0] ![1, 0, 1] ![1, 0, 1, 1] := by
    rw [isWmcigMiblpFollowerFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp
    · rw [isBinaryVec_iff]; intro j; fin_cases j <;> simp
    · rw [Fin.sum_univ_three]; simp; norm_num
    · intro j
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases j <;> simp
    · intro i
      fin_cases i <;> simp
  have hobj : wmcigMiblpObj example2Profit ![1, 0, 1, 1] = 15 := by
    rw [wmcigMiblpObj_def, Fin.sum_univ_four]
    simp
    norm_num
  have hfval : wmcigMiblpFollowerValue example2Covers example2Profit 2 ![0, 1, 0] = 15 := by
    rw [wmcigMiblpFollowerValue_eq_followerValue example2Profit_nonneg hbin010, ← example2Obj_def,
      example2_followerValue_010]
  have hmiblpOpt : IsWmcigMiblpLeaderOptimal example2Covers example2Profit 1 2 ![0, 1, 0] :=
    (isWmcigMiblpLeaderOptimal_iff_isLeaderOptimal example2Profit_nonneg).mpr
      example2_leaderOptimal_010
  have hval : wmcigMiblpValue example2Covers example2Profit 1 2 = 15 := by
    have hl1 := isLeast_wmcigMiblpValue example2Covers example2Profit 1 2
    obtain ⟨⟨hbin, hsum⟩, hmin⟩ := isWmcigMiblpLeaderOptimal_iff.mp hmiblpOpt
    have hl2 :
        IsLeast
          (wmcigMiblpFollowerValue example2Covers example2Profit 2 ''
            {x | IsBinaryVec x ∧ ∑ i : Fin 3, x i ≤ ((1 : ℕ) : ℝ)})
          15 := by
      refine ⟨⟨![0, 1, 0], ⟨hbin, hsum⟩, hfval⟩, ?_⟩
      rintro _ ⟨x', ⟨hx'bin, hx'sum⟩, rfl⟩
      rw [← hfval]
      exact hmin x' hx'bin hx'sum
    exact hl1.unique hl2
  exact ⟨hfol, hobj, hfval, hval, hmiblpOpt, example2_leaderOptimal_010⟩

/-- Intended-domain non-vacuity check for `(SEP)`, `enhancedIntSeparation`, and `sepFracHeur` on
`example2Obj` (`B = 2`): verifies `IsSepMipFeasible` and `IsSepMipApproxFeasible` at
`x = ![0, 1, 0]` and `θ = 15`, separation of a violated set at `w = 10` and `∅` at `w = 15`, and
`sepFracHeur` returning `{0, 2}` at `y* = ![3 / 4, 1 / 2, 4 / 5]` with follower feasibility and
strict stopping. -/
theorem example2_sepMip_nonvacuity :
    IsSepMipFeasible example2Obj unitCost (cardBudget 2) ![0, 1, 0] 15 ![1, 0, 1] ∧
      IsSepMipApproxFeasible example2Obj unitCost (cardBudget 2) ![0, 1, 0] 15 ![1, 0, 1] ∧
      (IsFollowerFeasible unitCost (cardBudget 2) ![0, 1, 0]
          (enhancedIntSeparation example2Obj unitCost (cardBudget 2) 10 ![0, 1, 0]) ∧
        10 < example2Obj
          (enhancedIntSeparation example2Obj unitCost (cardBudget 2) 10 ![0, 1, 0])) ∧
      enhancedIntSeparation example2Obj unitCost (cardBudget 2) 15 ![0, 1, 0] = ∅ ∧
      sepFracHeur (unitCost (N := Fin 3)) (cardBudget 2) 0 ![3 / 4, 1 / 2, 4 / 5] = {0, 2} ∧
      IsFollowerFeasible (unitCost (N := Fin 3)) (cardBudget 2) 0
        (sepFracHeur unitCost (cardBudget 2) 0 ![3 / 4, 1 / 2, 4 / 5]) ∧
      ∃ (k : ℕ) (_ : k < (sepFracHeurOrder (0 : Fin 3 → ℝ) ![3 / 4, 1 / 2, 4 / 5]).length),
        sepFracHeur (unitCost (N := Fin 3)) (cardBudget 2) 0 ![3 / 4, 1 / 2, 4 / 5] =
          ((sepFracHeurOrder (0 : Fin 3 → ℝ) ![3 / 4, 1 / 2, 4 / 5]).take k).toFinset ∧
        ¬ IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
          (insert ((sepFracHeurOrder (0 : Fin 3 → ℝ) ![3 / 4, 1 / 2, 4 / 5])[k])
            ((sepFracHeurOrder (0 : Fin 3 → ℝ) ![3 / 4, 1 / 2, 4 / 5]).take k).toFinset) := by
  have hbin010 : IsBinaryVec (![0, 1, 0] : Fin 3 → ℝ) := by
    rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp
  have havail : availableSet (![0, 1, 0] : Fin 3 → ℝ) = {0, 2} := by
    ext i; rw [mem_availableSet_iff]; fin_cases i <;> simp
  have hy_ind : (![1, 0, 1] : Fin 3 → ℝ) =
      fun i ↦ if i ∈ ({0, 2} : Finset (Fin 3)) then (1 : ℝ) else 0 := by
    funext i; fin_cases i <;> simp
  have hsep : IsSepMipFeasible example2Obj unitCost (cardBudget 2) ![0, 1, 0] 15 ![1, 0, 1] := by
    rw [isSepMipFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp
    · intro i hi; rw [havail] at hi; fin_cases i <;> simp_all
    · intro _; rw [Fin.sum_univ_three]; simp; norm_num
    · exact (forall_le_sepCut1Rhs_indicator_iff example2Obj_submodular (by rw [havail]) 15
        hy_ind).mpr (by rw [example2Obj_zero_two])
    · exact (forall_le_sepCut2Rhs_indicator_iff example2Obj_submodular (by rw [havail]) 15
        hy_ind).mpr (by rw [example2Obj_zero_two])
  have happrox :
      IsSepMipApproxFeasible example2Obj unitCost (cardBudget 2) ![0, 1, 0] 15 ![1, 0, 1] :=
    hsep.isSepMipApproxFeasible example2Obj_submodular
  have henh10 :=
    (enhancedIntSeparation_spec example2Obj (Q := cardBudget 2) (fun _ ↦ by simp) 10 hbin010).1
      (by rw [example2_followerValue_010]; norm_num)
  have henh15 :
      enhancedIntSeparation example2Obj unitCost (cardBudget 2) 15 ![0, 1, 0] = ∅ :=
    (enhancedIntSeparation_spec example2Obj (Q := cardBudget 2) (fun _ ↦ by simp) 15 hbin010).2
      (by rw [example2_followerValue_010])
  let yStar : Fin 3 → ℝ := ![3 / 4, 1 / 2, 4 / 5]
  have hord : sepFracHeurOrder (0 : Fin 3 → ℝ) yStar = [2, 0, 1] := by
    have hnd := sepFracHeurOrder_nodup (0 : Fin 3 → ℝ) yStar
    have hfin : (sepFracHeurOrder (0 : Fin 3 → ℝ) yStar).toFinset = Finset.univ := by
      rw [sepFracHeurOrder_toFinset, availableSet_zero]
    have hpw := sepFracHeurOrder_pairwise (0 : Fin 3 → ℝ) yStar
    have hlen : (sepFracHeurOrder (0 : Fin 3 → ℝ) yStar).length = 3 := by
      rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_univ, Fintype.card_fin]
    rcases hO : sepFracHeurOrder (0 : Fin 3 → ℝ) yStar with
      _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | rest⟩⟩⟩
    · simp [hO] at hlen
    · simp [hO] at hlen
    · simp [hO] at hlen
    · rw [hO] at hnd hpw
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        List.nodup_nil, and_true, List.pairwise_cons] at hnd hpw
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [yStar] at hnd hpw ⊢ <;> norm_num at hpw
    · simp [hO] at hlen
  have hheur : sepFracHeur (unitCost (N := Fin 3)) (cardBudget 2) 0 yStar = {0, 2} := by
    rw [sepFracHeur_def, hord, sepFracHeurPrefix_def, sepFracHeurPrefixLoop_cons]
    split_ifs with h1
    · rw [sepFracHeurPrefixLoop_cons]
      split_ifs with h2
      · rw [sepFracHeurPrefixLoop_cons]
        split_ifs with h3
        · exfalso
          have hc := isKnapsackFeasible_unitCost_iff.mp h3
          revert hc; decide
        · decide
      · exfalso
        exact h2 (isKnapsackFeasible_unitCost_iff.mpr (by decide))
    · exfalso
      exact h1 (isKnapsackFeasible_unitCost_iff.mpr (by decide))
  have hfeas_heur : IsFollowerFeasible (unitCost (N := Fin 3)) (cardBudget 2) 0
      (sepFracHeur unitCost (cardBudget 2) 0 yStar) :=
    sepFracHeur_isFollowerFeasible (fun _ ↦ by simp) isBinaryVec_zero yStar
  have hlen_lt : 2 < (sepFracHeurOrder (0 : Fin 3 → ℝ) yStar).length := by
    rw [hord]
    decide
  have hstop :
      ¬ IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
          (insert ((sepFracHeurOrder (0 : Fin 3 → ℝ) yStar)[2])
            ((sepFracHeurOrder (0 : Fin 3 → ℝ) yStar).take 2).toFinset) := by
    have hget : (sepFracHeurOrder (0 : Fin 3 → ℝ) yStar)[2] = 1 := by
      simp [hord]
    have htake : ((sepFracHeurOrder (0 : Fin 3 → ℝ) yStar).take 2).toFinset = {0, 2} := by
      rw [hord]
      decide
    rw [hget, htake]
    intro hknap
    have hc := isKnapsackFeasible_unitCost_iff.mp hknap
    revert hc; decide
  refine ⟨hsep, happrox, henh10, henh15, hheur, hfeas_heur, 2, hlen_lt, ?_, hstop⟩
  rw [hheur, hord]
  decide

/-- Intended-domain non-vacuity check for `acyclic_dominance_ineqs_preserve_optimal` on
`example2Obj` (`B = 2`, `k = 1`) using the nonempty acyclic dominance set `D = {(2, 0)}`. -/
theorem example2_acyclic_dominance_nonvacuity :
    let D : Finset (Fin 3 × Fin 3) := {(2, 0)}
    D.Nonempty ∧
      (∀ p ∈ D, ItemDominates example2Obj unitCost cardLeaderMatrix p.1 p.2) ∧
      (∀ a : Fin 3, ¬ Relation.TransGen (fun u v ↦ (u, v) ∈ D) a a) ∧
      ∃ x' : Fin 3 → ℝ,
        IsLeaderOptimal example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1) x' ∧
          ∀ p ∈ D, x' p.2 ≤ x' p.1 := by
  intro D
  have hne : D.Nonempty := ⟨(2, 0), Finset.mem_singleton_self _⟩
  have hD : ∀ p ∈ D, ItemDominates example2Obj unitCost cardLeaderMatrix p.1 p.2 := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact example2_itemDominates_two_zero
  have hreach : ∀ {a b : Fin 3}, Relation.TransGen (fun u v ↦ (u, v) ∈ D) a b →
      a = 2 ∧ b = 0 := by
    intro a b hab
    induction hab with
    | single h => simpa [D] using h
    | @tail b' c' _ h ih =>
      have h20 : b' = 2 ∧ c' = 0 := by simpa [D] using h
      exact ⟨ih.1, h20.2⟩
  have hacyc : ∀ a : Fin 3, ¬ Relation.TransGen (fun u v ↦ (u, v) ∈ D) a a := by
    intro a haa
    obtain ⟨ha2, ha0⟩ := hreach haa
    omega
  have hSne : ∃ S : Finset (Fin 3), IsKnapsackFeasible unitCost (cardBudget 2) S :=
    ⟨∅, isKnapsackFeasible_unitCost_iff.mpr (Nat.zero_le 2)⟩
  have hpres := acyclic_dominance_ineqs_preserve_optimal hD hacyc (fun _ _ ↦ by simp) hSne
    ⟨![0, 1, 0], example2_leaderOptimal_010⟩
  exact ⟨hne, hD, hacyc, hpres⟩

/-- Intended-domain non-vacuity check for fractional separation heuristics `S1`, `S2`, and `S3`
on `example2Obj` (`B = 2`, `k = 1`) at the fractional leader vector `x* = ![1 / 2, 0, 0]`. -/
theorem example2_fracSep_nonvacuity :
    let xStar : Fin 3 → ℝ := ![1 / 2, 0, 0]
    ¬ IsBinaryVec xStar ∧
      IsUnitBoxVec xStar ∧
      greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar = ![1, 0, 0] ∧
      IsLeaderFeasible cardLeaderMatrix (cardBudget 1)
        (greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar) ∧
      (∀ improved : Bool,
        fracSepS1 example2Obj unitCost (cardBudget 2) xStar improved ≠ [] ∧
          IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
            (fracSepS1 example2Obj unitCost (cardBudget 2) xStar improved).toFinset) ∧
      (∀ improved : Bool,
        fracSepS2 example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1) xStar
            improved ≠ [] ∧
          IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
            (fracSepS2 example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1) xStar
              improved).toFinset) ∧
      (fracSepS3Basic example2Obj unitCost (cardBudget 2) xStar ≠ [] ∧
        IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
          (fracSepS3Basic example2Obj unitCost (cardBudget 2) xStar).toFinset) ∧
      (fracSepS3Improved example2Obj unitCost (cardBudget 2) xStar ≠ [] ∧
        IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2)
          (fracSepS3Improved example2Obj unitCost (cardBudget 2) xStar).toFinset) := by
  intro xStar
  have hnotbin : ¬ IsBinaryVec xStar := by
    intro hbin
    rcases IsBinaryVec.apply hbin 0 with h0 | h1
    · simp [xStar] at h0
    · simp [xStar] at h1
  have hbox : IsUnitBoxVec xStar := by
    rw [isUnitBoxVec_iff]
    intro i
    fin_cases i
    · simp [xStar]; norm_num
    · simp [xStar]
    · simp [xStar]
  have hint_empty : interdictedSet xStar = ∅ := by
    ext i
    rw [mem_interdictedSet_iff]
    fin_cases i <;> simp [xStar]
  have hcand0 :
      (leaderRoundCandidates (cardLeaderMatrix (N := Fin 3)) (cardBudget 1) ∅).Nonempty := by
    refine ⟨0, mem_leaderRoundCandidates_iff.mpr ⟨Finset.notMem_empty 0, ?_⟩⟩
    intro u
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp
  have hcand_one_empty :
      leaderRoundCandidates (cardLeaderMatrix (N := Fin 3)) (cardBudget 1) {0} = ∅ := by
    ext i
    rw [mem_leaderRoundCandidates_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hi hle
    have hu := hle ()
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cardBudget_apply] at hu
    fin_cases i
    · exact absurd (Finset.mem_singleton_self 0) hi
    · simp at hu; norm_num at hu
    · simp at hu; norm_num at hu
  have hround : greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar = ![1, 0, 0] := by
    rw [greedyRoundLeaderVec_def, Fintype.card_fin, hint_empty]
    dsimp only
    obtain ⟨i', hi', hEq, hmax⟩ := greedyRoundLeaderLoop_step_optimal
      (cardLeaderMatrix (N := Fin 3)) (cardBudget 1) xStar 2 ∅ hcand0
    have hi'0 : i' = 0 := by
      have h0le := hmax 0 (mem_leaderRoundCandidates_iff.mpr ⟨Finset.notMem_empty 0, fun u ↦ by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp⟩)
      fin_cases i'
      · rfl
      · simp [xStar] at h0le; norm_num at h0le
      · simp [xStar] at h0le; norm_num at h0le
    subst hi'0
    have hloop2 :
        greedyRoundLeaderLoop (cardLeaderMatrix (N := Fin 3))
          (cardBudget 1) xStar 2 {0} = {0} := by
      rw [greedyRoundLeaderLoop_succ]
      split_ifs with hne
      · rw [hcand_one_empty] at hne
        exact absurd hne (by simp)
      · rfl
    have hins0 : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by simp
    have hD : greedyRoundLeaderLoop (cardLeaderMatrix (N := Fin 3)) (cardBudget 1) xStar 3 ∅ =
        {0} := by
      rw [hEq, hins0, hloop2]
    rw [hD]
    funext j
    fin_cases j <;> simp
  have hround_feas : IsLeaderFeasible cardLeaderMatrix (cardBudget 1)
      (greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar) := by
    rw [hround, isLeaderFeasible_card_iff_sum_le, Fin.sum_univ_three]
    refine ⟨?_, by simp⟩
    rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp
  have hknap1 : IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2) {1} :=
    isKnapsackFeasible_unitCost_iff.mpr (by decide)
  have h1avail : (1 : Fin 3) ∈ availableSet xStar := mem_availableSet_iff.mpr (by simp [xStar])
  have hS1_ne : ∀ b : Bool, fracSepS1 example2Obj unitCost (cardBudget 2) xStar b ≠ [] := by
    intro b
    cases b
    · intro hnil
      have hsub : (fracSepS1 example2Obj unitCost (cardBudget 2) xStar false).toFinset = ∅ := by
        simp [hnil]
      have hmax := greedyFollowerList_maximal_on example2Obj unitCost (cardBudget 2)
        (availableSet xStar) (i := 1)
      rw [← fracSepS1_false, hsub] at hmax
      exact hmax (Finset.mem_sdiff.mpr ⟨h1avail, Finset.notMem_empty 1⟩) (by simp)
    · intro hnil
      have hmax := fracSepS1_true_isMaximalFollowerSolution example2Obj
        (c := unitCost (N := Fin 3)) (Q := cardBudget 2) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
        xStar
      have hsub : (fracSepS1 example2Obj unitCost (cardBudget 2) xStar true).toFinset = ∅ := by
        simp [hnil]
      rw [hsub] at hmax
      have heq := hmax.eq_of_subset hknap1 (Finset.empty_subset {1})
      exact Finset.singleton_ne_empty 1 heq
  have h1round_avail : (1 : Fin 3) ∈
      availableSet (greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar) := by
    rw [hround, mem_availableSet_iff]
    simp
  have hS2_ne : ∀ b : Bool,
      fracSepS2 example2Obj unitCost (cardBudget 2) cardLeaderMatrix (cardBudget 1) xStar b ≠
        [] := by
    intro b
    rw [fracSepS2_def]
    cases b
    · intro hnil
      have hsub :
          (fracSepS1 example2Obj unitCost (cardBudget 2)
            (greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar) false).toFinset =
            ∅ := by
        simp [hnil]
      have hmax := greedyFollowerList_maximal_on example2Obj unitCost (cardBudget 2)
        (availableSet (greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar)) (i := 1)
      rw [← fracSepS1_false, hsub] at hmax
      exact hmax (Finset.mem_sdiff.mpr ⟨h1round_avail, Finset.notMem_empty 1⟩) (by simp)
    · intro hnil
      have hmax := fracSepS1_true_isMaximalFollowerSolution example2Obj
        (c := unitCost (N := Fin 3)) (Q := cardBudget 2) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
        (greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar)
      have hsub :
          (fracSepS1 example2Obj unitCost (cardBudget 2)
            (greedyRoundLeaderVec cardLeaderMatrix (cardBudget 1) xStar) true).toFinset = ∅ := by
        simp [hnil]
      rw [hsub] at hmax
      have heq := hmax.eq_of_subset hknap1 (Finset.empty_subset {1})
      exact Finset.singleton_ne_empty 1 heq
  have hS3B_ne : fracSepS3Basic example2Obj unitCost (cardBudget 2) xStar ≠ [] := by
    intro hnil
    have hsub : (fracSepS3Basic example2Obj unitCost (cardBudget 2) xStar).toFinset = ∅ := by
      simp [hnil]
    have hterm := fracSepS3Basic_termination example2Obj unitCost (cardBudget 2) xStar (i := 1)
    rw [hsub] at hterm
    have hlt := hterm (Finset.notMem_empty 1) (by simp)
    rw [basicCutViolationGain_def, example2_marginalReturn_one_empty] at hlt
    simp [xStar] at hlt
    norm_num at hlt
  have hS3I_ne : fracSepS3Improved example2Obj unitCost (cardBudget 2) xStar ≠ [] := by
    intro hnil
    have hmax := fracSepS3Improved_isMaximalFollowerSolution example2Obj_monotone
      (c := unitCost (N := Fin 3)) (Q := cardBudget 2) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
      hbox
    have hsub : (fracSepS3Improved example2Obj unitCost (cardBudget 2) xStar).toFinset = ∅ := by
      simp [hnil]
    rw [hsub] at hmax
    have heq := hmax.eq_of_subset hknap1 (Finset.empty_subset {1})
    exact Finset.singleton_ne_empty 1 heq
  exact ⟨hnotbin, hbox, hround, hround_feas,
    fun b ↦ ⟨hS1_ne b, fracSepS1_isKnapsackFeasible example2Obj (fun _ ↦ by simp) xStar b⟩,
    fun b ↦ ⟨hS2_ne b, fracSepS2_isKnapsackFeasible example2Obj (fun _ ↦ by simp) cardLeaderMatrix
      (cardBudget 1) xStar b⟩,
    ⟨hS3B_ne, fracSepS3Basic_isKnapsackFeasible example2Obj (fun _ ↦ by simp) xStar⟩,
    ⟨hS3I_ne, fracSepS3Improved_isKnapsackFeasible example2Obj (fun _ ↦ by simp) xStar⟩⟩

private lemma heuristicPairStep_eq_append_of_singleton_pos {N : Type*} [DecidableEq N]
    (candFn : Finset N → N → Finset N) (gainFn : Finset N → N → N → ℝ)
    (pairs : List (N × N)) (i j : N)
    (hcand : candFn (pairs.map Prod.snd).toFinset i = {j})
    (hpos : 0 < gainFn (pairs.map Prod.snd).toFinset i j) :
    heuristicPairStep candFn gainFn pairs i = pairs ++ [(i, j)] := by
  rw [heuristicPairStep_def]
  dsimp only
  split_ifs with hne hlt
  · have hm := (Classical.choose_spec
      ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
        (gainFn (pairs.map Prod.snd).toFinset i) hne)).1
    have hj : Classical.choose
        ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
          (gainFn (pairs.map Prod.snd).toFinset i) hne) = j :=
      Finset.mem_singleton.mp (hcand ▸ hm)
    rw [hj]
  · have hm := (Classical.choose_spec
      ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
        (gainFn (pairs.map Prod.snd).toFinset i) hne)).1
    have hj : Classical.choose
        ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
          (gainFn (pairs.map Prod.snd).toFinset i) hne) = j :=
      Finset.mem_singleton.mp (hcand ▸ hm)
    rw [hj] at hlt
    exact absurd hpos hlt
  · exact absurd (by rw [hcand]; exact ⟨j, Finset.mem_singleton_self j⟩) hne

private lemma heuristicPairStep_eq_self_of_singleton_nonpos {N : Type*} [DecidableEq N]
    (candFn : Finset N → N → Finset N) (gainFn : Finset N → N → N → ℝ)
    (pairs : List (N × N)) (i j : N)
    (hcand : candFn (pairs.map Prod.snd).toFinset i = {j})
    (hnonpos : gainFn (pairs.map Prod.snd).toFinset i j ≤ 0) :
    heuristicPairStep candFn gainFn pairs i = pairs := by
  rw [heuristicPairStep_def]
  dsimp only
  split_ifs with hne hlt
  · have hm := (Classical.choose_spec
      ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
        (gainFn (pairs.map Prod.snd).toFinset i) hne)).1
    have hj : Classical.choose
        ((candFn (pairs.map Prod.snd).toFinset i).exists_max_image
          (gainFn (pairs.map Prod.snd).toFinset i) hne) = j :=
      Finset.mem_singleton.mp (hcand ▸ hm)
    rw [hj] at hlt
    exact absurd hlt (not_lt.mpr hnonpos)
  · rfl
  · rfl

private lemma heuristicPairStep_eq_self_of_empty {N : Type*} [DecidableEq N]
    (candFn : Finset N → N → Finset N) (gainFn : Finset N → N → N → ℝ)
    (pairs : List (N × N)) (i : N) (hcand : candFn (pairs.map Prod.snd).toFinset i = ∅) :
    heuristicPairStep candFn gainFn pairs i = pairs := by
  rw [heuristicPairStep_def]
  dsimp only
  split_ifs with hne _
  · exfalso
    rw [hcand] at hne
    exact Finset.not_nonempty_empty hne
  · rfl
  · rfl

/-- Intended-domain non-vacuity check for `heuristicLiftPairs`,
`heuristicLiftPairs_strict_dominates`, and `heuristicLiftPairs_valid` on `example1Obj`
(`S = {0, 1}`, `σ = ![0, 1]`, `domList = ![{2}, ∅, ∅]`, fractional `x* = ![0, 0, 1 / 2]`,
`orderS = [0, 1]`). -/
theorem example1_heuristicLiftPairs_nonvacuity :
    let domList : Fin 3 → Finset (Fin 3) := ![{2}, ∅, ∅]
    let xStar : Fin 3 → ℝ := ![0, 0, 1 / 2]
    let pairs := heuristicLiftPairs example1Obj domList {0, 1} xStar [0, 1]
    pairs = [(0, 2)] ∧
      pairs ≠ [] ∧
      improvedSICRhs example1Obj ![0, 1] xStar <
        liftedSICRhs example1Obj ![0, 1] (pairFstVec pairs) (pairSndVec pairs) xStar ∧
      (∃ w y, IsSingleLevelFeasible example1Obj unitCost (cardBudget 2) cardLeaderMatrix
        (cardBudget 1) w y) ∧
      (∀ {w : ℝ} {y : Fin 3 → ℝ},
        IsSingleLevelFeasible example1Obj unitCost (cardBudget 2) cardLeaderMatrix
          (cardBudget 1) w y →
          liftedSICRhs example1Obj ![0, 1] (pairFstVec pairs) (pairSndVec pairs) y ≤ w) := by
  intro domList xStar pairs
  have hpairs : pairs = [(0, 2)] := by
    dsimp only [pairs]
    rw [heuristicLiftPairs_def, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have hcand0 :
        domList 0 \ ({0, 1} ∪ (([] : List (Fin 3 × Fin 3)).map Prod.snd).toFinset) = {2} := by
      simp [domList]
    have hgain0 :
        0 < liftPairGain example1Obj {0, 1} (([] : List (Fin 3 × Fin 3)).map Prod.snd).toFinset
          xStar 0 2 := by
      have her : insert (2 : Fin 3) (({0, 1} : Finset (Fin 3)).erase 0) = {1, 2} := by decide
      rw [liftPairGain_def, List.map_nil, List.toFinset_nil, Finset.union_empty, her,
        example1_lifting_coeff]
      simp [xStar]
      norm_num
    have hstep0 := heuristicPairStep_eq_append_of_singleton_pos
      (fun B i ↦ domList i \ ({0, 1} ∪ B))
      (fun B i ↦ liftPairGain example1Obj {0, 1} B xStar i) [] 0 2 hcand0 hgain0
    rw [hstep0]
    have hcand1 :
        domList 1 \ ({0, 1} ∪ (([(0, 2)] : List (Fin 3 × Fin 3)).map Prod.snd).toFinset) = ∅ := by
      simp [domList]
    exact heuristicPairStep_eq_self_of_empty (fun B i ↦ domList i \ ({0, 1} ∪ B))
      (fun B i ↦ liftPairGain example1Obj {0, 1} B xStar i) [(0, 2)] 1 hcand1
  have hne : pairs ≠ [] := by
    rw [hpairs]
    simp
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hσ_inj : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have hS : IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2) {0, 1} :=
    isKnapsackFeasible_unitCost_iff.mpr (by decide)
  have hdom_exch :
      ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ j ∈ domList i, j ∉ ({0, 1} : Finset (Fin 3)) →
        ∀ U : Finset (Fin 3), i ∈ U → j ∉ U → ∀ r ∈ ({0, 1} : Finset (Fin 3)) \ U,
          marginalReturn example1Obj r (insert j (U.erase i)) ≤
            marginalReturn example1Obj r U := by
    intro i hi j hj hjS U hiU hjU r hr
    fin_cases i
    · have hj2 : j = 2 := by simpa [domList] using hj
      subst hj2
      have hr_not : r ∉ insert (2 : Fin 3) U := by
        rw [Finset.mem_sdiff] at hr
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hrU
        · exact hjS hr.1
        · exact hr.2 hrU
      rw [example1Obj_def]
      exact biig_exchange_marginalReturn_le example1Prob_mem_Icc
        (by simp [Finset.subset_iff]) (by simp; norm_num) hiU hjU hr_not
    · simp [domList] at hj
    · simp at hi
  obtain ⟨w₀, x₀, hfeas₀, _, _⟩ := example1_nonvacuity
  refine ⟨hpairs, hne,
    heuristicLiftPairs_strict_dominates example1Obj domList himg xStar [0, 1] hne,
    ⟨w₀, x₀, hfeas₀⟩, fun {w} {y} hfeas ↦ ?_⟩
  exact heuristicLiftPairs_valid example1Obj_monotone example1Obj_submodular (fun _ _ ↦ by simp)
    hσ_inj himg hS xStar (by decide) (by decide) (fun _ _ _ _ _ ↦ by simp) hdom_exch hfeas

/-- Intended-domain non-vacuity check for `heuristicAltPairs`,
`heuristicAltPairs_strict_dominates`, and `heuristicAltPairs_valid` on `example2Obj`
(`S = {0, 1}`, `σ = ![0, 1]`, fractional `x* = ![1 / 2, 0, 0]`, `orderS = [1, 0]`). -/
theorem example2_heuristicAltPairs_nonvacuity :
    let xStar : Fin 3 → ℝ := ![1 / 2, 0, 0]
    let pairs := heuristicAltPairs example2Obj unitCost {0, 1} xStar [1, 0]
    pairs = [(0, 2)] ∧
      pairs ≠ [] ∧
      improvedSICRhs example2Obj ![0, 1] xStar <
        alternativeSICRhs example2Obj ![0, 1] (pairFstVec pairs) (pairSndVec pairs) xStar ∧
      (∃ w y, IsSingleLevelFeasible example2Obj unitCost (cardBudget 2) cardLeaderMatrix
        (cardBudget 1) w y) ∧
      (∀ {w : ℝ} {y : Fin 3 → ℝ},
        IsSingleLevelFeasible example2Obj unitCost (cardBudget 2) cardLeaderMatrix
          (cardBudget 1) w y →
          alternativeSICRhs example2Obj ![0, 1] (pairFstVec pairs) (pairSndVec pairs) y ≤ w) := by
  intro xStar pairs
  have hpairs : pairs = [(0, 2)] := by
    dsimp only [pairs]
    rw [heuristicAltPairs_def, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have hcand1 :
        altPairCandidates (unitCost (N := Fin 3)) {0, 1}
          (([] : List (Fin 3 × Fin 3)).map Prod.snd).toFinset 1 = {2} := by
      ext j
      rw [mem_altPairCandidates_iff]
      fin_cases j <;> simp
    have hgain1 :
        altPairGain example2Obj {0, 1} (([] : List (Fin 3 × Fin 3)).map Prod.snd).toFinset
          xStar 1 2 ≤ 0 := by
      rw [altPairGain_def]
      simp [xStar]
    have hstep1 := heuristicPairStep_eq_self_of_singleton_nonpos
      (fun B i ↦ altPairCandidates (unitCost (N := Fin 3)) {0, 1} B i)
      (fun B i ↦ altPairGain example2Obj {0, 1} B xStar i) [] 1 2 hcand1 hgain1
    rw [hstep1]
    have hcand0 :
        altPairCandidates (unitCost (N := Fin 3)) {0, 1}
          (([] : List (Fin 3 × Fin 3)).map Prod.snd).toFinset 0 = {2} := by
      ext j
      rw [mem_altPairCandidates_iff]
      fin_cases j <;> simp
    have hgain0 :
        0 < altPairGain example2Obj {0, 1} (([] : List (Fin 3 × Fin 3)).map Prod.snd).toFinset
          xStar 0 2 := by
      have her : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
      rw [altPairGain_def, List.map_nil, List.toFinset_nil, Finset.union_empty, her,
        example2_marginalReturn_two_one]
      simp [xStar]
    exact heuristicPairStep_eq_append_of_singleton_pos
      (fun B i ↦ altPairCandidates (unitCost (N := Fin 3)) {0, 1} B i)
      (fun B i ↦ altPairGain example2Obj {0, 1} B xStar i) [] 0 2 hcand0 hgain0
  have hne : pairs ≠ [] := by
    rw [hpairs]
    simp
  have himg : Finset.univ.image (![0, 1] : Fin 2 → Fin 3) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hS : IsKnapsackFeasible (unitCost (N := Fin 3)) (cardBudget 2) {0, 1} :=
    isKnapsackFeasible_unitCost_iff.mpr (by decide)
  obtain ⟨⟨w₀, x₀, hfeas₀, _, _⟩, _⟩ := example2_nonvacuity
  refine ⟨hpairs, hne,
    heuristicAltPairs_strict_dominates example2Obj unitCost himg xStar [1, 0] hne,
    ⟨w₀, x₀, hfeas₀⟩, fun {w} {y} hfeas ↦ ?_⟩
  exact heuristicAltPairs_valid example2Obj_monotone example2Obj_submodular (fun _ _ ↦ by simp)
    himg hS xStar (by decide) (by decide) hfeas

end IntendedDomainNonVacuity

end Papers.arxiv_2103_15788

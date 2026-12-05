module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.Reductions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Errata Disproofs, Counterexamples, and Sharp Repairs

This module proves `sorry`-free, standard-Lean-axioms-only disproofs, non-vacuity witnesses, and
sharp mathematical repairs for the three compiled errata in
`main.tex` (`arXiv:2104.06547v1`), strictly inside
`Papers.arxiv_2104_06547`.

## Main declarations

- **Erratum 1 (`main.tex:312-315`)**: `erratum_one_rpow_gt_one`,
  `erratum_one_branch_sum_gt_one`, `erratum_one_not_le_one`, `erratum_one_repair_lt_one`,
  `erratum_one_repair_asym_lt_one`, `erratum_one_subcase_other_lt_one`.
- **Erratum 2 (`main.tex:304-305`)**: `twinBridgeCounterGraph`, `twinBridgeCounterList`,
  `connected_twinBridgeCounterGraph`, `hasListColoring_twinBridgeCounterGraph`,
  `twinBridgeCounterGraph_hasLowDegreeCondition`, `twinBridgeCounterGraph_hasRelaxedCondition`,
  `twinBridgeCounterGraph_isTwinBridge`, `twinBridgeCounterGraph_measure_eq_seventeen`,
  `twinBridgeCounterGraph_branch_drops_9_9_6`, `twinBridgeCounterGraph_branch_rpow_gt`,
  `case3_subcase1_nonTwin_drop_ten`, `twinBridgeCounterGraph_r3_repair`.
- **Erratum 3 (`main.tex:513, 524, 530`)**: `erratum_three_counterexample`,
  `erratum_three_branch_count_witness`, `erratum_three_bipartite_degree_repair`,
  `two_le_13196_rpow_five_halves`, `erratum_three_repair_bound`, `case4_first_part_bound`.

## Formalization Notes

1. `main.tex:312-315`: When $u'_1 \in N(v)$ and $\{c_1, c_2\} = \{1, 2\}$, the asserted branching
   sum $(1.3196)^{-4.5} + (1.3196)^{-4.5} + (1.3196)^{-3} \approx 1.00945 > 1$.
2. `main.tex:304-305`: When $u_2$ has degree at least $2$ and $u'_1 \notin N(v)$, a twin bridge
   $N(u_1) = N(u_2) = \{v, u'_1\}$ prevents the claimed $(10, 9, 6)$ drop in `subScaledMeasure`,
   yielding drops $(9, 9, 6)$ whose `1.3196` branching sum exceeds $1$.
3. `main.tex:513, 524, 530`: Case 4 prints $y_2 \le 3 x_2$ (rather than $3 y_2 \le x_2$) and
   $2^{x_1 + x_2}$ (rather than $2^{x_1 + y_2}$).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Erratum 1: Case 3 Subcase 1 (`u'₁ ∈ N(v)`) Branching Inequality -/

section ErratumOne

private lemma rpow_neg_nat {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : a ^ (-(n : ℝ)) = (a⁻¹) ^ n := by
  rw [Real.rpow_neg ha, Real.rpow_natCast, inv_pow]

private lemma rpow_neg_half_mul_gt_of_lt_sq {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hax : a < x ^ 2) {k : ℕ} (hk : 0 < k) : (x⁻¹ : ℝ) ^ k < a ^ (-(k : ℝ) / 2) := by
  have hx0 : 0 < x := by nlinarith
  have hlt := Real.rpow_lt_rpow_of_neg ha (by simpa [Real.rpow_two] using hax : a < x ^ (2 : ℝ))
    (by linarith [show (0 : ℝ) < k by exact_mod_cast hk] : -(k : ℝ) / 2 < 0)
  have heq : (x ^ (2 : ℝ)) ^ (-(k : ℝ) / 2) = (x⁻¹ : ℝ) ^ k := by
    rw [← Real.rpow_mul hx0.le, show (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by ring,
      rpow_neg_nat hx0.le k]
  exact heq ▸ hlt

private lemma rpow_neg_half_mul_lt_of_sq_lt {a x : ℝ} (hx : 0 < x) (hxa : x ^ 2 < a)
    {k : ℕ} (hk : 0 < k) : a ^ (-(k : ℝ) / 2) < (x⁻¹ : ℝ) ^ k := by
  have hlt := Real.rpow_lt_rpow_of_neg (by positivity)
    (by simpa [Real.rpow_two] using hxa : x ^ (2 : ℝ) < a)
    (by linarith [show (0 : ℝ) < k by exact_mod_cast hk] : -(k : ℝ) / 2 < 0)
  have heq : (x ^ (2 : ℝ)) ^ (-(k : ℝ) / 2) = (x⁻¹ : ℝ) ^ k := by
    rw [← Real.rpow_mul hx.le, show (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by ring,
      rpow_neg_nat hx.le k]
  exact heq ▸ hlt

/-- Strict lower bound `1 < 2 * 1.3196 ^ (-9 / 2) + 1.3196 ^ (-3)` refuting the branching
inequality for exponents `-4.5, -4.5, -3`. -/
theorem erratum_one_rpow_gt_one :
    (1 : ℝ) < 2 * (1.3196 : ℝ) ^ (-9 / 2 : ℝ) + (1.3196 : ℝ) ^ (-3 : ℝ) := by
  have h1 := rpow_neg_half_mul_gt_of_lt_sq (k := 9) (by norm_num : (0 : ℝ) < 1.3196)
    (by norm_num) (by norm_num : (1.3196 : ℝ) < 1.1488 ^ 2) (by decide)
  have h2 : (1.3196 : ℝ) ^ (-3 : ℝ) = ((1.3196 : ℝ)⁻¹) ^ 3 := by
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, rpow_neg_nat (by norm_num) 3]
  linarith [show (1 : ℝ) < 2 * ((1.1488 : ℝ)⁻¹) ^ 9 + ((1.3196 : ℝ)⁻¹) ^ 3 by norm_num]

/-- Strict lower bound `1 < 1.3196 ^ (-5 + 0.5 * 1) + 1.3196 ^ (-5 + 0.5 * 1) +`
`1.3196 ^ (-5 + 0.5 * 4)` in the unsimplified branching-exponent form. -/
theorem erratum_one_branch_sum_gt_one :
    (1 : ℝ) < (1.3196 : ℝ) ^ (-5 + 0.5 * (1 : ℝ)) +
      (1.3196 : ℝ) ^ (-5 + 0.5 * (1 : ℝ)) + (1.3196 : ℝ) ^ (-5 + 0.5 * (4 : ℝ)) := by
  rw [show (-5 + 0.5 * (1 : ℝ)) = (-9 / 2 : ℝ) by norm_num,
    show (-5 + 0.5 * (4 : ℝ)) = (-3 : ℝ) by norm_num]
  linarith [erratum_one_rpow_gt_one]

/-- Explicit negation of the `≤ 1` branching bound for exponents `-4.5, -4.5, -3`. -/
theorem erratum_one_not_le_one :
    ¬ ((1.3196 : ℝ) ^ (-5 + 0.5 * (1 : ℝ)) +
      (1.3196 : ℝ) ^ (-5 + 0.5 * (1 : ℝ)) + (1.3196 : ℝ) ^ (-5 + 0.5 * (4 : ℝ)) ≤ 1) :=
  not_le_of_gt erratum_one_branch_sum_gt_one

/-- Sharp repair inequality: strengthening the third branch drop from `-3` to `-7 / 2` brings
the branching sum strictly below `1`. -/
theorem erratum_one_repair_lt_one :
    2 * (1.3196 : ℝ) ^ (-9 / 2 : ℝ) + (1.3196 : ℝ) ^ (-7 / 2 : ℝ) < 1 := by
  have h1 := rpow_neg_half_mul_lt_of_sq_lt (k := 9) (by norm_num)
    (by norm_num : (1.1487 : ℝ) ^ 2 < 1.3196) (by decide)
  have h2 := rpow_neg_half_mul_lt_of_sq_lt (k := 7) (by norm_num)
    (by norm_num : (1.1487 : ℝ) ^ 2 < 1.3196) (by decide)
  linarith [show 2 * ((1.1487 : ℝ)⁻¹) ^ 9 + ((1.1487 : ℝ)⁻¹) ^ 7 < (1 : ℝ) by norm_num]

/-- Alternative asymmetric repair inequality when one of the first two branches drops by `-5`. -/
theorem erratum_one_repair_asym_lt_one :
    (1.3196 : ℝ) ^ (-5 : ℝ) + (1.3196 : ℝ) ^ (-9 / 2 : ℝ) + (1.3196 : ℝ) ^ (-3 : ℝ) < 1 := by
  have h1 : (1.3196 : ℝ) ^ (-5 : ℝ) = ((1.3196 : ℝ)⁻¹) ^ 5 := by
    rw [show (-5 : ℝ) = -(5 : ℕ) by norm_num, rpow_neg_nat (by norm_num) 5]
  have h2 := rpow_neg_half_mul_lt_of_sq_lt (k := 9) (by norm_num)
    (by norm_num : (1.1487 : ℝ) ^ 2 < 1.3196) (by decide)
  have h3 : (1.3196 : ℝ) ^ (-3 : ℝ) = ((1.3196 : ℝ)⁻¹) ^ 3 := by
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, rpow_neg_nat (by norm_num) 3]
  linarith [show ((1.3196 : ℝ)⁻¹) ^ 5 + ((1.1487 : ℝ)⁻¹) ^ 9 +
    ((1.3196 : ℝ)⁻¹) ^ 3 < (1 : ℝ) by norm_num]

/-- Verification that the companion branching sum for exponents `-4, -4.5, -3.5` is strictly
below `1`. -/
theorem erratum_one_subcase_other_lt_one :
    (1.3196 : ℝ) ^ (-5 + 0.5 * (2 : ℝ)) +
      (1.3196 : ℝ) ^ (-5 + 0.5 * (1 : ℝ)) + (1.3196 : ℝ) ^ (-5 + 0.5 * (3 : ℝ)) < 1 := by
  rw [show (-5 + 0.5 * (2 : ℝ)) = (-4 : ℝ) by norm_num,
    show (-5 + 0.5 * (1 : ℝ)) = (-9 / 2 : ℝ) by norm_num,
    show (-5 + 0.5 * (3 : ℝ)) = (-7 / 2 : ℝ) by norm_num]
  have h4 : (1.3196 : ℝ) ^ (-4 : ℝ) = ((1.3196 : ℝ)⁻¹) ^ 4 := by
    rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, rpow_neg_nat (by norm_num) 4]
  have h9 := rpow_neg_half_mul_lt_of_sq_lt (k := 9) (by norm_num)
    (by norm_num : (1.1487 : ℝ) ^ 2 < 1.3196) (by decide)
  have h7 := rpow_neg_half_mul_lt_of_sq_lt (k := 7) (by norm_num)
    (by norm_num : (1.1487 : ℝ) ^ 2 < 1.3196) (by decide)
  linarith [show ((1.3196 : ℝ)⁻¹) ^ 4 + ((1.1487 : ℝ)⁻¹) ^ 9 +
    ((1.1487 : ℝ)⁻¹) ^ 7 < (1 : ℝ) by norm_num]

end ErratumOne

/-! ### 2. Erratum 2: Twin-Bridge Obstruction and Non-Twin / Rule-R3 Repairs -/

section ErratumTwo

/-- Explicit `11`-vertex graph witnessing a twin-bridge obstruction: vertex `0` (`v`) has four
size-`3` neighbors `{1, 2, 3, 4}` and two size-`2` neighbors `{5, 6}` (`u₁, u₂`), both sharing
the non-neighbor `7` (`u'₁ ∉ N(0)`), while `{8, 9, 10}` provide size-`2` neighbors so
`HasLowDegreeListTwoCondition` holds everywhere. -/
def twinBridgeCounterGraph : SimpleGraph (Fin 11) where
  Adj i j :=
    (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 6) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ 6) ∨
    (i.1 = 7 ∧ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 5 ∨ j.1 = 6 ∨ j.1 = 8)) ∨
    (j.1 = 7 ∧ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 6 ∨ i.1 = 8)) ∨
    (8 ≤ i.1 ∧ 1 ≤ j.1 ∧ j.1 ≤ 4) ∨ (8 ≤ j.1 ∧ 1 ≤ i.1 ∧ i.1 ≤ 4)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩

@[simp, grind =] theorem twinBridgeCounterGraph_adj {i j : Fin 11} :
    twinBridgeCounterGraph.Adj i j ↔
      (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 6) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ 6) ∨
      (i.1 = 7 ∧ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 5 ∨ j.1 = 6 ∨ j.1 = 8)) ∨
      (j.1 = 7 ∧ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 6 ∨ i.1 = 8)) ∨
      (8 ≤ i.1 ∧ 1 ≤ j.1 ∧ j.1 ≤ 4) ∨ (8 ≤ j.1 ∧ 1 ≤ i.1 ∧ i.1 ≤ 4) := by rfl

/-- Color-list assignment on `Fin 11` assigning `{0, 1}` to `{5, 6}`, `{1, 2}` to `{8, 9, 10}`,
and `Finset.univ` (`{0, 1, 2}`) to `{0, 1, 2, 3, 4, 7}`. -/
def twinBridgeCounterList (v : Fin 11) : Finset (Fin 3) :=
  if v.1 = 5 ∨ v.1 = 6 then {0, 1} else if 8 ≤ v.1 then {1, 2} else Finset.univ

lemma twinBridgeCounterList_def (v : Fin 11) : twinBridgeCounterList v =
    if v.1 = 5 ∨ v.1 = 6 then {0, 1} else if 8 ≤ v.1 then {1, 2} else Finset.univ := by rfl

/-- `twinBridgeCounterGraph` is connected. -/
theorem connected_twinBridgeCounterGraph : twinBridgeCounterGraph.Connected := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  have h01 : twinBridgeCounterGraph.Adj 0 1 := by decide
  have hreach0 : ∀ v : Fin 11, twinBridgeCounterGraph.Reachable 0 v := fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.refl 0
      | exact ⟨Walk.cons (by decide) Walk.nil⟩
      | exact ⟨Walk.cons h01 (Walk.cons (by decide) Walk.nil)⟩
  exact Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

/-- Non-vacuity witness: `twinBridgeCounterGraph` admits a proper `twinBridgeCounterList`-coloring
(`0, 7 ↦ 2`, `1..4 ↦ 0`, `5, 6, 8..10 ↦ 1`). -/
theorem hasListColoring_twinBridgeCounterGraph :
    twinBridgeCounterGraph.HasListColoring twinBridgeCounterList := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  let col : Fin 11 → Fin 3 := fun v ↦
    if v.1 = 0 ∨ v.1 = 7 then 2 else if 1 ≤ v.1 ∧ v.1 ≤ 4 then 0 else 1
  refine ⟨Coloring.mk col ?_, ?_⟩
  · intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · intro v; simp only [twinBridgeCounterList_def]; fin_cases v <;> decide

/-- `(twinBridgeCounterGraph, twinBridgeCounterList)` satisfies `HasLowDegreeListTwoCondition`. -/
theorem twinBridgeCounterGraph_hasLowDegreeCondition :
    HasLowDegreeListTwoCondition twinBridgeCounterGraph twinBridgeCounterList := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  rw [hasLowDegreeListTwoCondition_iff]
  intro v hdeg hLv
  rw [natCard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree] at hdeg
  have hfilter : (listSizeNeighbors twinBridgeCounterGraph twinBridgeCounterList 2 v).card =
      ((twinBridgeCounterGraph.neighborFinset v).filter fun w ↦
        (twinBridgeCounterList w).card = 2).card := by
    congr 1; ext w; simp [mem_listSizeNeighbors, mem_neighborFinset]
  rw [hfilter]; simp only [twinBridgeCounterList_def] at hLv ⊢
  fin_cases v <;> revert hdeg hLv <;> decide

/-- `(twinBridgeCounterGraph, twinBridgeCounterList)` satisfies `HasSubgraphRelaxedCondition`. -/
theorem twinBridgeCounterGraph_hasRelaxedCondition :
    HasSubgraphRelaxedCondition twinBridgeCounterGraph Finset.univ twinBridgeCounterList :=
  hasSubgraphRelaxedCondition_univ_iff.mpr twinBridgeCounterGraph_hasLowDegreeCondition.toRelaxed

/-- `(twinBridgeCounterGraph, twinBridgeCounterList)` realizes the degree-`>= 2` twin-bridge
configuration at `v = 0, u₁ = 5, u₂ = 6, u'₁ = 7`, with `¬ Adj 0 7` and `N(5) = N(6) = {0, 7}`. -/
theorem twinBridgeCounterGraph_isTwinBridge :
    (twinBridgeCounterList 0).card = 3 ∧
    (listSizeNeighbors twinBridgeCounterGraph twinBridgeCounterList 3 0).card = 4 ∧
    twinBridgeCounterGraph.Adj 0 5 ∧ twinBridgeCounterList 5 = {0, 1} ∧
    twinBridgeCounterGraph.Adj 0 6 ∧ twinBridgeCounterList 6 = {0, 1} ∧
    ¬ twinBridgeCounterGraph.Adj 0 7 ∧
    (twinBridgeCounterList 7).card = 3 ∧ (1 : Fin 3) ∈ twinBridgeCounterList 7 ∧
    2 ≤ Nat.card (twinBridgeCounterGraph.neighborSet 6) ∧
    subNeighbors twinBridgeCounterGraph Finset.univ 5 = {0, 7} ∧
    subNeighbors twinBridgeCounterGraph Finset.univ 6 = {0, 7} := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  have hN3 :
      listSizeNeighbors twinBridgeCounterGraph twinBridgeCounterList 3 0 = {1, 2, 3, 4} := by
    ext w; simp only [mem_listSizeNeighbors, twinBridgeCounterList_def, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases w <;> decide
  have hN56 : ∀ u : Fin 11, u = 5 ∨ u = 6 →
      subNeighbors twinBridgeCounterGraph Finset.univ u = {0, 7} := by
    rintro u (rfl | rfl) <;> (ext w; simp only [mem_subNeighbors, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]; fin_cases w <;> decide)
  have hdeg6 : Nat.card (twinBridgeCounterGraph.neighborSet 6) = 2 := by
    rw [natCard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]; decide
  refine ⟨by simp [twinBridgeCounterList_def], by rw [hN3]; decide, by decide,
    by simp [twinBridgeCounterList_def], by decide, by simp [twinBridgeCounterList_def],
    by decide, by simp [twinBridgeCounterList_def], by simp [twinBridgeCounterList_def],
    by omega, hN56 5 (Or.inl rfl), hN56 6 (Or.inr rfl)⟩

/-- Initial counts `n₃ = 6`, `n₂ = 5`, and `subScaledMeasure = 17` on `twinBridgeCounterGraph`. -/
theorem twinBridgeCounterGraph_measure_eq_seventeen :
    subListSizeCount Finset.univ twinBridgeCounterList 3 = 6 ∧
    subListSizeCount Finset.univ twinBridgeCounterList 2 = 5 ∧
    subScaledMeasure Finset.univ twinBridgeCounterList = 17 := by
  have hc3 : subListSizeCount Finset.univ twinBridgeCounterList 3 = 6 := by
    rw [subListSizeCount_def, show subListSizeFinset Finset.univ twinBridgeCounterList 3 =
        {0, 1, 2, 3, 4, 7} by
      ext w; simp only [mem_subListSizeFinset, Finset.mem_univ, true_and,
        twinBridgeCounterList_def, Finset.mem_insert, Finset.mem_singleton]
      fin_cases w <;> decide]; decide
  have hc2 : subListSizeCount Finset.univ twinBridgeCounterList 2 = 5 := by
    rw [subListSizeCount_def, show subListSizeFinset Finset.univ twinBridgeCounterList 2 =
        {5, 6, 8, 9, 10} by
      ext w; simp only [mem_subListSizeFinset, Finset.mem_univ, true_and,
        twinBridgeCounterList_def, Finset.mem_insert, Finset.mem_singleton]
      fin_cases w <;> decide]; decide
  exact ⟨hc3, hc2, by rw [subScaledMeasure_def, hc3, hc2]⟩

private lemma twinBridge_L1_card {w : Fin 11} (hw0 : w ≠ 0) (hw5 : w ≠ 5) (hw6 : w ≠ 6) :
    (colorUpdate twinBridgeCounterGraph 6 1 (colorUpdate twinBridgeCounterGraph 5 1
      (colorUpdate twinBridgeCounterGraph 0 0 twinBridgeCounterList)) w).card = 2 := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  fin_cases w <;> first
    | exact absurd rfl hw0 | exact absurd rfl hw5 | exact absurd rfl hw6
    | (simp only [colorUpdate_def, twinBridgeCounterList_def, Fin.isValue]; decide)

private lemma twinBridge_L2_card {w : Fin 11} (hw0 : w ≠ 0) (hw5 : w ≠ 5) (hw6 : w ≠ 6) :
    (colorUpdate twinBridgeCounterGraph 6 0 (colorUpdate twinBridgeCounterGraph 5 0
      (colorUpdate twinBridgeCounterGraph 0 1 twinBridgeCounterList)) w).card = 2 := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  fin_cases w <;> first
    | exact absurd rfl hw0 | exact absurd rfl hw5 | exact absurd rfl hw6
    | (simp only [colorUpdate_def, twinBridgeCounterList_def, Fin.isValue]; decide)

private lemma twinBridge_L3_card {w : Fin 11} (hw0 : w ≠ 0) :
    (colorUpdate twinBridgeCounterGraph 0 2 twinBridgeCounterList w).card =
      if w = 7 then 3 else 2 := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  fin_cases w <;> first
    | exact absurd rfl hw0
    | (simp only [colorUpdate_def, twinBridgeCounterList_def, Fin.isValue]; decide)

private lemma twinBridge_measure_of_all_two {S : Finset (Fin 11)} {L : Fin 11 → Finset (Fin 3)}
    (hL : ∀ w ∈ S, (L w).card = 2) : subScaledMeasure S L = S.card := by
  have hc3 : subListSizeCount S L 3 = 0 := by
    rw [subListSizeCount_def, Finset.card_eq_zero]; ext w
    simp only [mem_subListSizeFinset, Finset.notMem_empty, iff_false, not_and]
    intro hw; rw [hL w hw]; decide
  have hc2 : subListSizeCount S L 2 = S.card := by
    rw [subListSizeCount_def, show subListSizeFinset S L 2 = S by
      ext w; simp only [mem_subListSizeFinset, and_iff_left_iff_imp]; exact hL w]
  rw [subScaledMeasure_def, hc3, hc2]; omega

private lemma twinBridge_L3_measure {S : Finset (Fin 11)} (h7 : (7 : Fin 11) ∈ S)
    (h0 : ∀ w ∈ S, w ≠ 0) :
    subScaledMeasure S (colorUpdate twinBridgeCounterGraph 0 2 twinBridgeCounterList) =
      S.card + 1 := by
  let L₃ := colorUpdate twinBridgeCounterGraph 0 2 twinBridgeCounterList
  have hc3 : subListSizeCount S L₃ 3 = 1 := by
    rw [subListSizeCount_def, show subListSizeFinset S L₃ 3 = {7} by
      ext w; simp only [mem_subListSizeFinset, Finset.mem_singleton]
      refine ⟨fun ⟨hwS, hw⟩ ↦ ?_, fun h ↦ h ▸ ⟨h7, by rw [twinBridge_L3_card (h0 7 h7)]; simp⟩⟩
      rw [twinBridge_L3_card (h0 w hwS)] at hw; split_ifs at hw <;> first | assumption | omega,
      Finset.card_singleton]
  have hc2 : subListSizeCount S L₃ 2 = (S.erase 7).card := by
    rw [subListSizeCount_def, show subListSizeFinset S L₃ 2 = S.erase 7 by
      ext w; simp only [mem_subListSizeFinset, Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨hwS, hw⟩ ↦ ⟨?_, hwS⟩, fun ⟨h7', hwS⟩ ↦ ⟨hwS, ?_⟩⟩
      · rw [twinBridge_L3_card (h0 w hwS)] at hw; split_ifs at hw <;> first | assumption | omega
      · rw [twinBridge_L3_card (h0 w hwS)]; simp [h7']]
  have hcard : (S.erase 7).card + 1 = S.card := Finset.card_erase_add_one h7
  rw [subScaledMeasure_def, hc3, hc2]; omega

/-- On `twinBridgeCounterGraph`, the branches `G₁ = G₂ = G - {0, 5, 6}` and `G₃ = G - {0}` have
`subScaledMeasure` drops `(9, 9, 6)` rather than `(10, 9, 6)`. -/
theorem twinBridgeCounterGraph_branch_drops_9_9_6 :
    let S₁ : Finset (Fin 11) := ((Finset.univ.erase 0).erase 5).erase 6
    let S₃ : Finset (Fin 11) := Finset.univ.erase 0
    let L₁ := colorUpdate twinBridgeCounterGraph 6 1 (colorUpdate twinBridgeCounterGraph 5 1
      (colorUpdate twinBridgeCounterGraph 0 0 twinBridgeCounterList))
    let L₂ := colorUpdate twinBridgeCounterGraph 6 0 (colorUpdate twinBridgeCounterGraph 5 0
      (colorUpdate twinBridgeCounterGraph 0 1 twinBridgeCounterList))
    let L₃ := colorUpdate twinBridgeCounterGraph 0 2 twinBridgeCounterList
    subScaledMeasure S₁ L₁ + 9 = subScaledMeasure Finset.univ twinBridgeCounterList ∧
    subScaledMeasure S₁ L₂ + 9 = subScaledMeasure Finset.univ twinBridgeCounterList ∧
    subScaledMeasure S₃ L₃ + 6 = subScaledMeasure Finset.univ twinBridgeCounterList ∧
    ¬ (subScaledMeasure S₁ L₁ + 10 ≤ subScaledMeasure Finset.univ twinBridgeCounterList) := by
  intro S₁ S₃ L₁ L₂ L₃
  have h17 := twinBridgeCounterGraph_measure_eq_seventeen.2.2
  have hS1 : S₁.card = 8 := by decide
  have hmemS1 : ∀ {w : Fin 11}, w ∈ S₁ → w ≠ 0 ∧ w ≠ 5 ∧ w ≠ 6 := fun hw ↦ by
    simp only [S₁, Finset.mem_erase, Finset.mem_univ, and_true] at hw
    exact ⟨hw.2.2, hw.2.1, hw.1⟩
  have hm1 : subScaledMeasure S₁ L₁ = 8 := by
    rw [twinBridge_measure_of_all_two fun w hw ↦
      let ⟨h0, h5, h6⟩ := hmemS1 hw; twinBridge_L1_card h0 h5 h6, hS1]
  have hm2 : subScaledMeasure S₁ L₂ = 8 := by
    rw [twinBridge_measure_of_all_two fun w hw ↦
      let ⟨h0, h5, h6⟩ := hmemS1 hw; twinBridge_L2_card h0 h5 h6, hS1]
  have hm3 : subScaledMeasure S₃ L₃ = 11 := by
    rw [twinBridge_L3_measure (by decide) fun _ hw ↦ (Finset.mem_erase.mp hw).1]; decide
  omega

/-- On `twinBridgeCounterGraph`, the actual `1.3196` branching sum across `G₁, G₂, G₃` strictly
exceeds `1.3196 ^ (subListExponent Finset.univ twinBridgeCounterList)`. -/
theorem twinBridgeCounterGraph_branch_rpow_gt :
    let S₁ : Finset (Fin 11) := ((Finset.univ.erase 0).erase 5).erase 6
    let S₃ : Finset (Fin 11) := Finset.univ.erase 0
    let L₁ := colorUpdate twinBridgeCounterGraph 6 1 (colorUpdate twinBridgeCounterGraph 5 1
      (colorUpdate twinBridgeCounterGraph 0 0 twinBridgeCounterList))
    let L₂ := colorUpdate twinBridgeCounterGraph 6 0 (colorUpdate twinBridgeCounterGraph 5 0
      (colorUpdate twinBridgeCounterGraph 0 1 twinBridgeCounterList))
    let L₃ := colorUpdate twinBridgeCounterGraph 0 2 twinBridgeCounterList
    (1.3196 : ℝ) ^ (subListExponent Finset.univ twinBridgeCounterList) <
      (1.3196 : ℝ) ^ (subListExponent S₁ L₁) +
      (1.3196 : ℝ) ^ (subListExponent S₁ L₂) +
      (1.3196 : ℝ) ^ (subListExponent S₃ L₃) := by
  intro S₁ S₃ L₁ L₂ L₃
  obtain ⟨hd1, hd2, hd3, _⟩ := twinBridgeCounterGraph_branch_drops_9_9_6
  have h17 := twinBridgeCounterGraph_measure_eq_seventeen.2.2
  have hm1 : subScaledMeasure S₁ L₁ = 8 := by dsimp only [S₁, L₁] at hd1 ⊢; omega
  have hm2 : subScaledMeasure S₁ L₂ = 8 := by dsimp only [S₁, L₂] at hd2 ⊢; omega
  have hm3 : subScaledMeasure S₃ L₃ = 11 := by dsimp only [S₃, L₃] at hd3 ⊢; omega
  simp only [subListExponent_eq_half_subScaledMeasure, h17, hm1, hm2, hm3]
  have hbase : (0 : ℝ) < 1.3196 := by norm_num
  have hpos : (0 : ℝ) < (1.3196 : ℝ) ^ (17 / 2 : ℝ) := by positivity
  rw [show ((8 : ℕ) : ℝ) / 2 = (17 / 2 : ℝ) + (-9 / 2 : ℝ) by norm_num,
    show ((11 : ℕ) : ℝ) / 2 = (17 / 2 : ℝ) + (-3 : ℝ) by norm_num,
    Real.rpow_add hbase, Real.rpow_add hbase]
  nlinarith [erratum_one_rpow_gt_one]

/-- Structural non-twin-bridge repair: whenever `u₂` has a neighbor `w ∉ {v, u₁, u₂, u'₁}` with
`1 ∈ L w` and `2 ≤ (L w).card`, assigning `v ← 0` and `u₁, u₂ ← 1` drops `subScaledMeasure` by
at least `10`. -/
theorem case3_subcase1_nonTwin_drop_ten {V : Type*} {G : SimpleGraph V} {S N₃ : Finset V}
    {L : V → Finset (Fin 3)} {v u₁ u₂ u'₁ w : V}
    (hv : v ∈ S) (hLv : (L v).card = 3)
    (hN₃_sub : N₃ ⊆ subListSizeNeighbors G S L 3 v) (hN₃_card : 4 ≤ N₃.card)
    (hu₁ : u₁ ∈ S) (hLu₁ : (L u₁).card = 2) (hu₂ : u₂ ∈ S) (hLu₂ : (L u₂).card = 2)
    (hu₁₂ : u₁ ≠ u₂) (hu'₁_adj : G.Adj u₁ u'₁) (hu'₁_mem : u'₁ ∈ S) (hLu'₁ : (L u'₁).card = 3)
    (hvu'₁ : v ≠ u'₁) (hnadj_vu'₁ : ¬ G.Adj v u'₁)
    (hw_mem : w ∈ S) (hw_adj : G.Adj u₂ w) (hw_c : (1 : Fin 3) ∈ L w) (hLw : 2 ≤ (L w).card)
    (hw_ne_v : w ≠ v) (hw_ne_u₁ : w ≠ u₁) (hw_ne_u₂ : w ≠ u₂) (hw_ne_u'₁ : w ≠ u'₁) :
    let S₁ : Finset V := by classical exact ((S.erase v).erase u₁).erase u₂
    let L₁ := colorUpdate G u₂ 1 (colorUpdate G u₁ 1 (colorUpdate G v 0 L))
    subScaledMeasure S₁ L₁ + 10 ≤ subScaledMeasure S L := by
  classical
  intro S₁ L₁
  let K₀ := insert v (insert u'₁ N₃)
  have hS₁_sub : S₁ ⊆ S :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hL₁_sub : ∀ x ∈ S₁, L₁ x ⊆ L x := fun x _ ↦ (colorUpdate_subset _ _ _ _ _).trans
    ((colorUpdate_subset _ _ _ _ _).trans (colorUpdate_subset _ _ _ _ _))
  have hv_not_N₃ : v ∉ N₃ :=
    fun h ↦ G.loopless.irrefl v (mem_subListSizeNeighbors.mp (hN₃_sub h)).1.2
  have hu'₁_not_N₃ : u'₁ ∉ N₃ := fun h ↦ hnadj_vu'₁ (mem_subListSizeNeighbors.mp (hN₃_sub h)).1.2
  have hv_not_S₁ : v ∉ S₁ :=
    fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
  have hu₁_not_S₁ : u₁ ∉ S₁ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hu₂_not_S₁ : u₂ ∉ S₁ := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hK₀_sub : K₀ ⊆ subListSizeFinset S L 3 := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact mem_subListSizeFinset.mpr ⟨hv, hLv⟩
    · exact (Finset.mem_insert.mp hz').elim (· ▸ mem_subListSizeFinset.mpr ⟨hu'₁_mem, hLu'₁⟩)
        (fun h ↦ subListSizeNeighbors_subset_subListSizeFinset G S L 3 v (hN₃_sub h))
  have hK₀_card : 6 ≤ K₀.card := by
    rw [Finset.card_insert_of_notMem (by simp [hvu'₁, hv_not_N₃]),
      Finset.card_insert_of_notMem hu'₁_not_N₃]; omega
  have hK₀_hd : ∀ z ∈ K₀, z ∈ S₁ → (L₁ z).card ≤ 2 := fun z hz hzS₁ ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact absurd hzS₁ hv_not_S₁
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · have h0 : colorUpdate G v 0 L z = L z := colorUpdate_of_not_adj hnadj_vu'₁ 0 L
        exact (card_colorUpdate_le _ _ _ _ _).trans
          (card_colorUpdate_of_adj_of_card_eq_three hu'₁_adj 1 (h0 ▸ hLu'₁)).le
      · rcases mem_subListSizeNeighbors.mp (hN₃_sub hz'') with ⟨⟨_, hadj⟩, hcard⟩
        exact (card_colorUpdate_le _ _ _ _ _).trans ((card_colorUpdate_le _ _ _ _ _).trans
          (card_colorUpdate_of_adj_of_card_eq_three hadj 0 hcard).le)
  have hK₂_sub : ({u₁, u₂} : Finset V) ⊆ subListSizeFinset S L 2 := fun z hz ↦
    (Finset.mem_insert.mp hz).elim (· ▸ mem_subListSizeFinset.mpr ⟨hu₁, hLu₁⟩)
      (Finset.mem_singleton.mp · ▸ mem_subListSizeFinset.mpr ⟨hu₂, hLu₂⟩)
  have hK₂_hd : ∀ z ∈ ({u₁, u₂} : Finset V), z ∈ S₁ → (L₁ z).card ≤ 1 := fun z hz hzS₁ ↦
    (Finset.mem_insert.mp hz).elim (fun h ↦ absurd (h ▸ hzS₁) hu₁_not_S₁)
      (fun h ↦ absurd (Finset.mem_singleton.mp h ▸ hzS₁) hu₂_not_S₁)
  have hK₂_card : ({u₁, u₂} : Finset V).card = 2 := Finset.card_pair hu₁₂
  have hL₁_w_erase : L₁ w ⊆ (L w).erase 1 := fun d hd ↦
    Finset.mem_erase.mpr ⟨(mem_colorUpdate.mp hd).2 hw_adj, colorUpdate_subset _ _ _ _ _
      (colorUpdate_subset _ _ _ _ _ (colorUpdate_subset _ _ _ _ _ hd))⟩
  have hw_le3 : (L w).card ≤ 3 := (L w).card_le_univ
  by_cases hw3 : (L w).card = 3
  · by_cases hwN₃ : w ∈ N₃
    · have hadj_vw : G.Adj v w := (mem_subListSizeNeighbors.mp (hN₃_sub hwN₃)).1.2
      have hL₁_w_le1 : (L₁ w).card ≤ 1 := by
        have hsub : L₁ w ⊆ ({2} : Finset (Fin 3)) := fun d hd ↦ by
          have hd0 : d ≠ 0 := (mem_colorUpdate.mp (colorUpdate_subset _ _ _ _ _
            (colorUpdate_subset _ _ _ _ _ hd))).2 hadj_vw
          have hd1 : d ≠ 1 := (mem_colorUpdate.mp hd).2 hw_adj
          fin_cases d <;> first
            | exact absurd rfl hd0 | exact absurd rfl hd1 | exact Finset.mem_singleton_self 2
        exact (Finset.card_le_card hsub).trans (by decide)
      have hdrop := subScaledMeasure_add_le_of_le_one hS₁_sub hL₁_sub hK₀_sub
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwN₃))⟩) hK₂_sub hK₀_hd
        (fun z hz hzS₁ ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ absurd (h ▸ hzS₁) hv_not_S₁)
          (Finset.mem_singleton.mp · ▸ hL₁_w_le1)) hK₂_hd
      have hc31 : ({v, w} : Finset V).card = 2 := Finset.card_pair hw_ne_v.symm
      omega
    · have hL₁_w_le2 : (L₁ w).card ≤ 2 := by
        have := Finset.card_le_card hL₁_w_erase; rwa [Finset.card_erase_of_mem hw_c, hw3] at this
      have hdrop := subScaledMeasure_add_le_of_le_one hS₁_sub hL₁_sub
        (Finset.insert_subset_iff.mpr ⟨mem_subListSizeFinset.mpr ⟨hw_mem, hw3⟩, hK₀_sub⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        hK₂_sub (fun z hz hzS₁ ↦ (Finset.mem_insert.mp hz).elim (· ▸ hL₁_w_le2) (hK₀_hd z · hzS₁))
        (fun z hz hzS₁ ↦ absurd (Finset.mem_singleton.mp hz ▸ hzS₁) hv_not_S₁) hK₂_hd
      have hc3 : (insert w K₀).card ≥ 7 := by
        rw [Finset.card_insert_of_notMem (by simp [K₀, hw_ne_v, hw_ne_u'₁, hwN₃])]; omega
      simp only [Finset.card_singleton] at hdrop; omega
  · have hw2 : (L w).card = 2 := by omega
    have hL₁_w_le1 : (L₁ w).card ≤ 1 := by
      have := Finset.card_le_card hL₁_w_erase; rwa [Finset.card_erase_of_mem hw_c, hw2] at this
    have hdrop := subScaledMeasure_add_le_of_le_one hS₁_sub hL₁_sub hK₀_sub
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.insert_subset_iff.mpr ⟨mem_subListSizeFinset.mpr ⟨hw_mem, hw2⟩, hK₂_sub⟩) hK₀_hd
      (fun z hz hzS₁ ↦ absurd (Finset.mem_singleton.mp hz ▸ hzS₁) hv_not_S₁)
      (fun z hz hzS₁ ↦ (Finset.mem_insert.mp hz).elim (· ▸ hL₁_w_le1) (hK₂_hd z · hzS₁))
    have hc2 : (insert w ({u₁, u₂} : Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hw_ne_u₁, hw_ne_u₂]), hK₂_card]
    simp only [Finset.card_singleton] at hdrop; omega

/-- On `twinBridgeCounterGraph`, Rule R3 (`erase_of_subNeighbors_eq_singleton_high_slack`) removes
the false-twin degree-1 vertices `5` and `6` inside branch `G₃ = G - {0}`, repairing the
branching drops to `(9, 9, 8)` with `2 * 1.3196 ^ (-9 / 2) + 1.3196 ^ (-4) < 1`. -/
theorem twinBridgeCounterGraph_r3_repair :
    let S₃ : Finset (Fin 11) := Finset.univ.erase 0
    let L₃ := colorUpdate twinBridgeCounterGraph 0 2 twinBridgeCounterList
    (HasSubgraphListColoring twinBridgeCounterGraph S₃ L₃ ↔
      HasSubgraphListColoring twinBridgeCounterGraph ((S₃.erase 5).erase 6) L₃) ∧
    (HasSubgraphRelaxedCondition twinBridgeCounterGraph S₃ L₃ →
      HasSubgraphRelaxedCondition twinBridgeCounterGraph ((S₃.erase 5).erase 6) L₃) ∧
    subScaledMeasure ((S₃.erase 5).erase 6) L₃ + 8 =
      subScaledMeasure Finset.univ twinBridgeCounterList ∧
    2 * (1.3196 : ℝ) ^ (-9 / 2 : ℝ) + (1.3196 : ℝ) ^ (-4 : ℝ) < 1 := by
  let _ : DecidableRel twinBridgeCounterGraph.Adj :=
    fun i j ↦ decidable_of_iff' _ twinBridgeCounterGraph_adj
  intro S₃ L₃
  have hL56 : ∀ u : Fin 11, u = 5 ∨ u = 6 → 2 ≤ (L₃ u).card := by
    rintro u (rfl | rfl) <;> (dsimp only [L₃]; rw [twinBridge_L3_card (by decide)]; decide)
  have hN5 : subNeighbors twinBridgeCounterGraph S₃ 5 = {7} := by
    ext w; simp only [mem_subNeighbors, S₃, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      Finset.mem_singleton]; fin_cases w <;> decide
  have hN6 : subNeighbors twinBridgeCounterGraph (S₃.erase 5) 6 = {7} := by
    ext w; simp only [mem_subNeighbors, S₃, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      Finset.mem_singleton]; fin_cases w <;> decide
  have hS7_elem : ∀ w ∈ ({1, 2, 3, 5, 6} : Finset (Fin 11)),
      twinBridgeCounterGraph.Adj 7 w ∧ (L₃ w).card ≤ 2 := fun w hw ↦ by
    fin_cases w <;> first
      | exact absurd hw (by decide)
      | exact ⟨by decide, by dsimp only [L₃]; rw [twinBridge_L3_card (by decide)]; decide⟩
  have hS7a : 4 ≤ (subListLeTwoNeighbors twinBridgeCounterGraph S₃ L₃ 7).card :=
    le_trans (by decide) (Finset.card_le_card fun w (hw : w ∈ ({1, 2, 3, 5} : Finset (Fin 11))) ↦
      have hw' : w ∈ ({1, 2, 3, 5, 6} : Finset (Fin 11)) := by
        fin_cases w <;> first | exact absurd hw (by decide) | decide
      have hm : w ∈ S₃ := by
        fin_cases w <;> first | exact absurd hw (by decide) | (dsimp only [S₃]; decide)
      mem_subListLeTwoNeighbors.mpr ⟨⟨hm, (hS7_elem w hw').1⟩, (hS7_elem w hw').2⟩)
  have hS7b : 4 ≤ (subListLeTwoNeighbors twinBridgeCounterGraph (S₃.erase 5) L₃ 7).card :=
    le_trans (by decide) (Finset.card_le_card fun w (hw : w ∈ ({1, 2, 3, 6} : Finset (Fin 11))) ↦
      have hw' : w ∈ ({1, 2, 3, 5, 6} : Finset (Fin 11)) := by
        fin_cases w <;> first | exact absurd hw (by decide) | decide
      have hm : w ∈ S₃.erase 5 := by
        fin_cases w <;> first | exact absurd hw (by decide) | (dsimp only [S₃]; decide)
      mem_subListLeTwoNeighbors.mpr ⟨⟨hm, (hS7_elem w hw').1⟩, (hS7_elem w hw').2⟩)
  have hR5 :=
    erase_of_subNeighbors_eq_singleton_high_slack (hL56 5 (Or.inl rfl)) hN5 (Or.inr hS7a)
  have hR6 :=
    erase_of_subNeighbors_eq_singleton_high_slack (hL56 6 (Or.inr rfl)) hN6 (Or.inr hS7b)
  have hm3 : subScaledMeasure ((S₃.erase 5).erase 6) L₃ = 9 := by
    dsimp only [L₃]
    rw [twinBridge_L3_measure (by decide) fun w hw ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2).1]; decide
  have h17 := twinBridgeCounterGraph_measure_eq_seventeen.2.2
  have hineq : 2 * (1.3196 : ℝ) ^ (-9 / 2 : ℝ) + (1.3196 : ℝ) ^ (-4 : ℝ) < 1 := by
    have h9 := rpow_neg_half_mul_lt_of_sq_lt (k := 9) (by norm_num)
      (by norm_num : (1.1487 : ℝ) ^ 2 < 1.3196) (by decide)
    have h4 : (1.3196 : ℝ) ^ (-4 : ℝ) = ((1.3196 : ℝ)⁻¹) ^ 4 := by
      rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, rpow_neg_nat (by norm_num) 4]
    linarith [show 2 * ((1.1487 : ℝ)⁻¹) ^ 9 + ((1.3196 : ℝ)⁻¹) ^ 4 < (1 : ℝ) by norm_num]
  refine ⟨(by convert hR5.1 : HasSubgraphListColoring _ _ _ ↔ _).trans (by convert hR6.1),
    fun h ↦ by convert hR6.2 (by convert hR5.2 h), by omega, hineq⟩

end ErratumTwo

/-! ### 3. Erratum 3: Inverted Bipartite Degree Inequality and Branch Count -/

section ErratumThree

/-- Explicit numerical counterexample: `y₂ = 4, x₂ = 3` satisfies `y₂ ≤ 3 * x₂`, violates
`3 * y₂ ≤ x₂`, and refutes `2 ^ y₂ ≤ 1.3196 ^ (y₂ + 0.5 * x₂)`. -/
theorem erratum_three_counterexample :
    (4 : ℕ) ≤ 3 * 3 ∧ ¬ (3 * 4 ≤ 3) ∧
      (1.3196 : ℝ) ^ ((4 : ℝ) + 0.5 * (3 : ℝ)) < (2 : ℝ) ^ (4 : ℕ) := by
  refine ⟨by decide, by decide, ?_⟩
  have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1.3196)
    (by norm_num : (4 : ℝ) + 0.5 * (3 : ℝ) ≤ (6 : ℝ))
  rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast] at h1
  linarith [show (1.3196 : ℝ) ^ (6 : ℕ) < (2 : ℝ) ^ (4 : ℕ) by norm_num]

/-- Sharp degree double-counting bound: if every vertex in `X₂` has at most `1` neighbor in
`Y₂` and every vertex in `Y₂` has at least `3` neighbors in `X₂`, then `3 * Y₂.card ≤ X₂.card`. -/
theorem erratum_three_bipartite_degree_repair {V : Type*} (G : SimpleGraph V) (X₂ Y₂ : Finset V)
    (hX₂ : ∀ x ∈ X₂, (subNeighbors G Y₂ x).card ≤ 1)
    (hY₂ : ∀ y ∈ Y₂, 3 ≤ (subNeighbors G X₂ y).card) : 3 * Y₂.card ≤ X₂.card := by
  classical
  have hlow : 3 * Y₂.card ≤ ∑ y ∈ Y₂, (subNeighbors G X₂ y).card := by
    rw [show 3 * Y₂.card = ∑ _ ∈ Y₂, 3 by simp [mul_comm]]; exact Finset.sum_le_sum hY₂
  have hswap : ∑ y ∈ Y₂, (subNeighbors G X₂ y).card = ∑ x ∈ X₂, (subNeighbors G Y₂ x).card := by
    simp only [subNeighbors_def, Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by simp [G.adj_comm]
  have hup : ∑ x ∈ X₂, (subNeighbors G Y₂ x).card ≤ X₂.card :=
    (Finset.sum_le_sum hX₂).trans (by simp)
  omega

/-- Numerical base inequality: `2 ≤ 1.3196 ^ (5 / 2)` (since `4 ≤ 1.3196 ^ 5`). -/
theorem two_le_13196_rpow_five_halves : (2 : ℝ) ≤ (1.3196 : ℝ) ^ (5 / 2 : ℝ) := by
  have hpow : (2 : ℝ) ^ (2 : ℝ) ≤ ((1.3196 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num), show (5 / 2 : ℝ) * 2 = (5 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_two]; norm_num
  have hle := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at hle; simpa using hle

private lemma two_pow_le_13196_rpow {k : ℕ} {e : ℝ} (he : 5 / 2 * (k : ℝ) ≤ e) :
    (2 : ℝ) ^ k ≤ (1.3196 : ℝ) ^ e := by
  have hbase := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_13196_rpow_five_halves k
  have hmul : ((1.3196 : ℝ) ^ (5 / 2 : ℝ)) ^ k = (1.3196 : ℝ) ^ (5 / 2 * (k : ℝ)) := by
    rw [← Real.rpow_natCast ((1.3196 : ℝ) ^ (5 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
  exact hbase.trans (hmul ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

/-- Sharp complexity bound under the repaired hypothesis `3 * y₂ ≤ x₂`. -/
theorem erratum_three_repair_bound {y₂ x₂ : ℕ} (h : 3 * y₂ ≤ x₂) :
    (2 : ℝ) ^ y₂ ≤ (1.3196 : ℝ) ^ ((y₂ : ℝ) + 0.5 * (x₂ : ℝ)) :=
  two_pow_le_13196_rpow (by linarith [show (3 * y₂ : ℝ) ≤ x₂ by exact_mod_cast h])

/-- Companion complexity bound for `(X₁, Y₁)` under `2 * x₁ ≤ y₁`. -/
theorem case4_first_part_bound {x₁ y₁ : ℕ} (h : 2 * x₁ ≤ y₁) :
    (2 : ℝ) ^ x₁ ≤ (1.3196 : ℝ) ^ ((y₁ : ℝ) + 0.5 * (x₁ : ℝ)) :=
  two_pow_le_13196_rpow (by linarith [show (2 * x₁ : ℝ) ≤ y₁ by exact_mod_cast h])

/-- Concrete `K_{1,3}` partition witnessing `3 * y₂ ≤ x₂` (`y₂ = 1, x₂ = 3`) and separating the
branch exponent `0 + y₂ = 1` from `0 + x₂ = 3`. -/
theorem erratum_three_branch_count_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.mk (fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0))
    let X₂ : Finset (Fin 4) := {1, 2, 3}
    let Y₂ : Finset (Fin 4) := {0}
    (∀ x ∈ X₂, (subNeighbors G Y₂ x).card ≤ 1) ∧
    (∀ y ∈ Y₂, 3 ≤ (subNeighbors G X₂ y).card) ∧
    3 * Y₂.card ≤ X₂.card ∧ (2 : ℕ) ^ (0 + Y₂.card) < (2 : ℕ) ^ (0 + X₂.card) := by
  intro G X₂ Y₂
  have hX₂ : ∀ x ∈ X₂, (subNeighbors G Y₂ x).card ≤ 1 := fun x _ ↦
    (Finset.card_le_card (subNeighbors_subset G Y₂ x)).trans (by decide)
  have hY₂ : ∀ y ∈ Y₂, 3 ≤ (subNeighbors G X₂ y).card := fun y hy ↦ by
    rw [Finset.mem_singleton.mp hy, show subNeighbors G X₂ 0 = {1, 2, 3} by
      ext w; simp only [mem_subNeighbors, Finset.mem_insert, Finset.mem_singleton, G, X₂]
      fin_cases w <;> decide]; decide
  exact ⟨hX₂, hY₂, erratum_three_bipartite_degree_repair G X₂ Y₂ hX₂ hY₂, by decide⟩

end ErratumThree

end Papers.arxiv_2104_06547

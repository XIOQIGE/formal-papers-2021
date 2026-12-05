module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Prachi Shah, "Lower bound
   on size of branch-and-bound trees for solving lot-sizing problem", arXiv:2112.03965,
   https://arxiv.org/abs/2112.03965. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.SplitBranchBound
public import Papers.arxiv_2112_03965.OddHorizon
public import Papers.arxiv_2112_03965.EvenHorizon

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Exponential Lower Bound on General Branch-and-Bound Trees for Lot-Sizing

This module combines the odd- and even-horizon adversarial families from
`Papers.arxiv_2112_03965.OddHorizon` and `Papers.arxiv_2112_03965.EvenHorizon` with the
convexity-pigeonhole lower bound `Optimization.SplitBranchTree.card_le_leafCount_of_solvesMILP`
to establish Theorem 1 of Dey and Shah (`arXiv:2112.03965`): every general split-disjunction
branch-and-bound tree solving the `n`-period Dey–Shah lot-sizing instance has at least
`2 ^ ((n : ℝ) / 2 - 1)` leaf nodes.

## Main declarations

- `Papers.arxiv_2112_03965.leafCount_ge_of_odd`: exact lower bound
  `2 ^ ((n - 1) / 2) ≤ T.leafCount` for odd `n`.
- `Papers.arxiv_2112_03965.leafCount_ge_of_even`: exact lower bound
  `2 ^ (n / 2 - 1) ≤ T.leafCount` for even `n ≥ 2`.
- `Papers.arxiv_2112_03965.theorem_one`: Theorem 1, proving
  `(2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≤ (T.leafCount : ℝ)` for every `n : ℕ`.
- `Papers.arxiv_2112_03965.nodeCount_ge_of_solvesMILP`: total node-count lower bound
  `2 * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) - 1 ≤ (T.nodeCount : ℝ)`.
- `Papers.arxiv_2112_03965.finThreeBranchTree`,
  `Papers.arxiv_2112_03965.finThreeBranchTree_solvesMILP`: concrete 8-leaf split
  branch-and-bound tree solving the `n = 3` Dey–Shah instance (`optVal 3 = 9`), demonstrating
  joint non-vacuity of the hypotheses of `theorem_one`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2112.03965`):
- Theorem  (lines 86–94) and Section 2 conclusion (lines 137–202):
  `leafCount_ge_of_odd`, `leafCount_ge_of_even`, `theorem_one`, `nodeCount_ge_of_solvesMILP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03965

open Optimization PaperLib.Optimization.LotSizing

/-! ### 1. Main Theorem: Exponential Lower Bound on General Branch-and-Bound Trees -/

/-- Exact leaf lower bound `2 ^ ((n - 1) / 2) ≤ T.leafCount` for odd horizon `n`. -/
theorem leafCount_ge_of_odd {n : ℕ} (hn : Odd n)
    {T : SplitBranchTree (Fin n ⊕ Fin n)}
    (hT : T.SolvesMILP (lpRelaxSet (demand n)) (Set.range Sum.inr)
      (milpObj (unitCost n) (fixedCost n)) (optVal n)) :
    2 ^ ((n - 1) / 2) ≤ T.leafCount := by
  rw [← card_adversarialSetOdd hn]
  refine SplitBranchTree.card_le_leafCount_of_solvesMILP hT ?_ ?_
  · intro w hw
    rcases mem_adversarialSetOdd_iff.mp (Finset.mem_coe.mp hw) with ⟨b, rfl⟩
    exact oddPlan_mem_milpFeasibleSet hn b
  · intro u hu v hv huv
    rcases mem_adversarialSetOdd_iff.mp hu with ⟨b₁, rfl⟩
    rcases mem_adversarialSetOdd_iff.mp hv with ⟨b₂, rfl⟩
    have hbne : b₁ ≠ b₂ := fun h ↦ huv (congrArg (oddPlan n) h)
    refine ⟨midpointOddPlan n b₁ b₂, midpointOddPlan_mem_lpRelaxSet hn b₁ b₂, ?_,
      milpObj_midpointOddPlan_lt_optVal hn hbne⟩
    rintro _ ⟨i, rfl⟩
    exact midpointOddPlan_inr n b₁ b₂ i

/-- Exact leaf lower bound `2 ^ (n / 2 - 1) ≤ T.leafCount` for even horizon `n ≥ 2`. -/
theorem leafCount_ge_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {T : SplitBranchTree (Fin n ⊕ Fin n)}
    (hT : T.SolvesMILP (lpRelaxSet (demand n)) (Set.range Sum.inr)
      (milpObj (unitCost n) (fixedCost n)) (optVal n)) :
    2 ^ (n / 2 - 1) ≤ T.leafCount := by
  rw [← card_adversarialSetEven hn hn2]
  refine SplitBranchTree.card_le_leafCount_of_solvesMILP hT ?_ ?_
  · intro w hw
    rcases mem_adversarialSetEven_iff.mp (Finset.mem_coe.mp hw) with ⟨b, rfl⟩
    exact evenPlan_mem_milpFeasibleSet hn hn2 b
  · intro u hu v hv huv
    rcases mem_adversarialSetEven_iff.mp hu with ⟨b₁, rfl⟩
    rcases mem_adversarialSetEven_iff.mp hv with ⟨b₂, rfl⟩
    have hbne : b₁ ≠ b₂ := fun h ↦ huv (congrArg (evenPlan n) h)
    refine ⟨midpointEvenPlan n b₁ b₂, midpointEvenPlan_mem_lpRelaxSet hn hn2 b₁ b₂, ?_,
      milpObj_midpointEvenPlan_lt_optVal hn hn2 hbne⟩
    rintro _ ⟨i, rfl⟩
    exact midpointEvenPlan_inr n b₁ b₂ i

/-- **Theorem 1**: Every general split-disjunction branch-and-bound tree `T`
solving the `n`-period Dey–Shah lot-sizing instance has at least `2 ^ ((n : ℝ) / 2 - 1)` leaf
nodes. -/
theorem theorem_one (n : ℕ) {T : SplitBranchTree (Fin n ⊕ Fin n)}
    (hT : T.SolvesMILP (lpRelaxSet (demand n)) (Set.range Sum.inr)
      (milpObj (unitCost n) (fixedCost n)) (optVal n)) :
    (2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≤ (T.leafCount : ℝ) := by
  rcases Nat.even_or_odd n with hev | hodd
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h1 : (1 : ℝ) ≤ (T.leafCount : ℝ) := by exact_mod_cast T.one_le_leafCount
      have hpow : (2 : ℝ) ^ ((0 : ℝ) / 2 - 1) ≤ 1 := by
        have hle : (0 : ℝ) / 2 - 1 ≤ 0 := by norm_num
        exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two hle
      linarith
    · obtain ⟨k, rfl⟩ := hev
      have hn2 : 2 ≤ k + k := by omega
      have hnat : 2 ^ ((k + k) / 2 - 1) ≤ T.leafCount := leafCount_ge_of_even ⟨k, rfl⟩ hn2 hT
      have hreal : ((2 ^ ((k + k) / 2 - 1) : ℕ) : ℝ) ≤ (T.leafCount : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      have hexp : (((k + k) / 2 - 1 : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) / 2 - 1 := by
        have hsub : (k + k) / 2 - 1 = k - 1 := by omega
        rw [hsub, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← Real.rpow_natCast, hexp] at hreal
      exact hreal
  · have hnat : 2 ^ ((n - 1) / 2) ≤ T.leafCount := leafCount_ge_of_odd hodd hT
    have hreal : ((2 ^ ((n - 1) / 2) : ℕ) : ℝ) ≤ (T.leafCount : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    have hexp : (n : ℝ) / 2 - 1 ≤ (((n - 1) / 2 : ℕ) : ℝ) := by
      obtain ⟨k, rfl⟩ := hodd
      have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hdiv]
      push_cast
      linarith
    have hrpow : (2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ (((n - 1) / 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    rw [Real.rpow_natCast] at hrpow
    linarith

/-- Total node-count corollary of Theorem 1: `2 * 2 ^ ((n : ℝ) / 2 - 1) - 1 ≤ (T.nodeCount : ℝ)`. -/
theorem nodeCount_ge_of_solvesMILP (n : ℕ) {T : SplitBranchTree (Fin n ⊕ Fin n)}
    (hT : T.SolvesMILP (lpRelaxSet (demand n)) (Set.range Sum.inr)
      (milpObj (unitCost n) (fixedCost n)) (optVal n)) :
    2 * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) - 1 ≤ (T.nodeCount : ℝ) := by
  have hleaf := theorem_one n hT
  have hrel : (2 * T.leafCount - 1 : ℕ) = T.nodeCount := T.two_mul_leafCount_sub_one_eq_nodeCount
  have h1 : 1 ≤ T.leafCount := T.one_le_leafCount
  have hrel_real : 2 * (T.leafCount : ℝ) - 1 = (T.nodeCount : ℝ) := by
    have : 2 * T.leafCount = T.nodeCount + 1 := by omega
    have hcast : ((2 * T.leafCount : ℕ) : ℝ) = ((T.nodeCount + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  linarith

/-! ### 2. Joint Non-Vacuity Witness on `n = 3` -/

/-- Full binary variable-branching tree on `(y_0, y_1, y_2)` for `n = 3` (`8` leaf nodes). -/
def finThreeBranchTree : SplitBranchTree (Fin 3 ⊕ Fin 3) :=
  let leaf0 := SplitBranchTree.leaf
  let subY2 := SplitBranchTree.branch (Sum.elim 0 ![0, 0, 1]) 0 leaf0 leaf0
  let subY1 := SplitBranchTree.branch (Sum.elim 0 ![0, 1, 0]) 0 subY2 subY2
  SplitBranchTree.branch (Sum.elim 0 ![1, 0, 0]) 0 subY1 subY1

private lemma finThreeBranchTree_leaf_bound {w : Fin 3 ⊕ Fin 3 → ℝ}
    (hlp : w ∈ lpRelaxSet (demand 3))
    (h0 : setupVar w 0 ≤ 0 ∨ 1 ≤ setupVar w 0)
    (h1 : setupVar w 1 ≤ 0 ∨ 1 ≤ setupVar w 1)
    (h2 : setupVar w 2 ≤ 0 ∨ 1 ≤ setupVar w 2) :
    9 ≤ milpObj (unitCost 3) (fixedCost 3) w := by
  have hIic0 : Finset.Iic (0 : Fin 3) = {0} := by ext k; fin_cases k <;> simp
  have hIic1 : Finset.Iic (1 : Fin 3) = {0, 1} := by ext k; fin_cases k <;> simp
  have hIcc01 : Finset.Icc (⟨0, by decide⟩ : Fin 3) 1 = {0, 1} := by
    ext k; fin_cases k <;> simp
  have hIcc02 : Finset.Icc (0 : Fin 3) 2 = {0, 1, 2} := by ext k; fin_cases k <;> simp
  have hIcc12 : Finset.Icc (1 : Fin 3) 2 = {1, 2} := by ext k; fin_cases k <;> simp
  obtain ⟨hpre, htot, hcap, hx_nn, hy_bounds⟩ := hlp
  have hx0_ge : 1 ≤ prodVar w 0 := by
    have := hpre 0 (by decide)
    simpa [cumDemand_def, hIic0] using this
  have hx01_ge : 2 ≤ prodVar w 0 + prodVar w 1 := by
    have := hpre 1 (by decide)
    simp only [cumDemand_def, hIic1, hIcc01, Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
      not_false_eq_true, Finset.sum_singleton] at this
    norm_num at this
    linarith
  have htot_eq : prodVar w 0 + prodVar w 1 + prodVar w 2 = 3 := by
    have := htot
    simp only [Fin.sum_univ_three] at this
    norm_num at this
    linarith
  have hcap0 : prodVar w 0 ≤ 3 * setupVar w 0 := by
    have := hcap 0
    have hcd : cumDemand (demand 3) 0 2 = 3 := by simp [cumDemand_def, hIcc02]
    simpa [hcd] using this
  have hcap1 : prodVar w 1 ≤ 2 * setupVar w 1 := by
    have := hcap 1
    have hcd : cumDemand (demand 3) 1 2 = 2 := by simp [cumDemand_def, hIcc12]
    simpa [hcd] using this
  have hcap2 : prodVar w 2 ≤ setupVar w 2 := by
    have := hcap 2
    simpa [cumDemand_def] using this
  have hx1_nn : 0 ≤ prodVar w 1 := hx_nn 1
  have hx2_nn : 0 ≤ prodVar w 2 := hx_nn 2
  have hy0_nn : 0 ≤ setupVar w 0 := (hy_bounds 0).1
  have hy1_nn : 0 ≤ setupVar w 1 := (hy_bounds 1).1
  have hy2_nn : 0 ≤ setupVar w 2 := (hy_bounds 2).1
  simp only [milpObj_def, Fin.sum_univ_three, unitCost_apply, fixedCost_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- `finThreeBranchTree` solves the `n = 3` Dey–Shah lot-sizing instance (`optVal 3 = 9`),
demonstrating joint non-vacuity of the hypotheses of `theorem_one`. -/
theorem finThreeBranchTree_solvesMILP :
    finThreeBranchTree.SolvesMILP (lpRelaxSet (demand 3)) (Set.range Sum.inr)
      (milpObj (unitCost 3) (fixedCost 3)) (optVal 3) := by
  have hvec : ∀ v : Fin 3 → ℤ, IsSplitVector (Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3))
      (Sum.elim 0 v) := by
    rintro v (i | i) hi
    · rfl
    · exact False.elim (hi (Set.mem_range_self i))
  refine ⟨⟨hvec _, ⟨hvec _, ⟨hvec _, trivial, trivial⟩, ⟨hvec _, trivial, trivial⟩⟩,
    ⟨hvec _, ⟨hvec _, trivial, trivial⟩, ⟨hvec _, trivial, trivial⟩⟩⟩, ?_⟩
  have hdot_y : ∀ (v : Fin 3 → ℤ) (w : Fin 3 ⊕ Fin 3 → ℝ),
      (fun i ↦ ((Sum.elim 0 v i : ℤ) : ℝ)) ⬝ᵥ w =
        (v 0 : ℝ) * setupVar w 0 + (v 1 : ℝ) * setupVar w 1 + (v 2 : ℝ) * setupVar w 2 := by
    intro v w
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, setupVar_def]
  intro Q hQ w hw
  have hopt : optVal 3 = 9 := by simp [optVal_def]; norm_num
  rw [hopt]
  simp only [finThreeBranchTree, SplitBranchTree.leafRegions_branch,
    SplitBranchTree.leafRegions_leaf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inl h0) (Or.inl h1) (Or.inl h2)
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inl h0) (Or.inl h1) (Or.inr h2)
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inl h0) (Or.inr h1) (Or.inl h2)
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inl h0) (Or.inr h1) (Or.inr h2)
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inr h0) (Or.inl h1) (Or.inl h2)
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inr h0) (Or.inl h1) (Or.inr h2)
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inr h0) (Or.inr h1) (Or.inl h2)
  · obtain ⟨⟨⟨hlp, h0⟩, h1⟩, h2⟩ := hw
    simp only [Set.mem_ofPred_eq, hdot_y] at h0 h1 h2; norm_num at h0 h1 h2
    exact finThreeBranchTree_leaf_bound hlp (Or.inr h0) (Or.inr h1) (Or.inr h2)

end Papers.arxiv_2112_03965

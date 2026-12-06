module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, "A Lattice Linear Predicate
   Parallel Algorithm for the Dynamic Programming Problems", arXiv:2103.06264,
   https://arxiv.org/abs/2103.06264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.OptimalBST.Basic
public import Papers.arxiv_2103_06264.Basic
public import Papers.arxiv_2103_06264.ParallelRW
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4: Optimal Binary Search Tree and Matrix Chain Multiplication via LLP

This module formalizes Section 4 (`sec:optimalBST`, `main.tex:606–746`) of Vijay K. Garg,
*A Lattice Linear Predicate Parallel Algorithm for the Dynamic Programming Problems*
(`arXiv:2103.06264`), under standard Lean axioms, directly reusing
`Cslib.Algorithms.Lean.OptimalBST` (`IsBST`, `treeCost`, `knuthWeight`, `optCost`,
`isLeast_optCost`).

## Main definitions

* `Papers.arxiv_2103_06264.freqSum`: interval frequency sum `s(i, j) = ∑_{k=i}^{j} p_k`
  (`main.tex:626–628`).
* `Papers.arxiv_2103_06264.obstLitPred`: literal Lemma 5 constraint over `i ≤ k < j`
  (`main.tex:649`).
* `Papers.arxiv_2103_06264.obstPred`, `Papers.arxiv_2103_06264.obstOptTable`: corrected OBST
  constraint over `i ≤ k ≤ j` matching `Cslib.Algorithms.Lean.OptimalBST.optCost`.
* `Papers.arxiv_2103_06264.obstCREWProgram`: concrete CREW read-write parallel execution of
  Algorithm 4 (`LLP-OptimalBinarySearchTree`, `main.tex:664–677`) in `n * (Nat.clog 2 n + 2)`
  parallel steps (`O(n log n)`).
* `Papers.arxiv_2103_06264.KeyNotParent`, `Papers.arxiv_2103_06264.obstNoParentPred`,
  `Papers.arxiv_2103_06264.SizeBalanced`, `Papers.arxiv_2103_06264.obstSizeBalancedPred`:
  constrained OBST predicates (Lemma 7, `main.tex:709–725`).
* `Papers.arxiv_2103_06264.MatrixChainTree`, `Papers.arxiv_2103_06264.matrixChainPred`:
  matrix chain multiplication remark (`main.tex:728–746`).

## Main results

* `Papers.arxiv_2103_06264.isLatticeLinear_obstLitPred`,
  `Papers.arxiv_2103_06264.isLatticeLinear_obstPred`: Lemma 5 (`main.tex:648–656`).
* `Papers.arxiv_2103_06264.obstLitRecurrence_ne_optCost_counterexample`: counterexample showing
  the literal `i ≤ k < j` bound in `main.tex:642, 674` omits root `k = j` and overestimates the
  optimal BST cost for `n = 2`, `p = (1, 2)` (`5` vs. optimal `4`).
* `Papers.arxiv_2103_06264.isLeast_obstPred_eq_optCost`: the least feasible vector of
  `obstPred` equals `Cslib.Algorithms.Lean.OptimalBST.optCost (knuthWeight p 0) (i - 1) j`.
* `Papers.arxiv_2103_06264.exists_parallel_obst_rw_algorithm`: Lemma 6 (`main.tex:704–706`).
* `Papers.arxiv_2103_06264.isLatticeLinear_obstNoParentPred`,
  `Papers.arxiv_2103_06264.isLeast_obstNoParentPred`,
  `Papers.arxiv_2103_06264.isLeast_obstNoParentCost`,
  `Papers.arxiv_2103_06264.isLatticeLinear_obstSizeBalancedPred`,
  `Papers.arxiv_2103_06264.isLeast_obstSizeBalancedPred`,
  `Papers.arxiv_2103_06264.isLeast_obstSizeBalancedCost`: Lemma 7 (`main.tex:709–725`).
* `Papers.arxiv_2103_06264.isLatticeLinear_matrixChainPred`,
  `Papers.arxiv_2103_06264.isLeast_matrixChainPred`,
  `Papers.arxiv_2103_06264.isLeast_matrixChainCost`: Matrix Chain Multiplication remark
  (`main.tex:728–746`).
-/

public section

namespace Papers.arxiv_2103_06264

open Cslib.Algorithms.Lean.OptimalBST

/-! ### Frequency Sums and Bridge to `Cslib.Algorithms.Lean.OptimalBST` -/

section OBSTCore

/-- Index type for the `(n + 2) × (n + 2)` OBST table `G[i, j]`, accommodating boundary empty
ranges `(i, i - 1)` down to `0` and `(j + 1, j)` up to `n + 1`. -/
abbrev OBSTIdx (n : ℕ) : Type := Fin (n + 2) × Fin (n + 2)

/-- Interval frequency sum `s(i, j) = ∑_{k=i}^{j} p_k`, equal to `0` when `i > j`
(`main.tex:626–628`). -/
@[expose]
def freqSum (p : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc i j, p k

/-- `freqSum p i j = 0` whenever `j < i` (`main.tex:628`). -/
theorem freqSum_of_gt (p : ℕ → ℝ) {i j : ℕ} (h : j < i) : freqSum p i j = 0 := by
  simp [freqSum, Finset.Icc_eq_empty (not_le_of_gt h)]

/-- `freqSum p i i = p i`. -/
theorem freqSum_self (p : ℕ → ℝ) (i : ℕ) : freqSum p i i = p i := by
  simp [freqSum]

/-- Exact identity connecting `freqSum p i j` to `Cslib.Algorithms.Lean.OptimalBST.knuthWeight`
with zero failure weights (`q = 0`) for `1 ≤ i`. -/
theorem freqSum_eq_knuthWeight (p : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) :
    freqSum p i j = knuthWeight p (fun _ => 0) (i - 1) j := by
  simp only [freqSum, knuthWeight, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- Shifted version of `freqSum_eq_knuthWeight` for `i = a + 1`. -/
theorem freqSum_succ_eq_knuthWeight (p : ℕ → ℝ) (a b : ℕ) :
    freqSum p (a + 1) b = knuthWeight p (fun _ => 0) a b := by
  simpa only [Nat.add_sub_cancel] using freqSum_eq_knuthWeight p (by omega : 1 ≤ a + 1)

/-- Safe lookup helper into an `OBSTIdx n` table: returns `G (i, j)` when `i, j < n + 2`,
else `0`. -/
@[expose]
def obstLookup {n : ℕ} (G : OBSTIdx n → ℝ) (i j : ℕ) : ℝ :=
  if hi : i < n + 2 then
    if hj : j < n + 2 then G (⟨i, hi⟩, ⟨j, hj⟩) else 0
  else 0

/-- Monotonicity of `obstLookup` in `G`. -/
theorem obstLookup_mono {n : ℕ} {G₁ G₂ : OBSTIdx n → ℝ} (hle : G₁ ≤ G₂) (i j : ℕ) :
    obstLookup G₁ i j ≤ obstLookup G₂ i j := by
  simp only [obstLookup]
  split_ifs
  · exact hle _
  · exact le_rfl
  · exact le_rfl

/-- Evaluation of `obstLookup` on in-bounds indices. -/
theorem obstLookup_of_lt {n : ℕ} (G : OBSTIdx n → ℝ) {i j : ℕ}
    (hi : i < n + 2) (hj : j < n + 2) :
    obstLookup G i j = G (⟨i, hi⟩, ⟨j, hj⟩) := by
  simp [obstLookup, hi, hj]

/-- Candidate root cost `G[i, k - 1] + s(i, j) + G[k + 1, j]` for root `k` on range `[i, j]`
(`main.tex:642`). -/
@[expose]
def obstRootExpr {n : ℕ} (p : ℕ → ℝ) (G : OBSTIdx n → ℝ) (i j k : ℕ) : ℝ :=
  obstLookup G i (k - 1) + freqSum p i j + obstLookup G (k + 1) j

/-- Monotonicity of `obstRootExpr` in `G`. -/
theorem obstRootExpr_mono {n : ℕ} (p : ℕ → ℝ) {G₁ G₂ : OBSTIdx n → ℝ} (hle : G₁ ≤ G₂)
    (i j k : ℕ) : obstRootExpr p G₁ i j k ≤ obstRootExpr p G₂ i j k :=
  add_le_add (add_le_add (obstLookup_mono hle _ _) le_rfl) (obstLookup_mono hle _ _)

/-- General monotonicity of `Finset.inf'` of `obstRootExpr` over any nonempty root set `S`. -/
theorem inf'_obstRootExpr_mono {n : ℕ} (p : ℕ → ℝ) (i j : ℕ) {S : Finset ℕ} (hS : S.Nonempty) :
    Monotone fun G : OBSTIdx n → ℝ => S.inf' hS (obstRootExpr p G i j) := by
  intro G₁ G₂ hle
  refine Finset.le_inf' hS _ fun k hk => ?_
  exact le_trans (Finset.inf'_le (obstRootExpr p G₁ i j) hk) (obstRootExpr_mono p hle i j k)

end OBSTCore

/-! ### Lemma 5, Literal `i ≤ k < j` Counterexample, and Repaired OBST Optimality -/

section OBSTLemma5

/-- **Literal Lemma 5 constraint (`main.tex:649`)** with the paper's written range `i ≤ k < j`
for all valid intervals `1 ≤ i < j ≤ n` (plus base `p i ≤ G (i, i)` from `main.tex:669`). -/
@[expose]
def obstLitPred (n : ℕ) (p : ℕ → ℝ) (G : OBSTIdx n → ℝ) : Prop :=
  (∀ i : Fin (n + 2), 1 ≤ i.val → i.val ≤ n → p i.val ≤ G (i, i)) ∧
  (∀ (i j : Fin (n + 2)), 1 ≤ i.val → i.val < j.val → j.val ≤ n →
    ∀ hne : (Finset.Ico i.val j.val).Nonempty,
      (Finset.Ico i.val j.val).inf' hne (obstRootExpr p G i.val j.val) ≤ G (i, j))

/-- **Repaired OBST constraint** over the full root range `i ≤ k ≤ j` for all `1 ≤ i ≤ j ≤ n`.
Note that for `i = j`, `Finset.Icc i i = {i}`, which enforces
`G[i, i - 1] + p i + G[i + 1, i] ≤ G[i, i]` and thus `p i ≤ G[i, i]` on `boxLattice T`. -/
@[expose]
def obstPred (n : ℕ) (p : ℕ → ℝ) (G : OBSTIdx n → ℝ) : Prop :=
  ∀ (i j : Fin (n + 2)), 1 ≤ i.val → i.val ≤ j.val → j.val ≤ n →
    ∀ hne : (Finset.Icc i.val j.val).Nonempty,
      (Finset.Icc i.val j.val).inf' hne (obstRootExpr p G i.val j.val) ≤ G (i, j)

/-- **Lemma 5 (literal range `i ≤ k < j`, `main.tex:648–656`)**: `obstLitPred n p` is
lattice-linear on `boxLattice T`. -/
theorem isLatticeLinear_obstLitPred (n : ℕ) (p : ℕ → ℝ) (T : OBSTIdx n → ℝ) :
    IsLatticeLinear (boxLattice T) (obstLitPred n p) := by
  refine isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_iAll fun i => isLatticeLinear_imp_const <| isLatticeLinear_imp_const <|
      isLatticeLinear_const_le (boxLattice T) (i, i) (p i.val)
  · refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun j =>
      isLatticeLinear_imp_const <| isLatticeLinear_imp_const <| isLatticeLinear_imp_const <|
      isLatticeLinear_pAll fun hne => ?_
    exact isLatticeLinear_ge_monotone
      (fun _ _ _ _ hle => inf'_obstRootExpr_mono p i.val j.val hne hle) (i, j)

/-- **Lemma 5 (repaired range `i ≤ k ≤ j`, `main.tex:648–656`)**: `obstPred n p` is
lattice-linear on `boxLattice T`. -/
theorem isLatticeLinear_obstPred (n : ℕ) (p : ℕ → ℝ) (T : OBSTIdx n → ℝ) :
    IsLatticeLinear (boxLattice T) (obstPred n p) := by
  refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun j =>
    isLatticeLinear_imp_const <| isLatticeLinear_imp_const <| isLatticeLinear_imp_const <|
    isLatticeLinear_pAll fun hne => ?_
  exact isLatticeLinear_ge_monotone
    (fun _ _ _ _ hle => inf'_obstRootExpr_mono p i.val j.val hne hle) (i, j)

/-- **Formalization Note Counterexample (`main.tex:642, 674`)**: on `n = 2` keys with strictly
increasing positive frequencies `p 1 = 1`, `p 2 = 2`, every nonnegative vector `G` satisfying
the literal `i ≤ k < j` constraint `obstLitPred 2 p G` has `G (1, 2) ≥ 5`, whereas the optimal
binary search tree (root `2`, left child `1`) has search cost
`optCost (knuthWeight p 0) 0 2 = 4 < 5`. -/
theorem obstLitRecurrence_ne_optCost_counterexample :
    let p : ℕ → ℝ := fun k => if k = 1 then 1 else if k = 2 then 2 else 0
    (∀ G : OBSTIdx 2 → ℝ, (∀ a, 0 ≤ G a) → obstLitPred 2 p G → (5 : ℝ) ≤ G (1, 2)) ∧
    optCost (knuthWeight p (fun _ => 0)) 0 2 = 4 := by
  intro p
  constructor
  · intro G hnonneg ⟨hbase, hstep⟩
    have h22 : (2 : ℝ) ≤ G (2, 2) := by
      have h := hbase ⟨2, by omega⟩ (by decide) (by decide)
      simpa [p] using h
    have hne : (Finset.Ico 1 2).Nonempty := ⟨1, by simp⟩
    have h12 : (Finset.Ico 1 2).inf' hne (obstRootExpr p G 1 2) ≤ G (1, 2) :=
      hstep ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) (by decide) hne
    have hIco : Finset.Ico 1 2 = {1} := by decide
    have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 2 := by simp
    have hle1 : (Finset.Ico 1 2).inf' hne (obstRootExpr p G 1 2) = obstRootExpr p G 1 2 1 := by
      refine le_antisymm (Finset.inf'_le _ h1_mem) (Finset.le_inf' hne _ fun k hk => ?_)
      rw [hIco, Finset.mem_singleton] at hk
      subst hk
      exact le_rfl
    rw [hle1] at h12
    have hs12 : freqSum p 1 2 = 3 := by
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [freqSum, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      norm_num [p]
    have hlook0 : 0 ≤ obstLookup G 1 0 := by
      rw [obstLookup_of_lt G (by omega) (by omega)]
      exact hnonneg _
    have hlook2 : obstLookup G 2 2 = G (2, 2) := obstLookup_of_lt G (by omega) (by omega)
    have hexpr : obstRootExpr p G 1 2 1 = obstLookup G 1 0 + 3 + G (2, 2) := by
      simp only [obstRootExpr, hs12, hlook2]
    linarith
  · have htree2 : IsBST 0 2 (.node 2 (.node 1 .nil .nil) .nil) :=
      .node (by omega) (by omega) (.node (by omega) (by omega) (.nil 0) (.nil 1)) (.nil 2)
    have hcost2 : treeCost (knuthWeight p (fun _ => 0)) 0 2 (.node 2 (.node 1 .nil .nil) .nil) =
        4 := by
      have hw02 : knuthWeight p (fun _ => 0) 0 2 = 3 := by
        rw [← freqSum_eq_knuthWeight p (by omega : 1 ≤ 1)]
        have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
        rw [freqSum, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
        norm_num [p]
      have hw01 : knuthWeight p (fun _ => 0) 0 1 = 1 := by
        rw [← freqSum_eq_knuthWeight p (by omega : 1 ≤ 1), freqSum_self]
        norm_num [p]
      simp only [treeCost, hw02, hw01]
      norm_num
    have hle4 : optCost (knuthWeight p (fun _ => 0)) 0 2 ≤ 4 :=
      hcost2 ▸ optCost_le_treeCost (knuthWeight p (fun _ => 0)) htree2
    have hge4 : (4 : ℝ) ≤ optCost (knuthWeight p (fun _ => 0)) 0 2 := by
      rw [optCost_eq (knuthWeight p (fun _ => 0)) (by omega : 0 < 2)]
      have hw02 : knuthWeight p (fun _ => 0) 0 2 = 3 := by
        rw [← freqSum_eq_knuthWeight p (by omega : 1 ≤ 1)]
        have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
        rw [freqSum, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
        norm_num [p]
      rw [hw02]
      have hinf : (1 : ℝ) ≤ (Finset.Ioc 0 2).inf' (Finset.nonempty_Ioc.2 (by omega))
          (splitCost (knuthWeight p (fun _ => 0)) 0 2) := by
        refine Finset.le_inf' _ _ fun k hk => ?_
        have hk' : k = 1 ∨ k = 2 := by
          rw [Finset.mem_Ioc] at hk; omega
        rcases hk' with rfl | rfl
        · simp only [splitCost, optCost_of_le _ (le_refl 0), zero_add]
          rw [optCost_eq (knuthWeight p (fun _ => 0)) (by omega : 1 < 2)]
          have hw12 : knuthWeight p (fun _ => 0) 1 2 = 2 := by
            rw [← freqSum_eq_knuthWeight p (by omega : 1 ≤ 2), freqSum_self]
            norm_num [p]
          have hsp : (Finset.Ioc 1 2).inf' (Finset.nonempty_Ioc.2 (by omega))
              (splitCost (knuthWeight p (fun _ => 0)) 1 2) = 0 := by
            refine le_antisymm ?_ ?_
            · have h2 : (2 : ℕ) ∈ Finset.Ioc 1 2 := by simp
              have hle := Finset.inf'_le (splitCost (knuthWeight p (fun _ => 0)) 1 2) h2
              rw [splitCost, optCost_of_le _ (by omega), optCost_of_le _ (by omega),
                add_zero] at hle
              exact hle
            · refine Finset.le_inf' _ _ fun m hm => ?_
              have hm2 : m = 2 := by rw [Finset.mem_Ioc] at hm; omega
              subst hm2
              simp [splitCost, optCost_of_le]
          rw [hw12, hsp]; norm_num
        · simp only [splitCost, optCost_of_le _ (le_refl 2), add_zero]
          rw [optCost_eq (knuthWeight p (fun _ => 0)) (by omega : 0 < 1)]
          have hw01 : knuthWeight p (fun _ => 0) 0 1 = 1 := by
            rw [← freqSum_eq_knuthWeight p (by omega : 1 ≤ 1), freqSum_self]
            norm_num [p]
          have hsp : (Finset.Ioc 0 1).inf' (Finset.nonempty_Ioc.2 (by omega))
              (splitCost (knuthWeight p (fun _ => 0)) 0 1) = 0 := by
            refine le_antisymm ?_ ?_
            · have h1 : (1 : ℕ) ∈ Finset.Ioc 0 1 := by simp
              have hle := Finset.inf'_le (splitCost (knuthWeight p (fun _ => 0)) 0 1) h1
              rw [splitCost, optCost_of_le _ (by omega), optCost_of_le _ (by omega),
                add_zero] at hle
              exact hle
            · refine Finset.le_inf' _ _ fun m hm => ?_
              have hm1 : m = 1 := by rw [Finset.mem_Ioc] at hm; omega
              subst hm1
              simp [splitCost, optCost_of_le]
          rw [hw01, hsp]; norm_num
      linarith
    linarith

/-- Optimal OBST table built directly from `Cslib.Algorithms.Lean.OptimalBST.optCost`. -/
noncomputable def obstOptTable (n : ℕ) (p : ℕ → ℝ) (idx : OBSTIdx n) : ℝ :=
  if 1 ≤ idx.1.val ∧ idx.1.val ≤ idx.2.val ∧ idx.2.val ≤ n then
    optCost (knuthWeight p (fun _ => 0)) (idx.1.val - 1) idx.2.val
  else 0

private theorem optCost_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (a b : ℕ) :
    0 ≤ optCost (knuthWeight p (fun _ => 0)) a b := by
  by_cases hab : a ≤ b
  · rw [← treeCost_optTree (knuthWeight p (fun _ => 0)) hab,
      treeCost_knuthWeight p (fun _ => 0) (isBST_optTree _ hab)]
    simp only [smul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonneg fun k _ => nsmul_nonneg (hp k) _
  · rw [optCost_of_le _ (le_of_not_ge hab)]

private theorem obstLookup_mkTable {n : ℕ} (G : OBSTIdx n → ℝ) (f : ℕ → ℕ → ℝ)
    (hG : ∀ a : OBSTIdx n, G a =
      if 1 ≤ a.1.val ∧ a.1.val ≤ a.2.val ∧ a.2.val ≤ n then f a.1.val a.2.val else 0)
    (hf : ∀ a b, 1 ≤ a → b < a → f a b = 0)
    {i j : Fin (n + 2)} (hi : 1 ≤ i.val) (hj : j.val ≤ n) {k : ℕ} (hkb : i.val ≤ k ∧ k ≤ j.val) :
    obstLookup G i.val (k - 1) = f i.val (k - 1) ∧
      obstLookup G (k + 1) j.val = f (k + 1) j.val := by
  refine ⟨?_, ?_⟩
  · rw [obstLookup_of_lt _ i.isLt (by omega), hG]
    dsimp only
    by_cases h : i.val ≤ k - 1
    · rw [ite_eq_left ⟨hi, h, by omega⟩]
    · rw [ite_eq_right (fun h' => h h'.2.1), hf _ _ hi (by omega)]
  · rw [obstLookup_of_lt _ (by omega) j.isLt, hG]
    dsimp only
    by_cases h : k + 1 ≤ j.val
    · rw [ite_eq_left ⟨by omega, h, hj⟩]
    · rw [ite_eq_right (fun h' => h h'.2.1), hf _ _ (by omega) (by omega)]

private theorem obstRootExpr_le_of_ih {n : ℕ} (p : ℕ → ℝ) (G H : OBSTIdx n → ℝ)
    (hG0 : ∀ i j : Fin (n + 2), ¬ (1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n) → G (i, j) = 0)
    (hH0 : ∀ x, 0 ≤ H x)
    {a b : Fin (n + 2)} (ha : 1 ≤ a.val) (hb : b.val ≤ n) {k : ℕ} (hkb : a.val ≤ k ∧ k ≤ b.val)
    (ih : ∀ a' b' : Fin (n + 2), 1 ≤ a'.val → a'.val ≤ b'.val → b'.val ≤ n →
      b'.val - a'.val < b.val - a.val → G (a', b') ≤ H (a', b')) :
    obstRootExpr p G a.val b.val k ≤ obstRootExpr p H a.val b.val k := by
  simp only [obstRootExpr]
  have hL : obstLookup G a.val (k - 1) ≤ obstLookup H a.val (k - 1) := by
    rw [obstLookup_of_lt _ a.isLt (by omega), obstLookup_of_lt _ a.isLt (by omega)]
    by_cases h : a.val ≤ k - 1
    · exact ih a ⟨k - 1, by omega⟩ ha h (by dsimp; omega) (by dsimp; omega)
    · rw [hG0 _ _ (fun h' => h h'.2.1)]; exact hH0 _
  have hR : obstLookup G (k + 1) b.val ≤ obstLookup H (k + 1) b.val := by
    rw [obstLookup_of_lt _ (by omega) b.isLt, obstLookup_of_lt _ (by omega) b.isLt]
    by_cases h : k + 1 ≤ b.val
    · exact ih ⟨k + 1, by omega⟩ b (by dsimp; omega) h hb (by dsimp; omega)
    · rw [hG0 _ _ (fun h' => h h'.2.1)]; exact hH0 _
  linarith

/-- Exact recurrence identity of `obstOptTable` matching `obstRootExpr`. -/
theorem obstOptTable_eq_inf' (n : ℕ) (p : ℕ → ℝ) {i j : Fin (n + 2)}
    (hi : 1 ≤ i.val) (hij : i.val ≤ j.val) (hj : j.val ≤ n)
    (hne : (Finset.Icc i.val j.val).Nonempty) :
    obstOptTable n p (i, j) =
      (Finset.Icc i.val j.val).inf' hne (obstRootExpr p (obstOptTable n p) i.val j.val) := by
  rw [obstOptTable, ite_eq_left ⟨hi, hij, hj⟩]
  dsimp only
  rw [optCost_eq (knuthWeight p (fun _ => 0)) (by omega), ← freqSum_eq_knuthWeight p hi]
  have hset : Finset.Ioc (i.val - 1) j.val = Finset.Icc i.val j.val := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hterm : ∀ k ∈ Finset.Icc i.val j.val,
      obstRootExpr p (obstOptTable n p) i.val j.val k =
        splitCost (knuthWeight p (fun _ => 0)) (i.val - 1) j.val k + freqSum p i.val j.val := by
    intro k hk
    have hLR := obstLookup_mkTable (obstOptTable n p)
      (fun a b => optCost (knuthWeight p (fun _ => 0)) (a - 1) b) (fun _ => rfl)
      (fun a b ha hlt => optCost_of_le _ (by omega)) hi hj (Finset.mem_Icc.mp hk)
    simp only [obstRootExpr, splitCost, hLR.1, hLR.2, Nat.add_sub_cancel]
    exact add_right_comm _ _ _
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hne _ fun k hk => ?_
    have hle := Finset.inf'_le (splitCost (knuthWeight p (fun _ => 0)) (i.val - 1) j.val)
      (hset ▸ hk)
    rw [hterm k hk]; linarith
  · obtain ⟨k, hk_ioc, hkeq⟩ :=
      Finset.exists_mem_eq_inf' (Finset.nonempty_Ioc.2 (show i.val - 1 < j.val by omega))
        (splitCost (knuthWeight p (fun _ => 0)) (i.val - 1) j.val)
    have hle := Finset.inf'_le (obstRootExpr p (obstOptTable n p) i.val j.val) (hset ▸ hk_ioc)
    rw [hterm k (hset ▸ hk_ioc)] at hle; rw [hkeq]; linarith

/-- **Exact optimality of the repaired OBST LLP predicate**: whenever `p ≥ 0` and `T` dominates
`obstOptTable n p`, `obstOptTable n p` is the unique least feasible vector of `obstPred n p` in
`boxLattice T`, and its `(1, n)` entry equals the minimum weighted search cost over all
`Cslib.Algorithms.Lean.OptimalBST.IsBST 0 n t`. -/
theorem isLeast_obstPred_eq_optCost (n : ℕ) {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {T : OBSTIdx n → ℝ} (hT : ∀ a, obstOptTable n p a ≤ T a) :
    IsLeast {H ∈ boxLattice T | obstPred n p H} (obstOptTable n p) := by
  refine ⟨⟨⟨fun a => by
    simp only [obstOptTable]; split_ifs <;> [exact optCost_nonneg hp _ _; exact le_rfl], hT⟩,
    fun i j hi hij hj hne => (obstOptTable_eq_inf' n p hi hij hj hne).symm.le⟩, ?_⟩
  rintro H ⟨hHbox, hHpred⟩ ⟨i, j⟩
  by_cases hcond : 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n
  · have hgen : ∀ (d : ℕ) (a b : Fin (n + 2)),
        1 ≤ a.val → a.val ≤ b.val → b.val ≤ n → b.val - a.val = d →
        obstOptTable n p (a, b) ≤ H (a, b) := by
      intro d; induction d using Nat.strong_induction_on with | _ d ih =>
      intro a b ha hab hb hdiff
      have hne : (Finset.Icc a.val b.val).Nonempty := ⟨a.val, Finset.left_mem_Icc.mpr hab⟩
      rw [obstOptTable_eq_inf' n p ha hab hb hne]
      refine le_trans (Finset.le_inf' hne _ fun k hk => le_trans (Finset.inf'_le _ hk) ?_)
        (hHpred a b ha hab hb hne)
      exact obstRootExpr_le_of_ih p _ H
        (fun i' j' h => by rw [obstOptTable, ite_eq_right h])
        hHbox.1 ha hb (Finset.mem_Icc.mp hk)
        fun a' b' ha' hab' hb' _ => ih (b'.val - a'.val) (by omega) a' b' ha' hab' hb' rfl
    exact hgen (j.val - i.val) i j hcond.1 hcond.2.1 hcond.2.2 rfl
  · rw [obstOptTable, ite_eq_right hcond]; exact hHbox.1 _

end OBSTLemma5

/-! ### Algorithm 4 (`LLP-OptimalBinarySearchTree`) & Lemma 6 (`main.tex:664–706`) -/

section OBSTLemma6

/-- Register address space for the CREW read-write parallel OBST algorithm:
`table i j` stores `G[i, j]` as `WithTop ℝ` and `scratch idx t` stores reduction-tree slots for
the diagonal entry starting at `i = idx + 1`. -/
inductive OBSTAddr (n L : ℕ)
  | table (i j : Fin (n + 2))
  | scratch (idx : Fin n) (t : Fin (2 ^ L))
  deriving DecidableEq

/-- Initial memory for the CREW OBST algorithm: all table entries start at `0` (as `some 0`) and
scratch slots start at `⊤`. -/
@[expose]
def obstInitMem (n L : ℕ) : OBSTAddr n L → WithTop ℝ
  | OBSTAddr.table _ _ => (0 : ℝ)
  | OBSTAddr.scratch _ _ => ⊤

/-- Step 1 of diagonal `d` (`0 ≤ d < n`) in Algorithm 4: processor `(idx, t)` evaluates candidate
root `k = (idx + 1) + t` for interval `[idx + 1, idx + 1 + d]` by reading `table (i, k - 1)` and
`table (k + 1, j)` (two atomic reads) and writing `G[i, k - 1] + s(i, j) + G[k + 1, j]` into
`scratch idx t` (or `⊤` when `t > d` or `j > n`). -/
@[expose]
def obstLoadStep (n L : ℕ) (p : ℕ → ℝ) (d : ℕ) :
    CREWStep (Fin n × Fin (2 ^ L)) (OBSTAddr n L) (WithTop ℝ) where
  read1 proc :=
    let i := proc.1.val + 1
    let k := i + proc.2.val
    if h : k - 1 < n + 2 then OBSTAddr.table ⟨i, by omega⟩ ⟨k - 1, h⟩
    else OBSTAddr.table ⟨0, by omega⟩ ⟨0, by omega⟩
  read2 proc :=
    let i := proc.1.val + 1
    let j := i + d
    let k := i + proc.2.val
    if h : k + 1 < n + 2 ∧ j < n + 2 then OBSTAddr.table ⟨k + 1, h.1⟩ ⟨j, h.2⟩
    else OBSTAddr.table ⟨0, by omega⟩ ⟨0, by omega⟩
  writeAddr proc _ _ := some (OBSTAddr.scratch proc.1 proc.2)
  writeVal proc v1 v2 :=
    let i := proc.1.val + 1
    let j := i + d
    if proc.2.val ≤ d ∧ j ≤ n then
      v1 + ((freqSum p i j : ℝ) : WithTop ℝ) + v2
    else ⊤

/-- Final write step of diagonal `d`: processor `(idx, 0)` reads the reduced minimum at
`scratch idx 0` and writes it to `table (idx + 1, idx + 1 + d)` whenever `idx + 1 + d ≤ n`. -/
@[expose]
def obstWriteStep (n L : ℕ) (d : ℕ) :
    CREWStep (Fin n × Fin (2 ^ L)) (OBSTAddr n L) (WithTop ℝ) where
  read1 proc := OBSTAddr.scratch proc.1 ⟨0, Nat.two_pow_pos L⟩
  read2 proc := OBSTAddr.scratch proc.1 ⟨0, Nat.two_pow_pos L⟩
  writeAddr proc _ _ :=
    let i := proc.1.val + 1
    let j := i + d
    if h : proc.2.val = 0 ∧ j ≤ n then
      some (OBSTAddr.table ⟨i, by omega⟩ ⟨j, by omega⟩)
    else none
  writeVal _ v1 _ := v1

/-- One diagonal round `d` (`0 ≤ d < n`) of Algorithm 4 (`Nat.clog 2 n + 2` CREW steps). -/
@[expose]
def obstCREWRound (n L : ℕ) (p : ℕ → ℝ) (d : ℕ) :
    List (CREWStep (Fin n × Fin (2 ^ L)) (OBSTAddr n L) (WithTop ℝ)) :=
  obstLoadStep n L p d ::
    batchedReduceSteps L (OBSTAddr.scratch (n := n) (L := L)) min ++
    [obstWriteStep n L d]

/-- Complete `n`-diagonal CREW read-write parallel program for Optimal Binary Search Tree
(`n * (Nat.clog 2 n + 2)` parallel steps, `O(n log n)`). -/
@[expose]
def obstCREWProgram (n : ℕ) (p : ℕ → ℝ) :
    CREWProgram (Fin n × Fin (2 ^ Nat.clog 2 n)) (OBSTAddr n (Nat.clog 2 n)) (WithTop ℝ) where
  steps := ((List.finRange n).map fun d => obstCREWRound n (Nat.clog 2 n) p d.val).flatten

private theorem withTop_min_assoc (a b c : WithTop ℝ) : min (min a b) c = min a (min b c) :=
  min_assoc a b c

private theorem withTop_min_comm (a b : WithTop ℝ) : min a b = min b a :=
  min_comm a b

private theorem withTop_min_lid (a : WithTop ℝ) : min (⊤ : WithTop ℝ) a = a :=
  min_eq_right le_top

private theorem withTop_min_rid (a : WithTop ℝ) : min a (⊤ : WithTop ℝ) = a :=
  min_eq_left le_top

private theorem obstTable_ite_eq_obstLookup {n d : ℕ} (p : ℕ → ℝ) {a b : Fin (n + 2)}
    (ha : 1 ≤ a.val) (hb : b.val ≤ n) (hlt : a.val ≤ b.val → b.val - a.val < d) :
    (if 1 ≤ a.val ∧ a.val ≤ b.val ∧ b.val ≤ n ∧ b.val - a.val < d then
      (obstOptTable n p (a, b) : WithTop ℝ) else ((0 : ℝ) : WithTop ℝ)) =
    ((obstLookup (obstOptTable n p) a.val b.val : ℝ) : WithTop ℝ) := by
  rw [obstLookup_of_lt _ a.isLt b.isLt]
  by_cases h : a.val ≤ b.val
  · rw [ite_eq_left ⟨ha, h, hb, hlt h⟩]
  · have hnot : ¬ (1 ≤ a.val ∧ a.val ≤ b.val ∧ b.val ≤ n) := fun x => h x.2.1
    rw [ite_eq_right (fun (x : 1 ≤ a.val ∧ a.val ≤ b.val ∧ b.val ≤ n ∧ b.val - a.val < d) =>
      h x.2.1)]
    dsimp only [obstOptTable]
    rw [ite_eq_right hnot]

private theorem obstCREWRound_spec (n L : ℕ) (hL : n ≤ 2 ^ L) (p : ℕ → ℝ)
    (d : ℕ) (hd : d < n) (mem : OBSTAddr n L → WithTop ℝ)
    (hprev : ∀ (i j : Fin (n + 2)),
      mem (OBSTAddr.table i j) =
        if 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < d then
          (obstOptTable n p (i, j) : WithTop ℝ)
        else (0 : ℝ)) :
    ValidCREWExecution (obstCREWRound n L p d) mem ∧
    (∀ (i j : Fin (n + 2)),
      execSteps (obstCREWRound n L p d) mem (OBSTAddr.table i j) =
        if 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < d + 1 then
          (obstOptTable n p (i, j) : WithTop ℝ)
        else (0 : ℝ)) := by
  let sLoad := obstLoadStep n L p d
  let sRed := batchedReduceSteps L (OBSTAddr.scratch (n := n) (L := L)) (min : WithTop ℝ → _ → _)
  let sWrite := obstWriteStep n L d
  have hload_ex : sLoad.ExclusiveWrites mem := by
    intro p₁ p₂ a h₁ h₂
    simp only [sLoad, obstLoadStep] at h₁ h₂
    injection h₁ with ha₁
    injection h₂ with ha₂
    have heq : OBSTAddr.scratch p₁.1 p₁.2 = OBSTAddr.scratch p₂.1 p₂.2 := ha₁.trans ha₂.symm
    injection heq with h1 h2
    exact Prod.ext h1 h2
  let mem₁ := sLoad.exec mem
  have hmem₁_tab : ∀ i j, mem₁ (OBSTAddr.table i j) = mem (OBSTAddr.table i j) := fun i j =>
    sLoad.exec_no_write fun proc hp => by simp [sLoad, obstLoadStep] at hp
  have hmem₁_sc : ∀ (idx : Fin n) (t : Fin (2 ^ L)),
      mem₁ (OBSTAddr.scratch idx t) =
        if t.val ≤ d ∧ idx.val + 1 + d ≤ n then
          (obstRootExpr p (obstOptTable n p) (idx.val + 1) (idx.val + 1 + d)
            (idx.val + 1 + t.val) : WithTop ℝ)
        else ⊤ := by
    intro idx t
    have hw : sLoad.writeAddr (idx, t) (mem (sLoad.read1 (idx, t))) (mem (sLoad.read2 (idx, t))) =
        some (OBSTAddr.scratch idx t) := rfl
    dsimp only [mem₁]
    rw [sLoad.exec_write hload_ex hw]
    simp only [sLoad, obstLoadStep]
    by_cases hcond : t.val ≤ d ∧ idx.val + 1 + d ≤ n
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      obtain ⟨htd, hjn⟩ := hcond
      have h1 : idx.val + 1 + t.val - 1 < n + 2 := by omega
      have h2 : idx.val + 1 + t.val + 1 < n + 2 ∧ idx.val + 1 + d < n + 2 := ⟨by omega, by omega⟩
      rw [dite_eq_left h1, dite_eq_left h2, hprev, hprev,
        obstTable_ite_eq_obstLookup (d := d) p (a := ⟨idx.val + 1, by omega⟩)
          (b := ⟨idx.val + 1 + t.val - 1, h1⟩) (by dsimp; omega) (by dsimp; omega)
          (fun hle => by dsimp at hle ⊢; omega),
        obstTable_ite_eq_obstLookup (d := d) p (a := ⟨idx.val + 1 + t.val + 1, h2.1⟩)
          (b := ⟨idx.val + 1 + d, h2.2⟩) (by dsimp; omega) (by dsimp; omega)
          (fun hle => by dsimp at hle ⊢; omega)]
      simp only [obstRootExpr, WithTop.coe_add]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  have hslot_inj :
      Function.Injective (fun p : Fin n × Fin (2 ^ L) => OBSTAddr.scratch p.1 p.2) := by
    intro p₁ p₂ h
    injection h with h1 h2
    exact Prod.ext h1 h2
  obtain ⟨hred_val, hred_root, hred_other⟩ :=
    batchedReduceSteps_spec L (OBSTAddr.scratch (n := n) (L := L)) hslot_inj
      (min : WithTop ℝ → _ → _) ⊤ withTop_min_assoc withTop_min_comm
      withTop_min_lid withTop_min_rid mem₁
  let mem₂ := execSteps sRed mem₁
  have hmem₂_tab : ∀ i j, mem₂ (OBSTAddr.table i j) = mem (OBSTAddr.table i j) := fun i j => by
    dsimp only [mem₂, sRed]
    rw [hred_other _ (fun _ _ h => by cases h), hmem₁_tab i j]
  have hmem₂_root : ∀ (idx : Fin n) (hjn : idx.val + 1 + d ≤ n),
      mem₂ (OBSTAddr.scratch idx ⟨0, Nat.two_pow_pos L⟩) =
        (obstOptTable n p (⟨idx.val + 1, by omega⟩, ⟨idx.val + 1 + d, by omega⟩) : WithTop ℝ) := by
    intro idx hjn
    dsimp only [mem₂, sRed]
    have hd1_le : d + 1 ≤ 2 ^ L := le_trans (Nat.succ_le_of_lt hd) hL
    rw [hred_root idx, finFold_pad withTop_min_assoc withTop_min_rid hd1_le _
      (fun t ht => by
        rw [hmem₁_sc idx t, ite_eq_right (fun h => by omega)]),
      finFold_min_eq_inf]
    have hne : (Finset.Icc (idx.val + 1) (idx.val + 1 + d)).Nonempty :=
      ⟨idx.val + 1, Finset.left_mem_Icc.mpr (by omega)⟩
    have hopt := obstOptTable_eq_inf' n p (i := ⟨idx.val + 1, by omega⟩)
      (j := ⟨idx.val + 1 + d, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; exact hjn) hne
    rw [hopt]
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hne
        (obstRootExpr p (obstOptTable n p) (idx.val + 1) (idx.val + 1 + d))
      rw [hkeq]
      have hkb := Finset.mem_Icc.mp hk
      let t : Fin (d + 1) := ⟨k - (idx.val + 1), by omega⟩
      have hle := Finset.inf_le (f := fun t : Fin (d + 1) =>
        mem₁ (OBSTAddr.scratch idx ⟨t.val, lt_of_lt_of_le t.isLt hd1_le⟩)) (Finset.mem_univ t)
      have hval : mem₁ (OBSTAddr.scratch idx ⟨t.val, lt_of_lt_of_le t.isLt hd1_le⟩) =
          (obstRootExpr p (obstOptTable n p) (idx.val + 1) (idx.val + 1 + d) k : WithTop ℝ) := by
        have ht_le : t.val ≤ d := Nat.le_of_lt_succ t.isLt
        rw [hmem₁_sc idx ⟨t.val, lt_of_lt_of_le t.isLt hd1_le⟩, ite_eq_left ⟨ht_le, hjn⟩]
        have hk_eq : idx.val + 1 + t.val = k := by simp only [t]; omega
        rw [hk_eq]
      exact hval ▸ hle
    · refine Finset.le_inf fun t _ => ?_
      have ht_le : t.val ≤ d := Nat.le_of_lt_succ t.isLt
      rw [hmem₁_sc idx ⟨t.val, lt_of_lt_of_le t.isLt hd1_le⟩, ite_eq_left ⟨ht_le, hjn⟩]
      exact WithTop.coe_le_coe.mpr
        (Finset.inf'_le (obstRootExpr p (obstOptTable n p) (idx.val + 1) (idx.val + 1 + d))
          (Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩))
  have hwrite_ex : sWrite.ExclusiveWrites mem₂ := by
    intro p₁ p₂ a h₁ h₂
    simp only [sWrite, obstWriteStep] at h₁ h₂
    split_ifs at h₁ h₂ with hc₁ hc₂
    injection h₁ with ha₁
    injection h₂ with ha₂
    have heq : OBSTAddr.table (n := n) (L := L) ⟨p₁.1.val + 1, by omega⟩
        ⟨p₁.1.val + 1 + d, by omega⟩ =
        OBSTAddr.table ⟨p₂.1.val + 1, by omega⟩ ⟨p₂.1.val + 1 + d, by omega⟩ :=
      ha₁.trans ha₂.symm
    injection heq with h1 _
    have hval1 : p₁.1.val + 1 = p₂.1.val + 1 := congrArg Fin.val h1
    have hp1 : p₁.1 = p₂.1 := Fin.ext (by omega)
    exact Prod.ext hp1 (Fin.ext (hc₁.1.trans hc₂.1.symm))
  let mem₃ := sWrite.exec mem₂
  have hmem₃_tab : ∀ (i j : Fin (n + 2)),
      mem₃ (OBSTAddr.table i j) =
        if 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < d + 1 then
          (obstOptTable n p (i, j) : WithTop ℝ)
        else (0 : ℝ) := by
    intro i j
    dsimp only [mem₃]
    by_cases hdiag : 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val = d
    · obtain ⟨hi, hij, hj, hdiff⟩ := hdiag
      have hcond : 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < d + 1 :=
        ⟨hi, hij, hj, by omega⟩
      rw [ite_eq_left hcond]
      let idx : Fin n := ⟨i.val - 1, by omega⟩
      let proc : Fin n × Fin (2 ^ L) := (idx, ⟨0, Nat.two_pow_pos L⟩)
      have hpc : proc.2.val = 0 ∧ idx.val + 1 + d ≤ n := ⟨rfl, by simp only [idx]; omega⟩
      have hi_eq : (⟨idx.val + 1, by omega⟩ : Fin (n + 2)) = i :=
        Fin.ext (by simp only [idx]; omega)
      have hj_eq : (⟨idx.val + 1 + d, by omega⟩ : Fin (n + 2)) = j :=
        Fin.ext (by simp only [idx]; omega)
      have hw : sWrite.writeAddr proc (mem₂ (sWrite.read1 proc)) (mem₂ (sWrite.read2 proc)) =
          some (OBSTAddr.table i j) := by
        change (if h : proc.2.val = 0 ∧ idx.val + 1 + d ≤ n then
          some (OBSTAddr.table ⟨idx.val + 1, by omega⟩ ⟨idx.val + 1 + d, by omega⟩)
        else none) = some (OBSTAddr.table i j)
        rw [dite_eq_left hpc, hi_eq, hj_eq]
      rw [sWrite.exec_write hwrite_ex hw]
      simp only [sWrite, obstWriteStep, proc, hmem₂_root idx hpc.2, hi_eq, hj_eq]
    · have hnw : ∀ proc,
          sWrite.writeAddr proc (mem₂ (sWrite.read1 proc)) (mem₂ (sWrite.read2 proc)) ≠
            some (OBSTAddr.table i j) := by
        intro proc hp
        simp only [sWrite, obstWriteStep] at hp
        split_ifs at hp with hpc
        injection hp with ha
        injection ha with h1 h2
        have hv1 : proc.1.val + 1 = i.val := congrArg Fin.val h1
        have hv2 : proc.1.val + 1 + d = j.val := congrArg Fin.val h2
        exact hdiag ⟨by omega, by omega, by omega, by omega⟩
      rw [sWrite.exec_no_write hnw, hmem₂_tab i j, hprev i j]
      by_cases hlt : 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < d
      · rw [ite_eq_left hlt, ite_eq_left ⟨hlt.1, hlt.2.1, hlt.2.2.1, by omega⟩]
      · have hnot1 : ¬ (1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < d + 1) := by
          intro h
          by_cases heq : j.val - i.val = d
          · exact hdiag ⟨h.1, h.2.1, h.2.2.1, heq⟩
          · exact hlt ⟨h.1, h.2.1, h.2.2.1, by omega⟩
        rw [ite_eq_right hlt, ite_eq_right hnot1]
  have hround_eq : obstCREWRound n L p d = [sLoad] ++ sRed ++ [sWrite] := rfl
  have hexec_eq : execSteps (obstCREWRound n L p d) mem = mem₃ := by
    rw [hround_eq, execSteps_append, execSteps_append]
    simp only [execSteps_cons, execSteps_nil]
    rfl
  refine ⟨?_, fun i j => hexec_eq ▸ hmem₃_tab i j⟩
  rw [hround_eq]
  refine validCREWExecution_append
    (validCREWExecution_append
      ((validCREWExecution_cons_iff _ _ _).mpr ⟨hload_ex, validCREWExecution_nil _⟩) ?_) ?_
  · simpa only [execSteps_cons, execSteps_nil] using hred_val
  · simp only [execSteps_append, execSteps_cons, execSteps_nil]
    exact (validCREWExecution_cons_iff _ _ _).mpr ⟨hwrite_ex, validCREWExecution_nil _⟩

/-- **Lemma 6 (`main.tex:704–706`)**: there exists a CREW parallel algorithm using strictly
read-write atomicity (`ValidCREWExecution`) that solves the Optimal Binary Search Tree problem
on `n` keys in exactly `n * (Nat.clog 2 n + 2)` parallel time (`O(n log n)`), computing
`Cslib.Algorithms.Lean.OptimalBST.optCost (knuthWeight p 0) 0 n` at register `(1, n)`. -/
theorem exists_parallel_obst_rw_algorithm (n : ℕ) (p : ℕ → ℝ) :
    let prog := obstCREWProgram n p
    let init := obstInitMem n (Nat.clog 2 n)
    ValidCREWExecution prog.steps init ∧
    prog.parallelTime = n * (Nat.clog 2 n + 2) ∧
    (1 ≤ n →
      prog.run init (OBSTAddr.table ⟨1, by omega⟩ ⟨n, by omega⟩) =
        ((optCost (knuthWeight p (fun _ => 0)) 0 n : ℝ) : WithTop ℝ)) := by
  intro prog init
  have hL : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
  have hpref : ∀ m : ℕ, m ≤ n →
      let steps := ((List.finRange m).map fun d =>
        obstCREWRound n (Nat.clog 2 n) p d.val).flatten
      ValidCREWExecution steps init ∧
      (∀ (i j : Fin (n + 2)),
        execSteps steps init (OBSTAddr.table i j) =
          if 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < m then
            (obstOptTable n p (i, j) : WithTop ℝ)
          else (0 : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.finRange_zero, List.map_nil, List.flatten_nil, validCREWExecution_nil,
        execSteps_nil]
      refine ⟨trivial, fun i j => ?_⟩
      have hfalse : ¬ (1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n ∧ j.val - i.val < 0) := by omega
      rw [ite_eq_right hfalse]
      rfl
    | succ m ih =>
      intro hm
      have hsplit :
          ((List.finRange (m + 1)).map fun d => obstCREWRound n (Nat.clog 2 n) p d.val).flatten =
          ((List.finRange m).map fun d => obstCREWRound n (Nat.clog 2 n) p d.val).flatten ++
            obstCREWRound n (Nat.clog 2 n) p m := by
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.map_map]
        rfl
      rw [hsplit]
      obtain ⟨hval, htab⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hr_val, hr_tab⟩ := obstCREWRound_spec n (Nat.clog 2 n) hL p m (Nat.lt_of_succ_le hm)
        (execSteps ((List.finRange m).map fun d => obstCREWRound n (Nat.clog 2 n) p d.val).flatten
          init) htab
      refine ⟨validCREWExecution_append hval hr_val, fun i j => ?_⟩
      rw [execSteps_append, hr_tab i j]
  obtain ⟨hval, htab⟩ := hpref n le_rfl
  refine ⟨hval, ?_, fun hn => ?_⟩
  · have hlen :
        (((List.finRange n).map fun d =>
          obstCREWRound n (Nat.clog 2 n) p d.val).flatten).length =
        n * (Nat.clog 2 n + 2) := by
      rw [List.length_flatten, List.map_map]
      have hconst : ((List.finRange n).map (List.length ∘ fun d : Fin n =>
          obstCREWRound n (Nat.clog 2 n) p d.val)) =
          List.replicate n (Nat.clog 2 n + 2) := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate, obstCREWRound,
            List.length_append, List.length_cons, List.length_nil, batchedReduceSteps_length]
      rw [hconst, List.sum_replicate, smul_eq_mul]
    exact hlen
  · rw [CREWProgram.run_eq]
    dsimp only [prog, obstCREWProgram]
    rw [htab ⟨1, by omega⟩ ⟨n, by omega⟩]
    have hcond : 1 ≤ 1 ∧ 1 ≤ n ∧ n ≤ n ∧ n - 1 < n := ⟨le_rfl, hn, le_rfl, by omega⟩
    rw [ite_eq_left hcond]
    have hcond' : 1 ≤ 1 ∧ 1 ≤ n ∧ n ≤ n := ⟨le_rfl, hn, le_rfl⟩
    simp only [obstOptTable, ite_eq_left hcond', Nat.sub_self]

end OBSTLemma6

/-! ### Lemma 7: Constrained OBST Predicates (`main.tex:709–725`) -/

section OBSTLemma7

/-- Combinatorial tree predicate for Lemma 7(1) (`main.tex:712`): key `x` is not a parent for any
key (if `x` appears at a node, both its left and right children are empty). -/
@[expose]
def KeyNotParent (x : ℕ) : BinaryTree ℕ → Prop
  | .nil => True
  | .node k l r => (k = x → l = .nil ∧ r = .nil) ∧ KeyNotParent x l ∧ KeyNotParent x r

/-- For any interval `[i, j]` with `i < j`, `(Finset.Icc i j).erase x` is nonempty. -/
theorem erase_Icc_nonempty {i j : ℕ} (hij : i < j) (x : ℕ) :
    ((Finset.Icc i j).erase x).Nonempty := by
  by_cases hix : i = x
  · exact ⟨j, Finset.mem_erase.mpr ⟨by omega, Finset.right_mem_Icc.mpr (le_of_lt hij)⟩⟩
  · exact ⟨i, Finset.mem_erase.mpr ⟨hix, Finset.left_mem_Icc.mpr (le_of_lt hij)⟩⟩

/-- **Lemma 7(1) predicate (`main.tex:712, 719`)**: key `x` cannot be chosen as the root of any
multi-key interval `[i, j]` (`i < j`), while single-key intervals `[i, i]` have cost `≥ p i`. -/
@[expose]
def obstNoParentPred (n : ℕ) (p : ℕ → ℝ) (x : ℕ) (G : OBSTIdx n → ℝ) : Prop :=
  (∀ i : Fin (n + 2), 1 ≤ i.val → i.val ≤ n → p i.val ≤ G (i, i)) ∧
  (∀ (i j : Fin (n + 2)), 1 ≤ i.val → i.val < j.val → j.val ≤ n →
    ∀ hne : ((Finset.Icc i.val j.val).erase x).Nonempty,
      ((Finset.Icc i.val j.val).erase x).inf' hne (obstRootExpr p G i.val j.val) ≤ G (i, j))

/-- **Lemma 7(1) (`main.tex:712, 718–720`)**: `obstNoParentPred n p x` is lattice-linear. -/
theorem isLatticeLinear_obstNoParentPred (n : ℕ) (p : ℕ → ℝ) (x : ℕ) (T : OBSTIdx n → ℝ) :
    IsLatticeLinear (boxLattice T) (obstNoParentPred n p x) := by
  refine isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_iAll fun i => isLatticeLinear_imp_const <| isLatticeLinear_imp_const <|
      isLatticeLinear_const_le (boxLattice T) (i, i) (p i.val)
  · refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun j =>
      isLatticeLinear_imp_const <| isLatticeLinear_imp_const <| isLatticeLinear_imp_const <|
      isLatticeLinear_pAll fun hne => ?_
    exact isLatticeLinear_ge_monotone
      (fun _ _ _ _ hle => inf'_obstRootExpr_mono p i.val j.val hne hle) (i, j)

/-- Fuel-based DP cost for OBSTs where key `x` is not a parent of any key. -/
noncomputable def obstNoParentCostAux (p : ℕ → ℝ) (x : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = j then p i else 0
  | f + 1, i, j =>
    if hlt : i < j then
      ((Finset.Icc i j).erase x).inf' (erase_Icc_nonempty hlt x) fun k =>
        obstNoParentCostAux p x f i (k - 1) + freqSum p i j +
          obstNoParentCostAux p x f (k + 1) j
    else if i = j then p i else 0

/-- Optimal cost of a BST on keys `i, ..., j` (`1 ≤ i ≤ j`) where key `x` is not a parent. -/
noncomputable def obstNoParentOpt (p : ℕ → ℝ) (x : ℕ) (i j : ℕ) : ℝ :=
  obstNoParentCostAux p x (j - i) i j

private theorem obstNoParentCostAux_eq (p : ℕ → ℝ) (x : ℕ) {f g i j : ℕ}
    (hf : j - i ≤ f) (hg : j - i ≤ g) :
    obstNoParentCostAux p x f i j = obstNoParentCostAux p x g i j := by
  induction f generalizing g i j with
  | zero =>
    cases g with
    | zero => rfl
    | succ g =>
      have hnot : ¬ i < j := by omega
      simp only [obstNoParentCostAux, dite_eq_right hnot]
  | succ f ih =>
    cases g with
    | zero =>
      have hnot : ¬ i < j := by omega
      simp only [obstNoParentCostAux, dite_eq_right hnot]
    | succ g =>
      simp only [obstNoParentCostAux]
      split_ifs with hlt
      · refine Finset.inf'_congr _ rfl fun k hk => ?_
        have hkb := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
        rw [ih (g := g) (by omega) (by omega), ih (g := g) (by omega) (by omega)]
      · rfl
      · rfl

private theorem obstNoParentOpt_of_gt (p : ℕ → ℝ) (x : ℕ) {i j : ℕ} (h : j < i) :
    obstNoParentOpt p x i j = 0 := by
  rw [obstNoParentOpt, show j - i = 0 by omega, obstNoParentCostAux, ite_eq_right (by omega)]

private theorem obstNoParentOpt_self (p : ℕ → ℝ) (x : ℕ) (i : ℕ) :
    obstNoParentOpt p x i i = p i := by
  rw [obstNoParentOpt, Nat.sub_self, obstNoParentCostAux, ite_eq_left rfl]

private theorem obstNoParentOpt_eq (p : ℕ → ℝ) (x : ℕ) {i j : ℕ} (hlt : i < j) :
    obstNoParentOpt p x i j =
      ((Finset.Icc i j).erase x).inf' (erase_Icc_nonempty hlt x) fun k =>
        obstNoParentOpt p x i (k - 1) + freqSum p i j + obstNoParentOpt p x (k + 1) j := by
  rw [obstNoParentOpt, show j - i = (j - i - 1) + 1 by omega, obstNoParentCostAux,
    dite_eq_left hlt]
  refine Finset.inf'_congr _ rfl fun k hk => ?_
  have hkb := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
  rw [obstNoParentOpt, obstNoParentOpt,
    obstNoParentCostAux_eq p x (i := i) (j := k - 1) (by omega) le_rfl,
    obstNoParentCostAux_eq p x (i := k + 1) (j := j) (by omega) le_rfl]

/-- **Combinatorial exactness of Lemma 7(1)**: for any `1 ≤ i ≤ j`, `obstNoParentOpt p x i j`
is the exact minimum weighted search cost among all binary search trees on keys `i, ..., j`
in which key `x` is not a parent for any key! -/
theorem isLeast_obstNoParentCost (p : ℕ → ℝ) (x : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    IsLeast {c | ∃ t, IsBST (i - 1) j t ∧ KeyNotParent x t ∧
        treeCost (knuthWeight p (fun _ => 0)) (i - 1) j t = c}
      (obstNoParentOpt p x i j) := by
  constructor
  · -- Existence of an optimal valid tree attaining `obstNoParentOpt p x i j`.
    have hex : ∀ (d i j : ℕ), 1 ≤ i → i ≤ j → j - i = d →
        ∃ t, IsBST (i - 1) j t ∧ KeyNotParent x t ∧
          treeCost (knuthWeight p (fun _ => 0)) (i - 1) j t = obstNoParentOpt p x i j := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i j hi hij hdiff
        by_cases hlt : i < j
        · rw [obstNoParentOpt_eq p x hlt]
          obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' (erase_Icc_nonempty hlt x) fun k =>
            obstNoParentOpt p x i (k - 1) + freqSum p i j + obstNoParentOpt p x (k + 1) j
          rw [hkeq]
          have hkx : k ≠ x := (Finset.mem_erase.mp hk).1
          have hkb := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
          have hL : ∃ l, IsBST (i - 1) (k - 1) l ∧ KeyNotParent x l ∧
              treeCost (knuthWeight p (fun _ => 0)) (i - 1) (k - 1) l =
                obstNoParentOpt p x i (k - 1) := by
            by_cases hki : i ≤ k - 1
            · exact ih ((k - 1) - i) (by omega) i (k - 1) hi hki rfl
            · have heq : i - 1 = k - 1 := by omega
              exact ⟨.nil, heq ▸ .nil (i - 1), trivial, by
                rw [treeCost, obstNoParentOpt_of_gt p x (by omega)]⟩
          have hR : ∃ r, IsBST k j r ∧ KeyNotParent x r ∧
              treeCost (knuthWeight p (fun _ => 0)) k j r =
                obstNoParentOpt p x (k + 1) j := by
            by_cases hkj : k + 1 ≤ j
            · have := ih (j - (k + 1)) (by omega) (k + 1) j (by omega) hkj rfl
              simpa [Nat.add_sub_cancel] using this
            · have heq : k = j := by omega
              exact ⟨.nil, heq ▸ .nil j, trivial, by
                rw [treeCost, obstNoParentOpt_of_gt p x (by omega)]⟩
          obtain ⟨l, hl_bst, hl_np, hl_cost⟩ := hL
          obtain ⟨r, hr_bst, hr_np, hr_cost⟩ := hR
          refine ⟨.node k l r, .node (by omega) hkb.2 hl_bst hr_bst,
            ⟨fun h => absurd h hkx, hl_np, hr_np⟩, ?_⟩
          rw [treeCost, hl_cost, hr_cost, ← freqSum_eq_knuthWeight p hi]
          linarith
        · have heq : i = j := by omega
          subst heq
          refine ⟨.node i .nil .nil, .node (by omega) le_rfl (.nil (i - 1)) (.nil i),
            ⟨fun _ => ⟨rfl, rfl⟩, trivial, trivial⟩, ?_⟩
          rw [treeCost, treeCost, treeCost, ← freqSum_eq_knuthWeight p hi, freqSum_self,
            obstNoParentOpt_self]
          linarith
    exact hex (j - i) i j hi hij rfl
  · -- Lower bound: every valid tree has cost ≥ `obstNoParentOpt p x i j`.
    rintro c ⟨t, hbst, hnp, rfl⟩
    have hlb : ∀ (a b : ℕ) (t : BinaryTree ℕ), IsBST a b t → KeyNotParent x t →
        obstNoParentOpt p x (a + 1) b ≤ treeCost (knuthWeight p (fun _ => 0)) a b t := by
      intro a b t hbst
      induction hbst with
      | nil a =>
        intro _
        rw [treeCost, obstNoParentOpt_of_gt p x (by omega)]
      | @node a b k l r hak hkb hl hr ihl ihr =>
        intro ⟨hroot, hnpL, hnpR⟩
        by_cases hlt : a + 1 < b
        · have hkx : k ≠ x := by
            intro h
            obtain ⟨rfl, rfl⟩ := hroot h
            cases hl
            cases hr
            omega
          have hkmem : k ∈ (Finset.Icc (a + 1) b).erase x :=
            Finset.mem_erase.mpr ⟨hkx, Finset.mem_Icc.mpr ⟨hak, hkb⟩⟩
          rw [obstNoParentOpt_eq p x hlt]
          refine le_trans (Finset.inf'_le _ hkmem) ?_
          have hL := ihl hnpL
          have hR := ihr hnpR
          rw [treeCost, ← freqSum_succ_eq_knuthWeight p a b]
          linarith
        · have heq : a + 1 = b := by omega
          have hk_eq : k = a + 1 := by omega
          subst heq
          subst hk_eq
          have hL := ihl hnpL
          have hR := ihr hnpR
          rw [Nat.add_sub_cancel] at hL
          rw [obstNoParentOpt_of_gt p x (by omega)] at hL
          rw [obstNoParentOpt_of_gt p x (by omega)] at hR
          rw [obstNoParentOpt_self, treeCost, ← freqSum_succ_eq_knuthWeight p a (a + 1),
            Nat.add_sub_cancel, freqSum_self]
          linarith
    have h := hlb (i - 1) j t hbst hnp
    rwa [Nat.sub_add_cancel hi] at h

private theorem obstNoParentCostAux_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (x : ℕ) :
    ∀ f i j, 0 ≤ obstNoParentCostAux p x f i j
  | 0, i, j => by simp only [obstNoParentCostAux]; split_ifs <;> [exact hp i; exact le_rfl]
  | f + 1, i, j => by
    simp only [obstNoParentCostAux]; split_ifs
    · exact Finset.le_inf' _ _ fun k _ => add_nonneg (add_nonneg
        (obstNoParentCostAux_nonneg hp x f i (k - 1)) (Finset.sum_nonneg fun m _ => hp m))
        (obstNoParentCostAux_nonneg hp x f (k + 1) j)
    · exact hp i
    · exact le_rfl

/-- Table view of `obstNoParentOpt` on `OBSTIdx n`. -/
noncomputable def obstNoParentOptTable (n : ℕ) (p : ℕ → ℝ) (x : ℕ) (idx : OBSTIdx n) : ℝ :=
  if 1 ≤ idx.1.val ∧ idx.1.val ≤ idx.2.val ∧ idx.2.val ≤ n then
    obstNoParentOpt p x idx.1.val idx.2.val
  else 0

/-- **LLP least-vector optimality of Lemma 7(1)**: whenever `p ≥ 0` and `T` dominates
`obstNoParentOptTable n p x`, `obstNoParentOptTable n p x` is the unique least feasible vector of
`obstNoParentPred n p x` in `boxLattice T`. -/
theorem isLeast_obstNoParentPred (n : ℕ) {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (x : ℕ)
    {T : OBSTIdx n → ℝ} (hT : ∀ a, obstNoParentOptTable n p x a ≤ T a) :
    IsLeast {H ∈ boxLattice T | obstNoParentPred n p x H} (obstNoParentOptTable n p x) := by
  have hrec : ∀ {i j : Fin (n + 2)} (hi : 1 ≤ i.val) (hlt : i.val < j.val) (hj : j.val ≤ n)
      (hne : ((Finset.Icc i.val j.val).erase x).Nonempty),
      obstNoParentOptTable n p x (i, j) =
        ((Finset.Icc i.val j.val).erase x).inf' hne
          (obstRootExpr p (obstNoParentOptTable n p x) i.val j.val) := by
    intro i j hi hlt hj hne
    rw [obstNoParentOptTable, ite_eq_left ⟨hi, le_of_lt hlt, hj⟩, obstNoParentOpt_eq p x hlt]
    refine Finset.inf'_congr _ rfl fun k hk => ?_
    have hLR := obstLookup_mkTable (obstNoParentOptTable n p x) (obstNoParentOpt p x)
      (fun _ => rfl) (fun _ _ _ h => obstNoParentOpt_of_gt p x h) hi hj
      (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2)
    simp only [obstRootExpr, hLR.1, hLR.2]
  refine ⟨⟨⟨fun a => by
    simp only [obstNoParentOptTable]
    split_ifs <;> [exact obstNoParentCostAux_nonneg hp x _ _ _; exact le_rfl], hT⟩,
    ⟨fun i hi hin => by
      rw [obstNoParentOptTable, ite_eq_left ⟨hi, le_rfl, hin⟩, obstNoParentOpt_self],
     fun i j hi hlt hj hne => (hrec hi hlt hj hne).symm.le⟩⟩, ?_⟩
  rintro H ⟨hHbox, hHbase, hHstep⟩ ⟨i, j⟩
  by_cases hcond : 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n
  · have hgen : ∀ (d : ℕ) (a b : Fin (n + 2)),
        1 ≤ a.val → a.val ≤ b.val → b.val ≤ n → b.val - a.val = d →
        obstNoParentOptTable n p x (a, b) ≤ H (a, b) := by
      intro d; induction d using Nat.strong_induction_on with | _ d ih =>
      intro a b ha hab hb hdiff
      by_cases hlt : a.val < b.val
      · have hne := erase_Icc_nonempty hlt x
        rw [hrec ha hlt hb hne]
        refine le_trans (Finset.le_inf' hne _ fun k hk => le_trans (Finset.inf'_le _ hk) ?_)
          (hHstep a b ha hlt hb hne)
        exact obstRootExpr_le_of_ih p _ H
          (fun _ _ h => by rw [obstNoParentOptTable, ite_eq_right h])
          hHbox.1 ha hb (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2)
          fun a' b' ha' hab' hb' _ => ih (b'.val - a'.val) (by omega) a' b' ha' hab' hb' rfl
      · obtain rfl : a = b := Fin.ext (by omega)
        rw [obstNoParentOptTable, ite_eq_left ⟨ha, le_rfl, hb⟩, obstNoParentOpt_self]
        exact hHbase a ha hb
    exact hgen (j.val - i.val) i j hcond.1 hcond.2.1 hcond.2.2 rfl
  · rw [obstNoParentOptTable, ite_eq_right hcond]; exact hHbox.1 _

/-- **Formalization Note (`main.tex:719`)**: under the paper's literal `i ≤ k < j` bound,
the candidate root set `{k | i ≤ k < j ∧ k ≠ x}` is empty whenever `j = i + 1` and `x = i`. -/
theorem obstNoParent_literal_empty_at_pair (i : ℕ) :
    (Finset.Ico i (i + 1)).erase i = ∅ := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_Ico, Finset.notMem_empty, iff_false]
  omega

/-- Combinatorial tree predicate for Lemma 7(2) (`main.tex:713`): at every internal node, the
left and right subtree sizes differ by at most `1`. -/
@[expose]
def SizeBalanced : BinaryTree ℕ → Prop
  | .nil => True
  | .node _ l r =>
      SizeBalanced l ∧ SizeBalanced r ∧ Int.natAbs ((l.numNodes : ℤ) - r.numNodes) ≤ 1

/-- Allowed root indices for interval `[i, j]` under the subtree-size-difference `≤ 1` constraint:
left subtree has `k - i` keys and right subtree has `j - k` keys, and
`|(k - i : ℤ) - (j - k)| = |((k - 1 : ℤ) - i) - (j - k - 1)| ≤ 1` (repairing the comma typo
`|k-1-i, j-k-1| ≤ 1` at `main.tex:722`). -/
@[expose]
def balancedRoots (i j : ℕ) : Finset ℕ :=
  (Finset.Icc i j).filter fun k => Int.natAbs (((k - i : ℕ) : ℤ) - ((j - k : ℕ) : ℤ)) ≤ 1

/-- `balancedRoots i j` is nonempty whenever `i ≤ j` (witnessed by midpoint `(i + j) / 2`). -/
theorem balancedRoots_nonempty {i j : ℕ} (hij : i ≤ j) : (balancedRoots i j).Nonempty := by
  refine ⟨(i + j) / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  omega

/-- **Lemma 7(2) predicate (`main.tex:713, 722`)**: every interval `[i, j]` (`1 ≤ i ≤ j ≤ n`)
minimizes over roots in `balancedRoots i j`. -/
@[expose]
def obstSizeBalancedPred (n : ℕ) (p : ℕ → ℝ) (G : OBSTIdx n → ℝ) : Prop :=
  ∀ (i j : Fin (n + 2)), 1 ≤ i.val → i.val ≤ j.val → j.val ≤ n →
    ∀ hne : (balancedRoots i.val j.val).Nonempty,
      (balancedRoots i.val j.val).inf' hne (obstRootExpr p G i.val j.val) ≤ G (i, j)

/-- **Lemma 7(2) (`main.tex:713, 721–723`)**: `obstSizeBalancedPred n p` is lattice-linear. -/
theorem isLatticeLinear_obstSizeBalancedPred (n : ℕ) (p : ℕ → ℝ) (T : OBSTIdx n → ℝ) :
    IsLatticeLinear (boxLattice T) (obstSizeBalancedPred n p) := by
  refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun j =>
    isLatticeLinear_imp_const <| isLatticeLinear_imp_const <| isLatticeLinear_imp_const <|
    isLatticeLinear_pAll fun hne => ?_
  exact isLatticeLinear_ge_monotone
    (fun _ _ _ _ hle => inf'_obstRootExpr_mono p i.val j.val hne hle) (i, j)

/-- Fuel-based DP cost for size-balanced OBSTs (`|size(l) - size(r)| ≤ 1`). -/
noncomputable def obstSizeBalancedCostAux (p : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = j then p i else 0
  | f + 1, i, j =>
    if hlt : i < j then
      (balancedRoots i j).inf' (balancedRoots_nonempty (le_of_lt hlt)) fun k =>
        obstSizeBalancedCostAux p f i (k - 1) + freqSum p i j +
          obstSizeBalancedCostAux p f (k + 1) j
    else if i = j then p i else 0

/-- Optimal cost of a size-balanced BST on keys `i, ..., j`. -/
noncomputable def obstSizeBalancedOpt (p : ℕ → ℝ) (i j : ℕ) : ℝ :=
  obstSizeBalancedCostAux p (j - i) i j

private theorem obstSizeBalancedCostAux_eq (p : ℕ → ℝ) {f g i j : ℕ}
    (hf : j - i ≤ f) (hg : j - i ≤ g) :
    obstSizeBalancedCostAux p f i j = obstSizeBalancedCostAux p g i j := by
  induction f generalizing g i j with
  | zero =>
    cases g with
    | zero => rfl
    | succ g =>
      have hnot : ¬ i < j := by omega
      simp only [obstSizeBalancedCostAux, dite_eq_right hnot]
  | succ f ih =>
    cases g with
    | zero =>
      have hnot : ¬ i < j := by omega
      simp only [obstSizeBalancedCostAux, dite_eq_right hnot]
    | succ g =>
      simp only [obstSizeBalancedCostAux]
      split_ifs with hlt
      · refine Finset.inf'_congr _ rfl fun k hk => ?_
        have hkb := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        rw [ih (g := g) (by omega) (by omega), ih (g := g) (by omega) (by omega)]
      · rfl
      · rfl

private theorem obstSizeBalancedOpt_of_gt (p : ℕ → ℝ) {i j : ℕ} (h : j < i) :
    obstSizeBalancedOpt p i j = 0 := by
  rw [obstSizeBalancedOpt, show j - i = 0 by omega, obstSizeBalancedCostAux,
    ite_eq_right (by omega)]

private theorem obstSizeBalancedOpt_self (p : ℕ → ℝ) (i : ℕ) :
    obstSizeBalancedOpt p i i = p i := by
  rw [obstSizeBalancedOpt, Nat.sub_self, obstSizeBalancedCostAux, ite_eq_left rfl]

private theorem obstSizeBalancedOpt_eq (p : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hle : i ≤ j) :
    obstSizeBalancedOpt p i j =
      (balancedRoots i j).inf' (balancedRoots_nonempty hle) fun k =>
        obstSizeBalancedOpt p i (k - 1) + freqSum p i j + obstSizeBalancedOpt p (k + 1) j := by
  by_cases hlt : i < j
  · rw [obstSizeBalancedOpt, show j - i = (j - i - 1) + 1 by omega, obstSizeBalancedCostAux,
      dite_eq_left hlt]
    refine Finset.inf'_congr _ rfl fun k hk => ?_
    have hkb := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    rw [obstSizeBalancedOpt, obstSizeBalancedOpt,
      obstSizeBalancedCostAux_eq p (i := i) (j := k - 1) (by omega) le_rfl,
      obstSizeBalancedCostAux_eq p (i := k + 1) (j := j) (by omega) le_rfl]
  · have heq : i = j := by omega
    subst heq
    rw [obstSizeBalancedOpt_self]
    have hbr : balancedRoots i i = {i} := by
      ext k
      simp only [balancedRoots, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      omega
    have hi_mem : i ∈ balancedRoots i i := by rw [hbr]; exact Finset.mem_singleton_self i
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun k hk => ?_
      rw [hbr, Finset.mem_singleton] at hk
      subst hk
      rw [obstSizeBalancedOpt_of_gt p (by omega), obstSizeBalancedOpt_of_gt p (by omega),
        freqSum_self]
      linarith
    · have hle' := Finset.inf'_le (f := fun k => obstSizeBalancedOpt p i (k - 1) + freqSum p i i +
        obstSizeBalancedOpt p (k + 1) i) hi_mem
      have hgt1 : obstSizeBalancedOpt p i (i - 1) = 0 := obstSizeBalancedOpt_of_gt p (by omega)
      have hgt2 : obstSizeBalancedOpt p (i + 1) i = 0 := obstSizeBalancedOpt_of_gt p (by omega)
      have hfs : freqSum p i i = p i := freqSum_self p i
      linarith

private theorem numNodes_eq_of_isBST {a b : ℕ} {t : BinaryTree ℕ} (h : IsBST a b t) :
    t.numNodes = b - a := by
  induction h with
  | nil a => simp [BinaryTree.numNodes]
  | @node a b k l r hak hkb hl hr ihl ihr =>
    have hle := hl.le
    simp only [BinaryTree.numNodes, ihl, ihr]
    omega

/-- **Combinatorial exactness of Lemma 7(2)**: for any `1 ≤ i ≤ j`, `obstSizeBalancedOpt p i j`
is the exact minimum weighted search cost among all size-balanced BSTs on keys `i, ..., j`! -/
theorem isLeast_obstSizeBalancedCost (p : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    IsLeast {c | ∃ t, IsBST (i - 1) j t ∧ SizeBalanced t ∧
        treeCost (knuthWeight p (fun _ => 0)) (i - 1) j t = c}
      (obstSizeBalancedOpt p i j) := by
  constructor
  · have hex : ∀ (d i j : ℕ), 1 ≤ i → i ≤ j → j - i = d →
        ∃ t, IsBST (i - 1) j t ∧ SizeBalanced t ∧
          treeCost (knuthWeight p (fun _ => 0)) (i - 1) j t = obstSizeBalancedOpt p i j := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i j hi hij hdiff
        rw [obstSizeBalancedOpt_eq p hi hij]
        obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' (balancedRoots_nonempty hij) fun k =>
          obstSizeBalancedOpt p i (k - 1) + freqSum p i j + obstSizeBalancedOpt p (k + 1) j
        rw [hkeq]
        have hkb := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        have hbal : Int.natAbs (((k - i : ℕ) : ℤ) - ((j - k : ℕ) : ℤ)) ≤ 1 :=
          (Finset.mem_filter.mp hk).2
        have hL : ∃ l, IsBST (i - 1) (k - 1) l ∧ SizeBalanced l ∧
            treeCost (knuthWeight p (fun _ => 0)) (i - 1) (k - 1) l =
              obstSizeBalancedOpt p i (k - 1) := by
          by_cases hki : i ≤ k - 1
          · exact ih ((k - 1) - i) (by omega) i (k - 1) hi hki rfl
          · have heq : i - 1 = k - 1 := by omega
            exact ⟨.nil, heq ▸ .nil (i - 1), trivial, by
              rw [treeCost, obstSizeBalancedOpt_of_gt p (by omega)]⟩
        have hR : ∃ r, IsBST k j r ∧ SizeBalanced r ∧
            treeCost (knuthWeight p (fun _ => 0)) k j r =
              obstSizeBalancedOpt p (k + 1) j := by
          by_cases hkj : k + 1 ≤ j
          · have := ih (j - (k + 1)) (by omega) (k + 1) j (by omega) hkj rfl
            simpa [Nat.add_sub_cancel] using this
          · have heq : k = j := by omega
            exact ⟨.nil, heq ▸ .nil j, trivial, by
              rw [treeCost, obstSizeBalancedOpt_of_gt p (by omega)]⟩
        obtain ⟨l, hl_bst, hl_bal, hl_cost⟩ := hL
        obtain ⟨r, hr_bst, hr_bal, hr_cost⟩ := hR
        have hl_nodes : l.numNodes = k - i := by
          rw [numNodes_eq_of_isBST hl_bst]; omega
        have hr_nodes : r.numNodes = j - k := numNodes_eq_of_isBST hr_bst
        refine ⟨.node k l r, .node (by omega) hkb.2 hl_bst hr_bst,
          ⟨hl_bal, hr_bal, by rw [hl_nodes, hr_nodes]; exact hbal⟩, ?_⟩
        rw [treeCost, hl_cost, hr_cost, ← freqSum_eq_knuthWeight p hi]
        linarith
    exact hex (j - i) i j hi hij rfl
  · rintro c ⟨t, hbst, hbal, rfl⟩
    have hlb : ∀ (a b : ℕ) (t : BinaryTree ℕ), IsBST a b t → SizeBalanced t →
        obstSizeBalancedOpt p (a + 1) b ≤ treeCost (knuthWeight p (fun _ => 0)) a b t := by
      intro a b t hbst
      induction hbst with
      | nil a =>
        intro _
        rw [treeCost, obstSizeBalancedOpt_of_gt p (by omega)]
      | @node a b k l r hak hkb hl hr ihl ihr =>
        intro ⟨hbalL, hbalR, hdiff⟩
        have hl_nodes : l.numNodes = k - (a + 1) := by
          rw [numNodes_eq_of_isBST hl]; omega
        have hr_nodes : r.numNodes = b - k := numNodes_eq_of_isBST hr
        have hkmem : k ∈ balancedRoots (a + 1) b := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hak, hkb⟩, ?_⟩
          rw [← hl_nodes, ← hr_nodes]
          exact hdiff
        rw [obstSizeBalancedOpt_eq p (by omega) (by omega)]
        refine le_trans (Finset.inf'_le _ hkmem) ?_
        have hL := ihl hbalL
        have hR := ihr hbalR
        rw [treeCost, ← freqSum_succ_eq_knuthWeight p a b]
        linarith
    have h := hlb (i - 1) j t hbst hbal
    rwa [Nat.sub_add_cancel hi] at h

private theorem obstSizeBalancedCostAux_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) :
    ∀ f i j, 0 ≤ obstSizeBalancedCostAux p f i j
  | 0, i, j => by simp only [obstSizeBalancedCostAux]; split_ifs <;> [exact hp i; exact le_rfl]
  | f + 1, i, j => by
    simp only [obstSizeBalancedCostAux]; split_ifs
    · exact Finset.le_inf' _ _ fun k _ => add_nonneg (add_nonneg
        (obstSizeBalancedCostAux_nonneg hp f i (k - 1)) (Finset.sum_nonneg fun m _ => hp m))
        (obstSizeBalancedCostAux_nonneg hp f (k + 1) j)
    · exact hp i
    · exact le_rfl

/-- Table view of `obstSizeBalancedOpt` on `OBSTIdx n`. -/
noncomputable def obstSizeBalancedOptTable (n : ℕ) (p : ℕ → ℝ) (idx : OBSTIdx n) : ℝ :=
  if 1 ≤ idx.1.val ∧ idx.1.val ≤ idx.2.val ∧ idx.2.val ≤ n then
    obstSizeBalancedOpt p idx.1.val idx.2.val
  else 0

/-- **LLP least-vector optimality of Lemma 7(2)**: whenever `p ≥ 0` and `T` dominates
`obstSizeBalancedOptTable n p`, `obstSizeBalancedOptTable n p` is the unique least feasible vector
of `obstSizeBalancedPred n p` in `boxLattice T`. -/
theorem isLeast_obstSizeBalancedPred (n : ℕ) {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {T : OBSTIdx n → ℝ} (hT : ∀ a, obstSizeBalancedOptTable n p a ≤ T a) :
    IsLeast {H ∈ boxLattice T | obstSizeBalancedPred n p H}
      (obstSizeBalancedOptTable n p) := by
  have hrec : ∀ {i j : Fin (n + 2)} (hi : 1 ≤ i.val) (hij : i.val ≤ j.val) (hj : j.val ≤ n)
      (hne : (balancedRoots i.val j.val).Nonempty),
      obstSizeBalancedOptTable n p (i, j) =
        (balancedRoots i.val j.val).inf' hne
          (obstRootExpr p (obstSizeBalancedOptTable n p) i.val j.val) := by
    intro i j hi hij hj hne
    rw [obstSizeBalancedOptTable, ite_eq_left ⟨hi, hij, hj⟩, obstSizeBalancedOpt_eq p hi hij]
    refine Finset.inf'_congr _ rfl fun k hk => ?_
    have hLR := obstLookup_mkTable (obstSizeBalancedOptTable n p) (obstSizeBalancedOpt p)
      (fun _ => rfl) (fun _ _ _ h => obstSizeBalancedOpt_of_gt p h) hi hj
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1)
    simp only [obstRootExpr, hLR.1, hLR.2]
  refine ⟨⟨⟨fun a => by
    simp only [obstSizeBalancedOptTable]
    split_ifs <;> [exact obstSizeBalancedCostAux_nonneg hp _ _ _; exact le_rfl], hT⟩,
    fun i j hi hij hj hne => (hrec hi hij hj hne).symm.le⟩, ?_⟩
  rintro H ⟨hHbox, hHpred⟩ ⟨i, j⟩
  by_cases hcond : 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n
  · have hgen : ∀ (d : ℕ) (a b : Fin (n + 2)),
        1 ≤ a.val → a.val ≤ b.val → b.val ≤ n → b.val - a.val = d →
        obstSizeBalancedOptTable n p (a, b) ≤ H (a, b) := by
      intro d; induction d using Nat.strong_induction_on with | _ d ih =>
      intro a b ha hab hb hdiff
      have hne := balancedRoots_nonempty hab
      rw [hrec ha hab hb hne]
      refine le_trans (Finset.le_inf' hne _ fun k hk => le_trans (Finset.inf'_le _ hk) ?_)
        (hHpred a b ha hab hb hne)
      exact obstRootExpr_le_of_ih p _ H
        (fun _ _ h => by rw [obstSizeBalancedOptTable, ite_eq_right h])
        hHbox.1 ha hb (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1)
        fun a' b' ha' hab' hb' _ => ih (b'.val - a'.val) (by omega) a' b' ha' hab' hb' rfl
    exact hgen (j.val - i.val) i j hcond.1 hcond.2.1 hcond.2.2 rfl
  · rw [obstSizeBalancedOptTable, ite_eq_right hcond]; exact hHbox.1 _

end OBSTLemma7

/-! ### Remark: Matrix Chain Multiplication (`main.tex:728–746`) -/

section MatrixChain

/-- Full binary parenthesization tree for multiplying matrices `M_i ... M_j` (`1 ≤ i ≤ j`). -/
inductive MatrixChainTree : ℕ → ℕ → Type
  | leaf (i : ℕ) : MatrixChainTree i i
  | mul {i k j : ℕ} (hik : i ≤ k) (hkj : k < j) :
      MatrixChainTree i k → MatrixChainTree (k + 1) j → MatrixChainTree i j

/-- Total scalar multiplications performed by a parenthesization tree when matrix `M_r` has
dimensions `m (r - 1) × m r` (`main.tex:734–741`). -/
@[expose]
def MatrixChainTree.cost (m : ℕ → ℕ) : {i j : ℕ} → MatrixChainTree i j → ℕ
  | _, _, .leaf _ => 0
  | i, j, @MatrixChainTree.mul _ k _ _ _ l r =>
      l.cost m + r.cost m + m (i - 1) * m k * m j

/-- Safe lookup into an `OBSTIdx n → ℕ` table for Matrix Chain Multiplication. -/
@[expose]
def mcLookup {n : ℕ} (G : OBSTIdx n → ℕ) (i j : ℕ) : ℕ :=
  if hi : i < n + 2 then
    if hj : j < n + 2 then G (⟨i, hi⟩, ⟨j, hj⟩) else 0
  else 0

/-- **Matrix Chain Multiplication predicate (`main.tex:743`)**:
`G[i, j] ≥ min_{i ≤ k < j} (G[i, k] + m_{i-1} m_k m_j + G[k + 1, j])` for `1 ≤ i < j ≤ n`. -/
@[expose]
def matrixChainPred (n : ℕ) (m : ℕ → ℕ) (G : OBSTIdx n → ℕ) : Prop :=
  ∀ (i j : Fin (n + 2)), 1 ≤ i.val → i.val < j.val → j.val ≤ n →
    ∀ hne : (Finset.Ico i.val j.val).Nonempty,
      (Finset.Ico i.val j.val).inf' hne (fun k =>
        mcLookup G i.val k + m (i.val - 1) * m k * m j.val + mcLookup G (k + 1) j.val) ≤
      G (i, j)

/-- **Matrix Chain Multiplication Remark (`main.tex:742–746`)**: `matrixChainPred n m` is
lattice-linear on any `boxLattice T`. -/
theorem isLatticeLinear_matrixChainPred (n : ℕ) (m : ℕ → ℕ) (T : OBSTIdx n → ℕ) :
    IsLatticeLinear (boxLattice T) (matrixChainPred n m) := by
  refine isLatticeLinear_iAll fun i => isLatticeLinear_iAll fun j =>
    isLatticeLinear_imp_const <| isLatticeLinear_imp_const <| isLatticeLinear_imp_const <|
    isLatticeLinear_pAll fun hne => ?_
  refine isLatticeLinear_ge_monotone ?_ (i, j)
  intro G₁ _ G₂ _ hle
  refine Finset.le_inf' hne _ fun k hk => ?_
  refine le_trans (Finset.inf'_le _ hk) ?_
  have hml : ∀ a b, mcLookup G₁ a b ≤ mcLookup G₂ a b := fun a b => by
    simp only [mcLookup]
    split_ifs
    · exact hle _
    · exact le_rfl
    · exact le_rfl
  exact Nat.add_le_add (Nat.add_le_add (hml _ _) le_rfl) (hml _ _)

/-- Fuel-based optimal matrix-chain multiplication cost for `M_i ... M_j`. -/
@[expose]
def matrixChainOptAux (m : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, i, j =>
    if hlt : i < j then
      (Finset.Ico i j).inf' ⟨i, Finset.left_mem_Ico.mpr hlt⟩ fun k =>
        matrixChainOptAux m f i k + m (i - 1) * m k * m j + matrixChainOptAux m f (k + 1) j
    else 0

/-- Optimal scalar multiplication cost for multiplying matrices `M_i ... M_j`. -/
@[expose]
def matrixChainOpt (m : ℕ → ℕ) (i j : ℕ) : ℕ :=
  matrixChainOptAux m (j - i) i j

private theorem matrixChainOptAux_eq (m : ℕ → ℕ) {f g i j : ℕ}
    (hf : j - i ≤ f) (hg : j - i ≤ g) :
    matrixChainOptAux m f i j = matrixChainOptAux m g i j := by
  induction f generalizing g i j with
  | zero => cases g <;> simp [matrixChainOptAux, show ¬ i < j by omega]
  | succ f ih =>
    cases g with
    | zero => simp [matrixChainOptAux, show ¬ i < j by omega]
    | succ g =>
      simp only [matrixChainOptAux]; split_ifs with hlt
      · refine Finset.inf'_congr _ rfl fun k hk => ?_
        have hkb := Finset.mem_Ico.mp hk
        rw [ih (g := g) (by omega) (by omega), ih (g := g) (by omega) (by omega)]
      · rfl

private theorem matrixChainOpt_eq (m : ℕ → ℕ) {i j : ℕ} (hlt : i < j) :
    matrixChainOpt m i j =
      (Finset.Ico i j).inf' ⟨i, Finset.left_mem_Ico.mpr hlt⟩ fun k =>
        matrixChainOpt m i k + m (i - 1) * m k * m j + matrixChainOpt m (k + 1) j := by
  rw [matrixChainOpt, show j - i = (j - i - 1) + 1 by omega, matrixChainOptAux, dite_eq_left hlt]
  refine Finset.inf'_congr _ rfl fun k hk => ?_
  have hkb := Finset.mem_Ico.mp hk
  rw [matrixChainOpt, matrixChainOpt,
    matrixChainOptAux_eq m (i := i) (j := k) (by omega) le_rfl,
    matrixChainOptAux_eq m (i := k + 1) (j := j) (by omega) le_rfl]

/-- **Combinatorial exactness of Matrix Chain Multiplication**: for any `i ≤ j`,
`matrixChainOpt m i j` is the minimum multiplication cost over all parenthesizations of
`M_i ... M_j`. -/
theorem isLeast_matrixChainCost (m : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    IsLeast {c | ∃ t : MatrixChainTree i j, t.cost m = c} (matrixChainOpt m i j) := by
  constructor
  · have hex : ∀ (d i j : ℕ), i ≤ j → j - i = d →
        ∃ t : MatrixChainTree i j, t.cost m = matrixChainOpt m i j := by
      intro d; induction d using Nat.strong_induction_on with | _ d ih =>
      intro i j hij hdiff
      by_cases hlt : i < j
      · rw [matrixChainOpt_eq m hlt]
        obtain ⟨k, hk, hkeq⟩ :=
          Finset.exists_mem_eq_inf' ⟨i, Finset.left_mem_Ico.mpr hlt⟩ fun k =>
            matrixChainOpt m i k + m (i - 1) * m k * m j + matrixChainOpt m (k + 1) j
        rw [hkeq]
        have hkb := Finset.mem_Ico.mp hk
        obtain ⟨l, hl⟩ := ih (k - i) (by omega) i k hkb.1 rfl
        obtain ⟨r, hr⟩ := ih (j - (k + 1)) (by omega) (k + 1) j (by omega) rfl
        exact ⟨MatrixChainTree.mul hkb.1 hkb.2 l r,
          by simp only [MatrixChainTree.cost, hl, hr]; omega⟩
      · obtain rfl : i = j := by omega
        exact ⟨.leaf i, by simp [MatrixChainTree.cost, matrixChainOpt, matrixChainOptAux]⟩
    exact hex (j - i) i j hij rfl
  · rintro c ⟨t, rfl⟩
    induction t with
    | leaf i => simp [MatrixChainTree.cost, matrixChainOpt, matrixChainOptAux]
    | @mul i k j hik hkj l r ihl ihr =>
      rw [matrixChainOpt_eq m (lt_of_le_of_lt hik hkj)]
      refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
      simp only [MatrixChainTree.cost]; omega

/-- Table view of `matrixChainOpt` on `OBSTIdx n`. -/
@[expose]
def matrixChainOptTable (n : ℕ) (m : ℕ → ℕ) (idx : OBSTIdx n) : ℕ :=
  if 1 ≤ idx.1.val ∧ idx.1.val ≤ idx.2.val ∧ idx.2.val ≤ n then
    matrixChainOpt m idx.1.val idx.2.val
  else 0

/-- **LLP least-vector optimality of Matrix Chain Multiplication (`main.tex:742–746`)**: whenever
`T` dominates `matrixChainOptTable n m`, `matrixChainOptTable n m` is the unique least feasible
vector of `matrixChainPred n m` in `boxLattice T`. -/
theorem isLeast_matrixChainPred (n : ℕ) (m : ℕ → ℕ)
    {T : OBSTIdx n → ℕ} (hT : ∀ a, matrixChainOptTable n m a ≤ T a) :
    IsLeast {H ∈ boxLattice T | matrixChainPred n m H} (matrixChainOptTable n m) := by
  have hrec : ∀ {i j : Fin (n + 2)} (hi : 1 ≤ i.val) (hlt : i.val < j.val) (hj : j.val ≤ n)
      (hne : (Finset.Ico i.val j.val).Nonempty),
      matrixChainOptTable n m (i, j) =
        (Finset.Ico i.val j.val).inf' hne (fun k =>
          mcLookup (matrixChainOptTable n m) i.val k + m (i.val - 1) * m k * m j.val +
            mcLookup (matrixChainOptTable n m) (k + 1) j.val) := by
    intro i j hi hlt hj hne
    rw [matrixChainOptTable, ite_eq_left ⟨hi, le_of_lt hlt, hj⟩]; dsimp only
    rw [matrixChainOpt_eq m hlt]
    refine Finset.inf'_congr _ rfl fun k hk => ?_
    have hkb := Finset.mem_Ico.mp hk
    have hL : mcLookup (matrixChainOptTable n m) i.val k = matrixChainOpt m i.val k := by
      rw [mcLookup, dite_eq_left i.isLt, dite_eq_left (by omega : k < n + 2),
        matrixChainOptTable]; dsimp only; rw [ite_eq_left ⟨hi, hkb.1, by omega⟩]
    have hR : mcLookup (matrixChainOptTable n m) (k + 1) j.val =
        matrixChainOpt m (k + 1) j.val := by
      rw [mcLookup, dite_eq_left (by omega : k + 1 < n + 2), dite_eq_left j.isLt,
        matrixChainOptTable]; dsimp only; rw [ite_eq_left ⟨by omega, hkb.2, hj⟩]
    rw [hL, hR]
  refine ⟨⟨⟨fun _ => Nat.zero_le _, hT⟩, fun i j hi hlt hj hne => (hrec hi hlt hj hne).symm.le⟩,
    ?_⟩
  rintro H ⟨_, hHpred⟩ ⟨i, j⟩
  by_cases hcond : 1 ≤ i.val ∧ i.val ≤ j.val ∧ j.val ≤ n
  · have hgen : ∀ (d : ℕ) (a b : Fin (n + 2)),
        1 ≤ a.val → a.val ≤ b.val → b.val ≤ n → b.val - a.val = d →
        matrixChainOptTable n m (a, b) ≤ H (a, b) := by
      intro d; induction d using Nat.strong_induction_on with | _ d ih =>
      intro a b ha hab hb hdiff
      by_cases hlt : a.val < b.val
      · have hne : (Finset.Ico a.val b.val).Nonempty := ⟨a.val, Finset.left_mem_Ico.mpr hlt⟩
        rw [hrec ha hlt hb hne]
        refine le_trans (Finset.le_inf' hne _ fun k hk => le_trans (Finset.inf'_le _ hk) ?_)
          (hHpred a b ha hlt hb hne)
        have hkb := Finset.mem_Ico.mp hk
        have hL : mcLookup (matrixChainOptTable n m) a.val k ≤ mcLookup H a.val k := by
          rw [mcLookup, mcLookup, dite_eq_left a.isLt, dite_eq_left a.isLt,
            dite_eq_left (by omega : k < n + 2), dite_eq_left (by omega : k < n + 2)]
          exact ih (k - a.val) (by omega) a ⟨k, by omega⟩ ha hkb.1 (by dsimp; omega) rfl
        have hR : mcLookup (matrixChainOptTable n m) (k + 1) b.val ≤ mcLookup H (k + 1) b.val := by
          rw [mcLookup, mcLookup, dite_eq_left (by omega : k + 1 < n + 2),
            dite_eq_left (by omega : k + 1 < n + 2), dite_eq_left b.isLt, dite_eq_left b.isLt]
          exact ih (b.val - (k + 1)) (by omega) ⟨k + 1, by omega⟩ b
            (by dsimp; omega) hkb.2 hb rfl
        omega
      · obtain rfl : a = b := Fin.ext (by omega)
        simp [matrixChainOptTable, matrixChainOpt, matrixChainOptAux]
    exact hgen (j.val - i.val) i j hcond.1 hcond.2.1 hcond.2.2 rfl
  · rw [matrixChainOptTable, ite_eq_right hcond]; exact Nat.zero_le _

end MatrixChain
attribute [nolint defsWithUnderscore] OBSTIdx freqSum obstLookup obstRootExpr obstLitPred obstPred
  obstOptTable instDecidableEqOBSTAddr instDecidableEqOBSTAddr.decEq obstInitMem obstLoadStep
  obstWriteStep obstCREWRound obstCREWProgram KeyNotParent obstNoParentPred obstNoParentCostAux
  obstNoParentOpt obstNoParentOptTable SizeBalanced balancedRoots obstSizeBalancedPred
  obstSizeBalancedCostAux obstSizeBalancedOpt obstSizeBalancedOptTable MatrixChainTree.cost
  mcLookup matrixChainPred matrixChainOptAux matrixChainOpt matrixChainOptTable
end Papers.arxiv_2103_06264

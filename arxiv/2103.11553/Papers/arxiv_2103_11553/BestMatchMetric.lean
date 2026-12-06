module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, "Two Metrics on Rooted Unordered
   Trees with Labels", arXiv:2103.11553, https://arxiv.org/abs/2103.11553, DOI:
   https://doi.org/10.1186/s13015-022-00220-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11553.TreeCompletion
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Best-Match Metric on Rooted Unordered Trees

This module formalizes Section 4 ("Best-match Metric on Unordered Trees") of Yue Wang,
*Two Metrics on Rooted Unordered Trees with Labels* (`arXiv:2103.11553`).

## Main declarations

- `Papers.arxiv_2103_11553.equivTrees`: finite enumeration of all ordered trees equivalent to a
  given completed `m`-level tree (`mem_equivTrees_iff`, `equivTrees_ne_nil`).
- `Papers.arxiv_2103_11553.bmDP`: recursive dynamic programming implementation
  `\mathrm{BM}(l, T_1, T_2)` (Algorithm 1) of the best-match distance, together with
  completion-depth invariance (`bmDP_complete_succ`, `bmDP_complete_eq_of_ge`).
- `Papers.arxiv_2103_11553.dBM`: variational definition
  `\mathrm{D_{BM}}(T_1, T_2) = \min_{T_1 \sim T_1',\, T_2 \sim T_2'} \mathrm{D_{OT}}(T_1', T_2')`,
  proved equal to `bmDP` (`dBM_eq_bmDP`) with attainment (`exists_treeEquiv_orderedDist_eq_bmDP`)
  and optimality (`bmDP_le_orderedDist_of_treeEquiv`).
- `Papers.arxiv_2103_11553.bmDP_comm`, `Papers.arxiv_2103_11553.bmDP_nonneg`,
  `Papers.arxiv_2103_11553.bmDP_eq_zero_iff`, `Papers.arxiv_2103_11553.bmDP_triangle`,
  `Papers.arxiv_2103_11553.bmDP_congr`, `Papers.arxiv_2103_11553.UnorderedCompleteTree.dBM`,
  `Papers.arxiv_2103_11553.UnorderedCompleteTree.bestMatchMetricSpace`,
  `Papers.arxiv_2103_11553.UnorderedTree.dBM`,
  `Papers.arxiv_2103_11553.UnorderedTree.bestMatchMetricSpace`: verification of metric criteria
  (A1)–(A3) on the fixed-depth and depth-independent quotient spaces `\mathcal{T}` of unordered
  trees.
- `Papers.arxiv_2103_11553.abs_bmDP_sub_le_orderedDist`: robustness under label perturbations.
- `Papers.arxiv_2103_11553.bmDPSteps`, `Papers.arxiv_2103_11553.bmDPSteps_eq_binaryBmSteps`,
  `Papers.arxiv_2103_11553.binaryBmSteps`, `Papers.arxiv_2103_11553.binaryBmSteps_closed_form`,
  `Papers.arxiv_2103_11553.binaryBmSteps_isBigO`, `Papers.arxiv_2103_11553.karyBmSteps`,
  `Papers.arxiv_2103_11553.karyBmSteps_closed_form`,
  `Papers.arxiv_2103_11553.karyBmSteps_isBigO`, `Papers.arxiv_2103_11553.binaryBmSpace_isBigO`:
  exact step-count recurrences, closed forms, asymptotic `\mathcal{O}(n^2)` time complexity
  for binary and `k`-ary trees, and `\mathcal{O}(n)` space complexity.

## Source correspondence

- `Two_metrics_on_trees.tex`:
  - Section 4.1 (lines 376–382): `equivTrees`, `dBM`, `bmDP_comm`, `bmDP_nonneg`,
    `bmDP_eq_zero_iff`, `bmDP_triangle`, `bmDP_congr`, `UnorderedCompleteTree.bestMatchMetricSpace`,
    `UnorderedTree.bestMatchMetricSpace`, `abs_bmDP_sub_le_orderedDist`.
  - Section 4.2, Algorithm 1 (lines 383–448): `bmDP`,
    `exists_treeEquiv_orderedDist_eq_bmDP`, `bmDP_le_orderedDist_of_treeEquiv`, `dBM_eq_bmDP`,
    `bmDP_complete_succ`, `bmDP_complete_eq_of_ge`.
  - Section 4.3 (lines 449–450): `bmDPSteps`, `bmDPSteps_eq_binaryBmSteps`, `binaryBmSteps`,
    `binaryBmSteps_closed_form`, `binaryBmSteps_isBigO`, `karyBmSteps`,
    `karyBmSteps_closed_form`, `karyBmSteps_isBigO`, `binaryBmSpace_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11553

universe u

/-! ### 1. Finite Enumeration of Equivalence Classes -/

section EquivEnumeration

variable {β : Type u}

/-- Finite list of all completed `m`-level ordered trees equivalent to `t`. -/
@[expose] def equivTrees : ∀ {m : ℕ}, CompleteBinaryTree β m → List (CompleteBinaryTree β m)
  | 0, .leaf x => [.leaf x]
  | _ + 1, .node x l r =>
      (equivTrees l).flatMap fun l' ↦
        (equivTrees r).flatMap fun r' ↦
          [.node x l' r', .node x r' l']

theorem mem_equivTrees_iff :
    ∀ {m : ℕ} {t t' : CompleteBinaryTree β m},
      t' ∈ equivTrees t ↔ TreeEquiv t t'
  | 0, .leaf x, .leaf y => by
    simp [equivTrees, eq_comm]
  | _ + 1, .node x l₁ r₁, .node y l₂ r₂ => by
    simp only [equivTrees, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      CompleteBinaryTree.node.injEq, treeEquiv_node]
    constructor
    · rintro ⟨l', hl', r', hr', ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨rfl, Or.inl ⟨(mem_equivTrees_iff).mp hl', (mem_equivTrees_iff).mp hr'⟩⟩
      · exact ⟨rfl, Or.inr ⟨(mem_equivTrees_iff).mp hl', (mem_equivTrees_iff).mp hr'⟩⟩
    · rintro ⟨rfl, ⟨hl, hr⟩ | ⟨hlr, hrl⟩⟩
      · exact ⟨l₂, mem_equivTrees_iff.mpr hl, r₂, mem_equivTrees_iff.mpr hr,
          Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨r₂, mem_equivTrees_iff.mpr hlr, l₂, mem_equivTrees_iff.mpr hrl,
          Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem self_mem_equivTrees {m : ℕ} (t : CompleteBinaryTree β m) :
    t ∈ equivTrees t :=
  mem_equivTrees_iff.mpr (treeEquiv_refl t)

theorem equivTrees_ne_nil {m : ℕ} (t : CompleteBinaryTree β m) :
    equivTrees t ≠ [] :=
  List.ne_nil_of_mem (self_mem_equivTrees t)

end EquivEnumeration

/-! ### 2. Dynamic Programming Algorithm 1 and Variational Best-Match Metric -/

section BestMatch

variable {β : Type u}

/-- Dynamic programming algorithm `\mathrm{BM}(l, T_1, T_2)` (Algorithm 1) computing the
best-match distance on completed level-`m` binary trees. -/
@[expose] def bmDP [Dist β] (w : ℕ → ℝ) :
    ∀ {m : ℕ}, CompleteBinaryTree β m → CompleteBinaryTree β m → ℝ
  | 0, .leaf x, .leaf y => w 0 * dist x y
  | _ + 1, .node x l₁ r₁, .node y l₂ r₂ =>
      let w' := fun d ↦ w (d + 1)
      let c₁ := bmDP w' l₁ l₂ + bmDP w' r₁ r₂
      let c₂ := bmDP w' l₁ r₂ + bmDP w' r₁ l₂
      w 0 * dist x y + min c₁ c₂

@[simp, grind =]
theorem bmDP_leaf [Dist β] (w : ℕ → ℝ) (x y : β) :
    bmDP w (CompleteBinaryTree.leaf x) (CompleteBinaryTree.leaf y) =
      w 0 * dist x y := rfl

@[simp, grind =]
theorem bmDP_node [Dist β] (w : ℕ → ℝ) {m : ℕ}
    (x y : β) (l₁ r₁ l₂ r₂ : CompleteBinaryTree β m) :
    bmDP w (CompleteBinaryTree.node x l₁ r₁) (CompleteBinaryTree.node y l₂ r₂) =
      w 0 * dist x y +
        min (bmDP (fun d ↦ w (d + 1)) l₁ l₂ + bmDP (fun d ↦ w (d + 1)) r₁ r₂)
            (bmDP (fun d ↦ w (d + 1)) l₁ r₂ + bmDP (fun d ↦ w (d + 1)) r₁ l₂) := rfl

/-- Variational definition of the best-match distance `\mathrm{D_{BM}}(T_1, T_2)` as the infimum
of `\mathrm{D_{OT}}(T_1', T_2')` over all `T_1' ~ T_1` and `T_2' ~ T_2`. -/
noncomputable def dBM [Dist β] (w : ℕ → ℝ) {m : ℕ}
    (t₁ t₂ : CompleteBinaryTree β m) : ℝ :=
  sInf { d : ℝ | ∃ t₁' t₂', TreeEquiv t₁ t₁' ∧ TreeEquiv t₂ t₂' ∧ orderedDist w t₁' t₂' = d }

/-- Algorithm 1's output `bmDP w t₁ t₂` is attained by some `t₁' ~ t₁` and `t₂' ~ t₂`. -/
theorem exists_treeEquiv_orderedDist_eq_bmDP [Dist β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) (t₁ t₂ : CompleteBinaryTree β m),
      ∃ t₁' t₂', TreeEquiv t₁ t₁' ∧ TreeEquiv t₂ t₂' ∧ orderedDist w t₁' t₂' = bmDP w t₁ t₂
  | 0, w, .leaf x, .leaf y =>
      ⟨.leaf x, .leaf y, rfl, rfl, rfl⟩
  | _ + 1, w, .node x l₁ r₁, .node y l₂ r₂ => by
    let w' := fun d ↦ w (d + 1)
    let c₁ := bmDP w' l₁ l₂ + bmDP w' r₁ r₂
    let c₂ := bmDP w' l₁ r₂ + bmDP w' r₁ l₂
    by_cases hle : c₁ ≤ c₂
    · obtain ⟨l₁', l₂', hl₁, hl₂, hdl⟩ := exists_treeEquiv_orderedDist_eq_bmDP w' l₁ l₂
      obtain ⟨r₁', r₂', hr₁, hr₂, hdr⟩ := exists_treeEquiv_orderedDist_eq_bmDP w' r₁ r₂
      refine ⟨.node x l₁' r₁', .node y l₂' r₂',
        ⟨rfl, Or.inl ⟨hl₁, hr₁⟩⟩, ⟨rfl, Or.inl ⟨hl₂, hr₂⟩⟩, ?_⟩
      simp only [orderedDist_node, bmDP_node]
      rw [show (fun d ↦ w (d + 1)) = w' from rfl, hdl, hdr, add_assoc, min_eq_left hle]
    · push Not at hle
      obtain ⟨l₁', r₂', hl₁, hr₂, hdlr⟩ := exists_treeEquiv_orderedDist_eq_bmDP w' l₁ r₂
      obtain ⟨r₁', l₂', hr₁, hl₂, hdrl⟩ := exists_treeEquiv_orderedDist_eq_bmDP w' r₁ l₂
      refine ⟨.node x l₁' r₁', .node y r₂' l₂',
        ⟨rfl, Or.inl ⟨hl₁, hr₁⟩⟩, ⟨rfl, Or.inr ⟨hl₂, hr₂⟩⟩, ?_⟩
      simp only [orderedDist_node, bmDP_node]
      rw [show (fun d ↦ w (d + 1)) = w' from rfl, hdlr, hdrl, add_assoc,
        min_eq_right (le_of_lt hle)]

/-- Lower bound: `bmDP w t₁ t₂ ≤ orderedDist w t₁' t₂'` for all `t₁' ~ t₁` and `t₂' ~ t₂`. -/
theorem bmDP_le_orderedDist_of_treeEquiv [Dist β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) {t₁ t₁' t₂ t₂' : CompleteBinaryTree β m},
      TreeEquiv t₁ t₁' → TreeEquiv t₂ t₂' → bmDP w t₁ t₂ ≤ orderedDist w t₁' t₂'
  | 0, w, .leaf _, .leaf _, .leaf _, .leaf _, h₁, h₂ => by
    simp only [treeEquiv_leaf] at h₁ h₂
    subst h₁; subst h₂
    exact le_rfl
  | _ + 1, w, .node x l₁ r₁, .node x' l₁' r₁', .node y l₂ r₂, .node y' l₂' r₂', h₁, h₂ => by
    simp only [treeEquiv_node] at h₁ h₂
    rcases h₁ with ⟨rfl, ⟨hl₁, hr₁⟩ | ⟨hlr₁, hrl₁⟩⟩ <;>
    rcases h₂ with ⟨rfl, ⟨hl₂, hr₂⟩ | ⟨hlr₂, hrl₂⟩⟩
    · have ih₁ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hl₁ hl₂
      have ih₂ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hr₁ hr₂
      simp only [bmDP_node, orderedDist_node]
      have hmin : min (bmDP (fun d ↦ w (d + 1)) l₁ l₂ + bmDP (fun d ↦ w (d + 1)) r₁ r₂)
          (bmDP (fun d ↦ w (d + 1)) l₁ r₂ + bmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
          bmDP (fun d ↦ w (d + 1)) l₁ l₂ + bmDP (fun d ↦ w (d + 1)) r₁ r₂ := min_le_left _ _
      linarith
    · have ih₁ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hl₁ hrl₂
      have ih₂ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hr₁ hlr₂
      simp only [bmDP_node, orderedDist_node]
      have hmin : min (bmDP (fun d ↦ w (d + 1)) l₁ l₂ + bmDP (fun d ↦ w (d + 1)) r₁ r₂)
          (bmDP (fun d ↦ w (d + 1)) l₁ r₂ + bmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
          bmDP (fun d ↦ w (d + 1)) l₁ r₂ + bmDP (fun d ↦ w (d + 1)) r₁ l₂ := min_le_right _ _
      linarith
    · have ih₁ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hlr₁ hr₂
      have ih₂ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hrl₁ hl₂
      simp only [bmDP_node, orderedDist_node]
      have hmin : min (bmDP (fun d ↦ w (d + 1)) l₁ l₂ + bmDP (fun d ↦ w (d + 1)) r₁ r₂)
          (bmDP (fun d ↦ w (d + 1)) l₁ r₂ + bmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
          bmDP (fun d ↦ w (d + 1)) l₁ r₂ + bmDP (fun d ↦ w (d + 1)) r₁ l₂ := min_le_right _ _
      linarith
    · have ih₁ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hlr₁ hlr₂
      have ih₂ := bmDP_le_orderedDist_of_treeEquiv (fun d ↦ w (d + 1)) hrl₁ hrl₂
      simp only [bmDP_node, orderedDist_node]
      have hmin : min (bmDP (fun d ↦ w (d + 1)) l₁ l₂ + bmDP (fun d ↦ w (d + 1)) r₁ r₂)
          (bmDP (fun d ↦ w (d + 1)) l₁ r₂ + bmDP (fun d ↦ w (d + 1)) r₁ l₂) ≤
          bmDP (fun d ↦ w (d + 1)) l₁ l₂ + bmDP (fun d ↦ w (d + 1)) r₁ r₂ := min_le_left _ _
      linarith

/-- Equivalence between the variational definition `\mathrm{D_{BM}}(T_1, T_2)` and the dynamic
programming algorithm `\mathrm{BM}(m, T_1, T_2)`. -/
theorem dBM_eq_bmDP [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) :
    dBM w t₁ t₂ = bmDP w t₁ t₂ := by
  let S : Set ℝ :=
    { d : ℝ | ∃ t₁' t₂', TreeEquiv t₁ t₁' ∧ TreeEquiv t₂ t₂' ∧ orderedDist w t₁' t₂' = d }
  have hne : S.Nonempty :=
    ⟨orderedDist w t₁ t₂, t₁, t₂, treeEquiv_refl t₁, treeEquiv_refl t₂, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨bmDP w t₁ t₂, ?_⟩
    rintro d ⟨t₁', t₂', h₁, h₂, rfl⟩
    exact bmDP_le_orderedDist_of_treeEquiv w h₁ h₂
  apply le_antisymm
  · obtain ⟨t₁', t₂', h₁, h₂, heq⟩ := exists_treeEquiv_orderedDist_eq_bmDP w t₁ t₂
    exact csInf_le hbdd ⟨t₁', t₂', h₁, h₂, heq⟩
  · refine le_csInf hne ?_
    rintro d ⟨t₁', t₂', h₁, h₂, rfl⟩
    exact bmDP_le_orderedDist_of_treeEquiv w h₁ h₂

end BestMatch

/-! ### 3. Metric Criteria (A1)–(A3) and Quotient MetricSpace on T -/

section BestMatchMetricProperties

variable {β : Type u}

/-- Distance between identical constant trees vanishes for any weight function `w`. -/
theorem bmDP_constTree_self [PseudoMetricSpace β] (w : ℕ → ℝ) (x : β) :
    ∀ m : ℕ, bmDP w (CompleteBinaryTree.constTree x m) (CompleteBinaryTree.constTree x m) = 0
  | 0 => by simp
  | m + 1 => by
    simp [bmDP_constTree_self (fun d ↦ w (d + 1)) x m]

/-- Criterion (A1): Symmetry `\mathrm{D_{BM}}(T_1, T_2) = \mathrm{D_{BM}}(T_2, T_1)`. -/
theorem bmDP_comm [PseudoMetricSpace β] :
    ∀ {m : ℕ} (w : ℕ → ℝ) (t₁ t₂ : CompleteBinaryTree β m),
      bmDP w t₁ t₂ = bmDP w t₂ t₁
  | 0, w, .leaf x, .leaf y => by simp [dist_comm]
  | _ + 1, w, .node x l₁ r₁, .node y l₂ r₂ => by
    simp only [bmDP_node, dist_comm]
    rw [bmDP_comm (fun d ↦ w (d + 1)) l₁ l₂, bmDP_comm (fun d ↦ w (d + 1)) r₁ r₂,
      bmDP_comm (fun d ↦ w (d + 1)) l₁ r₂, bmDP_comm (fun d ↦ w (d + 1)) r₁ l₂]
    have h1 : bmDP (fun d ↦ w (d + 1)) l₂ r₁ + bmDP (fun d ↦ w (d + 1)) r₂ l₁ =
        bmDP (fun d ↦ w (d + 1)) r₂ l₁ + bmDP (fun d ↦ w (d + 1)) l₂ r₁ := add_comm _ _
    rw [h1]

/-- Criterion (A2a): Non-negativity `\mathrm{D_{BM}}(T_1, T_2) \ge 0`. -/
theorem bmDP_nonneg [PseudoMetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₂ : CompleteBinaryTree β m) :
    0 ≤ bmDP w t₁ t₂ := by
  obtain ⟨t₁', t₂', _, _, heq⟩ := exists_treeEquiv_orderedDist_eq_bmDP w t₁ t₂
  rw [← heq]
  exact orderedDist_nonneg hw t₁' t₂'

theorem bmDP_self [PseudoMetricSpace β] {w : ℕ → ℝ} (hw : IsPosWeight w) {m : ℕ}
    (t : CompleteBinaryTree β m) :
    bmDP w t t = 0 := by
  have hle : bmDP w t t ≤ orderedDist w t t :=
    bmDP_le_orderedDist_of_treeEquiv w (treeEquiv_refl t) (treeEquiv_refl t)
  rw [orderedDist_self] at hle
  exact le_antisymm hle (bmDP_nonneg hw t t)

/-- Invariance of `\mathrm{D_{BM}}` under unordered tree equivalence `T₁ ~ T₁'` and `T₂ ~ T₂'`. -/
theorem bmDP_congr [Dist β] {m : ℕ} (w : ℕ → ℝ) {t₁ t₁' t₂ t₂' : CompleteBinaryTree β m}
    (h₁ : TreeEquiv t₁ t₁') (h₂ : TreeEquiv t₂ t₂') :
    bmDP w t₁ t₂ = bmDP w t₁' t₂' := by
  apply le_antisymm
  · obtain ⟨u₁, u₂, hu₁, hu₂, heq⟩ := exists_treeEquiv_orderedDist_eq_bmDP w t₁' t₂'
    rw [← heq]
    exact bmDP_le_orderedDist_of_treeEquiv w (treeEquiv_trans h₁ hu₁) (treeEquiv_trans h₂ hu₂)
  · obtain ⟨u₁, u₂, hu₁, hu₂, heq⟩ := exists_treeEquiv_orderedDist_eq_bmDP w t₁ t₂
    rw [← heq]
    exact bmDP_le_orderedDist_of_treeEquiv w
      (treeEquiv_trans (treeEquiv_symm h₁) hu₁) (treeEquiv_trans (treeEquiv_symm h₂) hu₂)

/-- Criterion (A2b): `\mathrm{D_{BM}}(T_1, T_2) = 0 \iff T_1 \sim T_2` for positive weights. -/
theorem bmDP_eq_zero_iff [MetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₂ : CompleteBinaryTree β m) :
    bmDP w t₁ t₂ = 0 ↔ TreeEquiv t₁ t₂ := by
  constructor
  · intro hzero
    obtain ⟨t₁', t₂', h₁, h₂, heq⟩ := exists_treeEquiv_orderedDist_eq_bmDP w t₁ t₂
    rw [← heq] at hzero
    have hEq : t₁' = t₂' := (orderedDist_eq_zero_iff hw t₁' t₂').mp hzero
    subst hEq
    exact treeEquiv_trans h₁ (treeEquiv_symm h₂)
  · intro heq
    rw [bmDP_congr w heq (treeEquiv_refl t₂), bmDP_self hw]

/-- Criterion (A3): Triangle inequality
`\mathrm{D_{BM}}(T_1, T_3) \le \mathrm{D_{BM}}(T_1, T_2) + \mathrm{D_{BM}}(T_2, T_3)`. -/
theorem bmDP_triangle [PseudoMetricSpace β] :
    ∀ {m : ℕ} {w : ℕ → ℝ} (_hw : IsPosWeight w) (t₁ t₂ t₃ : CompleteBinaryTree β m),
      bmDP w t₁ t₃ ≤ bmDP w t₁ t₂ + bmDP w t₂ t₃
  | 0, w, hw, .leaf x, .leaf y, .leaf z => by
    simp only [bmDP_leaf]
    have h := dist_triangle x y z
    nlinarith [hw 0]
  | _ + 1, w, hw, .node x l₁ r₁, .node y l₂ r₂, .node z l₃ r₃ => by
    let w' := fun d ↦ w (d + 1)
    have h0 := dist_triangle x y z
    have hll_ll := bmDP_triangle hw.shift l₁ l₂ l₃
    have hrr_rr := bmDP_triangle hw.shift r₁ r₂ r₃
    have hlr_rl := bmDP_triangle hw.shift l₁ r₂ l₃
    have hrl_lr := bmDP_triangle hw.shift r₁ l₂ r₃
    have hll_lr := bmDP_triangle hw.shift l₁ l₂ r₃
    have hrr_rl := bmDP_triangle hw.shift r₁ r₂ l₃
    have hlr_rr := bmDP_triangle hw.shift l₁ r₂ r₃
    have hrl_ll := bmDP_triangle hw.shift r₁ l₂ l₃
    simp only [bmDP_node]
    have hmin_bound :
        min (bmDP w' l₁ l₃ + bmDP w' r₁ r₃) (bmDP w' l₁ r₃ + bmDP w' r₁ l₃) ≤
          min (bmDP w' l₁ l₂ + bmDP w' r₁ r₂) (bmDP w' l₁ r₂ + bmDP w' r₁ l₂) +
          min (bmDP w' l₂ l₃ + bmDP w' r₂ r₃) (bmDP w' l₂ r₃ + bmDP w' r₂ l₃) := by
      rcases le_total (bmDP w' l₁ l₂ + bmDP w' r₁ r₂)
        (bmDP w' l₁ r₂ + bmDP w' r₁ l₂) with h1 | h1 <;>
      rcases le_total (bmDP w' l₂ l₃ + bmDP w' r₂ r₃)
        (bmDP w' l₂ r₃ + bmDP w' r₂ l₃) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_left h1, min_eq_right h2]
        exact le_trans (min_le_right _ _) (by linarith)
      · rw [min_eq_right h1, min_eq_left h2]
        exact le_trans (min_le_right _ _) (by linarith)
      · rw [min_eq_right h1, min_eq_right h2]
        exact le_trans (min_le_left _ _) (by linarith)
    nlinarith [hw 0]

/-- Robustness under label perturbations: changing labels of `t₁` to `t₁'` shifts `\mathrm{D_{BM}}`
by at most `\mathrm{D_{OT}}(t₁, t₁')` (at most `1` when one vertex label changes under unit
weights and the discrete metric). -/
theorem abs_bmDP_sub_le_orderedDist [PseudoMetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₁' t₂ : CompleteBinaryTree β m) :
    |bmDP w t₁ t₂ - bmDP w t₁' t₂| ≤ orderedDist w t₁ t₁' := by
  have h1 : bmDP w t₁ t₂ ≤ bmDP w t₁ t₁' + bmDP w t₁' t₂ := bmDP_triangle hw t₁ t₁' t₂
  have h2 : bmDP w t₁' t₂ ≤ bmDP w t₁' t₁ + bmDP w t₁ t₂ := bmDP_triangle hw t₁' t₁ t₂
  have h3 : bmDP w t₁ t₁' ≤ orderedDist w t₁ t₁' :=
    bmDP_le_orderedDist_of_treeEquiv w (treeEquiv_refl t₁) (treeEquiv_refl t₁')
  rw [bmDP_comm w t₁' t₁] at h2
  rw [abs_le]
  constructor <;> linarith

namespace UnorderedCompleteTree

/-- Best-match metric `\mathrm{D_{BM}}` descended to the quotient space `\mathcal{T}` of
unordered trees. -/
@[expose] def dBM [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} :
    UnorderedCompleteTree β m → UnorderedCompleteTree β m → ℝ :=
  Quotient.lift₂ (bmDP w) (fun _ _ _ _ h₁ h₂ ↦ bmDP_congr w h₁ h₂)

@[simp, grind =]
theorem dBM_mk [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) :
    dBM w (Quotient.mk (treeEquivSetoid β m) t₁) (Quotient.mk (treeEquivSetoid β m) t₂) =
      bmDP w t₁ t₂ := rfl

/-- Best-match distance with positive weights defines a `MetricSpace` on the space `\mathcal{T}`
of rooted unordered trees. -/
@[instance_reducible]
def bestMatchMetricSpace [MetricSpace β] {w : ℕ → ℝ} (hw : IsPosWeight w) (m : ℕ) :
    MetricSpace (UnorderedCompleteTree β m) where
  dist := dBM w
  dist_self := Quotient.ind fun t ↦ bmDP_self hw t
  dist_comm := Quotient.ind₂ fun t₁ t₂ ↦ bmDP_comm w t₁ t₂
  dist_triangle := by
    intro q₁ q₂ q₃
    refine Quotient.inductionOn₃ q₁ q₂ q₃ fun t₁ t₂ t₃ ↦ ?_
    exact bmDP_triangle hw t₁ t₂ t₃
  eq_of_dist_eq_zero := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ h ↦ ?_
    exact Quotient.sound ((bmDP_eq_zero_iff hw t₁ t₂).mp h)

end UnorderedCompleteTree

/-- Completing two trees of edge depth `≤ m` to level `m + 1` instead of level `m` leaves
`\mathrm{D_{BM}}` unchanged. -/
theorem bmDP_complete_succ {α : Type u} [PseudoMetricSpace (Option α)] :
    ∀ {m : ℕ} (w : ℕ → ℝ) {t₁ t₂ : BinaryTree α},
      edgeDepth t₁ ≤ m → edgeDepth t₂ ≤ m →
      bmDP w (completeTree t₁ (m + 1)) (completeTree t₂ (m + 1)) =
        bmDP w (completeTree t₁ m) (completeTree t₂ m)
  | 0, w, t₁, t₂, h₁, h₂ => by
    have hd₁ : edgeDepth t₁ = 0 := Nat.eq_zero_of_le_zero h₁
    have hd₂ : edgeDepth t₂ = 0 := Nat.eq_zero_of_le_zero h₂
    rw [completeTree_eq_constTree_none_of_edgeDepth_zero hd₁ 0,
      completeTree_eq_constTree_none_of_edgeDepth_zero hd₂ 0]
    rw [CompleteBinaryTree.eq_leaf_rootLabel (completeTree t₁ 0),
      CompleteBinaryTree.eq_leaf_rootLabel (completeTree t₂ 0)]
    simp
  | m + 1, w, t₁, t₂, h₁, h₂ => by
    cases t₁ with
    | nil =>
      cases t₂ with
      | nil => simp [bmDP_constTree_self]
      | node b l₂ r₂ =>
        have hl₂ : edgeDepth l₂ ≤ m := edgeDepth_left_le h₂
        have hr₂ : edgeDepth r₂ ≤ m := edgeDepth_right_le h₂
        change bmDP w
            (.node none (completeTree .nil (m + 1)) (completeTree .nil (m + 1)))
            (.node (some b) (completeTree l₂ (m + 1)) (completeTree r₂ (m + 1))) =
          bmDP w (.node none (completeTree .nil m) (completeTree .nil m))
            (.node (some b) (completeTree l₂ m) (completeTree r₂ m))
        simp only [bmDP_node]
        rw [bmDP_complete_succ (fun d ↦ w (d + 1)) (t₁ := .nil) (Nat.zero_le m) hl₂,
          bmDP_complete_succ (fun d ↦ w (d + 1)) (t₁ := .nil) (Nat.zero_le m) hr₂]
    | node a l₁ r₁ =>
      have hl₁ : edgeDepth l₁ ≤ m := edgeDepth_left_le h₁
      have hr₁ : edgeDepth r₁ ≤ m := edgeDepth_right_le h₁
      cases t₂ with
      | nil =>
        change bmDP w
            (.node (some a) (completeTree l₁ (m + 1)) (completeTree r₁ (m + 1)))
            (.node none (completeTree .nil (m + 1)) (completeTree .nil (m + 1))) =
          bmDP w (.node (some a) (completeTree l₁ m) (completeTree r₁ m))
            (.node none (completeTree .nil m) (completeTree .nil m))
        simp only [bmDP_node]
        rw [bmDP_complete_succ (fun d ↦ w (d + 1)) (t₂ := .nil) hl₁ (Nat.zero_le m),
          bmDP_complete_succ (fun d ↦ w (d + 1)) (t₂ := .nil) hr₁ (Nat.zero_le m)]
      | node b l₂ r₂ =>
        have hl₂ : edgeDepth l₂ ≤ m := edgeDepth_left_le h₂
        have hr₂ : edgeDepth r₂ ≤ m := edgeDepth_right_le h₂
        simp only [completeTree_node_succ, bmDP_node]
        rw [bmDP_complete_succ (fun d ↦ w (d + 1)) hl₁ hl₂,
          bmDP_complete_succ (fun d ↦ w (d + 1)) hr₁ hr₂,
          bmDP_complete_succ (fun d ↦ w (d + 1)) hl₁ hr₂,
          bmDP_complete_succ (fun d ↦ w (d + 1)) hr₁ hl₂]

/-- Independence of `\mathrm{D_{BM}}(T_1, T_2)` from the completion depth
`m ≥ max (edgeDepth T_1) (edgeDepth T_2)`. -/
theorem bmDP_complete_eq_of_ge {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    {t₁ t₂ : BinaryTree α} {m₁ m₂ : ℕ}
    (hm₁ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m₁)
    (hm₂ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m₂) :
    bmDP w (completeTree t₁ m₁) (completeTree t₂ m₁) =
      bmDP w (completeTree t₁ m₂) (completeTree t₂ m₂) := by
  have aux : ∀ {m k : ℕ}, edgeDepth t₁ ≤ m → edgeDepth t₂ ≤ m →
      bmDP w (completeTree t₁ (m + k)) (completeTree t₂ (m + k)) =
        bmDP w (completeTree t₁ m) (completeTree t₂ m) := by
    intro m k h₁ h₂
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,
        bmDP_complete_succ w (le_trans h₁ (Nat.le_add_right m k))
          (le_trans h₂ (Nat.le_add_right m k))]
      exact ih
  let m₀ := max (edgeDepth t₁) (edgeDepth t₂)
  have h₁ : edgeDepth t₁ ≤ m₀ := Nat.le_max_left _ _
  have h₂ : edgeDepth t₂ ≤ m₀ := Nat.le_max_right _ _
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hm₁
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hm₂
  rw [aux h₁ h₂, aux h₁ h₂]

/-- Depth-independent best-match distance `\mathrm{D_{BM}}(T_1, T_2)` between uncompleted binary
trees, evaluated at canonical completion depth `max (edgeDepth T_1) (edgeDepth T_2)`. -/
def dBMUnordered {α : Type u} [Dist (Option α)] (w : ℕ → ℝ) (t₁ t₂ : BinaryTree α) : ℝ :=
  bmDP w (completeTree t₁ (max (edgeDepth t₁) (edgeDepth t₂)))
    (completeTree t₂ (max (edgeDepth t₁) (edgeDepth t₂)))

theorem dBMUnordered_eq_bmDP {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    {t₁ t₂ : BinaryTree α} {m : ℕ} (hm : max (edgeDepth t₁) (edgeDepth t₂) ≤ m) :
    dBMUnordered w t₁ t₂ = bmDP w (completeTree t₁ m) (completeTree t₂ m) :=
  bmDP_complete_eq_of_ge w le_rfl hm

theorem dBMUnordered_comm {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    (t₁ t₂ : BinaryTree α) : dBMUnordered w t₁ t₂ = dBMUnordered w t₂ t₁ := by
  unfold dBMUnordered
  rw [max_comm (edgeDepth t₁) (edgeDepth t₂)]
  exact bmDP_comm w _ _

theorem dBMUnordered_nonneg {α : Type u} [PseudoMetricSpace (Option α)] {w : ℕ → ℝ}
    (hw : IsPosWeight w) (t₁ t₂ : BinaryTree α) : 0 ≤ dBMUnordered w t₁ t₂ :=
  bmDP_nonneg hw _ _

theorem dBMUnordered_congr {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ)
    {t₁ t₁' t₂ t₂' : BinaryTree α}
    (h₁ : OrderedTreeEquiv t₁ t₁') (h₂ : OrderedTreeEquiv t₂ t₂') :
    dBMUnordered w t₁ t₂ = dBMUnordered w t₁' t₂' := by
  let m := max (max (edgeDepth t₁) (edgeDepth t₂)) (max (edgeDepth t₁') (edgeDepth t₂'))
  have hm₁ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m := le_max_left _ _
  have hm₂ : max (edgeDepth t₁') (edgeDepth t₂') ≤ m := le_max_right _ _
  rw [dBMUnordered_eq_bmDP w hm₁, dBMUnordered_eq_bmDP w hm₂]
  have he₁ : TreeEquiv (completeTree t₁ m) (completeTree t₁' m) :=
    (orderedTreeEquiv_iff_treeEquiv_complete
      (le_trans (le_max_left _ _) hm₁) (le_trans (le_max_left _ _) hm₂)).mp h₁
  have he₂ : TreeEquiv (completeTree t₂ m) (completeTree t₂' m) :=
    (orderedTreeEquiv_iff_treeEquiv_complete
      (le_trans (le_max_right _ _) hm₁) (le_trans (le_max_right _ _) hm₂)).mp h₂
  exact bmDP_congr w he₁ he₂

theorem dBMUnordered_triangle {α : Type u} [PseudoMetricSpace (Option α)] {w : ℕ → ℝ}
    (hw : IsPosWeight w) (t₁ t₂ t₃ : BinaryTree α) :
    dBMUnordered w t₁ t₃ ≤ dBMUnordered w t₁ t₂ + dBMUnordered w t₂ t₃ := by
  let m := max (edgeDepth t₁) (max (edgeDepth t₂) (edgeDepth t₃))
  have hm₁₂ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m :=
    max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hm₂₃ : max (edgeDepth t₂) (edgeDepth t₃) ≤ m :=
    max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm₁₃ : max (edgeDepth t₁) (edgeDepth t₃) ≤ m :=
    max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [dBMUnordered_eq_bmDP w hm₁₃, dBMUnordered_eq_bmDP w hm₁₂, dBMUnordered_eq_bmDP w hm₂₃]
  exact bmDP_triangle hw _ _ _

theorem dBMUnordered_eq_zero_iff {α : Type u} [MetricSpace (Option α)] {w : ℕ → ℝ}
    (hw : IsPosWeight w) (t₁ t₂ : BinaryTree α) :
    dBMUnordered w t₁ t₂ = 0 ↔ OrderedTreeEquiv t₁ t₂ := by
  rw [dBMUnordered, bmDP_eq_zero_iff hw]
  exact (orderedTreeEquiv_iff_treeEquiv_complete (le_max_left _ _) (le_max_right _ _)).symm

namespace UnorderedTree

/-- Best-match metric `\mathrm{D_{BM}}` on the depth-independent quotient space `\mathcal{T}` of
all rooted unordered binary trees. -/
@[expose] def dBM {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ) :
    UnorderedTree α → UnorderedTree α → ℝ :=
  Quotient.lift₂ (dBMUnordered w) (fun _ _ _ _ h₁ h₂ ↦ dBMUnordered_congr w h₁ h₂)

@[simp, grind =]
theorem dBM_mk {α : Type u} [PseudoMetricSpace (Option α)] (w : ℕ → ℝ) (t₁ t₂ : BinaryTree α) :
    dBM w (Quotient.mk (orderedTreeEquivSetoid α) t₁)
        (Quotient.mk (orderedTreeEquivSetoid α) t₂) =
      dBMUnordered w t₁ t₂ := rfl

/-- Best-match distance with positive weights defines a `MetricSpace` on the depth-independent
space `\mathcal{T}` of rooted unordered trees. -/
@[instance_reducible]
def bestMatchMetricSpace {α : Type u} [MetricSpace (Option α)] {w : ℕ → ℝ} (hw : IsPosWeight w) :
    MetricSpace (UnorderedTree α) where
  dist := dBM w
  dist_self := Quotient.ind fun t ↦ (dBMUnordered_eq_zero_iff hw t t).mpr (orderedTreeEquiv_refl t)
  dist_comm := Quotient.ind₂ fun t₁ t₂ ↦ dBMUnordered_comm w t₁ t₂
  dist_triangle := by
    intro q₁ q₂ q₃
    refine Quotient.inductionOn₃ q₁ q₂ q₃ fun t₁ t₂ t₃ ↦ ?_
    exact dBMUnordered_triangle hw t₁ t₂ t₃
  eq_of_dist_eq_zero := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ h ↦ ?_
    exact Quotient.sound ((dBMUnordered_eq_zero_iff hw t₁ t₂).mp h)

end UnorderedTree

end BestMatchMetricProperties

/-! ### 4. Computational Complexity Recurrences (Section 4.3) -/

section Complexity

/-- Step count `g(m)` for computing `\mathrm{D_{BM}}` between two `m`-level binary trees:
`g(0) = 1` and `g(m + 1) = 4 g(m) + 4`. -/
@[expose] def binaryBmSteps : ℕ → ℕ
  | 0 => 1
  | m + 1 => 4 * binaryBmSteps m + 4

@[simp, grind =]
theorem binaryBmSteps_zero : binaryBmSteps 0 = 1 := rfl

@[simp, grind =]
theorem binaryBmSteps_succ (m : ℕ) :
    binaryBmSteps (m + 1) = 4 * binaryBmSteps m + 4 := rfl

/-- Exact step counter attached to the recursive DP execution of `bmDP`: `1` step at leaves and
`4` local arithmetic/`min` steps plus the four recursive subcalls at internal vertices. -/
def bmDPSteps {β : Type u} :
    ∀ {m : ℕ}, CompleteBinaryTree β m → CompleteBinaryTree β m → ℕ
  | 0, .leaf _, .leaf _ => 1
  | _ + 1, .node _ l₁ r₁, .node _ l₂ r₂ =>
      4 + bmDPSteps l₁ l₂ + bmDPSteps r₁ r₂ + bmDPSteps l₁ r₂ + bmDPSteps r₁ l₂

/-- Every pair of `m`-level trees incurs the exact same step count `binaryBmSteps m` in `bmDP`
(so worst-case and expected time complexity are equal). -/
theorem bmDPSteps_eq_binaryBmSteps {β : Type u} :
    ∀ {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m), bmDPSteps t₁ t₂ = binaryBmSteps m
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node _ l₁ r₁, .node _ l₂ r₂ => by
    simp only [bmDPSteps, binaryBmSteps_succ,
      bmDPSteps_eq_binaryBmSteps l₁ l₂, bmDPSteps_eq_binaryBmSteps r₁ r₂,
      bmDPSteps_eq_binaryBmSteps l₁ r₂, bmDPSteps_eq_binaryBmSteps r₁ l₂]
    omega

/-- Vertex count `n = 2^(m + 1) - 1` of a completed `m`-level binary tree. -/
@[expose] def completeTreeSize (m : ℕ) : ℕ := 2 ^ (m + 1) - 1

theorem completeTreeSize_eq_numVertices {β : Type u} {m : ℕ} (t : CompleteBinaryTree β m) :
    t.numVertices = completeTreeSize m :=
  t.numVertices_eq

/-- Vertex count `\sum_{i=0}^{m} k^i = (k^{m+1} - 1)/(k - 1)` of a completed `m`-level `k`-ary
tree. -/
@[expose] def karyTreeSize (k m : ℕ) : ℕ := ∑ i ∈ Finset.range (m + 1), k ^ i

theorem karyTreeSize_def (k m : ℕ) :
    karyTreeSize k m = ∑ i ∈ Finset.range (m + 1), k ^ i := rfl

theorem karyTreeSize_cast_eq {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (karyTreeSize k m : ℝ) = ((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_sub_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold karyTreeSize
  rw [Nat.cast_sum]
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.cast_one, pow_one]
    field_simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_pow]
    field_simp
    ring

theorem karyTreeSize_le_pow_succ {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    karyTreeSize k m ≤ k ^ (m + 1) := by
  have hcast : (karyTreeSize k m : ℝ) ≤ ((k ^ (m + 1) : ℕ) : ℝ) := by
    rw [karyTreeSize_cast_eq hk m, Nat.cast_pow]
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk_sub_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    rw [div_le_iff₀ (by linarith)]
    have hpow_nonneg : 0 ≤ (k : ℝ) ^ (m + 1) := by positivity
    nlinarith
  exact_mod_cast hcast

/-- Closed-form complexity formula `g(m) = 4^{m+1} \cdot 7/12 - 4/3` for binary trees. -/
theorem binaryBmSteps_closed_form (m : ℕ) :
    (binaryBmSteps m : ℝ) = (4 : ℝ) ^ (m + 1) * (7 / 12) - 4 / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    simp only [binaryBmSteps_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih]
    ring

/-- Explicit quadratic upper bound `g(m) ≤ (7/3) * n^2` in terms of `n = 2^(m+1) - 1`. -/
theorem binaryBmSteps_le_sq (m : ℕ) :
    (binaryBmSteps m : ℝ) ≤ (7 / 3 : ℝ) * (completeTreeSize m : ℝ) ^ 2 := by
  rw [binaryBmSteps_closed_form]
  have h2m : (2 : ℝ) ^ m ≤ (completeTreeSize m : ℝ) := by
    have hnat : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by
      have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hcast : ((2 ^ m : ℕ) : ℝ) ≤ ((completeTreeSize m : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [completeTreeSize] using hcast
  have h4m : ((4 : ℝ) ^ m) ≤ (completeTreeSize m : ℝ) ^ 2 := by
    have hsq : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
  have hpow4 : (4 : ℝ) ^ (m + 1) * (7 / 12) = (7 / 3) * (4 : ℝ) ^ m := by ring
  linarith

/-- Asymptotic `\mathcal{O}(n^2)` time complexity for binary `\mathrm{D_{BM}}` in terms of tree
size `n = 2^(m + 1) - 1`. -/
theorem binaryBmSteps_isBigO :
    (fun m : ℕ ↦ (binaryBmSteps m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (7 / 3 : ℝ) (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (binaryBmSteps m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (completeTreeSize m : ℝ) ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  exact binaryBmSteps_le_sq m

/-- Asymptotic `\mathcal{O}(n^2)` time complexity directly for the DP step counter `bmDPSteps`
on any family of `m`-level binary trees. -/
theorem bmDPSteps_isBigO {β : Type u} (t₁ t₂ : ∀ m : ℕ, CompleteBinaryTree β m) :
    (fun m : ℕ ↦ (bmDPSteps (t₁ m) (t₂ m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ) ^ 2) := by
  simp_rw [bmDPSteps_eq_binaryBmSteps]
  exact binaryBmSteps_isBigO

/-- Step count `g_k(m)` for computing `\mathrm{D_{BM}}` between two `m`-level `k`-ary trees:
`g_k(0) = 1` and `g_k(m + 1) = k^2 g_k(m) + k \cdot k!`. -/
@[expose] def karyBmSteps (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => k ^ 2 * karyBmSteps k m + k * Nat.factorial k

@[simp, grind =]
theorem karyBmSteps_zero (k : ℕ) : karyBmSteps k 0 = 1 := rfl

@[simp, grind =]
theorem karyBmSteps_succ (k m : ℕ) :
    karyBmSteps k (m + 1) = k ^ 2 * karyBmSteps k m + k * Nat.factorial k := rfl

/-- Closed-form `\mathcal{O}(n^2)` complexity formula for `k`-ary trees (`k ≥ 2`). -/
theorem karyBmSteps_closed_form {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (karyBmSteps k m : ℝ) =
      (1 / (k : ℝ) ^ 2 + ((k - 1).factorial : ℝ) / ((k : ℝ) ^ 2 - 1)) *
        ((k : ℝ) ^ 2) ^ (m + 1) -
      ((k : ℝ) * (k.factorial : ℝ)) / ((k : ℝ) ^ 2 - 1) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hk2_sub_ne : (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hfac : ((k.factorial : ℕ) : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 + k' - 1 = 1 + k' by omega, show 2 + k' = (1 + k') + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul]
  induction m with
  | zero =>
    simp only [karyBmSteps_zero, Nat.cast_one]
    rw [hfac]
    field_simp
    ring
  | succ m ih =>
    simp only [karyBmSteps_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ih]
    rw [hfac]
    field_simp
    ring

/-- Asymptotic `\mathcal{O}(n^2)` time complexity for `k`-ary `\mathrm{D_{BM}}` (`k ≥ 2`) in terms
of `n = (k^{m + 1} - 1) / (k - 1)`. -/
theorem karyBmSteps_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun m : ℕ ↦ (karyBmSteps k m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) ^ 2) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk2_sub_pos : 0 < (k : ℝ) ^ 2 - 1 := by nlinarith
  let C : ℝ := (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2 + ((k - 1).factorial : ℝ) / ((k : ℝ) ^ 2 - 1))
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (karyBmSteps k m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, karyBmSteps_closed_form hk m]
  have hkm_nonneg : 0 ≤ (k : ℝ) ^ m := pow_nonneg (by linarith) m
  have h1_le_km : (1 : ℝ) ≤ (k : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hkm_le_n : (k : ℝ) ^ m ≤ ((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1) := by
    rw [le_div_iff₀ hk_sub_pos]
    have hpow : (k : ℝ) ^ (m + 1) = (k : ℝ) * (k : ℝ) ^ m := by ring
    nlinarith
  have hpow_sq : ((k : ℝ) ^ 2) ^ m ≤ (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) ^ 2 := by
    have hsq : ((k : ℝ) ^ m) ^ 2 = ((k : ℝ) ^ 2) ^ m := by ring
    nlinarith
  have hcoeff_nonneg :
      0 ≤ (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2 + ((k - 1).factorial : ℝ) / ((k : ℝ) ^ 2 - 1)) := by
    positivity
  have htail_nonneg : 0 ≤ ((k : ℝ) * (k.factorial : ℝ)) / ((k : ℝ) ^ 2 - 1) := by positivity
  have hlead :
      (1 / (k : ℝ) ^ 2 + ((k - 1).factorial : ℝ) / ((k : ℝ) ^ 2 - 1)) *
          ((k : ℝ) ^ 2) ^ (m + 1) =
        C * ((k : ℝ) ^ 2) ^ m := by
    simp only [C]
    ring
  nlinarith

/-- Total space `2n + (m + 1)` used to store both completed `m`-level binary trees and the
recursion stack of depth `m + 1` in `bmDP`. -/
@[expose] def binaryBmSpace (m : ℕ) : ℕ := 2 * completeTreeSize m + (m + 1)

/-- Auxiliary recursion-stack space `m + 1` used by `bmDP` on `m`-level binary trees. -/
@[expose] def binaryBmAuxSpace (m : ℕ) : ℕ := m + 1

private theorem succ_le_completeTreeSize (m : ℕ) : m + 1 ≤ completeTreeSize m := by
  have hle : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  unfold completeTreeSize
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- Asymptotic `\mathcal{O}(n)` auxiliary stack space complexity for `bmDP`. -/
theorem binaryBmAuxSpace_isBigO :
    (fun m : ℕ ↦ (binaryBmAuxSpace m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (binaryBmAuxSpace m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (completeTreeSize m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul]
  exact_mod_cast succ_le_completeTreeSize m

/-- Asymptotic `\mathcal{O}(n)` total space complexity for `\mathrm{D_{BM}}`. -/
theorem binaryBmSpace_isBigO :
    (fun m : ℕ ↦ (binaryBmSpace m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (binaryBmSpace m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (completeTreeSize m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hle := succ_le_completeTreeSize m
  have htot : binaryBmSpace m ≤ 3 * completeTreeSize m := by
    unfold binaryBmSpace
    omega
  exact_mod_cast htot

/-- Total space `2 * n_k + (m + 1)` for `k`-ary `\mathrm{D_{BM}}` (`k ≥ 2`). -/
@[expose] def karyBmSpace (k m : ℕ) : ℕ := 2 * karyTreeSize k m + (m + 1)

/-- Asymptotic `\mathcal{O}(n)` space complexity for `k`-ary `\mathrm{D_{BM}}` (`k ≥ 2`). -/
theorem karyBmSpace_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun m : ℕ ↦ (karyBmSpace k m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (karyTreeSize k m : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (karyBmSpace k m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (karyTreeSize k m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hsucc : m + 1 ≤ karyTreeSize k m := by
    unfold karyTreeSize
    calc m + 1 = ∑ _i ∈ Finset.range (m + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (m + 1), k ^ i :=
        Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i k (by omega)
  have htot : karyBmSpace k m ≤ 3 * karyTreeSize k m := by
    unfold karyBmSpace
    omega
  exact_mod_cast htot

end Complexity

attribute [nolint defsWithUnderscore]
  UnorderedCompleteTree.bestMatchMetricSpace
  UnorderedCompleteTree.dBM
  UnorderedTree.bestMatchMetricSpace
  UnorderedTree.dBM
  binaryBmAuxSpace
  binaryBmSpace
  binaryBmSteps
  bmDP
  bmDPSteps
  completeTreeSize
  dBM
  dBMUnordered
  equivTrees
  karyBmSpace
  karyBmSteps
  karyTreeSize

end Papers.arxiv_2103_11553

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
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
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
  `Papers.arxiv_2103_11553.UnorderedCompleteTree.bestMatchMetricSpace`: verification of metric
  criteria (A1)–(A3) on the quotient space `\mathcal{T}` of unordered trees.
- `Papers.arxiv_2103_11553.abs_bmDP_sub_le_orderedDist`: robustness under label perturbations.
- `Papers.arxiv_2103_11553.binaryBmSteps`, `Papers.arxiv_2103_11553.binaryBmSteps_closed_form`,
  `Papers.arxiv_2103_11553.karyBmSteps`, `Papers.arxiv_2103_11553.karyBmSteps_closed_form`:
  exact step-count recurrences and closed-form `\mathcal{O}(n^2)` complexity formulas for binary
  and general `k`-ary trees.

## Source correspondence

- `Two_metrics_on_trees.tex`:
  - Section 4.1 (lines 376–382): `equivTrees`, `dBM`, `bmDP_comm`, `bmDP_nonneg`,
    `bmDP_eq_zero_iff`, `bmDP_triangle`, `bmDP_congr`, `UnorderedCompleteTree.bestMatchMetricSpace`,
    `abs_bmDP_sub_le_orderedDist`.
  - Section 4.2, Algorithm `\ref{bm}` (lines 383–448): `bmDP`,
    `exists_treeEquiv_orderedDist_eq_bmDP`, `bmDP_le_orderedDist_of_treeEquiv`, `dBM_eq_bmDP`,
    `bmDP_complete_succ`, `bmDP_complete_eq_of_ge`.
  - Section 4.3 (lines 449–450): `binaryBmSteps`, `binaryBmSteps_closed_form`, `karyBmSteps`,
    `karyBmSteps_closed_form`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11553

universe u

/-! ### 1. Finite Enumeration of Equivalence Classes -/

section EquivEnumeration

variable {β : Type u}

/-- Finite list of all completed `m`-level ordered trees equivalent to `t`. -/
def equivTrees : ∀ {m : ℕ}, CompleteBinaryTree β m → List (CompleteBinaryTree β m)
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
def bmDP [Dist β] (w : ℕ → ℝ) :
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
def dBM [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} :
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

end BestMatchMetricProperties

/-! ### 4. Computational Complexity Recurrences (Section 4.3) -/

section Complexity

/-- Step count `g(m)` for computing `\mathrm{D_{BM}}` between two `m`-level binary trees:
`g(0) = 1` and `g(m + 1) = 4 g(m) + 4`. -/
def binaryBmSteps : ℕ → ℕ
  | 0 => 1
  | m + 1 => 4 * binaryBmSteps m + 4

@[simp, grind =]
theorem binaryBmSteps_zero : binaryBmSteps 0 = 1 := rfl

@[simp, grind =]
theorem binaryBmSteps_succ (m : ℕ) :
    binaryBmSteps (m + 1) = 4 * binaryBmSteps m + 4 := rfl

/-- Closed-form complexity formula `g(m) = 4^{m+1} \cdot 7/12 - 4/3` for binary trees. -/
theorem binaryBmSteps_closed_form (m : ℕ) :
    (binaryBmSteps m : ℝ) = (4 : ℝ) ^ (m + 1) * (7 / 12) - 4 / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    simp only [binaryBmSteps_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih]
    ring

/-- Step count `g_k(m)` for computing `\mathrm{D_{BM}}` between two `m`-level `k`-ary trees:
`g_k(0) = 1` and `g_k(m + 1) = k^2 g_k(m) + k \cdot k!`. -/
def karyBmSteps (k : ℕ) : ℕ → ℕ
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

end Complexity

end Papers.arxiv_2103_11553

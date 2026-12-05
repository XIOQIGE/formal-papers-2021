module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blelloch, Magdalen Dobson, "The
   Geometry of Tree-Based Sorting", arXiv:2110.11836, https://arxiv.org/abs/2110.11836. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SplayTree.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2110_11836.TopTree

import Mathlib.Tactic.Linarith

/-!
# Binary Search Tree Model and Top-Tree Reconfiguration

This module formalizes the unit-cost binary search tree (BST) model of Sleator–Tarjan,
Wilber, and Demaine et al. (`sec: prelims`, `main.tex:274-279`) and proves the linear-cost
top-tree reconfiguration theorem needed for the unconditional proof of Demaine et al.'s
simulation of arborally satisfied point sets.

## Main definitions

* `BSTAction`, `BSTAction.step`, `BSTAction.run`, `BSTAction.visited`: pointer moves
  (left/right/parent) and rotations on `Cslib.DataStructure.SplayTree.Focus`.
* `BSTSearch`, `BSTExecution`, `permAccessSeq`, `optBSTCost`: single-query searches,
  offline BST executions, and `OPT_BST(t₀, π)`.

## Main results

* `BSTAction.elements_and_ordered_run`: BST actions preserve key sets and BST ordering.
* `exists_topTree_reconfig`: any two ordered BSTs sharing a top tree `τ` and its hanging
  subtrees can be reconfigured in at most `16 * τ.card + 1` cost while visiting all of `τ`.
* `exists_full_reconfig`: any two ordered BSTs on the same key set can be reconfigured in
  linear cost.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree
open Cslib.DataStructure.SplayTree

/-! ### Unit-cost BST actions -/

section Actions

variable {α : Type*}

/-- Elementary unit-cost actions in the BST model (`main.tex:274-279`): move the pointer to
the left child, right child, or parent, or rotate the current node with its parent. -/
inductive BSTAction : Type
  | moveLeft
  | moveRight
  | moveParent
  | rotateWithParent
  deriving DecidableEq, Repr

/-- Execute a single BST action on a focused node. Returns `none` if inapplicable. -/
@[expose] def BSTAction.step : BSTAction → Focus α → Option (Focus α)
  | .moveLeft, f =>
      match f.leftSub with
      | .nil => none
      | .node a l r => some ⟨a, l, r, .left f.key f.rightSub :: f.ctx⟩
  | .moveRight, f =>
      match f.rightSub with
      | .nil => none
      | .node a l r => some ⟨a, l, r, .right f.leftSub f.key :: f.ctx⟩
  | .moveParent, f =>
      match f.ctx with
      | [] => none
      | .left p r :: rest => some ⟨p, f.sub, r, rest⟩
      | .right l p :: rest => some ⟨p, l, f.sub, rest⟩
  | .rotateWithParent, f =>
      match f.ctx with
      | [] => none
      | .left p r :: rest => some ⟨f.key, f.leftSub, .node p f.rightSub r, rest⟩
      | .right l p :: rest => some ⟨f.key, .node p l f.leftSub, f.rightSub, rest⟩

/-- Execute a sequence of BST actions from an initial focus. -/
@[expose] def BSTAction.run : List BSTAction → Focus α → Option (Focus α)
  | [], f => some f
  | a :: as, f => (a.step f).bind (BSTAction.run as)

@[simp] theorem BSTAction.run_nil (f : Focus α) : BSTAction.run [] f = some f := rfl

@[simp] theorem BSTAction.run_cons (a : BSTAction) (as : List BSTAction) (f : Focus α) :
    BSTAction.run (a :: as) f = (a.step f).bind (BSTAction.run as) := rfl

theorem BSTAction.run_append (as bs : List BSTAction) (f : Focus α) :
    BSTAction.run (as ++ bs) f = (BSTAction.run as f).bind (BSTAction.run bs) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, run_cons]
    cases h : a.step f with
    | none => rfl
    | some f' => exact ih f'

/-- Build the root focus of a non-empty binary tree. -/
@[expose] def rootFocus : BinaryTree α → Option (Focus α)
  | .nil => none
  | .node a l r => some ⟨a, l, r, []⟩

theorem rootFocus_toTree {t : BinaryTree α} {f : Focus α} (hf : rootFocus t = some f) :
    f.toTree = t := by
  cases t with
  | nil => simp [rootFocus] at hf
  | node a l r =>
    simp only [rootFocus, Option.some.injEq] at hf
    subst hf
    rfl

/-- Reversibility of a single BST action in at most 3 BST actions. -/
theorem BSTAction.exists_reverse_step {a : BSTAction} {f f' : Focus α} (h : a.step f = some f') :
    ∃ rev : List BSTAction, rev.length ≤ 3 ∧ BSTAction.run rev f' = some f := by
  cases a with
  | moveLeft =>
    cases hl : f.leftSub with
    | nil => simp [step, hl] at h
    | node x l r =>
      simp only [step, hl, Option.some.injEq] at h
      subst h
      refine ⟨[.moveParent], by decide, ?_⟩
      cases f; simp_all [run, step, Focus.sub]
  | moveRight =>
    cases hr : f.rightSub with
    | nil => simp [step, hr] at h
    | node x l r =>
      simp only [step, hr, Option.some.injEq] at h
      subst h
      refine ⟨[.moveParent], by decide, ?_⟩
      cases f; simp_all [run, step, Focus.sub]
  | moveParent =>
    cases hc : f.ctx with
    | nil => simp [step, hc] at h
    | cons fr rest =>
      cases fr with
      | left p r =>
        simp only [step, hc, Option.some.injEq] at h
        subst h
        refine ⟨[.moveLeft], by decide, ?_⟩
        cases f; simp_all [run, step, Focus.sub]
      | right l p =>
        simp only [step, hc, Option.some.injEq] at h
        subst h
        refine ⟨[.moveRight], by decide, ?_⟩
        cases f; simp_all [run, step, Focus.sub]
  | rotateWithParent =>
    cases hc : f.ctx with
    | nil => simp [step, hc] at h
    | cons fr rest =>
      cases fr with
      | left p r =>
        simp only [step, hc, Option.some.injEq] at h
        subst h
        refine ⟨[.moveRight, .rotateWithParent, .moveLeft], by decide, ?_⟩
        cases f; simp_all [run, step]
      | right l p =>
        simp only [step, hc, Option.some.injEq] at h
        subst h
        refine ⟨[.moveLeft, .rotateWithParent, .moveRight], by decide, ?_⟩
        cases f; simp_all [run, step]

/-- Reversibility of a sequence of BST actions: any trace of length `L` reverses in `≤ 3 * L`. -/
theorem BSTAction.exists_reverse_run {as : List BSTAction} {f f' : Focus α}
    (h : BSTAction.run as f = some f') :
    ∃ rev : List BSTAction, rev.length ≤ 3 * as.length ∧ BSTAction.run rev f' = some f := by
  induction as generalizing f with
  | nil =>
    simp only [run_nil, Option.some.injEq] at h
    exact ⟨[], by simp, by simp [h]⟩
  | cons a as ih =>
    simp only [run_cons] at h
    cases hs : a.step f with
    | none => simp [hs] at h
    | some f₁ =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨rev₁, hlen₁, hrun₁⟩ := exists_reverse_step hs
      obtain ⟨rev₂, hlen₂, hrun₂⟩ := ih h
      refine ⟨rev₂ ++ rev₁, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        omega
      · rw [run_append, hrun₂, Option.bind_some, hrun₁]

end Actions

/-! ### Ordered BST semantics, searches, and offline executions -/

section BSTExecutions

variable {α : Type*} [LinearOrder α]

/-- Set of keys visited during a sequence of BST actions (including the starting node). -/
def BSTAction.visited : List BSTAction → Focus α → Finset α
  | [], f => {f.key}
  | a :: as, f =>
      insert f.key (match a.step f with
        | none => ∅
        | some f' => BSTAction.visited as f')

theorem BSTAction.mem_visited_self (as : List BSTAction) (f : Focus α) :
    f.key ∈ BSTAction.visited as f := by
  cases as <;> simp [visited]

theorem BSTAction.visited_append {as bs : List BSTAction} {f f₁ : Focus α}
    (h : BSTAction.run as f = some f₁) :
    BSTAction.visited (as ++ bs) f = BSTAction.visited as f ∪ BSTAction.visited bs f₁ := by
  induction as generalizing f with
  | nil =>
    simp only [run_nil, Option.some.injEq] at h
    subst h
    simp [visited, mem_visited_self]
  | cons a as ih =>
    simp only [run_cons] at h
    cases hs : a.step f with
    | none => simp [hs] at h
    | some f' =>
      simp only [hs, Option.bind_some] at h
      simp only [List.cons_append, visited, hs, ih h, Finset.insert_union]

/-- Every single BST action preserves the key set of the underlying tree. -/
theorem BSTAction.elements_step {a : BSTAction} {f f' : Focus α} (h : a.step f = some f') :
    elements f'.toTree = elements f.toTree := by
  cases a with
  | moveLeft =>
    cases hl : f.leftSub with
    | nil => simp [step, hl] at h
    | node x l r =>
      simp only [step, hl, Option.some.injEq] at h; subst h
      simp [Focus.toTree, Focus.sub, hl]
  | moveRight =>
    cases hr : f.rightSub with
    | nil => simp [step, hr] at h
    | node x l r =>
      simp only [step, hr, Option.some.injEq] at h; subst h
      simp [Focus.toTree, Focus.sub, hr]
  | moveParent =>
    cases hc : f.ctx with
    | nil => simp [step, hc] at h
    | cons fr rest =>
      cases fr with
      | left p r =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simp [Focus.toTree, Focus.sub, hc]
      | right l p =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simp [Focus.toTree, Focus.sub, hc]
  | rotateWithParent =>
    cases hc : f.ctx with
    | nil => simp [step, hc] at h
    | cons fr rest =>
      cases fr with
      | left p r =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simp only [Focus.toTree, Focus.sub, hc, plug_left]
        exact elements_plug_congr rest (by
          simp only [elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
            Finset.insert_comm f.key p])
      | right l p =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simp only [Focus.toTree, Focus.sub, hc, plug_right]
        exact elements_plug_congr rest (by
          simp only [elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
            Finset.insert_comm f.key p])

/-- Every single BST action preserves the BST ordering invariant. -/
theorem BSTAction.ordered_step {a : BSTAction} {f f' : Focus α} (h : a.step f = some f')
    (ho : Ordered f.toTree) : Ordered f'.toTree := by
  cases a with
  | moveLeft =>
    cases hl : f.leftSub with
    | nil => simp [step, hl] at h
    | node x l r =>
      simp only [step, hl, Option.some.injEq] at h; subst h
      simpa [Focus.toTree, Focus.sub, hl] using ho
  | moveRight =>
    cases hr : f.rightSub with
    | nil => simp [step, hr] at h
    | node x l r =>
      simp only [step, hr, Option.some.injEq] at h; subst h
      simpa [Focus.toTree, Focus.sub, hr] using ho
  | moveParent =>
    cases hc : f.ctx with
    | nil => simp [step, hc] at h
    | cons fr rest =>
      cases fr with
      | left p r =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simpa [Focus.toTree, Focus.sub, hc] using ho
      | right l p =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simpa [Focus.toTree, Focus.sub, hc] using ho
  | rotateWithParent =>
    cases hc : f.ctx with
    | nil => simp [step, hc] at h
    | cons fr rest =>
      cases fr with
      | left p r =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simp only [Focus.toTree, Focus.sub, hc, plug_left] at ho ⊢
        refine ordered_plug_congr rest (by
          simp only [elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
            Finset.insert_comm f.key p]) (fun hsub => ?_) ho
        obtain ⟨⟨hl, hr, hlf, hfr⟩, hro, hlp, hpr⟩ := hsub
        have hfp : f.key < p := hlp f.key (by simp)
        refine ⟨hl, ⟨hr, hro, fun y hy => hlp y (by simp [hy]), hpr⟩, hlf, fun y hy => ?_⟩
        rcases mem_elements_node.mp hy with rfl | hy | hy
        · exact hfp
        · exact hfr y hy
        · exact hfp.trans (hpr y hy)
      | right l p =>
        simp only [step, hc, Option.some.injEq] at h; subst h
        simp only [Focus.toTree, Focus.sub, hc, plug_right] at ho ⊢
        refine ordered_plug_congr rest (by
          simp only [elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
            Finset.insert_comm f.key p]) (fun hsub => ?_) ho
        obtain ⟨hlo, ⟨hl, hr, hlf, hfr⟩, hlp, hpr⟩ := hsub
        have hpf : p < f.key := hpr f.key (by simp)
        refine ⟨⟨hlo, hl, hlp, fun y hy => hpr y (by simp [hy])⟩, hr, fun y hy => ?_, hfr⟩
        rcases mem_elements_node.mp hy with rfl | hy | hy
        · exact hpf
        · exact (hlp y hy).trans hpf
        · exact hlf y hy

/-- Executing a sequence of BST actions preserves key elements and BST ordering. -/
theorem BSTAction.elements_and_ordered_run {as : List BSTAction} {f f' : Focus α}
    (h : BSTAction.run as f = some f') (ho : Ordered f.toTree) :
    elements f'.toTree = elements f.toTree ∧ Ordered f'.toTree := by
  induction as generalizing f with
  | nil =>
    simp only [run_nil, Option.some.injEq] at h
    exact h ▸ ⟨rfl, ho⟩
  | cons a as ih =>
    simp only [run_cons] at h
    cases hs : a.step f with
    | none => simp [hs] at h
    | some f₁ =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨he, ho'⟩ := ih h (ordered_step hs ho)
      exact ⟨he.trans (elements_step hs), ho'⟩

end BSTExecutions

section BSTExecutionTypes

/-- A single valid BST search for key `x` transforming tree `t₁` into `t₂`. -/
structure BSTSearch (α : Type*) [LinearOrder α] (t₁ t₂ : BinaryTree α) (x : α) where
  /-- Sequence of pointer moves and rotations performed during the search. -/
  actions : List BSTAction
  /-- Initial focus at the root of `t₁`. -/
  initFocus : Focus α
  /-- Final focus at the end of the search. -/
  endFocus : Focus α
  /-- Search starts at the root of `t₁`. -/
  init_eq : rootFocus t₁ = some initFocus
  /-- Executing `actions` from `initFocus` succeeds and ends at `endFocus`. -/
  run_eq : BSTAction.run actions initFocus = some endFocus
  /-- The resulting tree is `t₂`. -/
  end_eq : endFocus.toTree = t₂
  /-- The searched key `x` is visited during the search. -/
  visited_target : x ∈ BSTAction.visited actions initFocus

/-- Cost of a single BST search: 1 for touching the root plus 1 per pointer move/rotation. -/
@[expose] def BSTSearch.cost {α : Type*} [LinearOrder α] {t₁ t₂ : BinaryTree α} {x : α}
    (s : BSTSearch α t₁ t₂ x) : ℕ :=
  s.actions.length + 1

/-- An offline BST execution serving an access sequence `xs` from initial BST `t₀`. -/
inductive BSTExecution (α : Type*) [LinearOrder α] :
    BinaryTree α → List α → BinaryTree α → Type _
  | nil (t : BinaryTree α) : BSTExecution α t [] t
  | cons {t₀ t₁ t₂ : BinaryTree α} {x : α} {xs : List α}
      (step : BSTSearch α t₀ t₁ x) (rest : BSTExecution α t₁ xs t₂) :
      BSTExecution α t₀ (x :: xs) t₂

/-- Total cost of a BST execution (sum of costs of all searches). -/
@[expose] def BSTExecution.cost {α : Type*} [LinearOrder α] :
    {t₀ t₂ : BinaryTree α} → {xs : List α} → BSTExecution α t₀ xs t₂ → ℕ
  | _, _, _, .nil _ => 0
  | _, _, _, .cons s rest => s.cost + rest.cost

@[simp] theorem BSTExecution.cost_nil {α : Type*} [LinearOrder α] (t : BinaryTree α) :
    (BSTExecution.nil t).cost = 0 := rfl

@[simp] theorem BSTExecution.cost_cons {α : Type*} [LinearOrder α]
    {t₀ t₁ t₂ : BinaryTree α} {x : α} {xs : List α}
    (s : BSTSearch α t₀ t₁ x) (rest : BSTExecution α t₁ xs t₂) :
    (BSTExecution.cons s rest).cost = s.cost + rest.cost := rfl

/-- Casting the access sequence along an equality preserves `BSTExecution.cost`. -/
theorem BSTExecution.cost_cast {α : Type*} [LinearOrder α] {t₀ t₂ : BinaryTree α}
    {xs ys : List α} (h : xs = ys) (e : BSTExecution α t₀ xs t₂) : (h ▸ e).cost = e.cost := by
  subst h; rfl

/-- The access sequence corresponding to a permutation `π : Equiv.Perm (Fin n)`. -/
@[expose] def permAccessSeq {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Fin n) :=
  List.ofFn π

theorem permAccessSeq_cons_drop {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    permAccessSeq π = π ⟨0, hn⟩ :: (List.ofFn π).drop 1 := by
  unfold permAccessSeq
  conv_lhs =>
    rw [← List.drop_zero (l := List.ofFn π), List.drop_eq_getElem_cons (by simp [hn]),
      List.getElem_ofFn]

/-- Optimal offline BST cost `OPT_BST(t₀, π)` (`main.tex:226, 229`) for serving permutation `π`
from an initial ordered BST `t₀` on `Fin n`. -/
noncomputable def optBSTCost {n : ℕ} (t₀ : BinaryTree (Fin n)) (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf { c : ℕ | ∃ (t₁ : BinaryTree (Fin n)) (e : BSTExecution (Fin n) t₀ (permAccessSeq π) t₁),
    e.cost = c }

/-- Any valid offline BST execution upper-bounds `optBSTCost`. -/
theorem optBSTCost_le {n : ℕ} {t₀ t₁ : BinaryTree (Fin n)} {π : Equiv.Perm (Fin n)}
    (e : BSTExecution (Fin n) t₀ (permAccessSeq π) t₁) :
    optBSTCost t₀ π ≤ e.cost :=
  Nat.sInf_le ⟨t₁, e, rfl⟩

end BSTExecutionTypes

/-! ### Top-tree reconfiguration via right-leaning spines -/

section Reconfiguration

variable {α : Type*} [LinearOrder α]

/-- Predicate asserting that the top tree `τ` inside `t` is a pure right-leaning spine:
every node `a ∈ τ` has its left child disjoint from `τ`. -/
def IsRightSpineTop (τ : Finset α) : BinaryTree α → Prop
  | .nil => True
  | .node a l r =>
      if a ∈ τ then Disjoint (elements l) τ ∧ IsRightSpineTop τ r
      else Disjoint (elements (.node a l r)) τ

private theorem isRightSpineTop_of_disjoint {τ : Finset α} {t : BinaryTree α}
    (hd : Disjoint (elements t) τ) : IsRightSpineTop τ t := by
  cases t with
  | nil => trivial
  | node a l r =>
    have ha : a ∉ τ := fun h => Finset.disjoint_left.mp hd (by simp) h
    simp [IsRightSpineTop, ha, hd]

private theorem hangingSubtrees_of_disjoint {τ : Finset α} {t : BinaryTree α}
    (hd : Disjoint (elements t) τ) :
    hangingSubtrees t τ = if t = .nil then [] else [t] := by
  cases t with
  | nil => simp [hangingSubtrees_nil]
  | node a l r =>
    have ha : a ∉ τ := fun h => Finset.disjoint_left.mp hd (by simp) h
    simp [hangingSubtrees_node, ha]

private theorem rightSpine_min_key {τ : Finset α} {a : α} {l r : BinaryTree α}
    (ho : Ordered (.node a l r)) (hs : IsRightSpineTop τ (.node a l r)) (ha : a ∈ τ) :
    ∀ x ∈ τ ∩ elements (.node a l r), a ≤ x := by
  intro x hx
  obtain ⟨hxτ, hxe⟩ := Finset.mem_inter.mp hx
  simp only [IsRightSpineTop, ha, ↓reduceIte] at hs
  rcases mem_elements_node.mp hxe with rfl | hxl | hxr
  · exact le_rfl
  · exact (Finset.disjoint_left.mp hs.1 hxl hxτ).elim
  · exact (ho.2.2.2 x hxr).le

private theorem rightSpine_unique {τ : Finset α} {t₁ t₂ : BinaryTree α}
    (ho₁ : Ordered t₁) (ho₂ : Ordered t₂)
    (hs₁ : IsRightSpineTop τ t₁) (hs₂ : IsRightSpineTop τ t₂)
    (hK : τ ∩ elements t₁ = τ ∩ elements t₂)
    (hH : (hangingSubtrees t₁ τ).toFinset = (hangingSubtrees t₂ τ).toFinset) :
    t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | node a₂ l₂ r₂ =>
      by_cases ha₂ : a₂ ∈ τ
      · have hmem : a₂ ∈ τ ∩ elements (.node a₂ l₂ r₂) := Finset.mem_inter.mpr ⟨ha₂, by simp⟩
        rw [← hK] at hmem; simp [elements] at hmem
      · have hmem : BinaryTree.node a₂ l₂ r₂ ∈ (hangingSubtrees (.node a₂ l₂ r₂) τ).toFinset := by
          simp [hangingSubtrees_node, ha₂]
        rw [← hH] at hmem; simp at hmem
  | node a₁ l₁ r₁ _ ihr₁ =>
    cases t₂ with
    | nil =>
      by_cases ha₁ : a₁ ∈ τ
      · have hmem : a₁ ∈ τ ∩ elements (.node a₁ l₁ r₁) := Finset.mem_inter.mpr ⟨ha₁, by simp⟩
        rw [hK] at hmem; simp [elements] at hmem
      · have hmem : BinaryTree.node a₁ l₁ r₁ ∈ (hangingSubtrees (.node a₁ l₁ r₁) τ).toFinset := by
          simp [hangingSubtrees_node, ha₁]
        rw [hH] at hmem; simp at hmem
    | node a₂ l₂ r₂ =>
      by_cases ha₁ : a₁ ∈ τ
      · have ha₁_in₂ : a₁ ∈ τ ∩ elements (.node a₂ l₂ r₂) := by
          rw [← hK]; exact Finset.mem_inter.mpr ⟨ha₁, by simp⟩
        have ha₂ : a₂ ∈ τ := by
          by_contra hna₂
          simp only [IsRightSpineTop, hna₂, ↓reduceIte] at hs₂
          exact Finset.disjoint_left.mp hs₂ (Finset.mem_inter.mp ha₁_in₂).2 ha₁
        have ha_eq : a₁ = a₂ := le_antisymm
          (rightSpine_min_key ho₁ hs₁ ha₁ a₂
            (by rw [hK]; exact Finset.mem_inter.mpr ⟨ha₂, by simp⟩))
          (rightSpine_min_key ho₂ hs₂ ha₂ a₁ ha₁_in₂)
        subst ha_eq
        simp only [IsRightSpineTop, ha₁, ↓reduceIte] at hs₁ hs₂
        have hhl₁ := hangingSubtrees_of_disjoint hs₁.1
        have hhl₂ := hangingSubtrees_of_disjoint hs₂.1
        have hH' : (hangingSubtrees l₁ τ).toFinset ∪ (hangingSubtrees r₁ τ).toFinset =
            (hangingSubtrees l₂ τ).toFinset ∪ (hangingSubtrees r₂ τ).toFinset := by
          simpa [hangingSubtrees_node, ha₁] using hH
        have hl_eq : l₁ = l₂ := by
          cases l₁ with
          | nil =>
            cases l₂ with
            | nil => rfl
            | node b₂ ll₂ lr₂ =>
              have hmem : BinaryTree.node b₂ ll₂ lr₂ ∈
                  (hangingSubtrees (.node b₂ ll₂ lr₂) τ).toFinset := by rw [hhl₂]; simp
              have hmem1 : BinaryTree.node b₂ ll₂ lr₂ ∈
                  (hangingSubtrees (.nil : BinaryTree α) τ).toFinset ∪
                  (hangingSubtrees r₁ τ).toFinset := by
                rw [hH']; exact Finset.mem_union_left _ hmem
              simp only [hangingSubtrees_nil, List.toFinset_nil, Finset.empty_union,
                List.mem_toFinset] at hmem1
              exact (lt_asymm (ho₂.2.2.1 b₂ (by simp))
                (ho₁.2.2.2 b₂ (elements_subset_of_mem_hangingSubtrees hmem1 (by simp)))).elim
          | node b₁ ll₁ lr₁ =>
            have hmem : BinaryTree.node b₁ ll₁ lr₁ ∈
                (hangingSubtrees (.node b₁ ll₁ lr₁) τ).toFinset := by rw [hhl₁]; simp
            have hmem2 : BinaryTree.node b₁ ll₁ lr₁ ∈
                (hangingSubtrees l₂ τ).toFinset ∪ (hangingSubtrees r₂ τ).toFinset := by
              rw [← hH']; exact Finset.mem_union_left _ hmem
            rcases Finset.mem_union.mp hmem2 with hl2 | hr2
            · rw [hhl₂] at hl2
              split_ifs at hl2
              · simp at hl2
              · simpa using hl2
            · rw [List.mem_toFinset] at hr2
              exact (lt_asymm (ho₁.2.2.1 b₁ (by simp))
                (ho₂.2.2.2 b₁ (elements_subset_of_mem_hangingSubtrees hr2 (by simp)))).elim
        subst hl_eq
        have hKr : τ ∩ elements r₁ = τ ∩ elements r₂ := by
          ext x; simp only [Finset.mem_inter]; constructor
          · rintro ⟨hxτ, hxr⟩
            have hmem : x ∈ τ ∩ elements (.node a₁ l₁ r₂) := by
              rw [← hK]
              exact Finset.mem_inter.mpr ⟨hxτ, mem_elements_node.mpr (Or.inr (Or.inr hxr))⟩
            rcases mem_elements_node.mp (Finset.mem_inter.mp hmem).2 with rfl | hxl | hxr₂
            · exact (lt_irrefl _ (ho₁.2.2.2 _ hxr)).elim
            · exact (Finset.disjoint_left.mp hs₂.1 hxl hxτ).elim
            · exact ⟨hxτ, hxr₂⟩
          · rintro ⟨hxτ, hxr⟩
            have hmem : x ∈ τ ∩ elements (.node a₁ l₁ r₁) := by
              rw [hK]
              exact Finset.mem_inter.mpr ⟨hxτ, mem_elements_node.mpr (Or.inr (Or.inr hxr))⟩
            rcases mem_elements_node.mp (Finset.mem_inter.mp hmem).2 with rfl | hxl | hxr₁
            · exact (lt_irrefl _ (ho₂.2.2.2 _ hxr)).elim
            · exact (Finset.disjoint_left.mp hs₁.1 hxl hxτ).elim
            · exact ⟨hxτ, hxr₁⟩
        have hHr : (hangingSubtrees r₁ τ).toFinset = (hangingSubtrees r₂ τ).toFinset := by
          ext s; constructor
          · intro hs
            have hs' : s ∈ (hangingSubtrees l₁ τ).toFinset ∪ (hangingSubtrees r₂ τ).toFinset := by
              rw [← hH']; exact Finset.mem_union_right _ hs
            rcases Finset.mem_union.mp hs' with hsl | hsr
            · rw [List.mem_toFinset] at hs hsl
              cases hsne : s with
              | nil => exact (ne_nil_of_mem_hangingSubtrees hs hsne).elim
              | node c lc rc =>
                exact (lt_asymm
                  (ho₂.2.2.1 c (elements_subset_of_mem_hangingSubtrees hsl (by simp [hsne])))
                  (ho₁.2.2.2 c (elements_subset_of_mem_hangingSubtrees hs (by simp [hsne])))).elim
            · exact hsr
          · intro hs
            have hs' : s ∈ (hangingSubtrees l₁ τ).toFinset ∪ (hangingSubtrees r₁ τ).toFinset := by
              rw [hH']; exact Finset.mem_union_right _ hs
            rcases Finset.mem_union.mp hs' with hsl | hsr
            · rw [List.mem_toFinset] at hs hsl
              cases hsne : s with
              | nil => exact (ne_nil_of_mem_hangingSubtrees hs hsne).elim
              | node c lc rc =>
                exact (lt_asymm
                  (ho₁.2.2.1 c (elements_subset_of_mem_hangingSubtrees hsl (by simp [hsne])))
                  (ho₂.2.2.2 c (elements_subset_of_mem_hangingSubtrees hs (by simp [hsne])))).elim
            · exact hsr
        rw [ihr₁ ho₁.2.1 ho₂.2.1 hs₁.2 hs₂.2 hKr hHr]
      · simp only [IsRightSpineTop, ha₁, ↓reduceIte] at hs₁
        have hKempty : τ ∩ elements (.node a₁ l₁ r₁) = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp hs₁.symm
        have ha₂ : a₂ ∉ τ := by
          intro ha₂
          have hmem : a₂ ∈ τ ∩ elements (.node a₂ l₂ r₂) := Finset.mem_inter.mpr ⟨ha₂, by simp⟩
          rw [← hK, hKempty] at hmem
          exact Finset.notMem_empty _ hmem
        have hmem1 : BinaryTree.node a₁ l₁ r₁ ∈
            (hangingSubtrees (.node a₂ l₂ r₂) τ).toFinset := by
          rw [← hH]; simp [hangingSubtrees_node, ha₁]
        simpa [hangingSubtrees_node, ha₂] using hmem1

private theorem rotateLeftChild_topTree_props {τ : Finset α} {a b : α}
    {ll lr r : BinaryTree α} (ho : Ordered (.node a (.node b ll lr) r))
    (hτ : IsTopTree (.node a (.node b ll lr) r) (τ ∩ elements (.node a (.node b ll lr) r)))
    (ha : a ∈ τ) (hb : b ∈ τ) :
    let t' : BinaryTree α := .node b ll (.node a lr r)
    elements t' = elements (.node a (.node b ll lr) r) ∧
    Ordered t' ∧
    IsTopTree t' (τ ∩ elements t') ∧
    hangingSubtrees t' τ = hangingSubtrees (.node a (.node b ll lr) r) τ := by
  intro t'
  have hel : elements t' = elements (.node a (.node b ll lr) r) := by
    simp only [t', elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
      Finset.insert_comm b a]
  have ho' : Ordered t' := by
    obtain ⟨⟨hll, hlr, hllb, hblr⟩, hr, hba, har⟩ := ho
    have hba' : b < a := hba b (by simp)
    refine ⟨hll, ⟨hlr, hr, fun y hy => hba y (by simp [hy]), har⟩, hllb, fun y hy => ?_⟩
    rcases mem_elements_node.mp hy with rfl | hy | hy
    · exact hba'
    · exact hblr y hy
    · exact hba'.trans (har y hy)
  have hτl := hτ.inter_left
  have hτll := hτl.inter_left
  have hτlr := hτl.inter_right
  have hτr := hτ.inter_right
  have hτ' : IsTopTree t' (τ ∩ elements t') := by
    refine ⟨Finset.inter_subset_right, fun x y hxy hy => ?_⟩
    have hyτ : y ∈ τ := (Finset.mem_inter.mp hy).1
    refine Finset.mem_inter.mpr ⟨?_, hxy.mem_left⟩
    rw [isAncestor_node] at hxy
    rcases hxy with ⟨rfl, _⟩ | hxy | hxy
    · exact hb
    · exact (Finset.mem_inter.mp
        (hτll.ancestor_mem x y hxy (Finset.mem_inter.mpr ⟨hyτ, hxy.mem_right⟩))).1
    · rw [isAncestor_node] at hxy
      rcases hxy with ⟨rfl, _⟩ | hxy | hxy
      · exact ha
      · exact (Finset.mem_inter.mp
          (hτlr.ancestor_mem x y hxy (Finset.mem_inter.mpr ⟨hyτ, hxy.mem_right⟩))).1
      · exact (Finset.mem_inter.mp
          (hτr.ancestor_mem x y hxy (Finset.mem_inter.mpr ⟨hyτ, hxy.mem_right⟩))).1
  have hhang : hangingSubtrees t' τ = hangingSubtrees (.node a (.node b ll lr) r) τ := by
    simp [t', hangingSubtrees_node, ha, hb, List.append_assoc]
  exact ⟨hel, ho', hτ', hhang⟩

/-- Number of nodes of `τ` lying on the right spine of `t`. -/
private def rightSpineLen (τ : Finset α) : BinaryTree α → ℕ
  | .nil => 0
  | .node a _ r => if a ∈ τ then 1 + rightSpineLen τ r else 0

private theorem rightSpineLen_le_card {τ : Finset α} {t : BinaryTree α} (ho : Ordered t) :
    rightSpineLen τ t ≤ (τ ∩ elements t).card := by
  induction t with
  | nil => simp [rightSpineLen]
  | node a l r _ ihr =>
    simp only [rightSpineLen]
    split_ifs with ha
    · have hlt : (τ ∩ elements r).card < (τ ∩ elements (.node a l r)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro z hz
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            mem_elements_node.mpr (Or.inr (Or.inr (Finset.mem_inter.mp hz).2))⟩
        · intro heq
          have hmem : a ∈ τ ∩ elements (.node a l r) := Finset.mem_inter.mpr ⟨ha, by simp⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (ho.2.2.2 _ (Finset.mem_inter.mp hmem).2)
      have := ihr ho.2.1
      omega
    · exact Nat.zero_le _

/-- Flatten the top tree `τ` of `f.sub` into a right-leaning spine, preserving `f.ctx` and
`hangingSubtrees`, visiting all of `τ ∩ elements f.sub`, in at most
`4 * (τ ∩ elements f.sub).card - 2 * rightSpineLen τ f.sub - 2` actions. -/
private theorem exists_flatten_sub_to_rightSpine {τ : Finset α} :
    ∀ (m : ℕ) (f : Focus α),
      Ordered f.sub →
      IsTopTree f.sub (τ ∩ elements f.sub) →
      f.key ∈ τ →
      2 * (τ ∩ elements f.sub).card - rightSpineLen τ f.sub ≤ m →
      ∃ (acts : List BSTAction) (f' : Focus α),
        BSTAction.run acts f = some f' ∧
        f'.ctx = f.ctx ∧
        elements f'.sub = elements f.sub ∧
        Ordered f'.sub ∧
        IsTopTree f'.sub (τ ∩ elements f'.sub) ∧
        IsRightSpineTop τ f'.sub ∧
        hangingSubtrees f'.sub τ = hangingSubtrees f.sub τ ∧
        τ ∩ elements f.sub ⊆ BSTAction.visited acts f ∧
        acts.length + 2 * rightSpineLen τ f.sub + 2 ≤ 4 * (τ ∩ elements f.sub).card := by
  intro m
  induction m with
  | zero =>
    intro f ho _ hf hm
    have hpos : 1 ≤ (τ ∩ elements f.sub).card :=
      Finset.card_pos.mpr ⟨f.key, Finset.mem_inter.mpr ⟨hf, by simp [Focus.sub]⟩⟩
    have hle := rightSpineLen_le_card (τ := τ) ho
    omega
  | succ m ih =>
    intro f ho hτ hf hm
    -- Unified helper when `Disjoint (elements f.leftSub) τ`:
    have handleDisjointLeft : Disjoint (elements f.leftSub) τ →
        ∃ (acts : List BSTAction) (f' : Focus α),
          BSTAction.run acts f = some f' ∧
          f'.ctx = f.ctx ∧
          elements f'.sub = elements f.sub ∧
          Ordered f'.sub ∧
          IsTopTree f'.sub (τ ∩ elements f'.sub) ∧
          IsRightSpineTop τ f'.sub ∧
          hangingSubtrees f'.sub τ = hangingSubtrees f.sub τ ∧
          τ ∩ elements f.sub ⊆ BSTAction.visited acts f ∧
          acts.length + 2 * rightSpineLen τ f.sub + 2 ≤ 4 * (τ ∩ elements f.sub).card := by
      intro hdisj_l
      have handleDisjointBoth : Disjoint (elements f.rightSub) τ →
          ∃ (acts : List BSTAction) (f' : Focus α),
            BSTAction.run acts f = some f' ∧ f'.ctx = f.ctx ∧
            elements f'.sub = elements f.sub ∧ Ordered f'.sub ∧
            IsTopTree f'.sub (τ ∩ elements f'.sub) ∧ IsRightSpineTop τ f'.sub ∧
            hangingSubtrees f'.sub τ = hangingSubtrees f.sub τ ∧
            τ ∩ elements f.sub ⊆ BSTAction.visited acts f ∧
            acts.length + 2 * rightSpineLen τ f.sub + 2 ≤ 4 * (τ ∩ elements f.sub).card := by
        intro hdisj_r
        refine ⟨[], f, rfl, rfl, rfl, ho, hτ, ?_, rfl, ?_, ?_⟩
        · simp only [Focus.sub, IsRightSpineTop, hf, ↓reduceIte]
          exact ⟨hdisj_l, isRightSpineTop_of_disjoint hdisj_r⟩
        · intro x hx
          obtain ⟨hxτ, hxe⟩ := Finset.mem_inter.mp hx
          rcases mem_elements_node.mp hxe with rfl | hxl | hxr
          · exact BSTAction.mem_visited_self [] f
          · exact (Finset.disjoint_left.mp hdisj_l hxl hxτ).elim
          · exact (Finset.disjoint_left.mp hdisj_r hxr hxτ).elim
        · have hset : τ ∩ elements f.sub = {f.key} := by
            ext x
            simp only [Focus.sub, Finset.mem_inter, mem_elements_node, Finset.mem_singleton]
            constructor
            · rintro ⟨hxτ, rfl | hxl | hxr⟩
              · rfl
              · exact (Finset.disjoint_left.mp hdisj_l hxl hxτ).elim
              · exact (Finset.disjoint_left.mp hdisj_r hxr hxτ).elim
            · rintro rfl; exact ⟨hf, Or.inl rfl⟩
          have hrs : rightSpineLen τ f.sub = 1 := by
            cases hr0 : f.rightSub with
            | nil => simp [Focus.sub, hr0, rightSpineLen, hf]
            | node xr rl rr =>
              have hxr : xr ∉ τ := fun h =>
                Finset.disjoint_left.mp hdisj_r (by simp [hr0]) h
              simp [Focus.sub, hr0, rightSpineLen, hf, hxr]
          rw [hset, Finset.card_singleton, hrs]
          simp
      cases hr : f.rightSub with
      | nil =>
        exact handleDisjointBoth (by simp [hr, elements])
      | node xr rl rr =>
        by_cases hxr : xr ∈ τ
        · have hsub_eq : f.sub = .node f.key f.leftSub (.node xr rl rr) := by
            simp [Focus.sub, hr]
          have hor : Ordered (.node xr rl rr) := (hsub_eq ▸ ho).2.1
          have hτr : IsTopTree (.node xr rl rr) (τ ∩ elements (.node xr rl rr)) :=
            (hsub_eq ▸ hτ).inter_right
          have hcard_split :
              (τ ∩ elements f.sub).card = 1 + (τ ∩ elements (.node xr rl rr)).card := by
            have heq : τ ∩ elements f.sub = insert f.key (τ ∩ elements (.node xr rl rr)) := by
              ext x
              simp only [hsub_eq, Finset.mem_inter, mem_elements_node, Finset.mem_insert]
              constructor
              · rintro ⟨hxτ, rfl | hxl | hxr'⟩
                · exact Or.inl rfl
                · exact (Finset.disjoint_left.mp hdisj_l hxl hxτ).elim
                · exact Or.inr ⟨hxτ, hxr'⟩
              · rintro (rfl | ⟨hxτ, hxr'⟩)
                · exact ⟨hf, Or.inl rfl⟩
                · exact ⟨hxτ, Or.inr (Or.inr hxr')⟩
            have hnot : f.key ∉ τ ∩ elements (.node xr rl rr) := fun h =>
              lt_irrefl _ ((hsub_eq ▸ ho).2.2.2 _ (Finset.mem_inter.mp h).2)
            rw [heq, Finset.card_insert_of_notMem hnot, Nat.add_comm]
          have hrs_split :
              rightSpineLen τ f.sub = 1 + rightSpineLen τ (.node xr rl rr) := by
            rw [hsub_eq]; simp [rightSpineLen, hf]
          let fR : Focus α := ⟨xr, rl, rr, .right f.leftSub f.key :: f.ctx⟩
          have hleR := rightSpineLen_le_card (τ := τ) hor
          have hmR : 2 * (τ ∩ elements fR.sub).card - rightSpineLen τ fR.sub ≤ m := by
            change 2 * (τ ∩ elements (.node xr rl rr)).card - rightSpineLen τ (.node xr rl rr) ≤ m
            omega
          obtain ⟨actsR, fR', hrunR, hctxR, helR, hoR', hτR', hspR', hhangR', hvisR, hlenR⟩ :=
            ih fR hor hτr hxr hmR
          let acts : List BSTAction := [.moveRight] ++ actsR ++ [.moveParent]
          let f' : Focus α := ⟨f.key, f.leftSub, fR'.sub, f.ctx⟩
          have hstep1 : BSTAction.moveRight.step f = some fR := by
            simp [BSTAction.step, hr, fR]
          have hstep3 : BSTAction.moveParent.step fR' = some f' := by
            rw [BSTAction.step, hctxR]
          have hrun : BSTAction.run acts f = some f' := by
            simp only [acts, BSTAction.run_append, BSTAction.run_cons, BSTAction.run_nil,
              Option.bind_some, hstep1, hrunR, hstep3]
          have hel' : elements f'.sub = elements f.sub := by
            change elements (.node f.key f.leftSub fR'.sub) = elements f.sub
            rw [hsub_eq, elements, elements, helR]
            rfl
          have ho' : Ordered f'.sub := by
            refine ⟨(hsub_eq ▸ ho).1, hoR', (hsub_eq ▸ ho).2.2.1, fun y hy => ?_⟩
            rw [helR] at hy; exact (hsub_eq ▸ ho).2.2.2 y hy
          have hτ' : IsTopTree f'.sub (τ ∩ elements f'.sub) := by
            refine ⟨Finset.inter_subset_right, fun x y hxy hy => ?_⟩
            refine Finset.mem_inter.mpr ⟨?_, hxy.mem_left⟩
            change IsAncestor (.node f.key f.leftSub fR'.sub) x y at hxy
            rw [isAncestor_node] at hxy
            rcases hxy with ⟨rfl, _⟩ | hxy | hxy
            · exact hf
            · exact (Finset.disjoint_left.mp hdisj_l hxy.mem_right
                (Finset.mem_inter.mp hy).1).elim
            · exact (Finset.mem_inter.mp
                (hτR'.ancestor_mem x y hxy (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
                  hxy.mem_right⟩))).1
          have hsp' : IsRightSpineTop τ f'.sub := by
            change IsRightSpineTop τ (.node f.key f.leftSub fR'.sub)
            simp only [IsRightSpineTop, hf, ↓reduceIte]
            exact ⟨hdisj_l, hspR'⟩
          have hhang' : hangingSubtrees f'.sub τ = hangingSubtrees f.sub τ := by
            change hangingSubtrees (.node f.key f.leftSub fR'.sub) τ = hangingSubtrees f.sub τ
            rw [hsub_eq, hangingSubtrees_node, hangingSubtrees_node]
            simp only [hf, ↓reduceIte]
            exact congrArg (hangingSubtrees f.leftSub τ ++ ·) hhangR'
          have hvis' : τ ∩ elements f.sub ⊆ BSTAction.visited acts f := by
            intro x hx
            have h1 : BSTAction.run ([BSTAction.moveRight] ++ actsR) f = some fR' := by
              simp [hstep1, hrunR]
            have hvis_eq : BSTAction.visited acts f =
                insert f.key
                  (BSTAction.visited actsR fR ∪ BSTAction.visited [.moveParent] fR') := by
              rw [show acts = ([BSTAction.moveRight] ++ actsR) ++ [.moveParent] from rfl,
                BSTAction.visited_append h1]
              simp only [List.singleton_append, BSTAction.visited, hstep1, Finset.insert_union]
            rw [hvis_eq]
            obtain ⟨hxτ, hxe⟩ := Finset.mem_inter.mp hx
            rw [hsub_eq, mem_elements_node] at hxe
            rcases hxe with rfl | hxl | hxr'
            · exact Finset.mem_insert_self _ _
            · exact (Finset.disjoint_left.mp hdisj_l hxl hxτ).elim
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (hvisR (Finset.mem_inter.mpr ⟨hxτ, hxr'⟩)))
          refine ⟨acts, f', hrun, rfl, hel', ho', hτ', hsp', hhang', hvis', ?_⟩
          have hlen_acts : acts.length = actsR.length + 2 := by simp [acts]
          change actsR.length + 2 * rightSpineLen τ (.node xr rl rr) + 2 ≤
            4 * (τ ∩ elements (.node xr rl rr)).card at hlenR
          omega
        · have hsub_eq : f.sub = .node f.key f.leftSub (.node xr rl rr) := by
            simp [Focus.sub, hr]
          have hτr := (hsub_eq ▸ hτ).inter_right
          have hdisj_r : Disjoint (elements f.rightSub) τ := by
            rw [hr]
            have hd := hτr.disjoint_of_root_notMem (fun h => hxr (Finset.mem_inter.mp h).1)
            exact Finset.disjoint_left.mpr fun z hz hzτ =>
              Finset.disjoint_left.mp hd hz (Finset.mem_inter.mpr ⟨hzτ, hz⟩)
          exact handleDisjointBoth hdisj_r
    -- Now case on leftSub:
    cases hl : f.leftSub with
    | nil =>
      exact handleDisjointLeft (by simp [hl, elements])
    | node xl ll lr =>
      by_cases hxl : xl ∈ τ
      · -- Rotate left child up: [moveLeft, rotateWithParent]
        have hsub_eq : f.sub = .node f.key (.node xl ll lr) f.rightSub := by
          simp [Focus.sub, hl]
        let f₁ : Focus α := ⟨xl, ll, lr, .left f.key f.rightSub :: f.ctx⟩
        let f₂ : Focus α := ⟨xl, ll, .node f.key lr f.rightSub, f.ctx⟩
        have hstep1 : BSTAction.moveLeft.step f = some f₁ := by
          simp [BSTAction.step, hl, f₁]
        have hstep2 : BSTAction.rotateWithParent.step f₁ = some f₂ := by
          simp [BSTAction.step, f₁, f₂]
        obtain ⟨hel₂, ho₂, hτ₂, hhang₂⟩ :=
          rotateLeftChild_topTree_props (hsub_eq ▸ ho) (hsub_eq ▸ hτ) hf hxl
        have helf₂ : elements f₂.sub = elements f.sub := by
          change elements (.node xl ll (.node f.key lr f.rightSub)) = elements f.sub
          rw [hsub_eq]; exact hel₂
        have hrs₂ : rightSpineLen τ f₂.sub = rightSpineLen τ f.sub + 1 := by
          change rightSpineLen τ (.node xl ll (.node f.key lr f.rightSub)) =
            rightSpineLen τ f.sub + 1
          rw [hsub_eq]
          simp [rightSpineLen, hf, hxl]
          omega
        have hle_f := rightSpineLen_le_card (τ := τ) ho
        have hle_f₂ := rightSpineLen_le_card (τ := τ) (by exact ho₂)
        have hm₂ : 2 * (τ ∩ elements f₂.sub).card - rightSpineLen τ f₂.sub ≤ m := by
          rw [helf₂, hrs₂]; omega
        obtain ⟨acts₂, f', hrun₂, hctx', hel', ho', hτ', hsp', hhang', hvis₂, hlen₂⟩ :=
          ih f₂ ho₂ hτ₂ hxl hm₂
        let acts : List BSTAction := [.moveLeft, .rotateWithParent] ++ acts₂
        have hrun12 : BSTAction.run [.moveLeft, .rotateWithParent] f = some f₂ := by
          simp [BSTAction.run, hstep1, hstep2]
        have hrun : BSTAction.run acts f = some f' := by
          rw [BSTAction.run_append, hrun12, Option.bind_some, hrun₂]
        have hvis' : τ ∩ elements f.sub ⊆ BSTAction.visited acts f := by
          rw [BSTAction.visited_append hrun12]
          exact fun x hx => Finset.mem_union_right _ (hvis₂ (helf₂.symm ▸ hx))
        have hhang_all : hangingSubtrees f'.sub τ = hangingSubtrees f.sub τ := by
          rw [hhang', show f₂.sub = .node xl ll (.node f.key lr f.rightSub) from rfl, hhang₂,
            ← hsub_eq]
        refine ⟨acts, f', hrun, hctx', hel'.trans helf₂, ho', hτ', hsp', hhang_all, hvis', ?_⟩
        have hlen_acts : acts.length = acts₂.length + 2 := by simp [acts]
        rw [helf₂, hrs₂] at hlen₂
        omega
      · have hsub_eq : f.sub = .node f.key (.node xl ll lr) f.rightSub := by
          simp [Focus.sub, hl]
        have hτl := (hsub_eq ▸ hτ).inter_left
        have hdisj_l : Disjoint (elements f.leftSub) τ := by
          rw [hl]
          have hd := hτl.disjoint_of_root_notMem (fun h => hxl (Finset.mem_inter.mp h).1)
          exact Finset.disjoint_left.mpr fun z hz hzτ =>
            Finset.disjoint_left.mp hd hz (Finset.mem_inter.mpr ⟨hzτ, hz⟩)
        exact handleDisjointLeft hdisj_l

/-- Top-tree reconfiguration theorem: given two ordered BSTs `t₁, t₂` sharing a non-empty top
tree `τ` and having the same set of hanging subtrees below `τ`, there exists a `BSTSearch`
transforming `t₁` into `t₂` of cost at most `16 * τ.card + 1` visiting any `x ∈ τ`. -/
theorem exists_topTree_reconfig {t₁ t₂ : BinaryTree α} {τ : Finset α}
    (ho₁ : Ordered t₁) (ho₂ : Ordered t₂)
    (hτ₁ : IsTopTree t₁ τ) (hτ₂ : IsTopTree t₂ τ)
    (hne : τ.Nonempty)
    (hH : (hangingSubtrees t₁ τ).toFinset = (hangingSubtrees t₂ τ).toFinset)
    {x : α} (hx : x ∈ τ) :
    ∃ s : BSTSearch α t₁ t₂ x, s.cost ≤ 16 * τ.card + 1 := by
  have ht₁_ne : t₁ ≠ .nil := by
    rintro rfl; obtain ⟨y, hy⟩ := hne; have := hτ₁.subset hy; simp [elements] at this
  have ht₂_ne : t₂ ≠ .nil := by
    rintro rfl; obtain ⟨y, hy⟩ := hne; have := hτ₂.subset hy; simp [elements] at this
  cases ht₁_eq : t₁ with
  | nil => exact (ht₁_ne ht₁_eq).elim
  | node a₁ l₁ r₁ =>
    cases ht₂_eq : t₂ with
    | nil => exact (ht₂_ne ht₂_eq).elim
    | node a₂ l₂ r₂ =>
      subst ht₁_eq; subst ht₂_eq
      have ha₁ : a₁ ∈ τ := hτ₁.root_mem hne
      have ha₂ : a₂ ∈ τ := hτ₂.root_mem hne
      let f₁ : Focus α := ⟨a₁, l₁, r₁, []⟩
      let f₂ : Focus α := ⟨a₂, l₂, r₂, []⟩
      have hτ₁' : τ ∩ elements f₁.sub = τ := Finset.inter_eq_left.mpr hτ₁.subset
      have hτ₂' : τ ∩ elements f₂.sub = τ := Finset.inter_eq_left.mpr hτ₂.subset
      obtain ⟨acts₁, s₁, hrun₁, hctx₁, hel₁, ho₁', _, hsp₁, hhang₁, hvis₁, hlen₁⟩ :=
        exists_flatten_sub_to_rightSpine
          (2 * (τ ∩ elements f₁.sub).card - rightSpineLen τ f₁.sub)
          f₁ ho₁ (hτ₁'.symm ▸ hτ₁) ha₁ le_rfl
      obtain ⟨acts₂, s₂, hrun₂, hctx₂, hel₂, ho₂', _, hsp₂, hhang₂, _, hlen₂⟩ :=
        exists_flatten_sub_to_rightSpine
          (2 * (τ ∩ elements f₂.sub).card - rightSpineLen τ f₂.sub)
          f₂ ho₂ (hτ₂'.symm ▸ hτ₂) ha₂ le_rfl
      have hsub_eq : s₁.sub = s₂.sub := rightSpine_unique ho₁' ho₂' hsp₁ hsp₂
        (by rw [hel₁, hel₂, hτ₁', hτ₂']) (by rw [hhang₁, hhang₂]; exact hH)
      have hf_eq : s₁ = s₂ := by
        cases s₁; cases s₂
        simp only [Focus.sub, BinaryTree.node.injEq] at hsub_eq
        simp only [f₁, f₂] at hctx₁ hctx₂
        obtain ⟨rfl, rfl, rfl⟩ := hsub_eq
        rw [hctx₁, hctx₂]
      obtain ⟨rev₂, hlen_rev, hrun_rev⟩ := BSTAction.exists_reverse_run hrun₂
      have hrun_all : BSTAction.run (acts₁ ++ rev₂) f₁ = some f₂ := by
        rw [BSTAction.run_append, hrun₁, Option.bind_some, hf_eq, hrun_rev]
      have hvis_x : x ∈ BSTAction.visited (acts₁ ++ rev₂) f₁ := by
        rw [BSTAction.visited_append hrun₁]
        exact Finset.mem_union_left _ (hvis₁ (hτ₁'.symm ▸ hx))
      refine ⟨⟨acts₁ ++ rev₂, f₁, f₂, rfl, hrun_all, rfl, hvis_x⟩, ?_⟩
      simp only [BSTSearch.cost, List.length_append]
      rw [hτ₁'] at hlen₁
      rw [hτ₂'] at hlen₂
      omega

/-- Any ordered BST `t₁` can be reconfigured into any other ordered BST `t₂` with the same key
set in at most `16 * (elements t₁).card + 1` cost while visiting any key `x ∈ elements t₁`. -/
theorem exists_full_reconfig {t₁ t₂ : BinaryTree α}
    (ho₁ : Ordered t₁) (ho₂ : Ordered t₂)
    (he : elements t₁ = elements t₂)
    {x : α} (hx : x ∈ elements t₁) :
    ∃ s : BSTSearch α t₁ t₂ x, s.cost ≤ 16 * (elements t₁).card + 1 := by
  have hhang : ∀ t : BinaryTree α, hangingSubtrees t (elements t) = [] := by
    intro t
    induction t with
    | nil => simp [hangingSubtrees_nil]
    | node a l r ihl ihr =>
      simp only [hangingSubtrees_node, mem_elements_node, true_or, ↓reduceIte]
      have hl : hangingSubtrees l (elements (.node a l r)) = hangingSubtrees l (elements l) :=
        hangingSubtrees_congr fun z hz => by simp [mem_elements_node, hz]
      have hr : hangingSubtrees r (elements (.node a l r)) = hangingSubtrees r (elements r) :=
        hangingSubtrees_congr fun z hz => by simp [mem_elements_node, hz]
      rw [hl, hr, ihl, ihr, List.append_nil]
  exact exists_topTree_reconfig ho₁ ho₂ (isTopTree_elements t₁)
    (he ▸ isTopTree_elements t₂) ⟨x, hx⟩ (by rw [hhang t₁, he, hhang t₂]) hx

end Reconfiguration

end Papers.arxiv_2110_11836

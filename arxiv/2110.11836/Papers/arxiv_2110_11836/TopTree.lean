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

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Tree.Basic

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Binary Tree Ancestry, Top Trees, and Top-Tree Transformations

This module develops the structural binary-search-tree machinery needed for Section 3
(`sec: sorting`) and Section 5 (`apdx: apm`) of Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`), building directly on Mathlib's
`BinaryTree` and `CslibFrontier`'s `SearchTree` (`elements`, `Ordered`).

## Main definitions

* `inOrder`, `IsAncestor`, `lca`: in-order traversal, ancestry, and lowest common ancestor.
* `IsTopTree`, `hangingSubtrees`, `forestElements`, `TopTreeTransform`: connected
  root-containing subtrees ("top trees", `main.tex:291`), their maximal unchanged hanging
  subtrees, and a transitive/framable forest transformation relation.

## Main results

* `lca_spec`: lowest common ancestor of two keys in an ordered BST lies between them.
* `hangingSubtrees_union`: refining a top tree refines its hanging subtrees.
* `topTreeTransform_trans`, `topTreeTransform_append`: sequential and parallel composition
  of top-tree transformations.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section TreeStructure

variable {α : Type*}

/-- Left-to-right in-order traversal of a binary tree. -/
def inOrder : BinaryTree α → List α
  | .nil => []
  | .node a l r => inOrder l ++ a :: inOrder r

@[simp] theorem inOrder_nil : inOrder (.nil : BinaryTree α) = [] := by
  rfl

@[simp] theorem inOrder_node (a : α) (l r : BinaryTree α) :
    inOrder (.node a l r) = inOrder l ++ a :: inOrder r := by
  rfl

/-- In-order traversal lists exactly the elements of the tree. -/
theorem mem_inOrder [LinearOrder α] {t : BinaryTree α} {x : α} :
    x ∈ inOrder t ↔ x ∈ elements t := by
  induction t with
  | nil => simp [elements]
  | node a l r ihl ihr =>
    simp only [inOrder_node, List.mem_append, List.mem_cons, mem_elements_node, ihl, ihr]
    tauto

/-- In-order traversal of a binary tree has length equal to its node count. -/
theorem length_inOrder (t : BinaryTree α) : (inOrder t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [inOrder_node, List.length_append, List.length_cons, BinaryTree.numNodes, ihl, ihr]
    omega

/-- In-order traversal of an ordered BST is strictly increasing. -/
theorem pairwise_lt_inOrder [LinearOrder α] {t : BinaryTree α} (ht : Ordered t) :
    (inOrder t).Pairwise (· < ·) := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [inOrder_node, List.pairwise_append, List.pairwise_cons, List.mem_cons]
    refine ⟨ihl hl, ⟨fun b hb => har b (mem_inOrder.mp hb), ihr hr⟩, ?_⟩
    intro x hx y hy
    have hx' : x < a := hla x (mem_inOrder.mp hx)
    rcases hy with rfl | hy
    · exact hx'
    · exact hx'.trans (har y (mem_inOrder.mp hy))

/-- In-order traversal of an ordered BST has no duplicates. -/
theorem nodup_inOrder [LinearOrder α] {t : BinaryTree α} (ht : Ordered t) :
    (inOrder t).Nodup :=
  (pairwise_lt_inOrder ht).imp fun h => ne_of_lt h

/-- `a` is an ancestor of `b` (possibly `a = b`) in a binary tree `t`. -/
def IsAncestor [LinearOrder α] : BinaryTree α → α → α → Prop
  | .nil, _, _ => False
  | .node x l r, a, b =>
      (a = x ∧ b ∈ elements (.node x l r)) ∨ IsAncestor l a b ∨ IsAncestor r a b

@[simp] theorem isAncestor_nil [LinearOrder α] (a b : α) :
    IsAncestor (.nil : BinaryTree α) a b ↔ False := by
  rfl

theorem isAncestor_node [LinearOrder α] (x : α) (l r : BinaryTree α) (a b : α) :
    IsAncestor (.node x l r) a b ↔
      (a = x ∧ b ∈ elements (.node x l r)) ∨ IsAncestor l a b ∨ IsAncestor r a b := by
  rfl

/-- Every key in `t` is its own ancestor. -/
theorem isAncestor_refl [LinearOrder α] {t : BinaryTree α} {a : α} (ha : a ∈ elements t) :
    IsAncestor t a a := by
  induction t with
  | nil => simp [elements] at ha
  | node x l r ihl ihr =>
    rcases mem_elements_node.mp ha with rfl | hl | hr
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

/-- The ancestor endpoint of `IsAncestor t a b` belongs to `elements t`. -/
theorem IsAncestor.mem_left [LinearOrder α] {t : BinaryTree α} {a b : α}
    (h : IsAncestor t a b) : a ∈ elements t := by
  induction t with
  | nil => exact h.elim
  | node x l r ihl ihr =>
    rcases h with ⟨rfl, _⟩ | hl | hr
    · simp
    · exact mem_elements_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_elements_node.mpr (Or.inr (Or.inr (ihr hr)))

/-- The descendant endpoint of `IsAncestor t a b` belongs to `elements t`. -/
theorem IsAncestor.mem_right [LinearOrder α] {t : BinaryTree α} {a b : α}
    (h : IsAncestor t a b) : b ∈ elements t := by
  induction t with
  | nil => exact h.elim
  | node x l r ihl ihr =>
    rcases h with ⟨_, hb⟩ | hl | hr
    · exact hb
    · exact mem_elements_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_elements_node.mpr (Or.inr (Or.inr (ihr hr)))

/-- Ancestry in an ordered BST is transitive. -/
theorem IsAncestor.trans [LinearOrder α] {t : BinaryTree α} (ht : Ordered t) {a b c : α}
    (hab : IsAncestor t a b) (hbc : IsAncestor t b c) : IsAncestor t a c := by
  induction t with
  | nil => exact hab.elim
  | node x l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases hab with ⟨rfl, _⟩ | hab | hab
    · exact Or.inl ⟨rfl, hbc.mem_right⟩
    · rcases hbc with ⟨rfl, _⟩ | hbc | hbc
      · exact False.elim (lt_irrefl _ (hla _ hab.mem_right))
      · exact Or.inr (Or.inl (ihl hl hab hbc))
      · exact False.elim (lt_asymm (hla _ hab.mem_right) (har _ hbc.mem_left))
    · rcases hbc with ⟨rfl, _⟩ | hbc | hbc
      · exact False.elim (lt_irrefl _ (har _ hab.mem_right))
      · exact False.elim (lt_asymm (hla _ hbc.mem_left) (har _ hab.mem_right))
      · exact Or.inr (Or.inr (ihr hr hab hbc))

/-- Ancestry in an ordered BST is antisymmetric. -/
theorem IsAncestor.antisymm [LinearOrder α] {t : BinaryTree α} (ht : Ordered t) {a b : α}
    (hab : IsAncestor t a b) (hba : IsAncestor t b a) : a = b := by
  induction t with
  | nil => exact hab.elim
  | node x l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases hab with ⟨rfl, _⟩ | hab | hab
    · rcases hba with ⟨rfl, _⟩ | hba | hba
      · rfl
      · exact False.elim (lt_irrefl _ (hla _ hba.mem_right))
      · exact False.elim (lt_irrefl _ (har _ hba.mem_right))
    · rcases hba with ⟨rfl, _⟩ | hba | hba
      · exact False.elim (lt_irrefl _ (hla _ hab.mem_right))
      · exact ihl hl hab hba
      · exact False.elim (lt_asymm (hla _ hab.mem_left) (har _ hba.mem_right))
    · rcases hba with ⟨rfl, _⟩ | hba | hba
      · exact False.elim (lt_irrefl _ (har _ hab.mem_right))
      · exact False.elim (lt_asymm (hla _ hba.mem_right) (har _ hab.mem_left))
      · exact ihr hr hab hba

/-- Lowest common ancestor of two keys `x` and `y` in an ordered BST. -/
def lca [LinearOrder α] : BinaryTree α → α → α → Option α
  | .nil, _, _ => none
  | .node a l r, x, y =>
      if x < a ∧ y < a then lca l x y
      else if a < x ∧ a < y then lca r x y
      else some a

/-- In an ordered BST, `lca t x y` exists for any `x, y ∈ elements t`, is a common ancestor
of `x` and `y`, and lies between `min x y` and `max x y`. -/
theorem lca_spec [LinearOrder α] {t : BinaryTree α} (ht : Ordered t) {x y : α}
    (hx : x ∈ elements t) (hy : y ∈ elements t) :
    ∃ c, lca t x y = some c ∧ c ∈ elements t ∧
      IsAncestor t c x ∧ IsAncestor t c y ∧ min x y ≤ c ∧ c ≤ max x y := by
  induction t with
  | nil => simp [elements] at hx
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [lca]
    split_ifs with hlt hgt
    · have hxl : x ∈ elements l := by
        rcases mem_elements_node.mp hx with rfl | h | h
        · exact (lt_irrefl _ hlt.1).elim
        · exact h
        · exact (lt_asymm hlt.1 (har _ h)).elim
      have hyl : y ∈ elements l := by
        rcases mem_elements_node.mp hy with rfl | h | h
        · exact (lt_irrefl _ hlt.2).elim
        · exact h
        · exact (lt_asymm hlt.2 (har _ h)).elim
      obtain ⟨c, hlc, hcm, hcx, hcy, hmin, hmax⟩ := ihl hl hxl hyl
      exact ⟨c, hlc, mem_elements_node.mpr (Or.inr (Or.inl hcm)),
        Or.inr (Or.inl hcx), Or.inr (Or.inl hcy), hmin, hmax⟩
    · have hxr : x ∈ elements r := by
        rcases mem_elements_node.mp hx with rfl | h | h
        · exact (lt_irrefl _ hgt.1).elim
        · exact (lt_asymm hgt.1 (hla _ h)).elim
        · exact h
      have hyr : y ∈ elements r := by
        rcases mem_elements_node.mp hy with rfl | h | h
        · exact (lt_irrefl _ hgt.2).elim
        · exact (lt_asymm hgt.2 (hla _ h)).elim
        · exact h
      obtain ⟨c, hlc, hcm, hcx, hcy, hmin, hmax⟩ := ihr hr hxr hyr
      exact ⟨c, hlc, mem_elements_node.mpr (Or.inr (Or.inr hcm)),
        Or.inr (Or.inr hcx), Or.inr (Or.inr hcy), hmin, hmax⟩
    · refine ⟨a, rfl, by simp, Or.inl ⟨rfl, hx⟩, Or.inl ⟨rfl, hy⟩, ?_, ?_⟩
      · by_cases hxa : x ≤ a
        · exact (min_le_left x y).trans hxa
        · have hax : a < x := lt_of_not_ge hxa
          have hya : y ≤ a := le_of_not_gt fun hay => hgt ⟨hax, hay⟩
          exact (min_le_right x y).trans hya
      · by_cases hax : a ≤ x
        · exact hax.trans (le_max_left x y)
        · have hxa : x < a := lt_of_not_ge hax
          have hay : a ≤ y := le_of_not_gt fun hya => hlt ⟨hxa, hya⟩
          exact hay.trans (le_max_right x y)

end TreeStructure

section TopTrees

variable {α : Type*} [LinearOrder α]

/-- A subset `τ` of keys of `t` is a *top tree* of `t` (`main.tex:291`) if it is contained in
`elements t` and is upward-closed under ancestry in `t`. -/
structure IsTopTree (t : BinaryTree α) (τ : Finset α) : Prop where
  /-- Every key in the top tree belongs to the tree. -/
  subset : τ ⊆ elements t
  /-- Every ancestor of a key in the top tree also belongs to the top tree. -/
  ancestor_mem : ∀ a b, IsAncestor t a b → b ∈ τ → a ∈ τ

theorem isTopTree_empty (t : BinaryTree α) : IsTopTree t ∅ :=
  ⟨Finset.empty_subset _, fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩

theorem isTopTree_elements (t : BinaryTree α) : IsTopTree t (elements t) :=
  ⟨Finset.Subset.rfl, fun _ _ hab _ => hab.mem_left⟩

theorem IsTopTree.union {t : BinaryTree α} {τ₁ τ₂ : Finset α}
    (h₁ : IsTopTree t τ₁) (h₂ : IsTopTree t τ₂) : IsTopTree t (τ₁ ∪ τ₂) :=
  ⟨Finset.union_subset h₁.subset h₂.subset, fun a b hab hb => by
    rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_union_left _ (h₁.ancestor_mem a b hab hb)
    · exact Finset.mem_union_right _ (h₂.ancestor_mem a b hab hb)⟩

theorem IsTopTree.root_mem {a : α} {l r : BinaryTree α} {τ : Finset α}
    (h : IsTopTree (.node a l r) τ) (hne : τ.Nonempty) : a ∈ τ := by
  obtain ⟨b, hb⟩ := hne
  exact h.ancestor_mem a b (Or.inl ⟨rfl, h.subset hb⟩) hb

theorem IsTopTree.left {a : α} {l r : BinaryTree α} {τ : Finset α}
    (h : IsTopTree (.node a l r) τ) : IsTopTree l (τ ∩ elements l) :=
  ⟨Finset.inter_subset_right, fun x y hxy hy =>
    Finset.mem_inter.mpr
      ⟨h.ancestor_mem x y (Or.inr (Or.inl hxy)) (Finset.mem_inter.mp hy).1, hxy.mem_left⟩⟩

theorem IsTopTree.right {a : α} {l r : BinaryTree α} {τ : Finset α}
    (h : IsTopTree (.node a l r) τ) : IsTopTree r (τ ∩ elements r) :=
  ⟨Finset.inter_subset_right, fun x y hxy hy =>
    Finset.mem_inter.mpr
      ⟨h.ancestor_mem x y (Or.inr (Or.inr hxy)) (Finset.mem_inter.mp hy).1, hxy.mem_left⟩⟩

theorem IsTopTree.disjoint_of_root_notMem {a : α} {l r : BinaryTree α} {τ : Finset α}
    (h : IsTopTree (.node a l r) τ) (ha : a ∉ τ) : Disjoint (elements (.node a l r)) τ :=
  Finset.disjoint_left.mpr fun b hb hbt => ha (h.ancestor_mem a b (Or.inl ⟨rfl, hb⟩) hbt)

theorem IsTopTree.inter_left {a : α} {l r : BinaryTree α} {τ : Finset α}
    (h : IsTopTree (.node a l r) (τ ∩ elements (.node a l r))) :
    IsTopTree l (τ ∩ elements l) := by
  have h1 := h.left
  rwa [Finset.inter_assoc,
    Finset.inter_eq_right.mpr (fun z hz => mem_elements_node.mpr (Or.inr (Or.inl hz)))] at h1

theorem IsTopTree.inter_right {a : α} {l r : BinaryTree α} {τ : Finset α}
    (h : IsTopTree (.node a l r) (τ ∩ elements (.node a l r))) :
    IsTopTree r (τ ∩ elements r) := by
  have h1 := h.right
  rwa [Finset.inter_assoc,
    Finset.inter_eq_right.mpr (fun z hz => mem_elements_node.mpr (Or.inr (Or.inr hz)))] at h1

/-- The maximal subtrees of `t` disjoint from a top-tree key set `τ`, listed in in-order. -/
def hangingSubtrees : BinaryTree α → Finset α → List (BinaryTree α)
  | .nil, _ => []
  | .node a l r, τ =>
      if a ∈ τ then hangingSubtrees l τ ++ hangingSubtrees r τ
      else [.node a l r]

@[simp] theorem hangingSubtrees_nil (τ : Finset α) :
    hangingSubtrees (.nil : BinaryTree α) τ = [] := by
  rfl

theorem hangingSubtrees_node (a : α) (l r : BinaryTree α) (τ : Finset α) :
    hangingSubtrees (.node a l r) τ =
      if a ∈ τ then hangingSubtrees l τ ++ hangingSubtrees r τ else [.node a l r] := by
  rfl

/-- `hangingSubtrees t τ` only depends on `τ ∩ elements t`. -/
theorem hangingSubtrees_congr {t : BinaryTree α} {τ₁ τ₂ : Finset α}
    (h : ∀ x ∈ elements t, x ∈ τ₁ ↔ x ∈ τ₂) :
    hangingSubtrees t τ₁ = hangingSubtrees t τ₂ := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [hangingSubtrees_node]
    have ha : a ∈ τ₁ ↔ a ∈ τ₂ := h a (by simp)
    by_cases ha₁ : a ∈ τ₁
    · have ha₂ : a ∈ τ₂ := ha.mp ha₁
      simp only [ha₁, ha₂, ↓reduceIte]
      rw [ihl fun x hx => h x (mem_elements_node.mpr (Or.inr (Or.inl hx))),
          ihr fun x hx => h x (mem_elements_node.mpr (Or.inr (Or.inr hx)))]
    · have ha₂ : a ∉ τ₂ := fun h2 => ha₁ (ha.mpr h2)
      simp only [ha₁, ha₂, ↓reduceIte]

theorem hangingSubtrees_inter_elements (t : BinaryTree α) (τ : Finset α) :
    hangingSubtrees t (τ ∩ elements t) = hangingSubtrees t τ :=
  hangingSubtrees_congr fun x hx => by simp [hx]

/-- Every hanging subtree is non-empty. -/
theorem ne_nil_of_mem_hangingSubtrees {t s : BinaryTree α} {τ : Finset α}
    (hs : s ∈ hangingSubtrees t τ) : s ≠ .nil := by
  induction t with
  | nil => simp at hs
  | node a l r ihl ihr =>
    simp only [hangingSubtrees_node] at hs
    split_ifs at hs
    · rcases List.mem_append.mp hs with h | h
      · exact ihl h
      · exact ihr h
    · simp only [List.mem_singleton] at hs
      subst hs
      simp

/-- Every hanging subtree of an ordered tree is ordered. -/
theorem ordered_of_mem_hangingSubtrees {t s : BinaryTree α} {τ : Finset α}
    (ht : Ordered t) (hs : s ∈ hangingSubtrees t τ) : Ordered s := by
  induction t with
  | nil => simp at hs
  | node a l r ihl ihr =>
    simp only [hangingSubtrees_node] at hs
    split_ifs at hs
    · rcases List.mem_append.mp hs with h | h
      · exact ihl ht.1 h
      · exact ihr ht.2.1 h
    · simp only [List.mem_singleton] at hs
      exact hs ▸ ht

/-- Every hanging subtree has its elements contained in `elements t`. -/
theorem elements_subset_of_mem_hangingSubtrees {t s : BinaryTree α} {τ : Finset α}
    (hs : s ∈ hangingSubtrees t τ) : elements s ⊆ elements t := by
  induction t with
  | nil => simp at hs
  | node a l r ihl ihr =>
    simp only [hangingSubtrees_node] at hs
    split_ifs at hs
    · rcases List.mem_append.mp hs with h | h
      · exact (ihl h).trans (fun x hx => mem_elements_node.mpr (Or.inr (Or.inl hx)))
      · exact (ihr h).trans (fun x hx => mem_elements_node.mpr (Or.inr (Or.inr hx)))
    · simp only [List.mem_singleton] at hs
      exact hs ▸ Finset.Subset.rfl

/-- Every hanging subtree of a top tree `τ` is disjoint from `τ`. -/
theorem disjoint_of_mem_hangingSubtrees {t s : BinaryTree α} {τ : Finset α}
    (hτ : IsTopTree t (τ ∩ elements t)) (hs : s ∈ hangingSubtrees t τ) :
    Disjoint (elements s) τ := by
  induction t with
  | nil => simp at hs
  | node a l r ihl ihr =>
    simp only [hangingSubtrees_node] at hs
    split_ifs at hs with ha
    · rcases List.mem_append.mp hs with h | h
      · exact ihl hτ.inter_left h
      · exact ihr hτ.inter_right h
    · simp only [List.mem_singleton] at hs
      subst hs
      have ha' : a ∉ τ ∩ elements (.node a l r) := fun h => ha (Finset.mem_inter.mp h).1
      have hd := hτ.disjoint_of_root_notMem ha'
      exact Finset.disjoint_left.mpr fun x hx hxt =>
        Finset.disjoint_left.mp hd hx (Finset.mem_inter.mpr ⟨hxt, hx⟩)

/-- Every key in `t \ τ` lies in some hanging subtree of `t` below `τ`. -/
theorem exists_mem_hangingSubtrees_of_notMem {t : BinaryTree α} {τ : Finset α} {x : α}
    (hx : x ∈ elements t) (hxτ : x ∉ τ) :
    ∃ s ∈ hangingSubtrees t τ, x ∈ elements s := by
  induction t with
  | nil => simp [elements] at hx
  | node a l r ihl ihr =>
    simp only [hangingSubtrees_node]
    split_ifs with ha
    · rcases mem_elements_node.mp hx with rfl | hl | hr
      · exact (hxτ ha).elim
      · obtain ⟨s, hs, hxs⟩ := ihl hl
        exact ⟨s, List.mem_append_left _ hs, hxs⟩
      · obtain ⟨s, hs, hxs⟩ := ihr hr
        exact ⟨s, List.mem_append_right _ hs, hxs⟩
    · exact ⟨.node a l r, by simp, hx⟩

/-- Ancestry outside a top tree `τ` stays inside a single hanging subtree of `τ`. -/
theorem isAncestor_mem_hangingSubtrees {t : BinaryTree α} {τ : Finset α}
    (ht : Ordered t) (hτ : IsTopTree t (τ ∩ elements t)) {a b : α}
    (hab : IsAncestor t a b) (ha : a ∉ τ) :
    ∃ s ∈ hangingSubtrees t τ, a ∈ elements s ∧ b ∈ elements s ∧ IsAncestor s a b := by
  induction t with
  | nil => exact hab.elim
  | node x l r ihl ihr =>
    obtain ⟨hl, hr, _, _⟩ := ht
    simp only [hangingSubtrees_node]
    split_ifs with hx
    · rcases hab with ⟨rfl, _⟩ | hab | hab
      · exact (ha hx).elim
      · obtain ⟨s, hs, has, hbs, h⟩ := ihl hl hτ.inter_left hab
        exact ⟨s, List.mem_append_left _ hs, has, hbs, h⟩
      · obtain ⟨s, hs, has, hbs, h⟩ := ihr hr hτ.inter_right hab
        exact ⟨s, List.mem_append_right _ hs, has, hbs, h⟩
    · exact ⟨.node x l r, by simp, hab.mem_left, hab.mem_right, hab⟩

/-- Ancestry inside a hanging subtree lifts to ancestry in the whole tree. -/
theorem isAncestor_of_mem_hangingSubtrees {t s : BinaryTree α} {τ : Finset α}
    (hs : s ∈ hangingSubtrees t τ) {a b : α} (hab : IsAncestor s a b) :
    IsAncestor t a b := by
  induction t with
  | nil => simp at hs
  | node x l r ihl ihr =>
    simp only [hangingSubtrees_node] at hs
    split_ifs at hs
    · rcases List.mem_append.mp hs with h | h
      · exact Or.inr (Or.inl (ihl h))
      · exact Or.inr (Or.inr (ihr h))
    · simp only [List.mem_singleton] at hs
      exact hs ▸ hab

/-- Refining a top tree `τ₁` by `τ₂` refines each hanging subtree of `τ₁` by `τ₂`. -/
theorem hangingSubtrees_union {t : BinaryTree α} {τ₁ τ₂ : Finset α}
    (hτ₁ : IsTopTree t (τ₁ ∩ elements t)) :
    hangingSubtrees t (τ₁ ∪ τ₂) =
      (hangingSubtrees t τ₁).flatMap (fun s => hangingSubtrees s τ₂) := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [hangingSubtrees_node]
    by_cases ha : a ∈ τ₁
    · have hau : a ∈ τ₁ ∪ τ₂ := Finset.mem_union_left _ ha
      simp only [ha, hau, ↓reduceIte, List.flatMap_append]
      rw [ihl hτ₁.inter_left, ihr hτ₁.inter_right]
    · simp only [ha, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have ha' : a ∉ τ₁ ∩ elements (.node a l r) := fun h => ha (Finset.mem_inter.mp h).1
      have hd := hτ₁.disjoint_of_root_notMem ha'
      have hcongr : ∀ x ∈ elements (.node a l r), x ∈ τ₁ ∪ τ₂ ↔ x ∈ τ₂ := fun x hx => by
        have hx1 : x ∉ τ₁ := fun h1 =>
          Finset.disjoint_left.mp hd hx (Finset.mem_inter.mpr ⟨h1, hx⟩)
        simp [hx1]
      exact (hangingSubtrees_node a l r (τ₁ ∪ τ₂)).symm.trans (hangingSubtrees_congr hcongr)

/-- Union of element sets of a list of binary trees. -/
def forestElements (F : List (BinaryTree α)) : Finset α :=
  F.foldr (fun t acc => elements t ∪ acc) ∅

@[simp] theorem forestElements_nil : forestElements ([] : List (BinaryTree α)) = ∅ := by
  rfl

@[simp] theorem forestElements_cons (t : BinaryTree α) (F : List (BinaryTree α)) :
    forestElements (t :: F) = elements t ∪ forestElements F := by
  rfl

theorem forestElements_append (F₁ F₂ : List (BinaryTree α)) :
    forestElements (F₁ ++ F₂) = forestElements F₁ ∪ forestElements F₂ := by
  induction F₁ with
  | nil => simp
  | cons t F₁ ih => simp [ih, Finset.union_assoc]

theorem mem_forestElements {F : List (BinaryTree α)} {x : α} :
    x ∈ forestElements F ↔ ∃ t ∈ F, x ∈ elements t := by
  induction F with
  | nil => simp
  | cons t F ih => simp [ih]

/-- A forest-level top-tree transformation: the ordered forests `F₀` and `F₁` share the same key
universe, `K` restricts to a top tree of every tree in `F₀` and `F₁`, and the hanging subtrees
below `K` coincide. -/
@[expose] def TopTreeTransform (F₀ F₁ : List (BinaryTree α)) (K : Finset α) : Prop :=
  (∀ t ∈ F₀, Ordered t) ∧
  (∀ u ∈ F₁, Ordered u) ∧
  (∀ t ∈ F₀, IsTopTree t (K ∩ elements t)) ∧
  (∀ u ∈ F₁, IsTopTree u (K ∩ elements u)) ∧
  forestElements F₀ = forestElements F₁ ∧
  (F₀.flatMap fun t => hangingSubtrees t K).toFinset =
    (F₁.flatMap fun u => hangingSubtrees u K).toFinset

/-- Reflexivity of top-tree transformations with empty touched set. -/
theorem topTreeTransform_refl {F : List (BinaryTree α)} (hF : ∀ t ∈ F, Ordered t) :
    TopTreeTransform F F ∅ :=
  ⟨hF, hF, fun t _ => by simpa using isTopTree_empty t,
    fun t _ => by simpa using isTopTree_empty t, rfl, rfl⟩

/-- Symmetry of top-tree transformations. -/
theorem topTreeTransform_symm {F₀ F₁ : List (BinaryTree α)} {K : Finset α}
    (h : TopTreeTransform F₀ F₁ K) : TopTreeTransform F₁ F₀ K :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Transitivity of top-tree transformations: composing `K₁` and `K₂` yields touched set
`K₁ ∪ K₂`. -/
theorem topTreeTransform_trans {F₀ F₁ F₂ : List (BinaryTree α)} {K₁ K₂ : Finset α}
    (h₁ : TopTreeTransform F₀ F₁ K₁) (h₂ : TopTreeTransform F₁ F₂ K₂) :
    TopTreeTransform F₀ F₂ (K₁ ∪ K₂) := by
  obtain ⟨ho0, ho1, ht0, ht1, he01, hh01⟩ := h₁
  obtain ⟨_, ho2, ht1', ht2, he12, hh12⟩ := h₂
  have htop0 : ∀ t ∈ F₀, IsTopTree t ((K₁ ∪ K₂) ∩ elements t) := by
    intro t ht
    refine ⟨Finset.inter_subset_right, fun a b hab hb => ?_⟩
    have hbK : b ∈ K₁ ∪ K₂ := (Finset.mem_inter.mp hb).1
    refine Finset.mem_inter.mpr ⟨?_, hab.mem_left⟩
    by_cases ha1 : a ∈ K₁
    · exact Finset.mem_union_left _ ha1
    · obtain ⟨s, hs, _, hbs, habs⟩ :=
        isAncestor_mem_hangingSubtrees (ho0 t ht) (ht0 t ht) hab ha1
      have hs0 : s ∈ (F₀.flatMap fun t' => hangingSubtrees t' K₁).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hs⟩)
      rw [hh01, List.mem_toFinset, List.mem_flatMap] at hs0
      obtain ⟨u, hu, hsu⟩ := hs0
      have hb1 : b ∉ K₁ := fun hb1 =>
        Finset.disjoint_left.mp (disjoint_of_mem_hangingSubtrees (ht0 t ht) hs) hbs hb1
      have hb2 : b ∈ K₂ := (Finset.mem_union.mp hbK).resolve_left hb1
      have habu : IsAncestor u a b := isAncestor_of_mem_hangingSubtrees hsu habs
      have ha2 : a ∈ K₂ ∩ elements u :=
        (ht1' u hu).ancestor_mem a b habu (Finset.mem_inter.mpr ⟨hb2, habu.mem_right⟩)
      exact Finset.mem_union_right _ (Finset.mem_inter.mp ha2).1
  have htop2 : ∀ u ∈ F₂, IsTopTree u ((K₁ ∪ K₂) ∩ elements u) := by
    intro u hu
    refine ⟨Finset.inter_subset_right, fun a b hab hb => ?_⟩
    have hbK : b ∈ K₁ ∪ K₂ := (Finset.mem_inter.mp hb).1
    refine Finset.mem_inter.mpr ⟨?_, hab.mem_left⟩
    by_cases ha2 : a ∈ K₂
    · exact Finset.mem_union_right _ ha2
    · obtain ⟨s, hs, _, hbs, habs⟩ :=
        isAncestor_mem_hangingSubtrees (ho2 u hu) (ht2 u hu) hab ha2
      have hs2 : s ∈ (F₂.flatMap fun u' => hangingSubtrees u' K₂).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u, hu, hs⟩)
      rw [← hh12, List.mem_toFinset, List.mem_flatMap] at hs2
      obtain ⟨v, hv, hsv⟩ := hs2
      have hb2 : b ∉ K₂ := fun hb2 =>
        Finset.disjoint_left.mp (disjoint_of_mem_hangingSubtrees (ht2 u hu) hs) hbs hb2
      have hb1 : b ∈ K₁ := (Finset.mem_union.mp hbK).resolve_right hb2
      have habv : IsAncestor v a b := isAncestor_of_mem_hangingSubtrees hsv habs
      have ha1 : a ∈ K₁ ∩ elements v :=
        (ht1 v hv).ancestor_mem a b habv (Finset.mem_inter.mpr ⟨hb1, habv.mem_right⟩)
      exact Finset.mem_union_left _ (Finset.mem_inter.mp ha1).1
  have hhang : (F₀.flatMap fun t => hangingSubtrees t (K₁ ∪ K₂)).toFinset =
      (F₂.flatMap fun u => hangingSubtrees u (K₁ ∪ K₂)).toFinset := by
    ext s
    simp only [List.mem_toFinset, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hs⟩
      rw [hangingSubtrees_union (ht0 t ht), List.mem_flatMap] at hs
      obtain ⟨r, hr, hsr⟩ := hs
      have hr1 : r ∈ (F₀.flatMap fun t' => hangingSubtrees t' K₁).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hr⟩)
      rw [hh01, List.mem_toFinset, List.mem_flatMap] at hr1
      obtain ⟨v, hv, hrv⟩ := hr1
      have hsv : s ∈ hangingSubtrees v (K₁ ∪ K₂) := by
        rw [hangingSubtrees_union (ht1 v hv), List.mem_flatMap]
        exact ⟨r, hrv, hsr⟩
      rw [Finset.union_comm, hangingSubtrees_union (ht1' v hv), List.mem_flatMap] at hsv
      obtain ⟨q, hq, hsq⟩ := hsv
      have hq2 : q ∈ (F₁.flatMap fun v' => hangingSubtrees v' K₂).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, hq⟩)
      rw [hh12, List.mem_toFinset, List.mem_flatMap] at hq2
      obtain ⟨u, hu, hqu⟩ := hq2
      refine ⟨u, hu, ?_⟩
      rw [Finset.union_comm, hangingSubtrees_union (ht2 u hu), List.mem_flatMap]
      exact ⟨q, hqu, hsq⟩
    · rintro ⟨u, hu, hs⟩
      rw [Finset.union_comm, hangingSubtrees_union (ht2 u hu), List.mem_flatMap] at hs
      obtain ⟨q, hq, hsq⟩ := hs
      have hq1 : q ∈ (F₂.flatMap fun u' => hangingSubtrees u' K₂).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u, hu, hq⟩)
      rw [← hh12, List.mem_toFinset, List.mem_flatMap] at hq1
      obtain ⟨v, hv, hqv⟩ := hq1
      have hsv : s ∈ hangingSubtrees v (K₂ ∪ K₁) := by
        rw [hangingSubtrees_union (ht1' v hv), List.mem_flatMap]
        exact ⟨q, hqv, hsq⟩
      rw [Finset.union_comm, hangingSubtrees_union (ht1 v hv), List.mem_flatMap] at hsv
      obtain ⟨r, hr, hsr⟩ := hsv
      have hr0 : r ∈ (F₁.flatMap fun v' => hangingSubtrees v' K₁).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, hr⟩)
      rw [← hh01, List.mem_toFinset, List.mem_flatMap] at hr0
      obtain ⟨t, ht, hrt⟩ := hr0
      refine ⟨t, ht, ?_⟩
      rw [hangingSubtrees_union (ht0 t ht), List.mem_flatMap]
      exact ⟨r, hrt, hsr⟩
  exact ⟨ho0, ho2, htop0, htop2, he01.trans he12, hhang⟩

/-- Parallel / framing composition of top-tree transformations on disjoint key universes. -/
theorem topTreeTransform_append {F₀ F₁ G₀ G₁ : List (BinaryTree α)} {K₁ K₂ : Finset α}
    (hF : TopTreeTransform F₀ F₁ K₁) (hG : TopTreeTransform G₀ G₁ K₂)
    (hK₁ : K₁ ⊆ forestElements F₀) (hK₂ : K₂ ⊆ forestElements G₀)
    (hdisj : Disjoint (forestElements F₀) (forestElements G₀)) :
    TopTreeTransform (F₀ ++ G₀) (F₁ ++ G₁) (K₁ ∪ K₂) := by
  obtain ⟨hoF0, hoF1, htF0, htF1, heF, hhF⟩ := hF
  obtain ⟨hoG0, hoG1, htG0, htG1, heG, hhG⟩ := hG
  have hF_inter : ∀ t ∈ F₀, (K₁ ∪ K₂) ∩ elements t = K₁ ∩ elements t := fun t ht => by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨hx, hxt⟩ => ⟨hx.resolve_right fun hx2 => ?_, hxt⟩,
      fun ⟨hx1, hxt⟩ => ⟨Or.inl hx1, hxt⟩⟩
    exact Finset.disjoint_left.mp hdisj (mem_forestElements.mpr ⟨t, ht, hxt⟩) (hK₂ hx2)
  have hF1_inter : ∀ u ∈ F₁, (K₁ ∪ K₂) ∩ elements u = K₁ ∩ elements u := fun u hu => by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨hx, hxu⟩ => ⟨hx.resolve_right fun hx2 => ?_, hxu⟩,
      fun ⟨hx1, hxu⟩ => ⟨Or.inl hx1, hxu⟩⟩
    exact Finset.disjoint_left.mp hdisj (heF ▸ mem_forestElements.mpr ⟨u, hu, hxu⟩) (hK₂ hx2)
  have hG_inter : ∀ t ∈ G₀, (K₁ ∪ K₂) ∩ elements t = K₂ ∩ elements t := fun t ht => by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨hx, hxt⟩ => ⟨hx.resolve_left fun hx1 => ?_, hxt⟩,
      fun ⟨hx2, hxt⟩ => ⟨Or.inr hx2, hxt⟩⟩
    exact Finset.disjoint_left.mp hdisj (hK₁ hx1) (mem_forestElements.mpr ⟨t, ht, hxt⟩)
  have hG1_inter : ∀ u ∈ G₁, (K₁ ∪ K₂) ∩ elements u = K₂ ∩ elements u := fun u hu => by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨hx, hxu⟩ => ⟨hx.resolve_left fun hx1 => ?_, hxu⟩,
      fun ⟨hx2, hxu⟩ => ⟨Or.inr hx2, hxu⟩⟩
    exact Finset.disjoint_left.mp hdisj (hK₁ hx1) (heG ▸ mem_forestElements.mpr ⟨u, hu, hxu⟩)
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (hoF0 t) (hoG0 t),
    fun u hu => (List.mem_append.mp hu).elim (hoF1 u) (hoG1 u),
    fun t ht => (List.mem_append.mp ht).elim
      (fun h => hF_inter t h ▸ htF0 t h) (fun h => hG_inter t h ▸ htG0 t h),
    fun u hu => (List.mem_append.mp hu).elim
      (fun h => hF1_inter u h ▸ htF1 u h) (fun h => hG1_inter u h ▸ htG1 u h),
    by simp [forestElements_append, heF, heG], ?_⟩
  have hhangF0 : (F₀.flatMap fun t => hangingSubtrees t (K₁ ∪ K₂)) =
      (F₀.flatMap fun t => hangingSubtrees t K₁) := by
    refine List.flatMap_congr fun t ht => ?_
    rw [← hangingSubtrees_inter_elements t (K₁ ∪ K₂), hF_inter t ht,
      hangingSubtrees_inter_elements]
  have hhangF1 : (F₁.flatMap fun u => hangingSubtrees u (K₁ ∪ K₂)) =
      (F₁.flatMap fun u => hangingSubtrees u K₁) := by
    refine List.flatMap_congr fun u hu => ?_
    rw [← hangingSubtrees_inter_elements u (K₁ ∪ K₂), hF1_inter u hu,
      hangingSubtrees_inter_elements]
  have hhangG0 : (G₀.flatMap fun t => hangingSubtrees t (K₁ ∪ K₂)) =
      (G₀.flatMap fun t => hangingSubtrees t K₂) := by
    refine List.flatMap_congr fun t ht => ?_
    rw [← hangingSubtrees_inter_elements t (K₁ ∪ K₂), hG_inter t ht,
      hangingSubtrees_inter_elements]
  have hhangG1 : (G₁.flatMap fun u => hangingSubtrees u (K₁ ∪ K₂)) =
      (G₁.flatMap fun u => hangingSubtrees u K₂) := by
    refine List.flatMap_congr fun u hu => ?_
    rw [← hangingSubtrees_inter_elements u (K₁ ∪ K₂), hG1_inter u hu,
      hangingSubtrees_inter_elements]
  simp only [List.flatMap_append, List.toFinset_append, hhangF0, hhangF1, hhangG0, hhangG1,
    hhF, hhG]

end TopTrees

end Papers.arxiv_2110_11836

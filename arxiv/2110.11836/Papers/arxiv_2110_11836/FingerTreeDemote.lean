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

public import Papers.arxiv_2110_11836.FingerTreePop

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous Finger Search Tree: Demotion Helpers for `O(log n)` Split

This module provides the `O(1)`-worst-case rank-demotion constructors `demoteRight` and
`demoteLeft` used by `FingerTreeRem` and `FingerTreeSplit` to achieve `O(log(min(|L|, |R|) + 1))`
amortized work and `O(log(|T| + 1))` worst-case span for `split` in Section 5 (`apdx: apm`) of
Blelloch and Dobson, *The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`).

## Main definitions

* `NEFinger.RightSafe`, `NEFinger.LeftSafe`: inner-digit safety predicates (`length ≥ 2` when
  `deep`) ensuring `O(1)` worst-case demotion without cascading pops.
* `unpackToRightDigit`, `unpackToLeftDigit`: unpack a rank-`(r + 1)` `Tree23` into a safe
  length-`2` or `3` rank-`r` digit.
* `demoteRight`, `demoteLeft`: `O(1)`-worst-case rank `(r + 1) → r` assembly preserving
  `RightSafe` / `LeftSafe`, `ValidAt r`, and `TopTreeTransform`.

## Main results

* `unpackToRightDigit_spec`, `unpackToLeftDigit_spec`: validity, length bounds, in-order
  equality, and `TopTreeTransform` for digit unpacking.
* `demoteRight_spec`, `demoteLeft_spec`: validity, exact in-order assembly, `RightSafe`/`LeftSafe`,
  amortized potential bound `2 * Φ' ≤ 2 * digitPhi + 2 * Φ_mid + 2`, and `TopTreeTransform`.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section SafetyPredicates

variable {α : Type*}

/-- A finger tree is `RightSafe` if it is `shallow`, or `deep` with right digit length `≥ 2`. -/
@[expose] def NEFinger.RightSafe : NEFinger α → Prop
  | .shallow _ _ _ => True
  | .deep _ _ _ rgt => 2 ≤ rgt.length

/-- A finger tree is `LeftSafe` if it is `shallow`, or `deep` with left digit length `≥ 2`. -/
@[expose] def NEFinger.LeftSafe : NEFinger α → Prop
  | .shallow _ _ _ => True
  | .deep _ l _ _ => 2 ≤ l.length

@[simp] theorem NEFinger.RightSafe_shallow (sz : ℕ) (h : Tree23 α)
    (tail : List (α × Tree23 α)) : (NEFinger.shallow sz h tail).RightSafe := trivial

@[simp] theorem NEFinger.RightSafe_deep (sz : ℕ) (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : (NEFinger.deep sz l mid rgt).RightSafe ↔ 2 ≤ rgt.length :=
  Iff.rfl

@[simp] theorem NEFinger.RightSafe_mkShallow (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.mkShallow h tail).RightSafe := trivial

@[simp] theorem NEFinger.RightSafe_mkDeep (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : (NEFinger.mkDeep l mid rgt).RightSafe ↔ 2 ≤ rgt.length :=
  Iff.rfl

@[simp] theorem NEFinger.LeftSafe_shallow (sz : ℕ) (h : Tree23 α)
    (tail : List (α × Tree23 α)) : (NEFinger.shallow sz h tail).LeftSafe := trivial

@[simp] theorem NEFinger.LeftSafe_deep (sz : ℕ) (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : (NEFinger.deep sz l mid rgt).LeftSafe ↔ 2 ≤ l.length :=
  Iff.rfl

@[simp] theorem NEFinger.LeftSafe_mkShallow (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.mkShallow h tail).LeftSafe := trivial

@[simp] theorem NEFinger.LeftSafe_mkDeep (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : (NEFinger.mkDeep l mid rgt).LeftSafe ↔ 2 ≤ l.length :=
  Iff.rfl

theorem ldigitInOrder_append (a b : List (Tree23 α × α)) :
    ldigitInOrder (a ++ b) = ldigitInOrder a ++ ldigitInOrder b := by
  induction a with
  | nil => rfl
  | cons p a ih => rcases p with ⟨t, k⟩; simp [ih, List.append_assoc]

theorem unwrapLeft_append (a b : List (Tree23 α × α)) :
    unwrapLeft (a ++ b) = unwrapLeft a ++ unwrapLeft b := by
  induction a with
  | nil => rfl
  | cons p a ih => rcases p with ⟨t, k⟩; simp [ih]

theorem ldigitKeys_append [DecidableEq α] (a b : List (Tree23 α × α)) :
    ldigitKeys (a ++ b) = ldigitKeys a ∪ ldigitKeys b := by
  induction a with
  | nil => simp
  | cons p a ih => rcases p with ⟨t, k⟩; simp [ih, Finset.insert_union]

theorem rdigitInOrder_append (xs ys : List (α × Tree23 α)) :
    rdigitInOrder (xs ++ ys) = rdigitInOrder ys ++ rdigitInOrder xs := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨k, s⟩
    simp [ih, List.append_assoc]

theorem rdigitInOrder_reverse (xs : List (α × Tree23 α)) :
    rdigitInOrder xs.reverse = shallowTailInOrder xs := by
  rw [rdigitInOrder_eq_shallowTailInOrder_reverse, List.reverse_reverse]

theorem mem_elements_unwrapRight_iff_mem_shallowTailInOrder [LinearOrder α]
    (xs : List (α × Tree23 α)) (x : α) :
    x ∈ forestElements (unwrapRight xs) ↔ x ∈ shallowTailInOrder xs := by
  have h1 : forestElements (unwrapRight xs) = forestElements (unwrapRight xs.reverse) := by
    have hperm : ∀ u, u ∈ unwrapRight xs ↔ u ∈ unwrapRight xs.reverse := fun u =>
      (unwrapRight_reverse xs u).symm
    ext z
    simp only [mem_forestElements]
    exact ⟨fun ⟨u, hu, hz⟩ => ⟨u, (hperm u).mp hu, hz⟩,
      fun ⟨u, hu, hz⟩ => ⟨u, (hperm u).mpr hu, hz⟩⟩
  rw [h1, mem_elements_unwrapRight_iff_mem_rdigitInOrder, rdigitInOrder_reverse]

theorem mem_ldigitInOrder_of_mem_ldigitKeys [DecidableEq α] (l : List (Tree23 α × α)) {x : α}
    (hx : x ∈ ldigitKeys l) : x ∈ ldigitInOrder l := by
  induction l with
  | nil => simp at hx
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    simp only [ldigitKeys_cons, Finset.mem_insert] at hx
    rcases hx with rfl | hds
    · simp
    · simp only [ldigitInOrder_cons, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr (ih hds))

theorem mem_rdigitInOrder_of_mem_rdigitKeys [DecidableEq α] (rgt : List (α × Tree23 α)) {x : α}
    (hx : x ∈ rdigitKeys rgt) : x ∈ rdigitInOrder rgt := by
  induction rgt with
  | nil => simp at hx
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp only [rdigitKeys_cons, Finset.mem_insert] at hx
    rcases hx with rfl | hds
    · simp
    · simp only [rdigitInOrder_cons, List.mem_append, List.mem_cons]
      exact Or.inl (ih hds)

theorem mem_shallowTailInOrder_of_mem_rdigitKeys [DecidableEq α] (tail : List (α × Tree23 α))
    {x : α} (hx : x ∈ rdigitKeys tail) : x ∈ shallowTailInOrder tail := by
  induction tail with
  | nil => simp at hx
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp only [rdigitKeys_cons, Finset.mem_insert] at hx
    rcases hx with rfl | hds
    · simp
    · simp only [shallowTailInOrder_cons, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (ih hds))

theorem ordered_single_key [LinearOrder α] (k : α) : Ordered (.node k .nil .nil) :=
  ⟨trivial, trivial, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim⟩

theorem ordered_unwrapLeft [LinearOrder α] {r : ℕ} {l : List (Tree23 α × α)}
    (hl : ∀ p ∈ l, p.1.ValidAt r) : ∀ u ∈ unwrapLeft l, Ordered u := by
  induction l with
  | nil => intro u hu; simp at hu
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    intro u hu
    simp only [unwrapLeft_cons, List.mem_cons] at hu
    rcases hu with rfl | rfl | hu'
    · exact (hl _ List.mem_cons_self).ordered
    · exact ordered_single_key k
    · exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) u hu'

theorem ordered_unwrapRight [LinearOrder α] {r : ℕ} {rgt : List (α × Tree23 α)}
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) : ∀ u ∈ unwrapRight rgt, Ordered u := by
  induction rgt with
  | nil => intro u hu; simp at hu
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    intro u hu
    simp only [unwrapRight_cons, List.mem_cons] at hu
    rcases hu with rfl | rfl | hu'
    · exact ordered_single_key k
    · exact (hr _ List.mem_cons_self).ordered
    · exact ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)) u hu'

theorem mem_forestElements_three_right [LinearOrder α] {l : List (Tree23 α × α)}
    {t : BinaryTree α} {e : List (α × Tree23 α)} {x : α}
    (hx : x ∈ ldigitInOrder l ++ inOrder t ++ shallowTailInOrder e) :
    x ∈ forestElements (unwrapLeft l ++ [t] ++ unwrapRight e) := by
  simp only [forestElements_append, forestElements_cons, forestElements_nil, Finset.union_empty,
    Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
    mem_elements_unwrapRight_iff_mem_shallowTailInOrder, List.mem_append] at hx ⊢
  rcases hx with (h1 | h2) | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (mem_inOrder.mp h2))
  · exact Or.inr h3

theorem mem_forestElements_three_left [LinearOrder α] {e : List (Tree23 α × α)}
    {t : BinaryTree α} {rgt : List (α × Tree23 α)} {x : α}
    (hx : x ∈ ldigitInOrder e ++ inOrder t ++ rdigitInOrder rgt) :
    x ∈ forestElements (unwrapLeft e ++ [t] ++ unwrapRight rgt) := by
  simp only [forestElements_append, forestElements_cons, forestElements_nil, Finset.union_empty,
    Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
    mem_elements_unwrapRight_iff_mem_rdigitInOrder, List.mem_append] at hx ⊢
  rcases hx with (h1 | h2) | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (mem_inOrder.mp h2))
  · exact Or.inr h3

theorem disjoint_unwrap_three_right [LinearOrder α] {l : List (Tree23 α × α)}
    {t : BinaryTree α} {e : List (α × Tree23 α)}
    (hpw : (ldigitInOrder l ++ inOrder t ++ shallowTailInOrder e).Pairwise (· < ·)) :
    Disjoint (forestElements (unwrapLeft l)) (forestElements ([t] ++ unwrapRight e)) ∧
    Disjoint (forestElements (unwrapLeft l ++ [t])) (forestElements (unwrapRight e)) ∧
    Disjoint (forestElements [t]) (forestElements (unwrapRight e)) := by
  have h1 : Disjoint (forestElements (unwrapLeft l)) (forestElements ([t] ++ unwrapRight e)) := by
    refine disjoint_of_pairwise_lt (xs := ldigitInOrder l)
      (ys := inOrder t ++ shallowTailInOrder e) (by simpa [List.append_assoc] using hpw)
      (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mp hx) ?_
    intro y hy
    simp only [forestElements_append, forestElements_cons, forestElements_nil, Finset.union_empty,
      Finset.mem_union, mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hy
    rcases hy with hy1 | hy2
    · exact List.mem_append_left _ (mem_inOrder.mpr hy1)
    · exact List.mem_append_right _ hy2
  have h2 : Disjoint (forestElements (unwrapLeft l ++ [t])) (forestElements (unwrapRight e)) := by
    refine disjoint_of_pairwise_lt (xs := ldigitInOrder l ++ inOrder t)
      (ys := shallowTailInOrder e) hpw ?_
      (fun y hy => (mem_elements_unwrapRight_iff_mem_shallowTailInOrder e y).mp hy)
    intro x hx
    simp only [forestElements_append, forestElements_cons, forestElements_nil, Finset.union_empty,
      Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
    rcases hx with hx1 | hx2
    · exact List.mem_append_left _ hx1
    · exact List.mem_append_right _ (mem_inOrder.mpr hx2)
  exact ⟨h1, h2, Disjoint.mono_left (by simp [forestElements_append]) h2⟩

theorem disjoint_unwrap_three_left [LinearOrder α] {e : List (Tree23 α × α)}
    {t : BinaryTree α} {rgt : List (α × Tree23 α)}
    (hpw : (ldigitInOrder e ++ inOrder t ++ rdigitInOrder rgt).Pairwise (· < ·)) :
    Disjoint (forestElements (unwrapLeft e)) (forestElements ([t] ++ unwrapRight rgt)) ∧
    Disjoint (forestElements (unwrapLeft e ++ [t])) (forestElements (unwrapRight rgt)) ∧
    Disjoint (forestElements [t]) (forestElements (unwrapRight rgt)) := by
  have h1 : Disjoint (forestElements (unwrapLeft e)) (forestElements ([t] ++ unwrapRight rgt)) := by
    refine disjoint_of_pairwise_lt (xs := ldigitInOrder e)
      (ys := inOrder t ++ rdigitInOrder rgt) (by simpa [List.append_assoc] using hpw)
      (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder e x).mp hx) ?_
    intro y hy
    simp only [forestElements_append, forestElements_cons, forestElements_nil, Finset.union_empty,
      Finset.mem_union, mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
    rcases hy with hy1 | hy2
    · exact List.mem_append_left _ (mem_inOrder.mpr hy1)
    · exact List.mem_append_right _ hy2
  have h2 : Disjoint (forestElements (unwrapLeft e ++ [t])) (forestElements (unwrapRight rgt)) := by
    refine disjoint_of_pairwise_lt (xs := ldigitInOrder e ++ inOrder t)
      (ys := rdigitInOrder rgt) hpw ?_
      (fun y hy => (mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt y).mp hy)
    intro x hx
    simp only [forestElements_append, forestElements_cons, forestElements_nil, Finset.union_empty,
      Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
    rcases hx with hx1 | hx2
    · exact List.mem_append_left _ hx1
    · exact List.mem_append_right _ (mem_inOrder.mpr hx2)
  exact ⟨h1, h2, Disjoint.mono_left (by simp [forestElements_append]) h2⟩

end SafetyPredicates

/-! ### `O(1)` worst-case demotion constructors (`demoteRight`, `demoteLeft`) -/

section DemoteOps

variable {α : Type*}

/-- Unpack a rank-`(r + 1)` `Tree23` with leading key `b` into an outermost-first right digit of
length `2` or `3`. -/
@[expose] def unpackToRightDigit (b : α) : Tree23 α → List (α × Tree23 α)
  | .node2 _ u₁ c₁ u₂ => [(c₁, u₂), (b, u₁)]
  | .node3 _ u₁ c₁ u₂ c₂ u₃ => [(c₂, u₃), (c₁, u₂), (b, u₁)]
  | .leaf => []

/-- Unpack a rank-`(r + 1)` `Tree23` with trailing key `b` into a left digit of length `2..3`. -/
@[expose] def unpackToLeftDigit : Tree23 α → α → List (Tree23 α × α)
  | .node2 _ u₁ c₁ u₂, b => [(u₁, c₁), (u₂, b)]
  | .node3 _ u₁ c₁ u₂ c₂ u₃, b => [(u₁, c₁), (u₂, c₂), (u₃, b)]
  | .leaf, _ => []

/-- Combine a rank-`r` left digit `l` (`1..5`), a `RightSafe` rank-`(r + 1)` finger tree `m`, and
`0..2` extra `(key, Tree23)` pairs `extra` (leftmost-first) into a `RightSafe` rank-`r` finger
tree in `O(1)` worst-case time. -/
@[expose] def demoteRight (l : List (Tree23 α × α)) (m : NEFinger α)
    (extra : List (α × Tree23 α)) : NEFinger α :=
  if extra.length = 2 then
    NEFinger.mkDeep l m extra.reverse
  else
    match m with
    | .shallow _ h [] =>
        match h with
        | .node2 _ u₁ c₁ u₂ =>
            let res := shallowPrependLeft l u₁ ((c₁, u₂) :: extra)
            NEFinger.mkShallow res.1 res.2
        | .node3 _ u₁ c₁ u₂ c₂ u₃ =>
            let res := shallowPrependLeft l u₁ ((c₁, u₂) :: (c₂, u₃) :: extra)
            NEFinger.mkShallow res.1 res.2
        | .leaf =>
            let res := shallowPrependLeft l .leaf extra
            NEFinger.mkShallow res.1 res.2
    | .shallow _ h tail =>
        match tail.dropLast, tail.getLast? with
        | init, some (b, h_last) =>
            NEFinger.mkDeep l (NEFinger.mkShallow h init)
              (extra.reverse ++ unpackToRightDigit b h_last)
        | _, none => NEFinger.mkDeep l m extra.reverse
    | .deep _ lm mm ((b, h_last) :: rm') =>
        NEFinger.mkDeep l (NEFinger.mkDeep lm mm rm')
          (extra.reverse ++ unpackToRightDigit b h_last)
    | .deep _ _ _ [] => NEFinger.mkDeep l m extra.reverse

theorem demoteRight_shallow_nil_node2 (l : List (Tree23 α × α)) (sz nsz : ℕ)
    (u₁ : Tree23 α) (c₁ : α) (u₂ : Tree23 α) (extra : List (α × Tree23 α))
    (h : extra.length ≠ 2) :
    demoteRight l (.shallow sz (.node2 nsz u₁ c₁ u₂) []) extra =
      let res := shallowPrependLeft l u₁ ((c₁, u₂) :: extra)
      NEFinger.mkShallow res.1 res.2 := by
  simp [demoteRight, h]

theorem demoteRight_shallow_nil_node3 (l : List (Tree23 α × α)) (sz nsz : ℕ)
    (u₁ : Tree23 α) (c₁ : α) (u₂ : Tree23 α) (c₂ : α) (u₃ : Tree23 α)
    (extra : List (α × Tree23 α)) (h : extra.length ≠ 2) :
    demoteRight l (.shallow sz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []) extra =
      let res := shallowPrependLeft l u₁ ((c₁, u₂) :: (c₂, u₃) :: extra)
      NEFinger.mkShallow res.1 res.2 := by
  simp [demoteRight, h]

theorem demoteRight_shallow_nil_leaf (l : List (Tree23 α × α)) (sz : ℕ)
    (extra : List (α × Tree23 α)) (h : extra.length ≠ 2) :
    demoteRight l (.shallow sz .leaf []) extra =
      let res := shallowPrependLeft l .leaf extra
      NEFinger.mkShallow res.1 res.2 := by
  simp [demoteRight, h]

theorem unpackToRightDigit_spec [LinearOrder α] {r : ℕ} (b : α) {h : Tree23 α}
    (hh : h.ValidAt (r + 1)) (hsep : ∀ x ∈ elements h.toBinaryTree, b < x) :
    (∀ p ∈ unpackToRightDigit b h, p.2.ValidAt r) ∧
    (2 ≤ (unpackToRightDigit b h).length ∧ (unpackToRightDigit b h).length ≤ 3) ∧
    rdigitInOrder (unpackToRightDigit b h) = b :: inOrder h.toBinaryTree ∧
    (∃ K : Finset α, K ⊆ elements h.toBinaryTree ∧ K.card ≤ 2 ∧
      rdigitKeys (unpackToRightDigit b h) ⊆ insert b K ∧
      TopTreeTransform [.node b .nil .nil, h.toBinaryTree]
        (unwrapRight (unpackToRightDigit b h)) K) := by
  have hdisj : Disjoint (forestElements [.node b .nil .nil]) (forestElements [h.toBinaryTree]) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty, elements,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
    subst hx1
    exact lt_irrefl _ (hsep _ hx2)
  have hord_h := hh.ordered
  cases h with
  | leaf => exact hh.elim
  | node2 nsz u₁ c₁ u₂ =>
    obtain ⟨hu1, hu2, _, _, _⟩ := hh
    have htr0 := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree hord_h
    have h1 := topTreeTransform_frame_right (by simp [ordered_single_key]) htr0
      (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp)
      hdisj
    have hperm : TopTreeTransform
        ([.node b .nil .nil] ++ [u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree])
        (unwrapRight [(c₁, u₂), (b, u₁)]) ∅ := by
      refine topTreeTransform_of_nonNil_eq h1.2.1
        (fun u hu => h1.2.1 u (by simp at hu ⊢; grind))
        (by ext u; simp; grind)
    refine ⟨by intro p hp; simp only [unpackToRightDigit, List.mem_cons, List.not_mem_nil,
        or_false] at hp; rcases hp with rfl | rfl <;> assumption,
      by simp [unpackToRightDigit],
      by simp [unpackToRightDigit],
      {c₁}, by
        intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp,
      by simp,
      by intro x hx; simp [unpackToRightDigit] at hx ⊢; grind,
      by simpa [Finset.union_empty, unpackToRightDigit] using
          topTreeTransform_trans h1 hperm⟩
  | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
    obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := hh
    have htr0 := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_h
    have h1 := topTreeTransform_frame_right (by simp [ordered_single_key]) htr0
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp) hdisj
    have hperm : TopTreeTransform
        ([.node b .nil .nil] ++ [u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree,
          .node c₂ .nil .nil, u₃.toBinaryTree])
        (unwrapRight [(c₂, u₃), (c₁, u₂), (b, u₁)]) ∅ := by
      refine topTreeTransform_of_nonNil_eq h1.2.1
        (fun u hu => h1.2.1 u (by simp at hu ⊢; grind))
        (by ext u; simp; grind)
    refine ⟨by intro p hp; simp only [unpackToRightDigit, List.mem_cons, List.not_mem_nil,
        or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption,
      by simp [unpackToRightDigit],
      by simp [unpackToRightDigit, List.append_assoc],
      {c₁, c₂}, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                   rcases hx with rfl | rfl <;> simp,
      by exact (Finset.card_insert_le _ _).trans (by simp),
      by intro x hx; simp [unpackToRightDigit] at hx ⊢; grind,
      by simpa [Finset.union_empty, unpackToRightDigit] using topTreeTransform_trans h1 hperm⟩

theorem unpackToLeftDigit_spec [LinearOrder α] {r : ℕ} {h : Tree23 α} (b : α)
    (hh : h.ValidAt (r + 1)) (hsep : ∀ x ∈ elements h.toBinaryTree, x < b) :
    (∀ p ∈ unpackToLeftDigit h b, p.1.ValidAt r) ∧
    (2 ≤ (unpackToLeftDigit h b).length ∧ (unpackToLeftDigit h b).length ≤ 3) ∧
    ldigitInOrder (unpackToLeftDigit h b) = inOrder h.toBinaryTree ++ [b] ∧
    (∃ K : Finset α, K ⊆ elements h.toBinaryTree ∧ K.card ≤ 2 ∧
      ldigitKeys (unpackToLeftDigit h b) ⊆ insert b K ∧
      TopTreeTransform [h.toBinaryTree, .node b .nil .nil]
        (unwrapLeft (unpackToLeftDigit h b)) K) := by
  have hdisj : Disjoint (forestElements [h.toBinaryTree]) (forestElements [.node b .nil .nil]) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty, elements,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
    subst hx2
    exact lt_irrefl _ (hsep _ hx1)
  have hord_h := hh.ordered
  cases h with
  | leaf => exact hh.elim
  | node2 nsz u₁ c₁ u₂ =>
    obtain ⟨hu1, hu2, _, _, _⟩ := hh
    have htr0 := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree hord_h
    have h1 := topTreeTransform_frame_left htr0
      (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp)
      (by simp [ordered_single_key]) hdisj
    refine ⟨by intro p hp; simp only [unpackToLeftDigit, List.mem_cons, List.not_mem_nil,
        or_false] at hp; rcases hp with rfl | rfl <;> assumption,
      by simp [unpackToLeftDigit],
      by simp [unpackToLeftDigit, List.append_assoc],
      {c₁}, by
        intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp,
      by simp,
      by intro x hx; simp [unpackToLeftDigit] at hx ⊢; grind,
      by simpa [unpackToLeftDigit] using h1⟩
  | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
    obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := hh
    have htr0 := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_h
    have h1 := topTreeTransform_frame_left htr0
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp)
      (by simp [ordered_single_key]) hdisj
    refine ⟨by intro p hp; simp only [unpackToLeftDigit, List.mem_cons, List.not_mem_nil,
        or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption,
      by simp [unpackToLeftDigit],
      by simp [unpackToLeftDigit, List.append_assoc],
      {c₁, c₂}, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                   rcases hx with rfl | rfl <;> simp,
      by exact (Finset.card_insert_le _ _).trans (by simp),
      by intro x hx; simp [unpackToLeftDigit] at hx ⊢; tauto,
      by simpa [unpackToLeftDigit] using h1⟩

/-- Full specification of `demoteRight`: `O(1)` worst-case assembly preserving `ValidAt r`,
`RightSafe`, exact in-order traversal, `2 * res.phi ≤ 2 * digitPhi l.length + 2 * m.phi + 2`,
and `TopTreeTransform` with `K.card ≤ 18`. -/
theorem demoteRight_spec [LinearOrder α] {r : ℕ} {l : List (Tree23 α × α)} {m : NEFinger α}
    {extra : List (α × Tree23 α)}
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hl1 : 1 ≤ l.length) (hl5 : l.length ≤ 5)
    (hm : m.ValidAt (r + 1)) (hmR : m.RightSafe)
    (he : ∀ p ∈ extra, p.2.ValidAt r) (he2 : extra.length ≤ 2)
    (hpw : (ldigitInOrder l ++ inOrder m.toBinaryTree ++ shallowTailInOrder extra).Pairwise
      (· < ·)) :
    let res := demoteRight l m extra
    res.ValidAt r ∧
    res.RightSafe ∧
    inOrder res.toBinaryTree =
      ldigitInOrder l ++ inOrder m.toBinaryTree ++ shallowTailInOrder extra ∧
    2 * res.phi ≤ 2 * digitPhi l.length + 2 * m.phi + 2 ∧
    res.depth ≤ m.depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (unwrapLeft l ++ [m.toBinaryTree] ++ unwrapRight extra) ∧
      K.card ≤ 18 ∧
      TopTreeTransform (unwrapLeft l ++ [m.toBinaryTree] ++ unwrapRight extra)
        [res.toBinaryTree] K := by
  have hord_l : ∀ u ∈ unwrapLeft l, Ordered u := ordered_unwrapLeft hl
  have hord_e : ∀ u ∈ unwrapRight extra, Ordered u := ordered_unwrapRight he
  obtain ⟨hdisj_l_me, _, hdisj_m_e⟩ := disjoint_unwrap_three_right hpw
  by_cases hex2 : extra.length = 2
  · set res := NEFinger.mkDeep l m extra.reverse
    have hres_eq : demoteRight l m extra = res := by simp [demoteRight, hex2, res]
    have hin : inOrder res.toBinaryTree =
        ldigitInOrder l ++ inOrder m.toBinaryTree ++ shallowTailInOrder extra := by
      simp [res, inOrder_embedLeft, inOrder_embedRight, rdigitInOrder_reverse, List.append_assoc]
    have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_deep l extra.reverse m.toBinaryTree hord_res
    have hLHS : TopTreeTransform (unwrapLeft l ++ [m.toBinaryTree] ++ unwrapRight extra)
        (unwrapLeft l ++ [m.toBinaryTree] ++ unwrapRight extra) ∅ :=
      topTreeTransform_refl (by
        intro u hu; simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with (h1 | rfl) | h2
        · exact hord_l u h1
        · exact hm.ordered
        · exact hord_e u h2)
    have htr := topTreeTransform_from_leaves hLHS hU (by
      ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, unwrapRight_reverse])
    simp only [Finset.empty_union] at htr
    have hKsub : ldigitKeys l ∪ rdigitKeys extra.reverse ⊆
        forestElements (unwrapLeft l ++ [m.toBinaryTree] ++ unwrapRight extra) :=
      fun _ hx => mem_forestElements_three_right (hin ▸ mem_inOrder.mpr (hUsub hx))
    have hKcard : (ldigitKeys l ∪ rdigitKeys extra.reverse).card ≤ 18 := by
      calc (ldigitKeys l ∪ rdigitKeys extra.reverse).card
          ≤ (ldigitKeys l).card + (rdigitKeys extra.reverse).card := Finset.card_union_le _ _
        _ ≤ l.length + extra.reverse.length :=
            Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le _)
        _ ≤ 18 := by simp; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
    · rw [hres_eq]
      exact ⟨hl, fun p hp => he p (List.mem_reverse.mp hp), hl1, hl5,
        by simp [hex2], by simp [hex2], hm, rfl, hord_res⟩
    · rw [hres_eq]; simp [res, hex2]
    · rw [hres_eq]; exact hin
    · rw [hres_eq]
      have : digitPhi extra.reverse.length = 0 := by simp [hex2]
      simp only [res, NEFinger.mkDeep_phi, this]; omega
    · rw [hres_eq]; simp [res]
    · rw [hres_eq]; simpa [res] using htr
  · have hex1 : extra.length ≤ 1 := by omega
    cases m with
    | shallow msz h tail =>
      obtain ⟨hh, htl, hlen_t, hmsz, hmord⟩ := hm
      cases tail with
      | nil =>
        cases h with
        | leaf => exact hh.elim
        | node2 nsz u₁ c₁ u₂ =>
          have hord_hh := hh.ordered
          obtain ⟨hu1, hu2, _, _, _⟩ := hh
          set sp := shallowPrependLeft l u₁ ((c₁, u₂) :: extra)
          set res := NEFinger.mkShallow sp.1 sp.2
          have hres_eq : demoteRight l (.shallow msz (.node2 nsz u₁ c₁ u₂) []) extra = res := by
            simp [demoteRight, hex2, res, sp]
          have hin : inOrder res.toBinaryTree =
              ldigitInOrder l ++
                inOrder (NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree ++
                shallowTailInOrder extra := by
            simp only [res, sp, NEFinger.mkShallow_toBinaryTree, NEFinger.toBinaryTree_shallow]
            rw [shallowPrependLeft_inOrder]
            simp [inOrder_embedShallow, List.append_assoc]
          have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
          have hsp_val := shallowPrependLeft_validAt (tail := (c₁, u₂) :: extra) hl hu1
            (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hu2
            · exact he p hp')
          have htr_h := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree hord_hh
          have hLHS1 := topTreeTransform_frame_left htr_h
            (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp)
            hord_e hdisj_m_e
          have hLHS := topTreeTransform_frame_right hord_l hLHS1
            (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp)
            hdisj_l_me
          obtain ⟨hRHS, hRHSsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_res
          have htr := topTreeTransform_from_leaves hLHS hRHS (by
            ext u
            simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false]
            have hsp := shallowPrependLeft_unwrap l u₁ ((c₁, u₂) :: extra) u
            simp only [sp, unwrapRight_cons, List.mem_append,
              List.mem_cons] at hsp ⊢
            grind)
          have hKsub : {c₁} ∪ rdigitKeys sp.2 ⊆
              forestElements (unwrapLeft l ++
                [(NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree] ++
                unwrapRight extra) := by
            intro x hx
            refine mem_forestElements_three_right (hin ▸ ?_)
            rcases Finset.mem_union.mp hx with h1 | h2
            · simp only [Finset.mem_singleton] at h1; subst h1
              rw [hin]; simp
            · exact mem_inOrder.mpr (hRHSsub h2)
          have hKcard : ({c₁} ∪ rdigitKeys sp.2).card ≤ 18 := by
            have hsp_len : sp.2.length = l.length + (extra.length + 1) := by
              simp [sp, shallowPrependLeft_length]
            calc ({c₁} ∪ rdigitKeys sp.2).card
                ≤ ({c₁} : Finset α).card + (rdigitKeys sp.2).card := Finset.card_union_le _ _
              _ ≤ 1 + sp.2.length := Nat.add_le_add (by simp) (card_rdigitKeys_le _)
              _ ≤ 18 := by omega
          refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
          · rw [hres_eq]
            exact ⟨hsp_val.1, hsp_val.2,
              by simp [sp, shallowPrependLeft_length]; omega, rfl, hord_res⟩
          · rw [hres_eq]; trivial
          · rw [hres_eq]; exact hin
          · rw [hres_eq]; simp [res]
          · rw [hres_eq]; simp [res]
          · rw [hres_eq]
            simpa [res, List.append_assoc] using htr
        | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
          have hord_hh := hh.ordered
          obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := hh
          set sp := shallowPrependLeft l u₁ ((c₁, u₂) :: (c₂, u₃) :: extra)
          set res := NEFinger.mkShallow sp.1 sp.2
          have hres_eq :
              demoteRight l (.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []) extra = res := by
            simp [demoteRight, hex2, res, sp]
          have hin : inOrder res.toBinaryTree =
              ldigitInOrder l ++
                inOrder (NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree ++
                shallowTailInOrder extra := by
            simp only [res, sp, NEFinger.mkShallow_toBinaryTree, NEFinger.toBinaryTree_shallow]
            rw [shallowPrependLeft_inOrder]
            simp [inOrder_embedShallow, List.append_assoc]
          have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
          have hsp_val := shallowPrependLeft_validAt (tail := (c₁, u₂) :: (c₂, u₃) :: extra) hl hu1
            (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hu2
            · rcases List.mem_cons.mp hp' with rfl | hp''
              · exact hu3
              · exact he p hp'')
          have htr_h := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_hh
          have hLHS1 := topTreeTransform_frame_left htr_h
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp)
            hord_e hdisj_m_e
          have hLHS := topTreeTransform_frame_right hord_l hLHS1
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp)
            hdisj_l_me
          obtain ⟨hRHS, hRHSsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_res
          have htr := topTreeTransform_from_leaves hLHS hRHS (by
            ext u
            simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false]
            have hsp := shallowPrependLeft_unwrap l u₁ ((c₁, u₂) :: (c₂, u₃) :: extra) u
            simp only [sp, unwrapRight_cons, List.mem_append,
              List.mem_cons] at hsp ⊢
            grind)
          have hKsub : {c₁, c₂} ∪ rdigitKeys sp.2 ⊆
              forestElements (unwrapLeft l ++
                [(NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree] ++
                unwrapRight extra) := by
            intro x hx
            refine mem_forestElements_three_right (hin ▸ ?_)
            rcases Finset.mem_union.mp hx with h1 | h2
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rw [hin]
              rcases h1 with rfl | rfl <;>
                simp
            · exact mem_inOrder.mpr (hRHSsub h2)
          have hKcard : ({c₁, c₂} ∪ rdigitKeys sp.2).card ≤ 18 := by
            have hsp_len : sp.2.length = l.length + (extra.length + 2) := by
              simp [sp, shallowPrependLeft_length]
            calc ({c₁, c₂} ∪ rdigitKeys sp.2).card
                ≤ ({c₁, c₂} : Finset α).card + (rdigitKeys sp.2).card := Finset.card_union_le _ _
              _ ≤ 2 + sp.2.length :=
                  Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
                    (card_rdigitKeys_le _)
              _ ≤ 18 := by omega
          refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
          · rw [hres_eq]
            exact ⟨hsp_val.1, hsp_val.2,
              by simp [sp, shallowPrependLeft_length]; omega, rfl, hord_res⟩
          · rw [hres_eq]; trivial
          · rw [hres_eq]; exact hin
          · rw [hres_eq]; simp [res]
          · rw [hres_eq]; simp [res]
          · rw [hres_eq]
            simpa [res, List.append_assoc] using htr
      | cons p0 ps =>
        set tail := p0 :: ps
        obtain ⟨init, ⟨b, h_last⟩, htail_eq⟩ :=
          (List.eq_nil_or_concat tail).resolve_left (by simp [tail])
        rw [List.concat_eq_append] at htail_eq
        have hh_last : h_last.ValidAt (r + 1) := htl (b, h_last) (by rw [htail_eq]; simp)
        have hinit_val : ∀ q ∈ init, q.2.ValidAt (r + 1) := fun q hq =>
          htl q (by rw [htail_eq]; exact List.mem_append_left _ hq)
        have htail_in : inOrder (embedShallow h tail) =
            inOrder (embedShallow h init) ++ b :: inOrder h_last.toBinaryTree := by
          simp [htail_eq, inOrder_embedShallow, shallowTailInOrder_append, List.append_assoc]
        have hsep_bh : ∀ x ∈ elements h_last.toBinaryTree, b < x := by
          intro x hx
          have hpw_m := pairwise_lt_inOrder hmord
          rw [htail_in] at hpw_m
          have hcons := (List.pairwise_append.mp hpw_m).2.1
          exact (List.pairwise_cons.mp hcons).1 x (mem_inOrder.mpr hx)
        obtain ⟨hu_val, ⟨hu2, hu3⟩, hu_in, K_u, hKu_sub, hKu_card, hKu_keys, htr_u⟩ :=
          unpackToRightDigit_spec b hh_last hsep_bh
        set m' := NEFinger.mkShallow h init
        set rgt' := extra.reverse ++ unpackToRightDigit b h_last
        set res := NEFinger.mkDeep l m' rgt'
        have hres_eq : demoteRight l (.shallow msz h tail) extra = res := by
          have hdl : tail.dropLast = init := by rw [htail_eq]; simp
          have hgl : tail.getLast? = some (b, h_last) := by rw [htail_eq]; simp
          simp [demoteRight, hex2, tail, hdl, hgl, res, m', rgt']
        have hin : inOrder res.toBinaryTree =
            ldigitInOrder l ++ inOrder (embedShallow h tail) ++ shallowTailInOrder extra := by
          simp [res, m', rgt', inOrder_embedLeft, inOrder_embedRight, rdigitInOrder_append,
            rdigitInOrder_reverse, hu_in, htail_in, List.append_assoc]
        have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
        have hord_m' : Ordered m'.toBinaryTree := by
          rw [ordered_iff_inOrder_pairwise]
          have hpw_m := pairwise_lt_inOrder hmord
          rw [htail_in] at hpw_m
          exact (List.pairwise_append.mp hpw_m).1
        have hm'_val : m'.ValidAt (r + 1) :=
          ⟨hh, hinit_val, by rw [htail_eq, List.length_append] at hlen_t; simp at hlen_t; omega,
            rfl, hord_m'⟩
        have hrgt'_len : 2 ≤ rgt'.length ∧ rgt'.length ≤ 4 := by
          simp only [rgt', List.length_append, List.length_reverse]; omega
        -- TopTreeTransform: unwrap `m`, unpack `h_last`, match leaves with `res` + `m'`.
        obtain ⟨hUm, hUm_sub⟩ := topTreeTransform_unwrap_embedShallow h tail hmord
        have hunwrap_tail : unwrapRight tail =
            unwrapRight init ++ [.node b .nil .nil, h_last.toBinaryTree] := by
          simp [htail_eq, unwrapRight_append]
        have hdisj_init_bh : Disjoint (forestElements (h.toBinaryTree :: unwrapRight init))
            (forestElements [.node b .nil .nil, h_last.toBinaryTree]) := by
          have hpw_m := pairwise_lt_inOrder hmord
          rw [htail_in, inOrder_embedShallow] at hpw_m
          refine disjoint_of_pairwise_lt (xs := inOrder h.toBinaryTree ++ shallowTailInOrder init)
            (ys := b :: inOrder h_last.toBinaryTree) hpw_m ?_ ?_
          · intro x hx
            simp only [forestElements_cons, Finset.mem_union,
              mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hx
            rcases hx with h1 | h2
            · exact List.mem_append_left _ (mem_inOrder.mpr h1)
            · exact List.mem_append_right _ h2
          · intro y hy
            simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
              Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
            simp only [List.mem_cons, mem_inOrder]; exact hy
        have hord_init : ∀ u ∈ h.toBinaryTree :: unwrapRight init, Ordered u := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hh.ordered
          · exact ordered_unwrapRight hinit_val u hu'
        have hUm' : TopTreeTransform [embedShallow h tail]
            ((h.toBinaryTree :: unwrapRight init) ++ [.node b .nil .nil, h_last.toBinaryTree])
            (rdigitKeys tail) := by
          simpa [hunwrap_tail, List.cons_append] using hUm
        have hM_unpack := topTreeTransform_trans hUm'
          (topTreeTransform_frame_right hord_init htr_u
            (by intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union]
                exact Or.inr (hKu_sub hx))
            hdisj_init_bh)
        have hKu_sub_m : K_u ⊆ elements (embedShallow h tail) := by
          intro x hx
          have : x ∈ inOrder (embedShallow h tail) := by
            rw [htail_in]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_inOrder.mpr (hKu_sub hx)))
          exact mem_inOrder.mp this
        have hLHS1 := topTreeTransform_frame_left hM_unpack
          (by intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
              · simpa using hUm_sub h1
              · simpa using hKu_sub_m h2)
          hord_e hdisj_m_e
        have hLHS := topTreeTransform_frame_right hord_l hLHS1
          (by intro x hx; simp only [forestElements_append, forestElements_cons,
                forestElements_nil, Finset.union_empty, Finset.mem_union]
              rcases Finset.mem_union.mp hx with h1 | h2
              · exact Or.inl (hUm_sub h1)
              · exact Or.inl (hKu_sub_m h2))
          hdisj_l_me
        obtain ⟨hDres, hDres_sub⟩ := topTreeTransform_unwrap_deep l rgt' m'.toBinaryTree hord_res
        obtain ⟨hUm', hUm'_sub⟩ := topTreeTransform_unwrap_embedShallow h init hord_m'
        have hpw_res : (ldigitInOrder l ++ inOrder m'.toBinaryTree ++ rdigitInOrder rgt').Pairwise
            (· < ·) := by
          have h := pairwise_lt_inOrder hord_res
          simpa [res, inOrder_embedLeft, inOrder_embedRight, List.append_assoc] using h
        obtain ⟨hdisj_l_m'_rgt', hdisj_lm'_rgt', _⟩ := disjoint_unwrap_three_left hpw_res
        have hdisj_l_m' : Disjoint (forestElements (unwrapLeft l))
            (forestElements [m'.toBinaryTree]) :=
          Disjoint.mono_right (by simp) hdisj_l_m'_rgt'
        have hUm'_frame1 := topTreeTransform_frame_right hord_l hUm'
          (by simpa [forestElements_cons, forestElements_nil] using hUm'_sub) hdisj_l_m'
        have hUm'_frame2 := topTreeTransform_frame_left hUm'_frame1
          (by intro x hx; simp only [forestElements_append, forestElements_cons,
                forestElements_nil, Finset.union_empty, Finset.mem_union]
              exact Or.inr (hUm'_sub hx))
          (ordered_unwrapRight (fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact he p (List.mem_reverse.mp h1)
            · exact hu_val p h2))
          hdisj_lm'_rgt'
        have hRHS := topTreeTransform_trans hDres hUm'_frame2
        have htr := topTreeTransform_from_leaves hLHS hRHS (by
          ext u
          simp only [rgt', unwrapRight_append, List.mem_toFinset, List.mem_filter, List.mem_append,
            List.mem_cons, unwrapRight_reverse]
          grind)
        have hK_inc : (rdigitKeys tail ∪ K_u) ∪
            ((ldigitKeys l ∪ rdigitKeys rgt') ∪ rdigitKeys init) ⊆
            (ldigitKeys l ∪ rdigitKeys extra) ∪ (rdigitKeys tail ∪ K_u) := by
          intro x hx
          have hinit_sub : rdigitKeys init ⊆ rdigitKeys tail := by
            rw [htail_eq, rdigitKeys_append]; exact Finset.subset_union_left
          have hb_mem : b ∈ rdigitKeys tail := by
            rw [htail_eq, rdigitKeys_append, rdigitKeys_cons]; simp
          simp only [rgt', rdigitKeys_append, rdigitKeys_reverse, Finset.mem_union] at hx ⊢
          rcases hx with (h1 | h2) | ((h3 | (h4 | h5)) | h6)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inl h3)
          · exact Or.inl (Or.inr h4)
          · rcases Finset.mem_insert.mp (hKu_keys h5) with rfl | hku
            · exact Or.inr (Or.inl hb_mem)
            · exact Or.inr (Or.inr hku)
          · exact Or.inr (Or.inl (hinit_sub h6))
        have hKsub : (rdigitKeys tail ∪ K_u) ∪
            ((ldigitKeys l ∪ rdigitKeys rgt') ∪ rdigitKeys init) ⊆
            forestElements (unwrapLeft l ++ [embedShallow h tail] ++ unwrapRight extra) := by
          intro x hx
          have hx' := hK_inc hx
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union]
          rcases Finset.mem_union.mp hx' with hle | htu
          · rcases Finset.mem_union.mp hle with hlx | hex
            · exact Or.inl (Or.inl ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mpr
                (mem_ldigitInOrder_of_mem_ldigitKeys l hlx)))
            · exact Or.inr ((mem_elements_unwrapRight_iff_mem_shallowTailInOrder extra x).mpr
                (mem_shallowTailInOrder_of_mem_rdigitKeys extra hex))
          · rcases Finset.mem_union.mp htu with ht | hu
            · exact Or.inl (Or.inr (hUm_sub ht))
            · exact Or.inl (Or.inr (hKu_sub_m hu))
        have hKcard : ((rdigitKeys tail ∪ K_u) ∪
            ((ldigitKeys l ∪ rdigitKeys rgt') ∪ rdigitKeys init)).card ≤ 18 := by
          calc _ ≤ ((ldigitKeys l ∪ rdigitKeys extra) ∪ (rdigitKeys tail ∪ K_u)).card :=
                Finset.card_le_card hK_inc
            _ ≤ (ldigitKeys l ∪ rdigitKeys extra).card + (rdigitKeys tail ∪ K_u).card :=
                Finset.card_union_le _ _
            _ ≤ (l.length + extra.length) + (tail.length + 2) := by
                have c1 := (Finset.card_union_le (ldigitKeys l) (rdigitKeys extra)).trans
                  (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le extra))
                have c2 := (Finset.card_union_le (rdigitKeys tail) K_u).trans
                  (Nat.add_le_add (card_rdigitKeys_le tail) hKu_card)
                omega
            _ ≤ 18 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
        · rw [hres_eq]
          exact ⟨hl, fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact he p (List.mem_reverse.mp h1)
            · exact hu_val p h2,
            hl1, hl5, by omega, by omega, hm'_val, rfl, hord_res⟩
        · rw [hres_eq]; exact hrgt'_len.1
        · rw [hres_eq]; exact hin
        · rw [hres_eq]
          simp only [res, m', NEFinger.mkDeep_phi, NEFinger.mkShallow_phi, NEFinger.phi_shallow]
          have : rgt'.length = 2 ∨ rgt'.length = 3 ∨ rgt'.length = 4 := by omega
          rcases this with h | h | h <;> simp [h]
        · rw [hres_eq]; simp [res, m']
        · rw [hres_eq]
          simpa [res, List.append_assoc]
            using htr
    | deep msz lm mm rm =>
      obtain ⟨hlm, hrm, hlm1, hlm5, hrm1, hrm5, hmm, hmsz, hmord⟩ := hm
      rcases rm with _ | ⟨⟨b, h_last⟩, rm'⟩
      · simp [NEFinger.RightSafe] at hmR
      · have hrm'_len : 1 ≤ rm'.length ∧ rm'.length ≤ 4 := by
          simp [NEFinger.RightSafe] at hmR hrm5; omega
        have hh_last : h_last.ValidAt (r + 1) := hrm _ List.mem_cons_self
        have hrm'_val : ∀ p ∈ rm', p.2.ValidAt (r + 1) := fun p hp =>
          hrm p (List.mem_cons_of_mem _ hp)
        set m' := NEFinger.mkDeep lm mm rm'
        have hm_in : inOrder (embedLeft lm (embedRight ((b, h_last) :: rm') mm.toBinaryTree)) =
            inOrder m'.toBinaryTree ++ b :: inOrder h_last.toBinaryTree := by
          simp [m', inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
        have hsep_bh : ∀ x ∈ elements h_last.toBinaryTree, b < x := by
          intro x hx
          have hpw_m := pairwise_lt_inOrder hmord
          rw [hm_in] at hpw_m
          exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw_m).2.1).1 x (mem_inOrder.mpr hx)
        obtain ⟨hu_val, ⟨hu2, hu3⟩, hu_in, K_u, hKu_sub, hKu_card, hKu_keys, htr_u⟩ :=
          unpackToRightDigit_spec b hh_last hsep_bh
        set rgt' := extra.reverse ++ unpackToRightDigit b h_last
        set res := NEFinger.mkDeep l m' rgt'
        have hres_eq : demoteRight l (.deep msz lm mm ((b, h_last) :: rm')) extra = res := by
          simp [demoteRight, hex2, res, m', rgt']
        have hin : inOrder res.toBinaryTree =
            ldigitInOrder l ++
              inOrder (NEFinger.deep msz lm mm ((b, h_last) :: rm')).toBinaryTree ++
              shallowTailInOrder extra := by
          simp [res, m', rgt', inOrder_embedLeft, inOrder_embedRight, rdigitInOrder_append,
            rdigitInOrder_reverse, hu_in, List.append_assoc]
        have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
        have hord_m' : Ordered m'.toBinaryTree := by
          rw [ordered_iff_inOrder_pairwise]
          have hpw_m := pairwise_lt_inOrder hmord
          rw [hm_in] at hpw_m
          exact (List.pairwise_append.mp hpw_m).1
        have hm'_val : m'.ValidAt (r + 1) :=
          ⟨hlm, hrm'_val, hlm1, hlm5, hrm'_len.1, by omega, hmm, rfl, hord_m'⟩
        have hrgt'_len : 2 ≤ rgt'.length ∧ rgt'.length ≤ 4 := by
          simp only [rgt', List.length_append, List.length_reverse]; omega
        -- Unwrap `lm` + root `b` of `m`, unpack `h_last`, match leaves with `res` + `lm`.
        obtain ⟨hUlm, hUlm_sub⟩ := topTreeTransform_unwrap_embedLeft lm
          (embedRight ((b, h_last) :: rm') mm.toBinaryTree) hmord
        have hUnwrapB := topTreeTransform_unwrap_node b (embedRight rm' mm.toBinaryTree)
          h_last.toBinaryTree (hUlm.2.1 _ (by simp))
        have hdisj_lm_r : Disjoint (forestElements (unwrapLeft lm))
            (forestElements [embedRight ((b, h_last) :: rm') mm.toBinaryTree]) := by
          have hpw_m := pairwise_lt_inOrder hmord
          rw [inOrder_embedLeft] at hpw_m
          exact disjoint_of_pairwise_lt hpw_m
            (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder lm x).mp hx)
            (fun y hy => mem_inOrder.mpr (by simpa using hy))
        have hM1 := topTreeTransform_trans hUlm
          (topTreeTransform_frame_right (fun g hg => hUlm.2.1 g (by simp [hg])) hUnwrapB
            (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp)
            hdisj_lm_r)
        have hdisj_lmr_bh : Disjoint
            (forestElements (unwrapLeft lm ++ [embedRight rm' mm.toBinaryTree]))
            (forestElements [.node b .nil .nil, h_last.toBinaryTree]) := by
          have hpw_m := pairwise_lt_inOrder hmord
          simp only [inOrder_embedLeft, inOrder_embedRight,
            rdigitInOrder_cons] at hpw_m
          refine disjoint_of_pairwise_lt
            (xs := ldigitInOrder lm ++ inOrder (embedRight rm' mm.toBinaryTree))
            (ys := b :: inOrder h_last.toBinaryTree)
            (by simpa [inOrder_embedRight, List.append_assoc] using hpw_m) ?_ ?_
          · intro x hx
            simp only [forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.mem_union,
              mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
            rcases hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (mem_inOrder.mpr h2)
          · intro y hy
            simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
              Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
            simp only [List.mem_cons, mem_inOrder]; exact hy
        have hM1' : TopTreeTransform [(NEFinger.deep msz lm mm ((b, h_last) :: rm')).toBinaryTree]
            ((unwrapLeft lm ++ [embedRight rm' mm.toBinaryTree]) ++
              [.node b .nil .nil, h_last.toBinaryTree])
            (ldigitKeys lm ∪ {b}) := by
          simpa [List.append_assoc] using hM1
        have hM_unpack := topTreeTransform_trans hM1'
          (topTreeTransform_frame_right
            (fun g hg => hM1'.2.1 g (List.mem_append_left _ hg))
            htr_u
            (by intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union]
                exact Or.inr (hKu_sub hx))
            hdisj_lmr_bh)
        have hKu_sub_m : K_u ⊆
            elements (NEFinger.deep msz lm mm ((b, h_last) :: rm')).toBinaryTree := by
          intro x hx
          have : x ∈ inOrder (NEFinger.deep msz lm mm ((b, h_last) :: rm')).toBinaryTree := by
            rw [NEFinger.toBinaryTree_deep, hm_in]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_inOrder.mpr (hKu_sub hx)))
          exact mem_inOrder.mp this
        have hb_sub_m : b ∈
            elements (NEFinger.deep msz lm mm ((b, h_last) :: rm')).toBinaryTree := by
          simp [elements_embedLeft, elements_embedRight]
        have hKM_sub_m : (ldigitKeys lm ∪ {b}) ∪ K_u ⊆
            elements (NEFinger.deep msz lm mm ((b, h_last) :: rm')).toBinaryTree := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact hUlm_sub h1a
            · simp only [Finset.mem_singleton] at h1b; subst h1b; exact hb_sub_m
          · exact hKu_sub_m h2
        have hLHS1 := topTreeTransform_frame_left hM_unpack
          (by simpa [forestElements_cons, forestElements_nil] using hKM_sub_m)
          hord_e hdisj_m_e
        have hLHS := topTreeTransform_frame_right hord_l hLHS1
          (by intro x hx; simp only [forestElements_append, forestElements_cons,
                forestElements_nil, Finset.union_empty, Finset.mem_union]
              exact Or.inl (hKM_sub_m hx))
          hdisj_l_me
        obtain ⟨hDres, hDres_sub⟩ := topTreeTransform_unwrap_deep l rgt' m'.toBinaryTree hord_res
        obtain ⟨hUlm', hUlm'_sub⟩ := topTreeTransform_unwrap_embedLeft lm
          (embedRight rm' mm.toBinaryTree) hord_m'
        have hpw_res : (ldigitInOrder l ++ inOrder m'.toBinaryTree ++ rdigitInOrder rgt').Pairwise
            (· < ·) := by
          have h := pairwise_lt_inOrder hord_res
          simpa [res, inOrder_embedLeft, inOrder_embedRight, List.append_assoc] using h
        obtain ⟨hdisj_l_m'_rgt', hdisj_lm'_rgt', _⟩ := disjoint_unwrap_three_left hpw_res
        have hdisj_l_m' : Disjoint (forestElements (unwrapLeft l))
            (forestElements [m'.toBinaryTree]) :=
          Disjoint.mono_right (by simp) hdisj_l_m'_rgt'
        have hUlm'_frame1 := topTreeTransform_frame_right hord_l hUlm'
          (by simpa [forestElements_cons, forestElements_nil] using hUlm'_sub) hdisj_l_m'
        have hUlm'_frame2 := topTreeTransform_frame_left hUlm'_frame1
          (by intro x hx; simp only [forestElements_append, forestElements_cons,
                forestElements_nil, Finset.union_empty, Finset.mem_union]
              exact Or.inr (hUlm'_sub hx))
          (ordered_unwrapRight (fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact he p (List.mem_reverse.mp h1)
            · exact hu_val p h2))
          hdisj_lm'_rgt'
        have hRHS := topTreeTransform_trans hDres hUlm'_frame2
        have htr := topTreeTransform_from_leaves hLHS hRHS (by
          ext u
          simp only [rgt', unwrapRight_append, List.mem_toFinset, List.mem_filter, List.mem_append,
            List.mem_cons, unwrapRight_reverse]
          grind)
        have hK_inc : ((ldigitKeys lm ∪ {b}) ∪ K_u) ∪
            ((ldigitKeys l ∪ rdigitKeys rgt') ∪ ldigitKeys lm) ⊆
            (ldigitKeys l ∪ rdigitKeys extra) ∪ (ldigitKeys lm ∪ insert b K_u) := by
          intro x hx
          simp only [rgt', rdigitKeys_append, rdigitKeys_reverse, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with ((h1 | h2) | h3) | ((h4 | (h5 | h6)) | h7)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inl (Or.inl h4)
          · exact Or.inl (Or.inr h5)
          · rcases Finset.mem_insert.mp (hKu_keys h6) with rfl | hku
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr hku))
          · exact Or.inr (Or.inl h7)
        have hKsub : ((ldigitKeys lm ∪ {b}) ∪ K_u) ∪
            ((ldigitKeys l ∪ rdigitKeys rgt') ∪ ldigitKeys lm) ⊆
            forestElements (unwrapLeft l ++
              [(NEFinger.deep msz lm mm ((b, h_last) :: rm')).toBinaryTree] ++
              unwrapRight extra) := by
          intro x hx
          have hx' := hK_inc hx
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union]
          rcases Finset.mem_union.mp hx' with hle | hmu
          · rcases Finset.mem_union.mp hle with hlx | hex
            · exact Or.inl (Or.inl ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mpr
                (mem_ldigitInOrder_of_mem_ldigitKeys l hlx)))
            · exact Or.inr ((mem_elements_unwrapRight_iff_mem_shallowTailInOrder extra x).mpr
                (mem_shallowTailInOrder_of_mem_rdigitKeys extra hex))
          · rcases Finset.mem_union.mp hmu with hlmx | hbu
            · exact Or.inl (Or.inr (hUlm_sub hlmx))
            · rcases Finset.mem_insert.mp hbu with rfl | hku
              · exact Or.inl (Or.inr hb_sub_m)
              · exact Or.inl (Or.inr (hKu_sub_m hku))
        have hKcard : (((ldigitKeys lm ∪ {b}) ∪ K_u) ∪
            ((ldigitKeys l ∪ rdigitKeys rgt') ∪ ldigitKeys lm)).card ≤ 18 := by
          calc _ ≤ ((ldigitKeys l ∪ rdigitKeys extra) ∪ (ldigitKeys lm ∪ insert b K_u)).card :=
                Finset.card_le_card hK_inc
            _ ≤ (ldigitKeys l ∪ rdigitKeys extra).card + (ldigitKeys lm ∪ insert b K_u).card :=
                Finset.card_union_le _ _
            _ ≤ (l.length + extra.length) + (lm.length + (1 + 2)) := by
                have c1 := (Finset.card_union_le (ldigitKeys l) (rdigitKeys extra)).trans
                  (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le extra))
                have c2 := (Finset.card_union_le (ldigitKeys lm) (insert b K_u)).trans
                  (Nat.add_le_add (card_ldigitKeys_le lm)
                    ((Finset.card_insert_le b K_u).trans (Nat.add_le_add_right hKu_card 1)))
                omega
            _ ≤ 18 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
        · rw [hres_eq]
          exact ⟨hl, fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact he p (List.mem_reverse.mp h1)
            · exact hu_val p h2,
            hl1, hl5, by omega, by omega, hm'_val, rfl, hord_res⟩
        · rw [hres_eq]; exact hrgt'_len.1
        · rw [hres_eq]; exact hin
        · rw [hres_eq]
          have hphi_r : digitPhi rgt'.length = 0 := by
            have : rgt'.length = 2 ∨ rgt'.length = 3 ∨ rgt'.length = 4 := by omega
            rcases this with h | h | h <;> simp [h]
          have hphi_rm : digitPhi rm'.length ≤ 1 := digitPhi_le_one _
          simp only [res, m', NEFinger.mkDeep_phi, NEFinger.phi_deep,
            hphi_r]; omega
        · rw [hres_eq]; simp [res, m']
        · rw [hres_eq]
          simpa [res, List.append_assoc] using htr

end DemoteOps

end Papers.arxiv_2110_11836

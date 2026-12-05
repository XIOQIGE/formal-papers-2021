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

public import Papers.arxiv_2110_11836.FingerTree

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous Finger Search Tree: Push Operations (`pushLeft`, `pushRight`)

This module implements and verifies the `O(1)`-amortized, `O(log n)`-worst-case double-ended queue
operations on `NEFinger α`, together with `TopTreeTransform` witnesses of touched-key budget
`≤ 14 * w`, serving as the building blocks for `join` and `split` in Section 5 (`apdx: apm`) of
Blelloch and Dobson, *The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`).

## Main definitions

* `NEFinger.pushLeft`, `NEFinger.pushRight`: prepend/append a rank-`r` 2-3 tree and separator key.
* `NEFinger.popLeft`, `NEFinger.popRight`: extract the leftmost/rightmost rank-`r` 2-3 tree and key.

## Main results

* `NEFinger.pushLeft_spec`, `NEFinger.pushRight_spec`: validity, exact in-order update,
  `w + 2 * f'.phi ≤ 2 * f.phi + 3`, `w ≤ f.depth + 1`, and `TopTreeTransform` witness.
* `NEFinger.popLeft_spec`, `NEFinger.popRight_spec`: validity, exact in-order decomposition,
  `w + 2 * f'.phi ≤ 2 * f.phi + 3`, `w ≤ f.depth + 1`, and `TopTreeTransform` witness.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section DequeHelpers

variable {α : Type*}

/-- Disjointness of two key sets contained in the left and right parts of a strictly increasing
list. -/
theorem disjoint_of_pairwise_lt [LinearOrder α] {xs ys : List α}
    (h : (xs ++ ys).Pairwise (· < ·)) {S T : Finset α}
    (hS : ∀ x ∈ S, x ∈ xs) (hT : ∀ y ∈ T, y ∈ ys) : Disjoint S T := by
  rw [Finset.disjoint_left]
  intro x hxS hxT
  exact lt_irrefl x ((List.pairwise_append.mp h).2.2 x (hS x hxS) x (hT x hxT))

/-- Disjointness of a middle segment from the union of outer segments in a strictly increasing
list. -/
theorem disjoint_of_pairwise_lt_mid [LinearOrder α] {xs ms ys : List α}
    (h : (xs ++ ms ++ ys).Pairwise (· < ·)) {M XY : Finset α}
    (hM : ∀ x ∈ M, x ∈ ms) (hXY : ∀ y ∈ XY, y ∈ xs ∨ y ∈ ys) : Disjoint M XY := by
  rw [Finset.disjoint_left]
  intro x hxM hxXY
  have h1 := List.pairwise_append.mp h
  have h2 := List.pairwise_append.mp h1.1
  rcases hXY x hxXY with hxs | hys
  · exact lt_irrefl x (h2.2.2 x hxs x (hM x hxM))
  · exact lt_irrefl x (h1.2.2 x (List.mem_append_right _ (hM x hxM)) x hys)

/-- Compositional subforest replacement for `TopTreeTransform`: unwrap `F₀` to `A₀ ++ G`, transform
`A₀` to `A₁` (disjoint from `G`), and rewrap `A₁ ++ G` to `F₁`. -/
theorem topTreeTransform_replace_subforest [LinearOrder α]
    {F₀ F₁ A₀ A₁ G : List (BinaryTree α)} {K₁ K₂ K₃ : Finset α}
    (h1 : TopTreeTransform F₀ (A₀ ++ G) K₁) (hK₁ : K₁ ⊆ forestElements F₀)
    (hmid : TopTreeTransform A₀ A₁ K₂) (hK₂ : K₂ ⊆ forestElements A₀)
    (h2 : TopTreeTransform F₁ (A₁ ++ G) K₃) (hK₃ : K₃ ⊆ forestElements F₁)
    (hdisj : Disjoint (forestElements A₀) (forestElements G)) :
    TopTreeTransform F₀ F₁ (K₁ ∪ K₂ ∪ K₃) ∧ (K₁ ∪ K₂ ∪ K₃) ⊆ forestElements F₀ := by
  have hframe := topTreeTransform_frame_left hmid hK₂
    (fun g hg => h1.2.1 g (List.mem_append_right _ hg)) hdisj
  have htr := topTreeTransform_trans (topTreeTransform_trans h1 hframe) (topTreeTransform_symm h2)
  have hF₁_eq : forestElements F₁ = forestElements F₀ := by
    rw [h2.2.2.2.2.1, forestElements_append, ← hmid.2.2.2.2.1, ← forestElements_append,
      ← h1.2.2.2.2.1]
  have hK₂_sub : K₂ ⊆ forestElements F₀ := by
    rw [h1.2.2.2.2.1, forestElements_append]
    exact Finset.Subset.trans hK₂ Finset.subset_union_left
  exact ⟨htr, Finset.union_subset (Finset.union_subset hK₁ hK₂_sub) (hF₁_eq ▸ hK₃)⟩

theorem pairwise_lt_prepend_tree_key [LinearOrder α] {t f : BinaryTree α} {a : α}
    (ht : Ordered t) (hf : Ordered f)
    (hlt : ∀ x ∈ elements t, x < a) (hgt : ∀ y ∈ elements f, a < y) :
    (inOrder t ++ a :: inOrder f).Pairwise (· < ·) := by
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨pairwise_lt_inOrder ht, ⟨fun y hy => hgt y (mem_inOrder.mp hy), pairwise_lt_inOrder hf⟩,
    fun x hx y hy => ?_⟩
  have hxa : x < a := hlt x (mem_inOrder.mp hx)
  rcases List.mem_cons.mp hy with rfl | hyf
  · exact hxa
  · exact hxa.trans (hgt y (mem_inOrder.mp hyf))

theorem pairwise_lt_append_key_tree [LinearOrder α] {f t : BinaryTree α} {a : α}
    (hf : Ordered f) (ht : Ordered t)
    (hlt : ∀ x ∈ elements f, x < a) (hgt : ∀ y ∈ elements t, a < y) :
    (inOrder f ++ a :: inOrder t).Pairwise (· < ·) :=
  pairwise_lt_prepend_tree_key hf ht hlt hgt

theorem mem_elements_unwrapLeft_iff_mem_ldigitInOrder [LinearOrder α]
    (l : List (Tree23 α × α)) (x : α) :
    x ∈ forestElements (unwrapLeft l) ↔ x ∈ ldigitInOrder l := by
  induction l with
  | nil => simp
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    simp only [unwrapLeft_cons, forestElements_cons, Finset.mem_union, elements,
      Finset.mem_insert, Finset.notMem_empty, or_false, ih, ldigitInOrder_cons,
      List.mem_append, List.mem_cons, mem_inOrder]

theorem mem_elements_unwrapRight_iff_mem_rdigitInOrder [LinearOrder α]
    (rgt : List (α × Tree23 α)) (x : α) :
    x ∈ forestElements (unwrapRight rgt) ↔ x ∈ rdigitInOrder rgt := by
  induction rgt with
  | nil => simp
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp only [unwrapRight_cons, forestElements_cons, Finset.mem_union, elements,
      Finset.mem_insert, Finset.notMem_empty, or_false, ih, rdigitInOrder_cons,
      List.mem_append, List.mem_cons, mem_inOrder]
    tauto

theorem ordered_single [LinearOrder α] (a : α) : Ordered (.node a .nil .nil) :=
  ⟨trivial, trivial, fun _ h => by simp [elements] at h, fun _ h => by simp [elements] at h⟩

/-- Prepend a left digit `l` onto a shallow chain `(h, tail)`. -/
def shallowPrependLeft :
    List (Tree23 α × α) → Tree23 α → List (α × Tree23 α) → Tree23 α × List (α × Tree23 α)
  | [], h, tail => (h, tail)
  | (s, k) :: ls, h, tail =>
      let res := shallowPrependLeft ls h tail
      (s, (k, res.1) :: res.2)

theorem shallowPrependLeft_length (l : List (Tree23 α × α)) (h : Tree23 α)
    (tail : List (α × Tree23 α)) :
    (shallowPrependLeft l h tail).2.length = l.length + tail.length := by
  induction l with
  | nil => simp [shallowPrependLeft]
  | cons p ls ih =>
    rcases p with ⟨s, k⟩
    simp only [shallowPrependLeft, List.length_cons, ih]; omega

theorem shallowPrependLeft_inOrder (l : List (Tree23 α × α)) (h : Tree23 α)
    (tail : List (α × Tree23 α)) :
    inOrder (embedShallow (shallowPrependLeft l h tail).1 (shallowPrependLeft l h tail).2) =
      ldigitInOrder l ++ inOrder (embedShallow h tail) := by
  induction l with
  | nil => simp [shallowPrependLeft]
  | cons p ls ih =>
    rcases p with ⟨s, k⟩
    simp only [shallowPrependLeft, embedShallow_cons, inOrder_node,
      ldigitInOrder_cons, ih, List.cons_append, List.append_assoc]

theorem shallowPrependLeft_validAt [LinearOrder α] {r : ℕ} {l : List (Tree23 α × α)}
    {h : Tree23 α} {tail : List (α × Tree23 α)}
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hh : h.ValidAt r) (ht : ∀ p ∈ tail, p.2.ValidAt r) :
    (shallowPrependLeft l h tail).1.ValidAt r ∧
      ∀ p ∈ (shallowPrependLeft l h tail).2, p.2.ValidAt r := by
  induction l with
  | nil => exact ⟨hh, ht⟩
  | cons p ls ih =>
    rcases p with ⟨s, k⟩
    have hs := hl (s, k) List.mem_cons_self
    have hls := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    refine ⟨hs, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hls.1
    · exact hls.2 q hq'

theorem shallowPrependLeft_rdigitKeys [DecidableEq α] (l : List (Tree23 α × α)) (h : Tree23 α)
    (tail : List (α × Tree23 α)) :
    rdigitKeys (shallowPrependLeft l h tail).2 = ldigitKeys l ∪ rdigitKeys tail := by
  induction l with
  | nil => simp [shallowPrependLeft]
  | cons p ls ih =>
    rcases p with ⟨s, k⟩
    simp [shallowPrependLeft, ih, Finset.insert_union]

theorem shallowPrependLeft_unwrap (l : List (Tree23 α × α)) (h : Tree23 α)
    (tail : List (α × Tree23 α)) :
    ∀ u, u ∈ (shallowPrependLeft l h tail).1.toBinaryTree ::
        unwrapRight (shallowPrependLeft l h tail).2 ↔
      u ∈ unwrapLeft l ++ h.toBinaryTree :: unwrapRight tail := by
  induction l with
  | nil => intro u; simp [shallowPrependLeft]
  | cons p ls ih =>
    rcases p with ⟨s, k⟩
    intro u
    simp only [shallowPrependLeft, unwrapRight_cons,
      unwrapLeft_cons, List.cons_append, List.mem_cons]
    have := ih u
    simp only [List.mem_cons] at this
    tauto

theorem unwrapRight_reverse (rgt : List (α × Tree23 α)) :
    ∀ u, u ∈ unwrapRight rgt.reverse ↔ u ∈ unwrapRight rgt := by
  have h_app : ∀ (xs ys : List (α × Tree23 α)),
      unwrapRight (xs ++ ys) = unwrapRight xs ++ unwrapRight ys := by
    intro xs ys
    induction xs with
    | nil => rfl
    | cons p xs ih => rcases p with ⟨k, s⟩; simp [ih]
  induction rgt with
  | nil => intro u; simp
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    intro u
    simp only [List.reverse_cons, h_app, unwrapRight_nil, unwrapRight_cons, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, ih]
    tauto

theorem rdigitKeys_reverse [DecidableEq α] (rgt : List (α × Tree23 α)) :
    rdigitKeys rgt.reverse = rdigitKeys rgt := by
  have h_app : ∀ (xs ys : List (α × Tree23 α)),
      rdigitKeys (xs ++ ys) = rdigitKeys xs ∪ rdigitKeys ys := by
    intro xs ys
    induction xs with
    | nil => simp
    | cons p xs ih => rcases p with ⟨k, s⟩; simp [ih, Finset.insert_union]
  induction rgt with
  | nil => simp
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp [List.reverse_cons, h_app, ih, Finset.union_comm]

theorem rdigitKeys_append [DecidableEq α] (xs ys : List (α × Tree23 α)) :
    rdigitKeys (xs ++ ys) = rdigitKeys xs ∪ rdigitKeys ys := by
  induction xs with
  | nil => simp
  | cons p xs ih => rcases p with ⟨k, s⟩; simp [ih, Finset.insert_union]

theorem unwrapRight_append (xs ys : List (α × Tree23 α)) :
    unwrapRight (xs ++ ys) = unwrapRight xs ++ unwrapRight ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨k, s⟩; simp [ih]

end DequeHelpers

/-! ### `pushLeft` and `pushRight` -/

section PushOps

variable {α : Type*}

/-- Prepend a rank-`r` 2-3 tree `t` and key `a` onto the left end of a rank-`r` `NEFinger`,
returning `(result, steps)`. -/
def NEFinger.pushLeft (t : Tree23 α) (a : α) : NEFinger α → NEFinger α × ℕ
  | .shallow _ h [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
      (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)] =>
      let l := [(t, a), (h, k₁), (t₁, k₂)]
      let n1 := Tree23.mkNode3 t₂ k₃ t₃ k₄ t₄
      let n2 := Tree23.mkNode3 t₅ k₆ t₆ k₇ t₇
      let mid := NEFinger.mkShallow n1 [(k₅, n2)]
      let rgt := [(k₁₀, t₁₀), (k₉, t₉), (k₈, t₈)]
      (NEFinger.mkDeep l mid rgt, 1)
  | .shallow _ h tail => (NEFinger.mkShallow t ((a, h) :: tail), 1)
  | .deep _ [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] mid rgt =>
      let n3 := Tree23.mkNode3 t₃ k₃ t₄ k₄ t₅
      let (mid', w) := mid.pushLeft n3 k₅
      (NEFinger.mkDeep [(t, a), (t₁, k₁), (t₂, k₂)] mid' rgt, w + 1)
  | .deep _ l mid rgt => (NEFinger.mkDeep ((t, a) :: l) mid rgt, 1)

/-- Append a key `a` and rank-`r` 2-3 tree `t` onto the right end of a rank-`r` `NEFinger`,
returning `(result, steps)`. -/
def NEFinger.pushRight : NEFinger α → α → Tree23 α → NEFinger α × ℕ
  | .shallow _ h [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
      (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)], a, t =>
      let l := [(h, k₁), (t₁, k₂), (t₂, k₃)]
      let n1 := Tree23.mkNode3 t₃ k₄ t₄ k₅ t₅
      let n2 := Tree23.mkNode3 t₆ k₇ t₇ k₈ t₈
      let mid := NEFinger.mkShallow n1 [(k₆, n2)]
      let rgt := [(a, t), (k₁₀, t₁₀), (k₉, t₉)]
      (NEFinger.mkDeep l mid rgt, 1)
  | .shallow _ h tail, a, t => (NEFinger.mkShallow h (tail ++ [(a, t)]), 1)
  | .deep _ l mid [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)], a, t =>
      let n3 := Tree23.mkNode3 t₁ k₂ t₂ k₃ t₃
      let (mid', w) := mid.pushRight k₁ n3
      (NEFinger.mkDeep l mid' [(a, t), (k₅, t₅), (k₄, t₄)], w + 1)
  | .deep _ l mid rgt, a, t => (NEFinger.mkDeep l mid ((a, t) :: rgt), 1)

private theorem topTreeTransform_reorder_mid [LinearOrder α] {L M R : List (BinaryTree α)}
    (ho : ∀ u ∈ L ++ M ++ R, Ordered u) :
    TopTreeTransform (L ++ M ++ R) (M ++ (L ++ R)) ∅ := by
  refine topTreeTransform_of_nonNil_eq ho
    (fun u hu => ho u (by simp only [List.mem_append] at hu ⊢; tauto))
    (by ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_append]; tauto)

private theorem topTreeTransform_rot3 [LinearOrder α] {x y z : BinaryTree α}
    {G : List (BinaryTree α)}
    (ho : ∀ u ∈ [x] ++ ([y, z] ++ G), Ordered u) :
    TopTreeTransform ([x] ++ ([y, z] ++ G)) ([y, z, x] ++ G) ∅ := by
  refine topTreeTransform_of_nonNil_eq ho
    (fun u hu => ho u (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      tauto))
    (by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      tauto)

private theorem NEFinger.pushLeft_shallow_spec [LinearOrder α] {r sz : ℕ} {t h : Tree23 α} {a : α}
    {tail : List (α × Tree23 α)}
    (ht : t.ValidAt r) (hf : (NEFinger.shallow sz h tail).ValidAt r)
    (hlt : ∀ x ∈ elements t.toBinaryTree, x < a)
    (hgt : ∀ y ∈ elements (NEFinger.shallow sz h tail).toBinaryTree, a < y) :
    let res := (NEFinger.shallow sz h tail).pushLeft t a
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree =
      inOrder t.toBinaryTree ++ a :: inOrder (NEFinger.shallow sz h tail).toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * (NEFinger.shallow sz h tail).phi + 3 ∧
    res.2 ≤ (NEFinger.shallow sz h tail).depth + 1 ∧
    res.1.depth ≤ (NEFinger.shallow sz h tail).depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements [t.toBinaryTree, .node a .nil .nil,
        (NEFinger.shallow sz h tail).toBinaryTree] ∧
      K.card ≤ 14 * res.2 ∧
      TopTreeTransform [t.toBinaryTree, .node a .nil .nil,
        (NEFinger.shallow sz h tail).toBinaryTree] [res.1.toBinaryTree] K := by
  obtain ⟨hh, htl, hlen, hsz, hord⟩ := hf
  have hpw_new : (inOrder t.toBinaryTree ++ a :: inOrder (embedShallow h tail)).Pairwise
      (· < ·) := pairwise_lt_prepend_tree_key ht.ordered hord hlt hgt
  have hord_new : Ordered (.node a t.toBinaryTree (embedShallow h tail)) :=
    ordered_iff_inOrder_pairwise.mpr (by simpa [inOrder_node] using hpw_new)
  -- Split on whether `tail` has length 10 or `< 10`:
  by_cases h10 : tail.length = 10
  · rcases tail with _ | ⟨⟨k₁, t₁⟩, _ | ⟨⟨k₂, t₂⟩, _ | ⟨⟨k₃, t₃⟩, _ | ⟨⟨k₄, t₄⟩,
      _ | ⟨⟨k₅, t₅⟩, _ | ⟨⟨k₆, t₆⟩, _ | ⟨⟨k₇, t₇⟩, _ | ⟨⟨k₈, t₈⟩,
      _ | ⟨⟨k₉, t₉⟩, _ | ⟨⟨k₁₀, t₁₀⟩, tail_rem⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp only [List.length_cons, List.length_nil] at h10; omega)
    cases tail_rem with
    | cons _ _ => simp at h10
    | nil =>
      dsimp only [pushLeft]
      set l := [(t, a), (h, k₁), (t₁, k₂)]
      set n1 := Tree23.mkNode3 t₂ k₃ t₃ k₄ t₄
      set n2 := Tree23.mkNode3 t₅ k₆ t₆ k₇ t₇
      set mid := NEFinger.mkShallow n1 [(k₅, n2)]
      set rgt := [(k₁₀, t₁₀), (k₉, t₉), (k₈, t₈)]
      set f' := NEFinger.mkDeep l mid rgt
      have hin : inOrder f'.toBinaryTree =
          inOrder t.toBinaryTree ++ a :: inOrder (embedShallow h
            [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
              (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)]) := by
        simp [f', l, n1, n2, mid, rgt,
          List.append_assoc]
      have hord_f' : Ordered f'.toBinaryTree :=
        ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw_new)
      have hord_mid : Ordered mid.toBinaryTree := by
        have hpw := pairwise_lt_inOrder hord_f'
        simp only [f', NEFinger.mkDeep_toBinaryTree,
          inOrder_embedLeft, inOrder_embedRight] at hpw
        exact ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp
          (List.pairwise_append.mp hpw).2.1).1
      have hv1 : t₁.ValidAt r := htl (k₁, t₁) (by simp)
      have hv2 : t₂.ValidAt r := htl (k₂, t₂) (by simp)
      have hv3 : t₃.ValidAt r := htl (k₃, t₃) (by simp)
      have hv4 : t₄.ValidAt r := htl (k₄, t₄) (by simp)
      have hv5 : t₅.ValidAt r := htl (k₅, t₅) (by simp)
      have hv6 : t₆.ValidAt r := htl (k₆, t₆) (by simp)
      have hv7 : t₇.ValidAt r := htl (k₇, t₇) (by simp)
      have hv8 : t₈.ValidAt r := htl (k₈, t₈) (by simp)
      have hv9 : t₉.ValidAt r := htl (k₉, t₉) (by simp)
      have hv10 : t₁₀.ValidAt r := htl (k₁₀, t₁₀) (by simp)
      have hn1 : n1.ValidAt (r + 1) :=
        Tree23.validAt_mkNode3_of_ordered hv2 hv3 hv4 hord_mid.1
      have hn2 : n2.ValidAt (r + 1) :=
        Tree23.validAt_mkNode3_of_ordered hv5 hv6 hv7 hord_mid.2.1
      have hmid_val : mid.ValidAt (r + 1) :=
        ⟨hn1, by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hn2,
          by simp, rfl, hord_mid⟩
      have hf'_val : f'.ValidAt r := by
        refine ⟨?_, ?_, by simp [l], by simp [l], by simp [rgt], by simp [rgt],
          hmid_val, rfl, hord_f'⟩
        · intro p hp; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        · intro p hp; simp only [rgt, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
      -- Build `TopTreeTransform` via leaf unwrapping!
      obtain ⟨hU0, hK0sub⟩ := topTreeTransform_unwrap_embedShallow h
        [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
          (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)] hord
      have hdisj_ta : Disjoint (forestElements [t.toBinaryTree, .node a .nil .nil])
          (forestElements [embedShallow h
            [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
              (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)]]) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
        rcases hx1 with hxt | rfl
        · exact lt_asymm (hlt x hxt) (hgt x hx2)
        · exact lt_irrefl x (hgt x hx2)
      have hLHS := topTreeTransform_frame_right (by simp [ht.ordered, ordered_single]) hU0
        (by simpa [forestElements_cons, forestElements_nil] using hK0sub) hdisj_ta
      -- Unwrap `f'` all the way down through `deep`, `mid`, `n1`, `n2`:
      obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l rgt mid.toBinaryTree hord_f'
      have hM1 := topTreeTransform_unwrap_node k₅ n1.toBinaryTree n2.toBinaryTree hord_mid
      have hN1 := topTreeTransform_unwrap_node3 _ t₂ t₃ t₄ k₃ k₄ hord_mid.1
      have hN2 := topTreeTransform_unwrap_node3 _ t₅ t₆ t₇ k₆ k₇ hord_mid.2.1
      have hdisj_n1_rest : Disjoint (forestElements [n1.toBinaryTree])
          (forestElements [.node k₅ .nil .nil, n2.toBinaryTree]) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
        rcases hx2 with rfl | hx2
        · exact lt_irrefl x (hord_mid.2.2.1 x hx1)
        · exact lt_asymm (hord_mid.2.2.1 x hx1) (hord_mid.2.2.2 x hx2)
      have hM2 := topTreeTransform_trans hM1
        (topTreeTransform_frame_left hN1
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp)
          (by simp [ordered_single, hn2.ordered]) hdisj_n1_rest)
      have hdisj_pre_n2 : Disjoint
          (forestElements [t₂.toBinaryTree, .node k₃ .nil .nil, t₃.toBinaryTree,
            .node k₄ .nil .nil, t₄.toBinaryTree, .node k₅ .nil .nil])
          (forestElements [n2.toBinaryTree]) := by
        have hpw := pairwise_lt_inOrder hord_mid
        simp only [mid, NEFinger.mkShallow_toBinaryTree,
          embedShallow_nil, embedShallow_cons, inOrder_node, n1,
          Tree23.mkNode3_toBinaryTree] at hpw
        refine disjoint_of_pairwise_lt (xs := inOrder t₂.toBinaryTree ++ k₃ ::
            inOrder t₃.toBinaryTree ++ k₄ :: inOrder t₄.toBinaryTree ++ [k₅])
          (ys := inOrder n2.toBinaryTree) (by simpa [List.append_assoc] using hpw) ?_ ?_
        · intro x hx
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
            Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_inOrder]
          tauto
        · intro y hy; simpa [mem_inOrder] using hy
      have hM2' : TopTreeTransform [mid.toBinaryTree]
          ([t₂.toBinaryTree, .node k₃ .nil .nil, t₃.toBinaryTree,
            .node k₄ .nil .nil, t₄.toBinaryTree, .node k₅ .nil .nil] ++ [n2.toBinaryTree])
          ({k₅} ∪ {k₃, k₄}) := hM2
      have hM3 := topTreeTransform_trans hM2'
        (topTreeTransform_frame_right
          (by
            intro g hg
            exact hM2'.2.1 g (List.mem_append_left _ hg))
          hN2
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [n2])
          hdisj_pre_n2)
      have hdisj_l_mid : Disjoint (forestElements (unwrapLeft l))
          (forestElements [mid.toBinaryTree]) := by
        have hpw := pairwise_lt_inOrder hord_f'
        rw [show f'.toBinaryTree = embedLeft l (embedRight rgt mid.toBinaryTree) from rfl,
          inOrder_embedLeft, inOrder_embedRight] at hpw
        refine disjoint_of_pairwise_lt (xs := ldigitInOrder l)
          (ys := inOrder mid.toBinaryTree ++ rdigitInOrder rgt) hpw
          (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mp hx)
          (fun y hy => List.mem_append_left _ (mem_inOrder.mpr (by simpa using hy)))
      have hdisj_mid_r : Disjoint (forestElements (unwrapLeft l ++ [mid.toBinaryTree]))
          (forestElements (unwrapRight rgt)) := by
        have hpw := pairwise_lt_inOrder hord_f'
        rw [show f'.toBinaryTree = embedLeft l (embedRight rgt mid.toBinaryTree) from rfl,
          inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
        refine disjoint_of_pairwise_lt (xs := ldigitInOrder l ++ inOrder mid.toBinaryTree)
          (ys := rdigitInOrder rgt) hpw ?_
          (fun y hy => (mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt y).mp hy)
        intro x hx
        rw [forestElements_append, Finset.mem_union] at hx
        rcases hx with hxl | hxm
        · exact List.mem_append_left _
            ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mp hxl)
        · exact List.mem_append_right _ (mem_inOrder.mpr (by simpa using hxm))
      have hM3_sub : ({k₅} ∪ {k₃, k₄} ∪ {k₆, k₇} : Finset α) ⊆
          forestElements [mid.toBinaryTree] := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx
        rcases hx with (rfl | rfl | rfl) | rfl | rfl <;>
          simp [mid, n1, n2]
      have hD2 : TopTreeTransform (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rgt)
          ((unwrapLeft l ++ [t₂.toBinaryTree, .node k₃ .nil .nil, t₃.toBinaryTree,
            .node k₄ .nil .nil, t₄.toBinaryTree, .node k₅ .nil .nil, t₅.toBinaryTree,
            .node k₆ .nil .nil, t₆.toBinaryTree, .node k₇ .nil .nil, t₇.toBinaryTree]) ++
            unwrapRight rgt)
          ({k₅} ∪ {k₃, k₄} ∪ {k₆, k₇}) :=
        topTreeTransform_frame_left
          (topTreeTransform_frame_right (fun g hg => hD1.2.1 g (by simp [hg])) hM3 hM3_sub
            hdisj_l_mid)
          (by
          rw [forestElements_append]
          exact Finset.Subset.trans hM3_sub Finset.subset_union_right)
          (fun g hg => hD1.2.1 g (by simp [hg])) hdisj_mid_r
      have hRHS := topTreeTransform_trans hD1 hD2
      have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
        ext u
        simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, unwrapLeft_nil, unwrapLeft_cons, unwrapRight_nil,
          unwrapRight_cons, l, rgt]
        grind)
      have hK_eq : rdigitKeys [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
          (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)] ∪
          (ldigitKeys l ∪ rdigitKeys rgt ∪ ({k₅} ∪ {k₃, k₄} ∪ {k₆, k₇})) =
          {a, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, rdigitKeys_nil,
          rdigitKeys_cons, ldigitKeys_nil, ldigitKeys_cons, l, rgt, Finset.notMem_empty, or_false]
        grind
      rw [hK_eq] at hleaf
      refine ⟨hf'_val, hin, le_rfl, by simp [f', mid, l, rgt],
        by simp, by simp [f', mid],
        {a, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀}, ?_, ?_, hleaf⟩
      · intro x hx
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hK0sub (by simpa using hx')))
      · calc ({a, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀} : Finset α).card ≤ 11 := by
              repeat (refine (Finset.card_insert_le _ _).trans ?_; apply Nat.add_le_add_right)
              simp
          _ ≤ 14 * 1 := by norm_num
  · -- `tail.length < 10`: simple cons onto shallow!
    have hpush_eq : (NEFinger.shallow sz h tail).pushLeft t a =
        (NEFinger.mkShallow t ((a, h) :: tail), 1) := by
      rcases tail with _ | ⟨⟨k₁, t₁⟩, _ | ⟨⟨k₂, t₂⟩, _ | ⟨⟨k₃, t₃⟩, _ | ⟨⟨k₄, t₄⟩,
        _ | ⟨⟨k₅, t₅⟩, _ | ⟨⟨k₆, t₆⟩, _ | ⟨⟨k₇, t₇⟩, _ | ⟨⟨k₈, t₈⟩,
        _ | ⟨⟨k₉, t₉⟩, _ | ⟨⟨k₁₀, t₁₀⟩, tail_rem⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try rfl
      cases tail_rem with
      | nil => simp at h10
      | cons _ _ => rfl
    rw [hpush_eq]
    dsimp only
    have hval : (NEFinger.mkShallow t ((a, h) :: tail)).ValidAt r := by
      refine ⟨ht, ?_, by simp; omega, rfl, hord_new⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hh
      · exact htl p hp'
    have htr : TopTreeTransform [t.toBinaryTree, .node a .nil .nil, embedShallow h tail]
        [embedShallow t ((a, h) :: tail)] {a} :=
      topTreeTransform_symm (topTreeTransform_unwrap_node a t.toBinaryTree
        (embedShallow h tail) hord_new)
    refine ⟨hval, by simp, le_rfl,
      by simp, by simp, by simp,
      {a}, by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [elements],
      by simp, htr⟩

/-- Full specification of `NEFinger.pushLeft`: validity, exact in-order update, `O(1)` amortized
work (`w + 2 Φ' ≤ 2 Φ + 3`), `O(depth)` worst-case work, and `TopTreeTransform` witness. -/
theorem NEFinger.pushLeft_spec [LinearOrder α] {r : ℕ} {t : Tree23 α} {a : α} {f : NEFinger α}
    (ht : t.ValidAt r) (hf : f.ValidAt r)
    (hlt : ∀ x ∈ elements t.toBinaryTree, x < a)
    (hgt : ∀ y ∈ elements f.toBinaryTree, a < y) :
    let res := f.pushLeft t a
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree = inOrder t.toBinaryTree ++ a :: inOrder f.toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * f.phi + 3 ∧
    res.2 ≤ f.depth + 1 ∧
    res.1.depth ≤ f.depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements [t.toBinaryTree, .node a .nil .nil, f.toBinaryTree] ∧
      K.card ≤ 14 * res.2 ∧
      TopTreeTransform [t.toBinaryTree, .node a .nil .nil, f.toBinaryTree]
        [res.1.toBinaryTree] K := by
  induction f generalizing r t a with
  | shallow sz h tail => exact pushLeft_shallow_spec ht hf hlt hgt
  | deep sz l mid rgt ih =>
    obtain ⟨hl, hr, hl2, hl5, hr2, hr5, hmid, hsz, hord⟩ := hf
    have hpw_new : (inOrder t.toBinaryTree ++ a ::
        inOrder (embedLeft l (embedRight rgt mid.toBinaryTree))).Pairwise (· < ·) :=
      pairwise_lt_prepend_tree_key ht.ordered hord hlt hgt
    have hord_new : Ordered (.node a t.toBinaryTree
        (embedLeft l (embedRight rgt mid.toBinaryTree))) :=
      ordered_iff_inOrder_pairwise.mpr (by simpa [inOrder_node] using hpw_new)
    by_cases h5 : l.length = 5
    · rcases l with _ | ⟨⟨t₁, k₁⟩, _ | ⟨⟨t₂, k₂⟩, _ | ⟨⟨t₃, k₃⟩,
        _ | ⟨⟨t₄, k₄⟩, _ | ⟨⟨t₅, k₅⟩, l_rem⟩⟩⟩⟩⟩
      all_goals try (simp only [List.length_cons, List.length_nil] at h5; omega)
      cases l_rem with
      | cons _ _ => simp at h5
      | nil =>
        dsimp only [pushLeft]
        set n3 := Tree23.mkNode3 t₃ k₃ t₄ k₄ t₅
        have hv1 : t₁.ValidAt r := hl (t₁, k₁) (by simp)
        have hv2 : t₂.ValidAt r := hl (t₂, k₂) (by simp)
        have hv3 : t₃.ValidAt r := hl (t₃, k₃) (by simp)
        have hv4 : t₄.ValidAt r := hl (t₄, k₄) (by simp)
        have hv5 : t₅.ValidAt r := hl (t₅, k₅) (by simp)
        have hpw_old : (inOrder t₁.toBinaryTree ++ k₁ :: inOrder t₂.toBinaryTree ++
            k₂ :: inOrder t₃.toBinaryTree ++ k₃ :: inOrder t₄.toBinaryTree ++
            k₄ :: inOrder t₅.toBinaryTree ++ k₅ ::
            (inOrder mid.toBinaryTree ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
          have := pairwise_lt_inOrder hord
          simpa [inOrder_embedLeft, inOrder_embedRight, List.append_assoc] using this
        have hpw_tail : ((inOrder t₃.toBinaryTree ++ k₃ :: inOrder t₄.toBinaryTree ++
            k₄ :: inOrder t₅.toBinaryTree) ++ k₅ :: inOrder mid.toBinaryTree).Pairwise (· < ·) := by
          have h1 := (List.pairwise_append.mp (show ((inOrder t₁.toBinaryTree ++ k₁ ::
              inOrder t₂.toBinaryTree ++ [k₂]) ++
              ((inOrder t₃.toBinaryTree ++ k₃ :: inOrder t₄.toBinaryTree ++
                k₄ :: inOrder t₅.toBinaryTree) ++ k₅ :: inOrder mid.toBinaryTree) ++
              rdigitInOrder rgt).Pairwise (· < ·) by
            simpa [List.append_assoc] using hpw_old)).1
          exact (List.pairwise_append.mp h1).2.1
        have hn3_ord : Ordered n3.toBinaryTree := by
          rw [ordered_iff_inOrder_pairwise]
          have h1 := (List.pairwise_append.mp hpw_tail).1
          simpa [n3, List.append_assoc] using h1
        have hn3_val : n3.ValidAt (r + 1) :=
          Tree23.validAt_mkNode3_of_ordered hv3 hv4 hv5 hn3_ord
        have hn3_lt : ∀ x ∈ elements n3.toBinaryTree, x < k₅ := by
          intro x hx
          have hx' : x ∈ inOrder t₃.toBinaryTree ++ k₃ :: inOrder t₄.toBinaryTree ++
              k₄ :: inOrder t₅.toBinaryTree := by
            have := mem_inOrder.mpr hx
            simpa [n3, List.append_assoc] using this
          exact (List.pairwise_append.mp hpw_tail).2.2 x hx' k₅ List.mem_cons_self
        have hmid_gt : ∀ y ∈ elements mid.toBinaryTree, k₅ < y := by
          intro y hy
          exact ((List.pairwise_cons.mp (List.pairwise_append.mp hpw_tail).2.1).1) y
            (mem_inOrder.mpr hy)
        have hrec := ih hn3_val hmid hn3_lt hmid_gt
        obtain ⟨hmid'_val, hmid'_in, hw_pos, hw_phi, hw_dep, hdep', K_mid, hK_mid_sub,
          hK_mid_card, htr_mid⟩ := hrec
        set mid' := (mid.pushLeft n3 k₅).1
        set w := (mid.pushLeft n3 k₅).2
        set l' := [(t, a), (t₁, k₁), (t₂, k₂)]
        set f' := NEFinger.mkDeep l' mid' rgt
        have hin : inOrder f'.toBinaryTree = inOrder t.toBinaryTree ++ a ::
            inOrder (embedLeft [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)]
              (embedRight rgt mid.toBinaryTree)) := by
          simp only [f', NEFinger.mkDeep_toBinaryTree,
            l', inOrder_embedLeft, inOrder_embedRight,
            ldigitInOrder_nil, ldigitInOrder_cons, hmid'_in, n3, Tree23.mkNode3_toBinaryTree,
            inOrder_node, List.cons_append, List.nil_append, List.append_assoc]
        have hord_f' : Ordered f'.toBinaryTree :=
          ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw_new)
        have hf'_val : f'.ValidAt r := by
          refine ⟨?_, hr, by simp [l'], by simp [l'], hr2, hr5, hmid'_val, rfl, hord_f'⟩
          intro p hp; simp only [l', List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        -- Build `TopTreeTransform` via `topTreeTransform_replace_subforest`:
        obtain ⟨hD0, hD0sub⟩ := topTreeTransform_unwrap_deep
          [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] rgt mid.toBinaryTree hord
        have hdisj_ta : Disjoint (forestElements [t.toBinaryTree, .node a .nil .nil])
            (forestElements [embedLeft [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)]
              (embedRight rgt mid.toBinaryTree)]) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
          rcases hx1 with hxt | rfl
          · exact lt_asymm (hlt x hxt) (hgt x hx2)
          · exact lt_irrefl x (hgt x hx2)
        have hStep1 := topTreeTransform_frame_right (by simp [ht.ordered, ordered_single]) hD0
          (by simpa [forestElements_cons, forestElements_nil] using hD0sub) hdisj_ta
        -- Reorder unwrapped pieces so `[t₃, k₃, t₄, k₄, t₅]` is at front, then fold into `n3`:
        set G := unwrapLeft l' ++ unwrapRight rgt
        set A₀ := [n3.toBinaryTree, .node k₅ .nil .nil, mid.toBinaryTree]
        have hN3_pack : TopTreeTransform
            [t₃.toBinaryTree, .node k₃ .nil .nil, t₄.toBinaryTree, .node k₄ .nil .nil,
              t₅.toBinaryTree] [n3.toBinaryTree] {k₃, k₄} :=
          topTreeTransform_symm (topTreeTransform_unwrap_node3 _ t₃ t₄ t₅ k₃ k₄ hn3_ord)
        have hdisj_n3_rest : Disjoint
            (forestElements [t₃.toBinaryTree, .node k₃ .nil .nil, t₄.toBinaryTree,
              .node k₄ .nil .nil, t₅.toBinaryTree])
            (forestElements ([.node k₅ .nil .nil, mid.toBinaryTree] ++ G)) := by
          refine disjoint_of_pairwise_lt_mid
            (xs := inOrder t.toBinaryTree ++ a :: inOrder t₁.toBinaryTree ++
              k₁ :: inOrder t₂.toBinaryTree ++ [k₂])
            (ms := inOrder t₃.toBinaryTree ++ k₃ :: inOrder t₄.toBinaryTree ++
              k₄ :: inOrder t₅.toBinaryTree)
            (ys := k₅ :: (inOrder mid.toBinaryTree ++ rdigitInOrder rgt))
            (by simpa [inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
              using hpw_new) ?_ ?_
          · intro x hx
            simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
              Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
            simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
          · intro y hy
            simp only [G, l', forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert,
              Finset.notMem_empty, or_false, unwrapLeft_nil, unwrapLeft_cons,
              mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_inOrder]
            tauto
        have hPerm0 : TopTreeTransform
            ([t.toBinaryTree, .node a .nil .nil] ++
              (unwrapLeft [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ++
                [mid.toBinaryTree] ++ unwrapRight rgt))
            ([t₃.toBinaryTree, .node k₃ .nil .nil, t₄.toBinaryTree,
              .node k₄ .nil .nil, t₅.toBinaryTree] ++
              ([.node k₅ .nil .nil, mid.toBinaryTree] ++ G)) ∅ := by
          have hmem_iff : ∀ u,
              u ∈ [t.toBinaryTree, .node a .nil .nil] ++
                (unwrapLeft [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ++
                  [mid.toBinaryTree] ++ unwrapRight rgt) ↔
              u ∈ [t₃.toBinaryTree, .node k₃ .nil .nil, t₄.toBinaryTree,
                .node k₄ .nil .nil, t₅.toBinaryTree] ++
                ([.node k₅ .nil .nil, mid.toBinaryTree] ++ G) := by
            intro u
            simp only [G, l', unwrapLeft_nil, unwrapLeft_cons, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false]
            grind
          refine topTreeTransform_of_nonNil_eq hStep1.2.1
            (fun u hu => hStep1.2.1 u ((hmem_iff u).mpr hu))
            (by ext u; simp only [List.mem_toFinset, List.mem_filter, hmem_iff])
        have hPackN3 := topTreeTransform_frame_left hN3_pack
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [elements])
          (fun g hg => hPerm0.2.1 g (List.mem_append_right _ hg)) hdisj_n3_rest
        have hPrep : TopTreeTransform
            [t.toBinaryTree, .node a .nil .nil,
              embedLeft [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)]
                (embedRight rgt mid.toBinaryTree)]
            (A₀ ++ G)
            (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪ rdigitKeys rgt) := by
          have h1 := topTreeTransform_trans (topTreeTransform_trans hStep1 hPerm0) hPackN3
          have hK_eq : (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪
              rdigitKeys rgt) ∪ ∅ ∪ {k₃, k₄} =
              ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪ rdigitKeys rgt := by
            ext x; simp
          rw [hK_eq] at h1
          simpa [A₀, List.cons_append] using h1
        obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l' rgt mid'.toBinaryTree hord_f'
        have hPerm1 : TopTreeTransform (unwrapLeft l' ++ [mid'.toBinaryTree] ++ unwrapRight rgt)
            ([mid'.toBinaryTree] ++ G) ∅ :=
          topTreeTransform_reorder_mid hD1.2.1
        have hPost : TopTreeTransform [f'.toBinaryTree] ([mid'.toBinaryTree] ++ G)
            (ldigitKeys l' ∪ rdigitKeys rgt) := by
          simpa [f', Finset.union_empty] using
            topTreeTransform_trans hD1 hPerm1
        have hdisj_A0_G : Disjoint (forestElements A₀) (forestElements G) := by
          refine disjoint_of_pairwise_lt_mid
            (xs := inOrder t.toBinaryTree ++ a :: inOrder t₁.toBinaryTree ++
              k₁ :: inOrder t₂.toBinaryTree ++ [k₂])
            (ms := inOrder n3.toBinaryTree ++ k₅ :: inOrder mid.toBinaryTree)
            (ys := rdigitInOrder rgt)
            (by simpa [n3, inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
              using hpw_new) ?_ ?_
          · intro x hx
            simp only [A₀, forestElements_cons, forestElements_nil, Finset.union_empty,
              Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
            simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
          · intro y hy
            simp only [G, l', forestElements_append, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
              mem_elements_unwrapRight_iff_mem_rdigitInOrder, Finset.mem_union] at hy
            rcases hy with hyl | hyr
            · simp only [ldigitInOrder_nil, ldigitInOrder_cons, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hyl
              exact Or.inl (by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
            · exact Or.inr hyr
        have hK1_sub : ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪
            rdigitKeys rgt ⊆ forestElements [t.toBinaryTree, .node a .nil .nil,
              embedLeft [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)]
                (embedRight rgt mid.toBinaryTree)] := by
          intro x hx
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union]
          exact Or.inr (Or.inr (hD0sub hx))
        obtain ⟨hFinal, hFinal_sub⟩ := topTreeTransform_replace_subforest
          hPrep hK1_sub htr_mid hK_mid_sub hPost
          (by
            simpa [f', forestElements_cons, forestElements_nil] using hD1sub)
          hdisj_A0_G
        have hK_card : ((ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪
            rdigitKeys rgt) ∪ K_mid ∪ (ldigitKeys l' ∪ rdigitKeys rgt)).card ≤ 14 * (w + 1) := by
          have hsub : (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪
              rdigitKeys rgt) ∪ K_mid ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
              (insert a (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪
                rdigitKeys rgt)) ∪ K_mid := by
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · rcases Finset.mem_union.mp h1 with h11 | h12
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h11)
              · exact Finset.mem_union_right _ h12
            · rcases Finset.mem_union.mp h2 with h21 | h22
              · simp only [l', ldigitKeys_nil, ldigitKeys_cons, Finset.mem_insert,
                Finset.notMem_empty, or_false] at h21
                rcases h21 with rfl | rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                    (Finset.mem_union_left _ (by simp)))
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                    (Finset.mem_union_left _ (by simp)))
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                  (Finset.mem_union_right _ h22))
          calc _ ≤ ((insert a (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪
                rdigitKeys rgt)) ∪ K_mid).card := Finset.card_le_card hsub
            _ ≤ (insert a (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪
                rdigitKeys rgt)).card + K_mid.card := Finset.card_union_le _ _
            _ ≤ (1 + (5 + rgt.length)) + 14 * w := by
                have c1 := card_ldigitKeys_le [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)]
                have c2 := card_rdigitKeys_le rgt
                have c3 := Finset.card_insert_le a
                  (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)] ∪ rdigitKeys rgt)
                have c4 := Finset.card_union_le
                  (ldigitKeys [(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄), (t₅, k₅)]) (rdigitKeys rgt)
                simp only [List.length_cons, List.length_nil] at c1
                omega
            _ ≤ 14 * (w + 1) := by omega
        refine ⟨hf'_val, hin, by omega, ?_, by simp; omega,
          by simp [f']; omega,
          _, hFinal_sub, hK_card, hFinal⟩
        simp [f', l']; omega
    · -- `l.length < 5`: simple cons onto left digit!
      have hpush_eq : (NEFinger.deep sz l mid rgt).pushLeft t a =
          (NEFinger.mkDeep ((t, a) :: l) mid rgt, 1) := by
        rcases l with _ | ⟨⟨t₁, k₁⟩, _ | ⟨⟨t₂, k₂⟩, _ | ⟨⟨t₃, k₃⟩,
          _ | ⟨⟨t₄, k₄⟩, _ | ⟨⟨t₅, k₅⟩, l_rem⟩⟩⟩⟩⟩
        all_goals try rfl
        cases l_rem with
        | nil => simp at h5
        | cons _ _ => rfl
      rw [hpush_eq]
      dsimp only
      have hval : (NEFinger.mkDeep ((t, a) :: l) mid rgt).ValidAt r := by
        refine ⟨?_, hr, by simp, by simp; omega, hr2, hr5, hmid, rfl, hord_new⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ht
        · exact hl p hp'
      have htr := topTreeTransform_symm
        (topTreeTransform_unwrap_node a t.toBinaryTree
          (embedLeft l (embedRight rgt mid.toBinaryTree)) hord_new)
      have hphi : 1 + 2 * (NEFinger.mkDeep ((t, a) :: l) mid rgt).phi ≤
          2 * (NEFinger.deep sz l mid rgt).phi + 3 := by
        simp only [NEFinger.mkDeep_phi, NEFinger.phi_deep, List.length_cons]
        have : l.length = 1 ∨ l.length = 2 ∨ l.length = 3 ∨ l.length = 4 := by omega
        rcases this with h | h | h | h <;> simp [h] <;> omega
      refine ⟨hval, by simp, le_rfl, hphi,
        by simp, by simp,
        {a}, by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [elements],
        by simp, htr⟩

private theorem NEFinger.pushRight_shallow_spec [LinearOrder α] {r sz : ℕ} {h t : Tree23 α}
    {a : α} {tail : List (α × Tree23 α)}
    (hf : (NEFinger.shallow sz h tail).ValidAt r) (ht : t.ValidAt r)
    (hlt : ∀ x ∈ elements (NEFinger.shallow sz h tail).toBinaryTree, x < a)
    (hgt : ∀ y ∈ elements t.toBinaryTree, a < y) :
    let res := (NEFinger.shallow sz h tail).pushRight a t
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree =
      inOrder (NEFinger.shallow sz h tail).toBinaryTree ++ a :: inOrder t.toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * (NEFinger.shallow sz h tail).phi + 3 ∧
    res.2 ≤ (NEFinger.shallow sz h tail).depth + 1 ∧
    res.1.depth ≤ (NEFinger.shallow sz h tail).depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements [(NEFinger.shallow sz h tail).toBinaryTree, .node a .nil .nil,
        t.toBinaryTree] ∧
      K.card ≤ 14 * res.2 ∧
      TopTreeTransform [(NEFinger.shallow sz h tail).toBinaryTree, .node a .nil .nil,
        t.toBinaryTree] [res.1.toBinaryTree] K := by
  obtain ⟨hh, htl, hlen, hsz, hord⟩ := hf
  have hpw_new : (inOrder (embedShallow h tail) ++ a :: inOrder t.toBinaryTree).Pairwise
      (· < ·) := pairwise_lt_append_key_tree hord ht.ordered hlt hgt
  by_cases h10 : tail.length = 10
  · rcases tail with _ | ⟨⟨k₁, t₁⟩, _ | ⟨⟨k₂, t₂⟩, _ | ⟨⟨k₃, t₃⟩, _ | ⟨⟨k₄, t₄⟩,
      _ | ⟨⟨k₅, t₅⟩, _ | ⟨⟨k₆, t₆⟩, _ | ⟨⟨k₇, t₇⟩, _ | ⟨⟨k₈, t₈⟩,
      _ | ⟨⟨k₉, t₉⟩, _ | ⟨⟨k₁₀, t₁₀⟩, tail_rem⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp only [List.length_cons, List.length_nil] at h10; omega)
    cases tail_rem with
    | cons _ _ => simp at h10
    | nil =>
      dsimp only [pushRight]
      set l := [(h, k₁), (t₁, k₂), (t₂, k₃)]
      set n1 := Tree23.mkNode3 t₃ k₄ t₄ k₅ t₅
      set n2 := Tree23.mkNode3 t₆ k₇ t₇ k₈ t₈
      set mid := NEFinger.mkShallow n1 [(k₆, n2)]
      set rgt := [(a, t), (k₁₀, t₁₀), (k₉, t₉)]
      set f' := NEFinger.mkDeep l mid rgt
      have hin : inOrder f'.toBinaryTree =
          inOrder (embedShallow h [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
            (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)]) ++
          a :: inOrder t.toBinaryTree := by
        simp [f', l, n1, n2, mid, rgt,
          List.append_assoc]
      have hord_f' : Ordered f'.toBinaryTree :=
        ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw_new)
      have hord_mid : Ordered mid.toBinaryTree := by
        have hpw := pairwise_lt_inOrder hord_f'
        simp only [f', NEFinger.mkDeep_toBinaryTree,
          inOrder_embedLeft, inOrder_embedRight] at hpw
        exact ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp
          (List.pairwise_append.mp hpw).2.1).1
      have hv1 : t₁.ValidAt r := htl (k₁, t₁) (by simp)
      have hv2 : t₂.ValidAt r := htl (k₂, t₂) (by simp)
      have hv3 : t₃.ValidAt r := htl (k₃, t₃) (by simp)
      have hv4 : t₄.ValidAt r := htl (k₄, t₄) (by simp)
      have hv5 : t₅.ValidAt r := htl (k₅, t₅) (by simp)
      have hv6 : t₆.ValidAt r := htl (k₆, t₆) (by simp)
      have hv7 : t₇.ValidAt r := htl (k₇, t₇) (by simp)
      have hv8 : t₈.ValidAt r := htl (k₈, t₈) (by simp)
      have hv9 : t₉.ValidAt r := htl (k₉, t₉) (by simp)
      have hv10 : t₁₀.ValidAt r := htl (k₁₀, t₁₀) (by simp)
      have hn1 : n1.ValidAt (r + 1) :=
        Tree23.validAt_mkNode3_of_ordered hv3 hv4 hv5 hord_mid.1
      have hn2 : n2.ValidAt (r + 1) :=
        Tree23.validAt_mkNode3_of_ordered hv6 hv7 hv8 hord_mid.2.1
      have hmid_val : mid.ValidAt (r + 1) :=
        ⟨hn1, by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hn2,
          by simp, rfl, hord_mid⟩
      have hf'_val : f'.ValidAt r := by
        refine ⟨?_, ?_, by simp [l], by simp [l], by simp [rgt], by simp [rgt],
          hmid_val, rfl, hord_f'⟩
        · intro p hp; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        · intro p hp; simp only [rgt, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
      obtain ⟨hU0, hK0sub⟩ := topTreeTransform_unwrap_embedShallow h
        [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
          (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)] hord
      have hdisj_at : Disjoint
          (forestElements [embedShallow h [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
            (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)]])
          (forestElements [.node a .nil .nil, t.toBinaryTree]) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
        rcases hx2 with rfl | hxt
        · exact lt_irrefl x (hlt x hx1)
        · exact lt_asymm (hlt x hx1) (hgt x hxt)
      have hLHS := topTreeTransform_frame_left hU0
        (by simpa [forestElements_cons, forestElements_nil] using hK0sub)
        (by simp [ordered_single, ht.ordered]) hdisj_at
      obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l rgt mid.toBinaryTree hord_f'
      have hM1 := topTreeTransform_unwrap_node k₆ n1.toBinaryTree n2.toBinaryTree hord_mid
      have hN1 := topTreeTransform_unwrap_node3 _ t₃ t₄ t₅ k₄ k₅ hord_mid.1
      have hN2 := topTreeTransform_unwrap_node3 _ t₆ t₇ t₈ k₇ k₈ hord_mid.2.1
      have hdisj_n1_rest : Disjoint (forestElements [n1.toBinaryTree])
          (forestElements [.node k₆ .nil .nil, n2.toBinaryTree]) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
        rcases hx2 with rfl | hx2
        · exact lt_irrefl x (hord_mid.2.2.1 x hx1)
        · exact lt_asymm (hord_mid.2.2.1 x hx1) (hord_mid.2.2.2 x hx2)
      have hM2 := topTreeTransform_trans hM1
        (topTreeTransform_frame_left hN1
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp)
          (by simp [ordered_single, hn2.ordered]) hdisj_n1_rest)
      have hdisj_pre_n2 : Disjoint
          (forestElements [t₃.toBinaryTree, .node k₄ .nil .nil, t₄.toBinaryTree,
            .node k₅ .nil .nil, t₅.toBinaryTree, .node k₆ .nil .nil])
          (forestElements [n2.toBinaryTree]) := by
        have hpw := pairwise_lt_inOrder hord_mid
        simp only [mid, NEFinger.mkShallow_toBinaryTree,
          embedShallow_nil, embedShallow_cons, inOrder_node, n1,
          Tree23.mkNode3_toBinaryTree] at hpw
        refine disjoint_of_pairwise_lt (xs := inOrder t₃.toBinaryTree ++ k₄ ::
            inOrder t₄.toBinaryTree ++ k₅ :: inOrder t₅.toBinaryTree ++ [k₆])
          (ys := inOrder n2.toBinaryTree) (by simpa [List.append_assoc] using hpw) ?_ ?_
        · intro x hx
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
            Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_inOrder]
          tauto
        · intro y hy; simpa [mem_inOrder] using hy
      have hM2' : TopTreeTransform [mid.toBinaryTree]
          ([t₃.toBinaryTree, .node k₄ .nil .nil, t₄.toBinaryTree,
            .node k₅ .nil .nil, t₅.toBinaryTree, .node k₆ .nil .nil] ++ [n2.toBinaryTree])
          ({k₆} ∪ {k₄, k₅}) := hM2
      have hM3 := topTreeTransform_trans hM2'
        (topTreeTransform_frame_right
          (by
            intro g hg
            exact hM2'.2.1 g (List.mem_append_left _ hg))
          hN2
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [n2])
          hdisj_pre_n2)
      have hdisj_l_mid : Disjoint (forestElements (unwrapLeft l))
          (forestElements [mid.toBinaryTree]) := by
        have hpw := pairwise_lt_inOrder hord_f'
        rw [show f'.toBinaryTree = embedLeft l (embedRight rgt mid.toBinaryTree) from rfl,
          inOrder_embedLeft, inOrder_embedRight] at hpw
        refine disjoint_of_pairwise_lt (xs := ldigitInOrder l)
          (ys := inOrder mid.toBinaryTree ++ rdigitInOrder rgt) hpw
          (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mp hx)
          (fun y hy => List.mem_append_left _ (mem_inOrder.mpr (by simpa using hy)))
      have hdisj_mid_r : Disjoint (forestElements (unwrapLeft l ++ [mid.toBinaryTree]))
          (forestElements (unwrapRight rgt)) := by
        have hpw := pairwise_lt_inOrder hord_f'
        rw [show f'.toBinaryTree = embedLeft l (embedRight rgt mid.toBinaryTree) from rfl,
          inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
        refine disjoint_of_pairwise_lt (xs := ldigitInOrder l ++ inOrder mid.toBinaryTree)
          (ys := rdigitInOrder rgt) hpw ?_
          (fun y hy => (mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt y).mp hy)
        intro x hx
        rw [forestElements_append, Finset.mem_union] at hx
        rcases hx with hxl | hxm
        · exact List.mem_append_left _
            ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mp hxl)
        · exact List.mem_append_right _ (mem_inOrder.mpr (by simpa using hxm))
      have hM3_sub : ({k₆} ∪ {k₄, k₅} ∪ {k₇, k₈} : Finset α) ⊆
          forestElements [mid.toBinaryTree] := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx
        rcases hx with (rfl | rfl | rfl) | rfl | rfl <;>
          simp [mid, n1, n2]
      have hD2 := topTreeTransform_frame_left
        (topTreeTransform_frame_right (fun g hg => hD1.2.1 g (by simp [hg])) hM3 hM3_sub
          hdisj_l_mid)
        (by
          rw [forestElements_append]
          exact Finset.Subset.trans hM3_sub Finset.subset_union_right)
        (fun g hg => hD1.2.1 g (by simp [hg])) hdisj_mid_r
      have hRHS := topTreeTransform_trans hD1 hD2
      have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
        ext u
        simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, unwrapLeft_nil, unwrapLeft_cons, unwrapRight_nil,
          unwrapRight_cons, l, rgt]
        grind)
      have hK_eq : rdigitKeys [(k₁, t₁), (k₂, t₂), (k₃, t₃), (k₄, t₄), (k₅, t₅),
          (k₆, t₆), (k₇, t₇), (k₈, t₈), (k₉, t₉), (k₁₀, t₁₀)] ∪
          (ldigitKeys l ∪ rdigitKeys rgt ∪ ({k₆} ∪ {k₄, k₅} ∪ {k₇, k₈})) =
          {a, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, rdigitKeys_nil,
          rdigitKeys_cons, ldigitKeys_nil, ldigitKeys_cons, l, rgt, Finset.notMem_empty, or_false]
        grind
      rw [hK_eq] at hleaf
      refine ⟨hf'_val, hin, le_rfl, by simp [f', mid, l, rgt],
        by simp, by simp [f', mid],
        {a, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀}, ?_, ?_, hleaf⟩
      · intro x hx
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hK0sub (by simpa using hx'))
      · calc ({a, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀} : Finset α).card ≤ 11 := by
              repeat (refine (Finset.card_insert_le _ _).trans ?_; apply Nat.add_le_add_right)
              simp
          _ ≤ 14 * 1 := by norm_num
  · -- `tail.length < 10`: append `(a, t)` to shallow tail!
    have hpush_eq : (NEFinger.shallow sz h tail).pushRight a t =
        (NEFinger.mkShallow h (tail ++ [(a, t)]), 1) := by
      rcases tail with _ | ⟨⟨k₁, t₁⟩, _ | ⟨⟨k₂, t₂⟩, _ | ⟨⟨k₃, t₃⟩, _ | ⟨⟨k₄, t₄⟩,
        _ | ⟨⟨k₅, t₅⟩, _ | ⟨⟨k₆, t₆⟩, _ | ⟨⟨k₇, t₇⟩, _ | ⟨⟨k₈, t₈⟩,
        _ | ⟨⟨k₉, t₉⟩, _ | ⟨⟨k₁₀, t₁₀⟩, tail_rem⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try rfl
      cases tail_rem with
      | nil => simp at h10
      | cons _ _ => rfl
    rw [hpush_eq]
    dsimp only
    have hin : inOrder (NEFinger.mkShallow h (tail ++ [(a, t)])).toBinaryTree =
        inOrder (embedShallow h tail) ++ a :: inOrder t.toBinaryTree := by
      simp [inOrder_embedShallow, shallowTailInOrder_append, List.append_assoc]
    have hord' : Ordered (embedShallow h (tail ++ [(a, t)])) :=
      ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw_new)
    have hval : (NEFinger.mkShallow h (tail ++ [(a, t)])).ValidAt r := by
      refine ⟨hh, ?_, by simp; omega, rfl, hord'⟩
      intro p hp
      rcases List.mem_append.mp hp with hp' | hp'
      · exact htl p hp'
      · simp only [List.mem_singleton] at hp'; subst hp'; exact ht
    obtain ⟨hU0, hK0sub⟩ := topTreeTransform_unwrap_embedShallow h tail hord
    obtain ⟨hU1, _⟩ := topTreeTransform_unwrap_embedShallow h (tail ++ [(a, t)]) hord'
    have hdisj_at : Disjoint (forestElements [embedShallow h tail])
        (forestElements [.node a .nil .nil, t.toBinaryTree]) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
        elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
      rcases hx2 with rfl | hxt
      · exact lt_irrefl x (hlt x hx1)
      · exact lt_asymm (hlt x hx1) (hgt x hxt)
    have hLHS := topTreeTransform_frame_left hU0
      (by simpa [forestElements_cons, forestElements_nil] using hK0sub)
      (by simp [ordered_single, ht.ordered]) hdisj_at
    have hleaf := topTreeTransform_from_leaves hLHS hU1 (by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, unwrapRight_append, unwrapRight_nil, unwrapRight_cons]
      tauto)
    have hK_eq : rdigitKeys tail ∪ rdigitKeys (tail ++ [(a, t)]) =
        insert a (rdigitKeys tail) := by
      ext x; simp [rdigitKeys_append]
    rw [hK_eq] at hleaf
    refine ⟨hval, hin, le_rfl, by simp, by simp,
      by simp, insert a (rdigitKeys tail), ?_, ?_, hleaf⟩
    · intro x hx
      simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
        elements, Finset.mem_insert, Finset.notMem_empty, or_false]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hK0sub hx')
    · calc (insert a (rdigitKeys tail)).card ≤ (rdigitKeys tail).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ tail.length + 1 := Nat.add_le_add_right (card_rdigitKeys_le tail) 1
        _ ≤ 14 * 1 := by omega

/-- Full specification of `NEFinger.pushRight`: symmetric mirror of `pushLeft_spec`. -/
theorem NEFinger.pushRight_spec [LinearOrder α] {r : ℕ} {f : NEFinger α} {a : α} {t : Tree23 α}
    (hf : f.ValidAt r) (ht : t.ValidAt r)
    (hlt : ∀ x ∈ elements f.toBinaryTree, x < a)
    (hgt : ∀ y ∈ elements t.toBinaryTree, a < y) :
    let res := f.pushRight a t
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree = inOrder f.toBinaryTree ++ a :: inOrder t.toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * f.phi + 3 ∧
    res.2 ≤ f.depth + 1 ∧
    res.1.depth ≤ f.depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements [f.toBinaryTree, .node a .nil .nil, t.toBinaryTree] ∧
      K.card ≤ 14 * res.2 ∧
      TopTreeTransform [f.toBinaryTree, .node a .nil .nil, t.toBinaryTree]
        [res.1.toBinaryTree] K := by
  induction f generalizing r a t with
  | shallow sz h tail => exact pushRight_shallow_spec hf ht hlt hgt
  | deep sz l mid rgt ih =>
    obtain ⟨hl, hr, hl2, hl5, hr2, hr5, hmid, hsz, hord⟩ := hf
    have hpw_new : (inOrder (embedLeft l (embedRight rgt mid.toBinaryTree)) ++
        a :: inOrder t.toBinaryTree).Pairwise (· < ·) :=
      pairwise_lt_append_key_tree hord ht.ordered hlt hgt
    by_cases h5 : rgt.length = 5
    · rcases rgt with _ | ⟨⟨k₅, t₅⟩, _ | ⟨⟨k₄, t₄⟩, _ | ⟨⟨k₃, t₃⟩,
        _ | ⟨⟨k₂, t₂⟩, _ | ⟨⟨k₁, t₁⟩, r_rem⟩⟩⟩⟩⟩
      all_goals try (simp only [List.length_cons, List.length_nil] at h5; omega)
      cases r_rem with
      | cons _ _ => simp at h5
      | nil =>
        dsimp only [pushRight]
        set n3 := Tree23.mkNode3 t₁ k₂ t₂ k₃ t₃
        have hv1 : t₁.ValidAt r := hr (k₁, t₁) (by simp)
        have hv2 : t₂.ValidAt r := hr (k₂, t₂) (by simp)
        have hv3 : t₃.ValidAt r := hr (k₃, t₃) (by simp)
        have hv4 : t₄.ValidAt r := hr (k₄, t₄) (by simp)
        have hv5 : t₅.ValidAt r := hr (k₅, t₅) (by simp)
        have hpw_old : (ldigitInOrder l ++ (inOrder mid.toBinaryTree ++
            k₁ :: (inOrder t₁.toBinaryTree ++ k₂ :: inOrder t₂.toBinaryTree ++
              k₃ :: inOrder t₃.toBinaryTree)) ++
            (k₄ :: inOrder t₄.toBinaryTree ++ k₅ :: inOrder t₅.toBinaryTree)).Pairwise
            (· < ·) := by
          have := pairwise_lt_inOrder hord
          simpa [inOrder_embedLeft, inOrder_embedRight, List.append_assoc] using this
        have hpw_mid : (inOrder mid.toBinaryTree ++
            k₁ :: (inOrder t₁.toBinaryTree ++ k₂ :: inOrder t₂.toBinaryTree ++
              k₃ :: inOrder t₃.toBinaryTree)).Pairwise (· < ·) :=
          (List.pairwise_append.mp (List.pairwise_append.mp hpw_old).1).2.1
        have hn3_ord : Ordered n3.toBinaryTree := by
          rw [ordered_iff_inOrder_pairwise]
          have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw_mid).2.1).2
          simpa [n3, List.append_assoc] using h1
        have hn3_val : n3.ValidAt (r + 1) :=
          Tree23.validAt_mkNode3_of_ordered hv1 hv2 hv3 hn3_ord
        have hmid_lt : ∀ x ∈ elements mid.toBinaryTree, x < k₁ := fun x hx =>
          (List.pairwise_append.mp hpw_mid).2.2 x (mem_inOrder.mpr hx) k₁ List.mem_cons_self
        have hn3_gt : ∀ y ∈ elements n3.toBinaryTree, k₁ < y := fun y hy => by
          have hy' : y ∈ inOrder t₁.toBinaryTree ++ k₂ :: inOrder t₂.toBinaryTree ++
              k₃ :: inOrder t₃.toBinaryTree := by
            have := mem_inOrder.mpr hy
            simpa [n3, List.append_assoc] using this
          exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw_mid).2.1).1 y hy'
        obtain ⟨hmid'_val, hmid'_in, hw_pos, hw_phi, hw_dep, hdep', K_mid, hK_mid_sub,
          hK_mid_card, htr_mid⟩ := ih hmid hn3_val hmid_lt hn3_gt
        set mid' := (mid.pushRight k₁ n3).1
        set w := (mid.pushRight k₁ n3).2
        set rgt' := [(a, t), (k₅, t₅), (k₄, t₄)]
        set f' := NEFinger.mkDeep l mid' rgt'
        have hin : inOrder f'.toBinaryTree =
            inOrder (embedLeft l (embedRight [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]
              mid.toBinaryTree)) ++ a :: inOrder t.toBinaryTree := by
          simp only [f', NEFinger.mkDeep_toBinaryTree,
            rgt', inOrder_embedLeft, inOrder_embedRight,
            rdigitInOrder_nil, rdigitInOrder_cons, hmid'_in, n3, Tree23.mkNode3_toBinaryTree,
            inOrder_node, List.cons_append, List.nil_append, List.append_assoc]
        have hord_f' : Ordered f'.toBinaryTree :=
          ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw_new)
        have hf'_val : f'.ValidAt r := by
          refine ⟨hl, ?_, hl2, hl5, by simp [rgt'], by simp [rgt'], hmid'_val, rfl, hord_f'⟩
          intro p hp; simp only [rgt', List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        obtain ⟨hD0, hD0sub⟩ := topTreeTransform_unwrap_deep l
          [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)] mid.toBinaryTree hord
        have hdisj_at : Disjoint
            (forestElements [embedLeft l (embedRight
              [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)] mid.toBinaryTree)])
            (forestElements [.node a .nil .nil, t.toBinaryTree]) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
          rcases hx2 with rfl | hxt
          · exact lt_irrefl x (hlt x hx1)
          · exact lt_asymm (hlt x hx1) (hgt x hxt)
        have hStep1 := topTreeTransform_frame_left hD0
          (by simpa [forestElements_cons, forestElements_nil] using hD0sub)
          (by simp [ordered_single, ht.ordered]) hdisj_at
        set G := unwrapLeft l ++ unwrapRight rgt'
        set A₀ := [mid.toBinaryTree, .node k₁ .nil .nil, n3.toBinaryTree]
        have hN3_pack : TopTreeTransform
            [t₁.toBinaryTree, .node k₂ .nil .nil, t₂.toBinaryTree, .node k₃ .nil .nil,
              t₃.toBinaryTree] [n3.toBinaryTree] {k₂, k₃} :=
          topTreeTransform_symm (topTreeTransform_unwrap_node3 _ t₁ t₂ t₃ k₂ k₃ hn3_ord)
        have hdisj_n3_rest : Disjoint
            (forestElements [t₁.toBinaryTree, .node k₂ .nil .nil, t₂.toBinaryTree,
              .node k₃ .nil .nil, t₃.toBinaryTree])
            (forestElements ([mid.toBinaryTree, .node k₁ .nil .nil] ++ G)) := by
          refine disjoint_of_pairwise_lt_mid
            (xs := ldigitInOrder l ++ inOrder mid.toBinaryTree ++ [k₁])
            (ms := inOrder t₁.toBinaryTree ++ k₂ :: inOrder t₂.toBinaryTree ++
              k₃ :: inOrder t₃.toBinaryTree)
            (ys := k₄ :: inOrder t₄.toBinaryTree ++ k₅ :: inOrder t₅.toBinaryTree ++
              a :: inOrder t.toBinaryTree)
            (by simpa [inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
              using hpw_new) ?_ ?_
          · intro x hx
            simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
              Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
            simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
          · intro y hy
            simp only [G, rgt', forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert,
              Finset.notMem_empty, or_false, unwrapRight_nil, unwrapRight_cons,
              mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hy
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_inOrder]
            tauto
        have hPerm0 : TopTreeTransform
            ((unwrapLeft l ++ [mid.toBinaryTree] ++
                unwrapRight [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]) ++
              [.node a .nil .nil, t.toBinaryTree])
            ([t₁.toBinaryTree, .node k₂ .nil .nil, t₂.toBinaryTree,
              .node k₃ .nil .nil, t₃.toBinaryTree] ++
              ([mid.toBinaryTree, .node k₁ .nil .nil] ++ G)) ∅ := by
          have hmem_iff : ∀ u,
              u ∈ (unwrapLeft l ++ [mid.toBinaryTree] ++
                unwrapRight [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]) ++
                [.node a .nil .nil, t.toBinaryTree] ↔
              u ∈ [t₁.toBinaryTree, .node k₂ .nil .nil, t₂.toBinaryTree,
                .node k₃ .nil .nil, t₃.toBinaryTree] ++
                ([mid.toBinaryTree, .node k₁ .nil .nil] ++ G) := by
            intro u
            simp only [G, rgt', unwrapRight_nil, unwrapRight_cons, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false]
            grind
          refine topTreeTransform_of_nonNil_eq hStep1.2.1
            (fun u hu => hStep1.2.1 u ((hmem_iff u).mpr hu))
            (by ext u; simp only [List.mem_toFinset, List.mem_filter, hmem_iff])
        have hPackN3 := topTreeTransform_frame_left hN3_pack
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [elements])
          (fun g hg => hPerm0.2.1 g (List.mem_append_right _ hg)) hdisj_n3_rest
        have hPerm0' : TopTreeTransform
            ([n3.toBinaryTree] ++ ([mid.toBinaryTree, .node k₁ .nil .nil] ++ G))
            (A₀ ++ G) ∅ :=
          topTreeTransform_rot3 hPackN3.2.1
        have hPrep : TopTreeTransform
            [embedLeft l (embedRight [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]
              mid.toBinaryTree), .node a .nil .nil, t.toBinaryTree]
            (A₀ ++ G)
            (ldigitKeys l ∪ rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]) := by
          have h1 := topTreeTransform_trans
            (topTreeTransform_trans (topTreeTransform_trans hStep1 hPerm0) hPackN3) hPerm0'
          have hK_eq : (ldigitKeys l ∪
              rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]) ∪ ∅ ∪
              {k₂, k₃} ∪ ∅ =
              ldigitKeys l ∪ rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)] := by
            ext x; simp
          rw [hK_eq] at h1
          exact h1
        obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l rgt' mid'.toBinaryTree hord_f'
        have hPerm1 : TopTreeTransform (unwrapLeft l ++ [mid'.toBinaryTree] ++ unwrapRight rgt')
            ([mid'.toBinaryTree] ++ G) ∅ :=
          topTreeTransform_reorder_mid hD1.2.1
        have hPost : TopTreeTransform [f'.toBinaryTree] ([mid'.toBinaryTree] ++ G)
            (ldigitKeys l ∪ rdigitKeys rgt') := by
          simpa [f', Finset.union_empty] using
            topTreeTransform_trans hD1 hPerm1
        have hdisj_A0_G : Disjoint (forestElements A₀) (forestElements G) := by
          refine disjoint_of_pairwise_lt_mid
            (xs := ldigitInOrder l)
            (ms := inOrder mid.toBinaryTree ++ k₁ :: inOrder n3.toBinaryTree)
            (ys := rdigitInOrder rgt')
            (by simpa [n3, rgt', inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
              using hpw_new) ?_ ?_
          · intro x hx
            simp only [A₀, forestElements_cons, forestElements_nil, Finset.union_empty,
              Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
            simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
          · intro y hy
            simp only [G, forestElements_append, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
              mem_elements_unwrapRight_iff_mem_rdigitInOrder, Finset.mem_union] at hy
            exact hy
        have hK1_sub : ldigitKeys l ∪
            rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)] ⊆
            forestElements [embedLeft l (embedRight
              [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)] mid.toBinaryTree),
              .node a .nil .nil, t.toBinaryTree] := by
          intro x hx
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union]
          exact Or.inl (hD0sub hx)
        obtain ⟨hFinal, hFinal_sub⟩ := topTreeTransform_replace_subforest
          hPrep hK1_sub htr_mid hK_mid_sub hPost
          (by
            simpa [f', forestElements_cons, forestElements_nil] using hD1sub)
          hdisj_A0_G
        have hK_card : ((ldigitKeys l ∪
            rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]) ∪ K_mid ∪
            (ldigitKeys l ∪ rdigitKeys rgt')).card ≤ 14 * (w + 1) := by
          have hsub : (ldigitKeys l ∪
              rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]) ∪ K_mid ∪
              (ldigitKeys l ∪ rdigitKeys rgt') ⊆
              (insert a (ldigitKeys l ∪
                rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)])) ∪ K_mid := by
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · rcases Finset.mem_union.mp h1 with h11 | h12
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h11)
              · exact Finset.mem_union_right _ h12
            · rcases Finset.mem_union.mp h2 with h21 | h22
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ h21))
              · simp only [rgt', rdigitKeys_nil, rdigitKeys_cons, Finset.mem_insert,
                Finset.notMem_empty, or_false] at h22
                rcases h22 with rfl | rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (by simp)))
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (by simp)))
          calc _ ≤ ((insert a (ldigitKeys l ∪
                rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)])) ∪ K_mid).card :=
                Finset.card_le_card hsub
            _ ≤ (insert a (ldigitKeys l ∪
                rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)])).card +
                K_mid.card := Finset.card_union_le _ _
            _ ≤ (1 + (l.length + 5)) + 14 * w := by
                have c1 := card_ldigitKeys_le l
                have c2 := card_rdigitKeys_le [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)]
                have c3 := Finset.card_insert_le a
                  (ldigitKeys l ∪ rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)])
                have c4 := Finset.card_union_le (ldigitKeys l)
                  (rdigitKeys [(k₅, t₅), (k₄, t₄), (k₃, t₃), (k₂, t₂), (k₁, t₁)])
                simp only [List.length_cons, List.length_nil] at c2
                omega
            _ ≤ 14 * (w + 1) := by omega
        refine ⟨hf'_val, hin, by omega, ?_, by simp; omega,
          by simp [f']; omega,
          _, hFinal_sub, hK_card, hFinal⟩
        simp [f', rgt']; omega
    · -- `rgt.length < 5`: cons `(a, t)` onto right digit!
      have hpush_eq : (NEFinger.deep sz l mid rgt).pushRight a t =
          (NEFinger.mkDeep l mid ((a, t) :: rgt), 1) := by
        rcases rgt with _ | ⟨⟨k₅, t₅⟩, _ | ⟨⟨k₄, t₄⟩, _ | ⟨⟨k₃, t₃⟩,
          _ | ⟨⟨k₂, t₂⟩, _ | ⟨⟨k₁, t₁⟩, r_rem⟩⟩⟩⟩⟩
        all_goals try rfl
        cases r_rem with
        | nil => simp at h5
        | cons _ _ => rfl
      rw [hpush_eq]
      dsimp only
      have hin : inOrder (NEFinger.mkDeep l mid ((a, t) :: rgt)).toBinaryTree =
          inOrder (embedLeft l (embedRight rgt mid.toBinaryTree)) ++
          a :: inOrder t.toBinaryTree := by
        simp [inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
      have hord' : Ordered (embedLeft l (embedRight ((a, t) :: rgt) mid.toBinaryTree)) :=
        ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw_new)
      have hval : (NEFinger.mkDeep l mid ((a, t) :: rgt)).ValidAt r := by
        refine ⟨hl, ?_, hl2, hl5, by simp, by simp; omega, hmid, rfl, hord'⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ht
        · exact hr p hp'
      obtain ⟨hU0, hK0sub⟩ :=
        topTreeTransform_unwrap_embedLeft l (embedRight rgt mid.toBinaryTree) hord
      obtain ⟨hU1, hK1sub⟩ := topTreeTransform_unwrap_embedLeft l
        (embedRight ((a, t) :: rgt) mid.toBinaryTree) hord'
      have hdisj_at : Disjoint (forestElements [embedLeft l (embedRight rgt mid.toBinaryTree)])
          (forestElements [.node a .nil .nil, t.toBinaryTree]) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
        rcases hx2 with rfl | hxt
        · exact lt_irrefl x (hlt x hx1)
        · exact lt_asymm (hlt x hx1) (hgt x hxt)
      have hLHS := topTreeTransform_frame_left hU0
        (by simpa [forestElements_cons, forestElements_nil] using hK0sub)
        (by simp [ordered_single, ht.ordered]) hdisj_at
      have hUnwrapA := topTreeTransform_unwrap_node a (embedRight rgt mid.toBinaryTree)
        t.toBinaryTree (hU1.2.1 _ (by simp))
      have hdisj_l_rgt : Disjoint (forestElements (unwrapLeft l))
          (forestElements [embedRight ((a, t) :: rgt) mid.toBinaryTree]) := by
        have hpw := pairwise_lt_inOrder hord'
        rw [inOrder_embedLeft] at hpw
        exact disjoint_of_pairwise_lt hpw
          (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mp hx)
          (fun y hy => mem_inOrder.mpr (by simpa using hy))
      have hRHS := topTreeTransform_trans hU1
        (topTreeTransform_frame_right (fun g hg => hU1.2.1 g (by simp [hg])) hUnwrapA
          (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp)
          hdisj_l_rgt)
      have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
        ext u
        simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        tauto)
      have hK_eq : ldigitKeys l ∪ (ldigitKeys l ∪ {a}) = insert a (ldigitKeys l) := by
        ext x; simp
      rw [hK_eq] at hleaf
      have hphi : 1 + 2 * (NEFinger.mkDeep l mid ((a, t) :: rgt)).phi ≤
          2 * (NEFinger.deep sz l mid rgt).phi + 3 := by
        simp only [NEFinger.mkDeep_phi, NEFinger.phi_deep, List.length_cons]
        have : rgt.length = 1 ∨ rgt.length = 2 ∨ rgt.length = 3 ∨ rgt.length = 4 := by omega
        rcases this with h | h | h | h <;> simp [h] <;> omega
      refine ⟨hval, hin, le_rfl, hphi, by simp, by simp,
        insert a (ldigitKeys l), ?_, ?_, hleaf⟩
      · intro x hx
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hK0sub hx')
      · calc (insert a (ldigitKeys l)).card ≤ (ldigitKeys l).card + 1 := Finset.card_insert_le _ _
          _ ≤ l.length + 1 := Nat.add_le_add_right (card_ldigitKeys_le l) 1
          _ ≤ 14 * 1 := by omega

end PushOps

end Papers.arxiv_2110_11836

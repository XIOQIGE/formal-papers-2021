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
# Heterogeneous Finger Search Tree: Concatenate (`app3`) and Rank-0 `join`

This module implements and verifies the `O(log(min(|f₁|, |f₂|) + 1))`-amortized,
`O(log(max(|f₁|, |f₂|) + 1))`-worst-case `join` operation on `NEFinger α`, together with
`TopTreeTransform` witnesses, for Section 5 (`apdx: apm`) of Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`).

## Main definitions

* `packNodes`: packs `2..15` rank-`r` 2-3 trees into `1..5` rank-`(r + 1)` 2-3 trees.
* `NEFinger.app3`: rank-`r` concatenation of two finger trees separated by `0..5` middle trees.
* `NEFinger.join`: rank-0 concatenation of two key-separated finger trees.

## Main results

* `NEFinger.app3_spec`: validity, exact in-order concatenation, amortized work
  `w + 2 Φ' ≤ 2 Φ₁ + 2 Φ₂ + 48 + min d₁ d₂`, worst-case bound, and `TopTreeTransform`.
* `NEFinger.join_spec`: rank-0 `join` specification with `O(log(min(|f₁|, |f₂|) + 1))` amortized
  work, `O(log(max(|f₁|, |f₂|) + 1))` worst-case span, and `TopTreeTransform` witness.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section ChainAndPack

variable {α : Type*}

/-- Reassociate `a :: [(t₁, k₁), ..., (t_m, k_m)]` into `([(a, t₁), ..., (k_{m-1}, t_m)], k_m)`. -/
def chainFromLeft (a : α) : List (Tree23 α × α) → List (α × Tree23 α) × α
  | [] => ([], a)
  | (t, b) :: ds =>
      let res := chainFromLeft b ds
      ((a, t) :: res.1, res.2)

/-- Reassociate `(h, [(k₁, t₁), ..., (k_m, t_m)], c)` into `[(h, k₁), ..., (t_m, c)]`. -/
def chainToLeft : Tree23 α → List (α × Tree23 α) → α → List (Tree23 α × α)
  | h, [], c => [(h, c)]
  | h, (k, t) :: rest, c => (h, k) :: chainToLeft t rest c

theorem chainFromLeft_length (a : α) (ds : List (Tree23 α × α)) :
    (chainFromLeft a ds).1.length = ds.length := by
  induction ds generalizing a with
  | nil => rfl
  | cons p ds ih => rcases p with ⟨t, b⟩; simp [chainFromLeft, ih]

theorem chainFromLeft_inOrder (a : α) (ds : List (Tree23 α × α)) :
    shallowTailInOrder (chainFromLeft a ds).1 ++ [(chainFromLeft a ds).2] =
      a :: ldigitInOrder ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨t, b⟩
    simp [chainFromLeft, ih, List.append_assoc]

theorem chainFromLeft_validAt [LinearOrder α] {r : ℕ} (a : α) {ds : List (Tree23 α × α)}
    (hds : ∀ p ∈ ds, p.1.ValidAt r) :
    ∀ p ∈ (chainFromLeft a ds).1, p.2.ValidAt r := by
  induction ds generalizing a with
  | nil => intro p hp; simp [chainFromLeft] at hp
  | cons p ds ih =>
    rcases p with ⟨t, b⟩
    intro q hq
    simp only [chainFromLeft, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact hds (t, b) List.mem_cons_self
    · exact ih b (fun x hx => hds x (List.mem_cons_of_mem _ hx)) q hq'

theorem chainFromLeft_keys [DecidableEq α] (a : α) (ds : List (Tree23 α × α)) :
    insert (chainFromLeft a ds).2 (rdigitKeys (chainFromLeft a ds).1) =
      insert a (ldigitKeys ds) := by
  induction ds generalizing a with
  | nil => simp [chainFromLeft]
  | cons p ds ih =>
    rcases p with ⟨t, b⟩
    simp only [chainFromLeft, rdigitKeys_cons, ldigitKeys_cons]
    rw [Finset.insert_comm, ih b]

theorem chainFromLeft_unwrap (a : α) (ds : List (Tree23 α × α)) :
    ∀ u, u ∈ unwrapRight (chainFromLeft a ds).1 ++ [.node (chainFromLeft a ds).2 .nil .nil] ↔
      u ∈ .node a .nil .nil :: unwrapLeft ds := by
  induction ds generalizing a with
  | nil => intro u; simp [chainFromLeft]
  | cons p ds ih =>
    rcases p with ⟨t, b⟩
    intro u
    simp only [chainFromLeft, unwrapRight_cons, unwrapLeft_cons,
      List.cons_append, List.mem_cons]
    have := ih b u
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto

theorem chainToLeft_length (h : Tree23 α) (rest : List (α × Tree23 α)) (c : α) :
    (chainToLeft h rest c).length = rest.length + 1 := by
  induction rest generalizing h with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨k, t⟩; simp [chainToLeft, ih]

theorem chainToLeft_inOrder (h : Tree23 α) (rest : List (α × Tree23 α)) (c : α) :
    ldigitInOrder (chainToLeft h rest c) = inOrder (embedShallow h rest) ++ [c] := by
  induction rest generalizing h with
  | nil => simp [chainToLeft]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp [chainToLeft, ih, List.append_assoc]

theorem chainToLeft_validAt [LinearOrder α] {r : ℕ} {h : Tree23 α} {rest : List (α × Tree23 α)}
    (c : α) (hh : h.ValidAt r) (hrest : ∀ p ∈ rest, p.2.ValidAt r) :
    ∀ p ∈ chainToLeft h rest c, p.1.ValidAt r := by
  induction rest generalizing h with
  | nil => intro p hp; simp only [chainToLeft, List.mem_singleton] at hp; subst hp; exact hh
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    intro q hq
    simp only [chainToLeft, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact hh
    · exact ih (hrest (k, t) List.mem_cons_self)
        (fun x hx => hrest x (List.mem_cons_of_mem _ hx)) q hq'

theorem chainToLeft_keys [DecidableEq α] (h : Tree23 α) (rest : List (α × Tree23 α)) (c : α) :
    ldigitKeys (chainToLeft h rest c) = insert c (rdigitKeys rest) := by
  induction rest generalizing h with
  | nil => simp [chainToLeft]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [chainToLeft, ldigitKeys_cons, rdigitKeys_cons, ih,
      Finset.insert_comm]

theorem chainToLeft_unwrap (h : Tree23 α) (rest : List (α × Tree23 α)) (c : α) :
    ∀ u, u ∈ unwrapLeft (chainToLeft h rest c) ↔
      u ∈ h.toBinaryTree :: unwrapRight rest ++ [.node c .nil .nil] := by
  induction rest generalizing h with
  | nil => intro u; simp [chainToLeft]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    intro u
    simp only [chainToLeft, unwrapLeft_cons, unwrapRight_cons,
      List.cons_append, List.mem_cons]
    have := ih t u
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto

/-- Pack a non-empty chain `(t₀, rest)` of `≥ 2` rank-`r` 2-3 trees (`rest.length ≥ 1`) into
rank-`(r + 1)` 2-3 trees using 2-nodes and 3-nodes. -/
def packNodes : Tree23 α → List (α × Tree23 α) → Tree23 α × List (α × Tree23 α)
  | t₁, [(a, t₂)] => (Tree23.mkNode2 t₁ a t₂, [])
  | t₁, [(a, t₂), (b, t₃)] => (Tree23.mkNode3 t₁ a t₂ b t₃, [])
  | t₁, [(a, t₂), (b, t₃), (c, t₄)] =>
      (Tree23.mkNode2 t₁ a t₂, [(b, Tree23.mkNode2 t₃ c t₄)])
  | t₁, (a, t₂) :: (b, t₃) :: (c, t₄) :: rest =>
      let res := packNodes t₄ rest
      (Tree23.mkNode3 t₁ a t₂ b t₃, (c, res.1) :: res.2)
  | t₁, [] => (t₁, [])

/-- Specification of `packNodes`: rank-`(r + 1)` validity, exact in-order preservation, length
bound `3 * us.length ≤ rest.length`, and `TopTreeTransform` witness inside `rdigitKeys rest`. -/
theorem packNodes_spec [LinearOrder α] {r : ℕ} :
    ∀ (rest : List (α × Tree23 α)) (t₀ : Tree23 α),
      t₀.ValidAt r → (∀ p ∈ rest, p.2.ValidAt r) → 1 ≤ rest.length →
      Ordered (embedShallow t₀ rest) →
      let res := packNodes t₀ rest
      res.1.ValidAt (r + 1) ∧
      (∀ p ∈ res.2, p.2.ValidAt (r + 1)) ∧
      inOrder (embedShallow res.1 res.2) = inOrder (embedShallow t₀ rest) ∧
      3 * res.2.length ≤ rest.length ∧
      rdigitKeys res.2 ⊆ rdigitKeys rest ∧
      ∃ K : Finset α, K ⊆ rdigitKeys rest ∧
        TopTreeTransform (t₀.toBinaryTree :: unwrapRight rest)
          (res.1.toBinaryTree :: unwrapRight res.2) K := by
  intro rest
  induction hn : rest.length using Nat.strong_induction_on generalizing rest with
  | _ n ih =>
    intro t₀ ht0 hrest hlen hord
    rcases rest with _ | ⟨⟨a, t₂⟩, rest₁⟩
    · simp at hn; omega
    · rcases rest₁ with _ | ⟨⟨b, t₃⟩, rest₂⟩
      · -- Length 1: single `mkNode2`!
        have ht2 : t₂.ValidAt r := hrest _ List.mem_cons_self
        have hord2 : Ordered (Tree23.mkNode2 t₀ a t₂).toBinaryTree := hord
        refine ⟨Tree23.validAt_mkNode2_of_ordered ht0 ht2 hord2, by simp [packNodes],
          by simp [packNodes],
          by simp [packNodes], by simp [packNodes],
          {a}, by simp,
          topTreeTransform_symm (topTreeTransform_unwrap_node a t₀.toBinaryTree t₂.toBinaryTree
            hord2)⟩
      · rcases rest₂ with _ | ⟨⟨c, t₄⟩, rest₃⟩
        · -- Length 2: single `mkNode3`!
          have ht2 : t₂.ValidAt r := hrest (a, t₂) (by simp)
          have ht3 : t₃.ValidAt r := hrest (b, t₃) (by simp)
          have hord3 : Ordered (Tree23.mkNode3 t₀ a t₂ b t₃).toBinaryTree := hord
          refine ⟨Tree23.validAt_mkNode3_of_ordered ht0 ht2 ht3 hord3, by simp [packNodes],
            by simp [packNodes],
            by simp [packNodes], by simp [packNodes],
            {a, b}, by simp,
            topTreeTransform_symm (topTreeTransform_unwrap_node3 _ t₀ t₂ t₃ a b hord3)⟩
        · rcases rest₃ with _ | ⟨⟨d, t₅⟩, rest₄⟩
          · -- Length 3: two `mkNode2`s separated by `b`!
            have ht2 : t₂.ValidAt r := hrest (a, t₂) (by simp)
            have ht3 : t₃.ValidAt r := hrest (b, t₃) (by simp)
            have ht4 : t₄.ValidAt r := hrest (c, t₄) (by simp)
            have hpw := pairwise_lt_inOrder hord
            simp only [inOrder_embedShallow, shallowTailInOrder_nil, shallowTailInOrder_cons] at hpw
            have hin : inOrder (embedShallow (Tree23.mkNode2 t₀ a t₂)
                [(b, Tree23.mkNode2 t₃ c t₄)]) =
                inOrder (embedShallow t₀ [(a, t₂), (b, t₃), (c, t₄)]) := by
              simp [List.append_assoc]
            have hord_out : Ordered (embedShallow (Tree23.mkNode2 t₀ a t₂)
                [(b, Tree23.mkNode2 t₃ c t₄)]) :=
              ordered_iff_inOrder_pairwise.mpr (by
                rw [hin]; exact pairwise_lt_inOrder hord)
            have hn1 : (Tree23.mkNode2 t₀ a t₂).ValidAt (r + 1) :=
              Tree23.validAt_mkNode2_of_ordered ht0 ht2 hord_out.1
            have hn2 : (Tree23.mkNode2 t₃ c t₄).ValidAt (r + 1) :=
              Tree23.validAt_mkNode2_of_ordered ht3 ht4 hord_out.2.1
            have h1 := topTreeTransform_symm
              (topTreeTransform_unwrap_node a t₀.toBinaryTree t₂.toBinaryTree hord_out.1)
            have h2 := topTreeTransform_symm
              (topTreeTransform_unwrap_node c t₃.toBinaryTree t₄.toBinaryTree hord_out.2.1)
            have hdisj1 : Disjoint
                (forestElements [t₀.toBinaryTree, .node a .nil .nil, t₂.toBinaryTree])
                (forestElements [.node b .nil .nil, t₃.toBinaryTree, .node c .nil .nil,
                  t₄.toBinaryTree]) := by
              refine disjoint_of_pairwise_lt
                (xs := inOrder t₀.toBinaryTree ++ a :: inOrder t₂.toBinaryTree)
                (ys := b :: inOrder t₃.toBinaryTree ++ c :: inOrder t₄.toBinaryTree)
                (by simpa [List.append_assoc] using hpw) ?_ ?_
              · intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
                  or_false] at hx
                simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
              · intro y hy
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
                  or_false] at hy
                simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
            have hdisj2 : Disjoint
                (forestElements [(Tree23.mkNode2 t₀ a t₂).toBinaryTree, .node b .nil .nil])
                (forestElements [t₃.toBinaryTree, .node c .nil .nil, t₄.toBinaryTree]) := by
              refine disjoint_of_pairwise_lt
                (xs := inOrder t₀.toBinaryTree ++ a :: inOrder t₂.toBinaryTree ++ [b])
                (ys := inOrder t₃.toBinaryTree ++ c :: inOrder t₄.toBinaryTree)
                (by simpa [List.append_assoc] using hpw) ?_ ?_
              · intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union, Tree23.mkNode2_toBinaryTree,
                  elements,
                  Finset.mem_insert, Finset.notMem_empty, or_false] at hx
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  mem_inOrder]; tauto
              · intro y hy
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
                  or_false] at hy
                simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
            have htr1 := topTreeTransform_frame_left h1
              (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [elements])
              (by simp [ordered_single, ht3.ordered, ht4.ordered]) hdisj1
            have htr2 := topTreeTransform_frame_right
              (fun _ hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact hord_out.1
                · exact ordered_single _) h2
              (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [elements])
              hdisj2
            have htr := topTreeTransform_trans htr1 htr2
            refine ⟨hn1,
              by intro p hp; simp only [packNodes, List.mem_singleton] at hp; subst hp; exact hn2,
              hin, by simp only [packNodes, List.length_cons, List.length_nil] at hn ⊢; omega,
              by intro x hx; simp [packNodes] at hx ⊢; tauto,
              {a} ∪ {c}, by intro x hx; simp at hx ⊢; tauto,
              by simpa [packNodes] using htr⟩
          · -- Length ≥ 4: pack `(t₀, a, t₂, b, t₃)` into `mkNode3` and recurse on `tail'`.
            set tail' := (d, t₅) :: rest₄
            have hlt_n : tail'.length < n := by simp [tail'] at hn ⊢; omega
            have ht2 : t₂.ValidAt r := hrest (a, t₂) (by simp)
            have ht3 : t₃.ValidAt r := hrest (b, t₃) (by simp)
            have ht4 : t₄.ValidAt r := hrest (c, t₄) (by simp)
            have htail'_val : ∀ p ∈ tail', p.2.ValidAt r := fun p hp =>
              hrest p (by simp [tail', hp])
            have hpw := pairwise_lt_inOrder hord
            simp only [inOrder_embedShallow, shallowTailInOrder_cons] at hpw
            have hpw_split : ((inOrder t₀.toBinaryTree ++ a :: inOrder t₂.toBinaryTree ++
                b :: inOrder t₃.toBinaryTree) ++
                c :: inOrder (embedShallow t₄ tail')).Pairwise (· < ·) := by
              simpa [inOrder_embedShallow, tail', List.append_assoc] using hpw
            have hord3 : Ordered (Tree23.mkNode3 t₀ a t₂ b t₃).toBinaryTree := by
              rw [ordered_iff_inOrder_pairwise]
              simpa [List.append_assoc] using
                (List.pairwise_append.mp hpw_split).1
            have hord_tail : Ordered (embedShallow t₄ tail') := by
              rw [ordered_iff_inOrder_pairwise]
              exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw_split).2.1).2
            obtain ⟨hu0, hus, hin_rec, hlen_rec, hkeys_rec, K_rec, hK_rec_sub, htr_rec⟩ :=
              ih tail'.length hlt_n tail' rfl t₄ ht4 htail'_val (by simp [tail']) hord_tail
            have hn3 : (Tree23.mkNode3 t₀ a t₂ b t₃).ValidAt (r + 1) :=
              Tree23.validAt_mkNode3_of_ordered ht0 ht2 ht3 hord3
            have h1 := topTreeTransform_symm
              (topTreeTransform_unwrap_node3 _ t₀ t₂ t₃ a b hord3)
            have hdisj1 : Disjoint
                (forestElements [t₀.toBinaryTree, .node a .nil .nil, t₂.toBinaryTree,
                  .node b .nil .nil, t₃.toBinaryTree])
                (forestElements (.node c .nil .nil :: t₄.toBinaryTree :: unwrapRight tail')) := by
              refine disjoint_of_pairwise_lt
                (xs := inOrder t₀.toBinaryTree ++ a :: inOrder t₂.toBinaryTree ++
                  b :: inOrder t₃.toBinaryTree)
                (ys := c :: inOrder (embedShallow t₄ tail')) hpw_split ?_ ?_
              · intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
                  or_false] at hx
                simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
              · intro y hy
                simp only [forestElements_cons, Finset.mem_union, elements, Finset.mem_insert,
                  Finset.notMem_empty, or_false] at hy
                rcases hy with rfl | hyt4 | hyt
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (by
                    rw [inOrder_embedShallow]; exact List.mem_append_left _ (mem_inOrder.mpr hyt4))
                · refine List.mem_cons_of_mem _ (by
                    rw [inOrder_embedShallow, ← List.reverse_reverse tail',
                      ← rdigitInOrder_eq_shallowTailInOrder_reverse]
                    have hy' : y ∈ forestElements (unwrapRight tail'.reverse) := by
                      rw [mem_forestElements] at hyt ⊢
                      obtain ⟨u, hu, hyu⟩ := hyt
                      exact ⟨u, (unwrapRight_reverse tail' u).mpr hu, hyu⟩
                    exact List.mem_append_right _
                      ((mem_elements_unwrapRight_iff_mem_rdigitInOrder tail'.reverse y).mp hy'))
            have hdisj2 : Disjoint
                (forestElements [(Tree23.mkNode3 t₀ a t₂ b t₃).toBinaryTree, .node c .nil .nil])
                (forestElements (t₄.toBinaryTree :: unwrapRight tail')) := by
              refine disjoint_of_pairwise_lt
                (xs := inOrder t₀.toBinaryTree ++ a :: inOrder t₂.toBinaryTree ++
                  b :: inOrder t₃.toBinaryTree ++ [c])
                (ys := inOrder (embedShallow t₄ tail'))
                (by simpa [List.append_assoc] using hpw_split) ?_ ?_
              · intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union, Tree23.mkNode3_toBinaryTree,
                  elements,
                  Finset.mem_insert, Finset.notMem_empty, or_false] at hx
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  mem_inOrder]; tauto
              · intro y hy
                simp only [forestElements_cons, Finset.mem_union] at hy
                rcases hy with hyt4 | hyt
                · rw [inOrder_embedShallow]; exact List.mem_append_left _ (mem_inOrder.mpr hyt4)
                · rw [inOrder_embedShallow, ← List.reverse_reverse tail',
                    ← rdigitInOrder_eq_shallowTailInOrder_reverse]
                  have hy' : y ∈ forestElements (unwrapRight tail'.reverse) := by
                    rw [mem_forestElements] at hyt ⊢
                    obtain ⟨u, hu, hyu⟩ := hyt
                    exact ⟨u, (unwrapRight_reverse tail' u).mpr hu, hyu⟩
                  exact List.mem_append_right _
                    ((mem_elements_unwrapRight_iff_mem_rdigitInOrder tail'.reverse y).mp hy')
            have htr1 := topTreeTransform_frame_left h1
              (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> simp [elements])
              (by intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                  · exact ordered_single c
                  · exact htr_rec.1 g hg') hdisj1
            have hK_rec_sub' : K_rec ⊆ forestElements (t₄.toBinaryTree :: unwrapRight tail') := by
              intro x hx
              have hx' : x ∈ rdigitKeys tail' := hK_rec_sub hx
              have hmem : ∀ (ys : List (α × Tree23 α)) (z : α),
                  z ∈ rdigitKeys ys → z ∈ forestElements (unwrapRight ys) := by
                intro ys z hz
                induction ys with
                | nil => simp at hz
                | cons q ys' ihy =>
                  rcases q with ⟨k', s'⟩
                  simp only [rdigitKeys_cons, Finset.mem_insert] at hz
                  simp only [unwrapRight_cons, forestElements_cons,
                    Finset.mem_union, elements, Finset.mem_insert]
                  rcases hz with rfl | hz'
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr (Or.inr (ihy hz'))
              simp only [forestElements_cons, Finset.mem_union]
              exact Or.inr (hmem tail' x hx')
            have htr2 := topTreeTransform_frame_right
              (fun _ hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact hord3
                · exact ordered_single _)
              htr_rec hK_rec_sub' hdisj2
            have htr := topTreeTransform_trans htr1 htr2
            have hpack_eq : packNodes t₀ ((a, t₂) :: (b, t₃) :: (c, t₄) :: tail') =
                (Tree23.mkNode3 t₀ a t₂ b t₃,
                  (c, (packNodes t₄ tail').1) :: (packNodes t₄ tail').2) := by
              simp [tail', packNodes]
            rw [hpack_eq]
            refine ⟨hn3, ?_, ?_, ?_, ?_, {a, b} ∪ K_rec, ?_, ?_⟩
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact hu0
              · exact hus p hp'
            · simp [inOrder_node, hin_rec, List.append_assoc]
            · simp only [List.length_cons] at hlen_rec hn ⊢
              simp only [tail', List.length_cons] at hlen_rec hn ⊢
              omega
            · intro x hx
              simp only [rdigitKeys_cons, Finset.mem_insert] at hx ⊢
              rcases hx with rfl | hx'
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (hkeys_rec hx')))
            · intro x hx
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [rdigitKeys_cons, Finset.mem_insert]
              rcases hx with (rfl | rfl) | hxr
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (hK_rec_sub hxr)))
            · simpa [tail'] using htr

end ChainAndPack

/-! ### Batch push helpers (`pushLeftMany`, `pushRightMany`) -/

section BatchPush

variable {α : Type*}

/-- Push a list of `(Tree23, key)` pairs onto the left end of a rank-`r` finger tree, from right
to left. -/
def pushLeftMany : List (Tree23 α × α) → NEFinger α → NEFinger α × ℕ
  | [], f => (f, 0)
  | (t, a) :: ds, f =>
      let r1 := pushLeftMany ds f
      let r2 := r1.1.pushLeft t a
      (r2.1, r1.2 + r2.2)

/-- Push a list of `(key, Tree23)` pairs onto the right end of a rank-`r` finger tree, from left
to right. -/
def pushRightMany : NEFinger α → List (α × Tree23 α) → NEFinger α × ℕ
  | f, [] => (f, 0)
  | f, (a, t) :: ds =>
      let r1 := f.pushRight a t
      let r2 := pushRightMany r1.1 ds
      (r2.1, r1.2 + r2.2)

theorem pushLeftMany_spec [LinearOrder α] {r : ℕ} (ds : List (Tree23 α × α)) (f : NEFinger α)
    (hds : ∀ p ∈ ds, p.1.ValidAt r) (hf : f.ValidAt r)
    (hpw : (ldigitInOrder ds ++ inOrder f.toBinaryTree).Pairwise (· < ·)) :
    let res := pushLeftMany ds f
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree = ldigitInOrder ds ++ inOrder f.toBinaryTree ∧
    res.2 + 2 * res.1.phi ≤ 2 * f.phi + 3 * ds.length ∧
    res.2 ≤ ds.length * (f.depth + ds.length) ∧
    res.1.depth ≤ f.depth + ds.length ∧
    ∃ K : Finset α, K ⊆ forestElements (unwrapLeft ds ++ [f.toBinaryTree]) ∧
      K.card ≤ 14 * res.2 ∧
      TopTreeTransform (unwrapLeft ds ++ [f.toBinaryTree]) [res.1.toBinaryTree] K := by
  induction ds with
  | nil =>
    exact ⟨hf, rfl, by simp [pushLeftMany], by simp [pushLeftMany], by simp [pushLeftMany],
      ∅, Finset.empty_subset _, by simp, topTreeTransform_refl (by simp [hf.ordered])⟩
  | cons p ds ih =>
    rcases p with ⟨t, a⟩
    have ht : t.ValidAt r := hds (t, a) List.mem_cons_self
    have hds' : ∀ q ∈ ds, q.1.ValidAt r := fun q hq => hds q (List.mem_cons_of_mem _ hq)
    have hpw_split : ((inOrder t.toBinaryTree ++ [a]) ++
        (ldigitInOrder ds ++ inOrder f.toBinaryTree)).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpw
    have hpw_tail : (ldigitInOrder ds ++ inOrder f.toBinaryTree).Pairwise (· < ·) :=
      (List.pairwise_append.mp hpw_split).2.1
    obtain ⟨hf1, hin1, hphi1, hw1, hdep1, K1, hK1sub, hK1card, htr1⟩ := ih hds' hpw_tail
    set f1 := (pushLeftMany ds f).1
    set w1 := (pushLeftMany ds f).2
    have hlt : ∀ x ∈ elements t.toBinaryTree, x < a := by
      intro x hx
      have h1 := (List.pairwise_append.mp hpw_split).1
      exact (List.pairwise_append.mp h1).2.2 x (mem_inOrder.mpr hx) a (List.mem_singleton_self a)
    have hgt : ∀ y ∈ elements f1.toBinaryTree, a < y := by
      intro y hy
      have hy' : y ∈ ldigitInOrder ds ++ inOrder f.toBinaryTree := by
        rw [← hin1]; exact mem_inOrder.mpr hy
      exact (List.pairwise_append.mp hpw_split).2.2 a (by simp) y hy'
    obtain ⟨hf2, hin2, _, hphi2, hw2, hdep2, K2, hK2sub, hK2card, htr2⟩ :=
      NEFinger.pushLeft_spec ht hf1 hlt hgt
    have hdisj : Disjoint (forestElements [t.toBinaryTree, .node a .nil .nil])
        (forestElements (unwrapLeft ds ++ [f.toBinaryTree])) := by
      refine disjoint_of_pairwise_lt hpw_split ?_ ?_
      · intro x hx
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        simp only [List.mem_append, List.mem_singleton, mem_inOrder]; exact hx
      · intro y hy
        rw [forestElements_append, Finset.mem_union,
          mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hy
        rcases hy with hyd | hyf
        · exact List.mem_append_left _ hyd
        · exact List.mem_append_right _ (mem_inOrder.mpr (by simpa using hyf))
    have hframe := topTreeTransform_frame_right (by simp [ht.ordered, ordered_single]) htr1
      hK1sub hdisj
    have htr := topTreeTransform_trans hframe htr2
    have hKsub : K1 ∪ K2 ⊆ forestElements (unwrapLeft ((t, a) :: ds) ++ [f.toBinaryTree]) := by
      refine Finset.union_subset ?_ ?_
      · intro x hx
        simp only [unwrapLeft_cons, List.cons_append, forestElements_cons,
          Finset.mem_union]
        exact Or.inr (Or.inr (hK1sub hx))
      · have hfr := hframe.2.2.2.2.1
        simp only [List.cons_append, List.nil_append] at hfr
        rw [← hfr] at hK2sub
        simpa [List.cons_append] using hK2sub
    refine ⟨hf2, by simp [pushLeftMany, f1, hin2, hin1, List.append_assoc],
      by dsimp only [pushLeftMany]; simp only [List.length_cons]; change w1 + (f1.pushLeft t a).2 +
          2 * (f1.pushLeft t a).1.phi ≤ 2 * f.phi + 3 * (ds.length + 1); omega,
      ?_, by
        dsimp only [pushLeftMany]; simp only [List.length_cons]
        change (f1.pushLeft t a).1.depth ≤ f.depth + (ds.length + 1); omega,
      K1 ∪ K2, hKsub, ?_, by simpa [pushLeftMany, f1, List.cons_append] using htr⟩
    · dsimp only [pushLeftMany]; simp only [List.length_cons]
      change w1 + (f1.pushLeft t a).2 ≤ (ds.length + 1) * (f.depth + (ds.length + 1))
      have hmul : ds.length * (f.depth + ds.length) + (f.depth + ds.length + 1) ≤
          (ds.length + 1) * (f.depth + (ds.length + 1)) := by nlinarith
      omega
    · dsimp only [pushLeftMany]
      change (K1 ∪ K2).card ≤ 14 * (w1 + (f1.pushLeft t a).2)
      calc (K1 ∪ K2).card ≤ K1.card + K2.card := Finset.card_union_le _ _
        _ ≤ 14 * w1 + 14 * (f1.pushLeft t a).2 := Nat.add_le_add hK1card hK2card
        _ = 14 * (w1 + (f1.pushLeft t a).2) := by linarith

theorem pushRightMany_spec [LinearOrder α] {r : ℕ} (f : NEFinger α) (ds : List (α × Tree23 α))
    (hf : f.ValidAt r) (hds : ∀ p ∈ ds, p.2.ValidAt r)
    (hpw : (inOrder f.toBinaryTree ++ shallowTailInOrder ds).Pairwise (· < ·)) :
    let res := pushRightMany f ds
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree = inOrder f.toBinaryTree ++ shallowTailInOrder ds ∧
    res.2 + 2 * res.1.phi ≤ 2 * f.phi + 3 * ds.length ∧
    res.2 ≤ ds.length * (f.depth + ds.length) ∧
    res.1.depth ≤ f.depth + ds.length ∧
    ∃ K : Finset α, K ⊆ forestElements (f.toBinaryTree :: unwrapRight ds) ∧
      K.card ≤ 14 * res.2 ∧
      TopTreeTransform (f.toBinaryTree :: unwrapRight ds) [res.1.toBinaryTree] K := by
  induction ds generalizing f with
  | nil =>
    exact ⟨hf, by simp [pushRightMany], by simp [pushRightMany],
      by simp [pushRightMany], by simp [pushRightMany],
      ∅, Finset.empty_subset _, by simp,
      topTreeTransform_refl (by simp [hf.ordered])⟩
  | cons p ds ih =>
    rcases p with ⟨a, t⟩
    have ht : t.ValidAt r := hds (a, t) List.mem_cons_self
    have hds' : ∀ q ∈ ds, q.2.ValidAt r := fun q hq => hds q (List.mem_cons_of_mem _ hq)
    have hpw_split : ((inOrder f.toBinaryTree ++ a :: inOrder t.toBinaryTree) ++
        shallowTailInOrder ds).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpw
    have hpw_head : (inOrder f.toBinaryTree ++ a :: inOrder t.toBinaryTree).Pairwise (· < ·) :=
      (List.pairwise_append.mp hpw_split).1
    have hlt : ∀ x ∈ elements f.toBinaryTree, x < a := fun x hx =>
      (List.pairwise_append.mp hpw_head).2.2 x (mem_inOrder.mpr hx) a List.mem_cons_self
    have hgt : ∀ y ∈ elements t.toBinaryTree, a < y := fun y hy =>
      (List.pairwise_cons.mp (List.pairwise_append.mp hpw_head).2.1).1 y (mem_inOrder.mpr hy)
    obtain ⟨hf1, hin1, _, hphi1, hw1, hdep1, K1, hK1sub, hK1card, htr1⟩ :=
      NEFinger.pushRight_spec hf ht hlt hgt
    set f1 := (f.pushRight a t).1
    set w1 := (f.pushRight a t).2
    have hpw_rec : (inOrder f1.toBinaryTree ++ shallowTailInOrder ds).Pairwise (· < ·) := by
      rwa [hin1]
    obtain ⟨hf2, hin2, hphi2, hw2, hdep2, K2, hK2sub, hK2card, htr2⟩ := ih f1 hf1 hds' hpw_rec
    have hdisj : Disjoint (forestElements [f.toBinaryTree, .node a .nil .nil, t.toBinaryTree])
        (forestElements (unwrapRight ds)) := by
      refine disjoint_of_pairwise_lt hpw_split ?_ ?_
      · intro x hx
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
      · intro y hy
        rw [← List.reverse_reverse ds, ← rdigitInOrder_eq_shallowTailInOrder_reverse]
        have hy' : y ∈ forestElements (unwrapRight ds.reverse) := by
          rw [mem_forestElements] at hy ⊢
          obtain ⟨u, hu, hyu⟩ := hy
          exact ⟨u, (unwrapRight_reverse ds u).mpr hu, hyu⟩
        exact (mem_elements_unwrapRight_iff_mem_rdigitInOrder ds.reverse y).mp hy'
    have hframe := topTreeTransform_frame_left htr1 hK1sub
      (fun g hg => htr2.1 g (List.mem_cons_of_mem _ hg)) hdisj
    have htr := topTreeTransform_trans hframe htr2
    have hKsub : K1 ∪ K2 ⊆ forestElements (f.toBinaryTree :: unwrapRight ((a, t) :: ds)) := by
      refine Finset.union_subset ?_ ?_
      · intro x hx
        have hx' := hK1sub hx
        simp only [unwrapRight_cons, forestElements_cons, forestElements_nil,
          Finset.union_empty, Finset.mem_union] at hx' ⊢
        tauto
      · have hfr := hframe.2.2.2.2.1
        simp only [List.cons_append, List.nil_append] at hfr
        rw [← hfr] at hK2sub
        simpa using hK2sub
    refine ⟨hf2, by simp [pushRightMany, f1, hin2, hin1, List.append_assoc],
      by dsimp only [pushRightMany]; simp only [List.length_cons]
         change w1 + (pushRightMany f1 ds).2 + 2 * (pushRightMany f1 ds).1.phi ≤
           2 * f.phi + 3 * (ds.length + 1); omega,
      ?_, by dsimp only [pushRightMany]; simp only [List.length_cons]
             change (pushRightMany f1 ds).1.depth ≤ f.depth + (ds.length + 1); omega,
      K1 ∪ K2, hKsub, ?_, by simpa [pushRightMany, f1] using htr⟩
    · dsimp only [pushRightMany]; simp only [List.length_cons]
      change w1 + (pushRightMany f1 ds).2 ≤ (ds.length + 1) * (f.depth + (ds.length + 1))
      have hle : ds.length * (f1.depth + ds.length) ≤ ds.length * ((f.depth + 1) + ds.length) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : (f.depth + 1) + ds.length * ((f.depth + 1) + ds.length) ≤
          (ds.length + 1) * (f.depth + (ds.length + 1)) := by nlinarith
      omega
    · dsimp only [pushRightMany]
      change (K1 ∪ K2).card ≤ 14 * (w1 + (pushRightMany f1 ds).2)
      calc (K1 ∪ K2).card ≤ K1.card + K2.card := Finset.card_union_le _ _
        _ ≤ 14 * w1 + 14 * (pushRightMany f1 ds).2 := Nat.add_le_add hK1card hK2card
        _ = 14 * (w1 + (pushRightMany f1 ds).2) := by linarith

end BatchPush

/-! ### `app3` and rank-0 `join` -/

section JoinOps

variable {α : Type*}

/-- Rank-`r` concatenation of two finger trees `f₁` and `f₂` separated by a non-empty middle chain
`a₀ :: ldigitInOrder ts` (`ts.length ≤ 5`), returning `(result, steps)`. -/
def NEFinger.app3 : NEFinger α → α → List (Tree23 α × α) → NEFinger α → NEFinger α × ℕ
  | .shallow _ h tail, a₀, ts, f₂ =>
      let res := pushLeftMany (chainToLeft h tail a₀ ++ ts) f₂
      (res.1, res.2 + 1)
  | f₁, a₀, ts, .shallow _ h tail =>
      let mid := chainFromLeft a₀ ts
      let res := pushRightMany f₁ (mid.1 ++ (mid.2, h) :: tail)
      (res.1, res.2 + 1)
  | .deep _ l₁ m₁ r₁, a₀, ts, .deep _ l₂ m₂ r₂ =>
      match r₁.reverse with
      | (p₁, u₁) :: r₁_tail =>
          let mid := chainFromLeft a₀ (ts ++ l₂)
          let packed := packNodes u₁ (r₁_tail ++ mid.1)
          let ts' := chainToLeft packed.1 packed.2 mid.2
          let recRes := NEFinger.app3 m₁ p₁ ts' m₂
          (NEFinger.mkDeep l₁ recRes.1 r₂, recRes.2 + 1)
      | [] =>
          let res := pushLeftMany (ts ++ l₂) m₂
          (res.1, res.2 + 1)

/-- Left-shallow case of `NEFinger.app3_spec`. -/
private theorem app3_shallow_left [LinearOrder α] {r : ℕ} (sz₁ : ℕ) (h₁ : Tree23 α)
    (tail₁ : List (α × Tree23 α)) (a₀ : α) (ts : List (Tree23 α × α)) (f₂ : NEFinger α)
    (hf₁ : (NEFinger.shallow sz₁ h₁ tail₁).ValidAt r) (hts : ∀ p ∈ ts, p.1.ValidAt r)
    (hts5 : ts.length ≤ 5) (hf₂ : f₂.ValidAt r)
    (hpw : (inOrder (NEFinger.shallow sz₁ h₁ tail₁).toBinaryTree ++ a₀ :: ldigitInOrder ts ++
      inOrder f₂.toBinaryTree).Pairwise (· < ·)) :
    let res := NEFinger.app3 (NEFinger.shallow sz₁ h₁ tail₁) a₀ ts f₂
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree =
      inOrder (NEFinger.shallow sz₁ h₁ tail₁).toBinaryTree ++ a₀ :: ldigitInOrder ts ++
        inOrder f₂.toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤
      2 * (NEFinger.shallow sz₁ h₁ tail₁).phi + 2 * f₂.phi + 49 +
        min (NEFinger.shallow sz₁ h₁ tail₁).depth f₂.depth ∧
    res.2 ≤ 17 * (max (NEFinger.shallow sz₁ h₁ tail₁).depth f₂.depth + 17) ∧
    ∃ K : Finset α,
      K ⊆ forestElements ([(NEFinger.shallow sz₁ h₁ tail₁).toBinaryTree, .node a₀ .nil .nil] ++
        unwrapLeft ts ++ [f₂.toBinaryTree]) ∧
      K.card ≤ 26 * res.2 ∧
      TopTreeTransform ([(NEFinger.shallow sz₁ h₁ tail₁).toBinaryTree, .node a₀ .nil .nil] ++
        unwrapLeft ts ++ [f₂.toBinaryTree]) [res.1.toBinaryTree] K := by
  obtain ⟨hh₁, htl₁, hlen₁, _, hord₁⟩ := hf₁
  set xs := chainToLeft h₁ tail₁ a₀ ++ ts
  have hxs_len : xs.length ≤ 16 := by
    simp only [xs, List.length_append, chainToLeft_length]; omega
  have hxs_val : ∀ p ∈ xs, p.1.ValidAt r := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact chainToLeft_validAt a₀ hh₁ htl₁ p hp1
    · exact hts p hp2
  have hldigit_append : ∀ (l₁ l₂ : List (Tree23 α × α)),
      ldigitInOrder (l₁ ++ l₂) = ldigitInOrder l₁ ++ ldigitInOrder l₂ := by
    intro l₁ l₂; induction l₁ with
    | nil => rfl
    | cons p l₁ ih => rcases p with ⟨t, k⟩; simp [ih, List.append_assoc]
  have hxs_in : ldigitInOrder xs = inOrder (embedShallow h₁ tail₁) ++ a₀ :: ldigitInOrder ts := by
    simp [xs, hldigit_append, chainToLeft_inOrder, List.append_assoc]
  have hpw_xs : (ldigitInOrder xs ++ inOrder f₂.toBinaryTree).Pairwise (· < ·) := by
    rwa [hxs_in]
  obtain ⟨hres_val, hres_in, hres_phi, hres_w, _, K_push, hKpush_sub, hKpush_card, htr_push⟩ :=
    pushLeftMany_spec xs f₂ hxs_val hf₂ hpw_xs
  obtain ⟨hU1, hU1sub⟩ := topTreeTransform_unwrap_embedShallow h₁ tail₁ hord₁
  have hdisj1 : Disjoint (forestElements [embedShallow h₁ tail₁])
      (forestElements ([.node a₀ .nil .nil] ++ unwrapLeft ts ++ [f₂.toBinaryTree])) := by
    refine disjoint_of_pairwise_lt (xs := inOrder (embedShallow h₁ tail₁))
      (ys := a₀ :: ldigitInOrder ts ++ inOrder f₂.toBinaryTree)
      (by simpa [List.append_assoc] using hpw)
      (fun x hx => mem_inOrder.mpr (by simpa using hx)) ?_
    intro y hy
    simp only [forestElements_append, forestElements_cons, forestElements_nil,
      Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
      or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hy
    simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
  have hunwrap_append : ∀ (l₁ l₂ : List (Tree23 α × α)),
      unwrapLeft (l₁ ++ l₂) = unwrapLeft l₁ ++ unwrapLeft l₂ := by
    intro l₁ l₂; induction l₁ with
    | nil => rfl
    | cons q l₁ ih => rcases q with ⟨t, k⟩; simp [ih]
  have hLHS := topTreeTransform_frame_left hU1
    (by simpa [forestElements_cons, forestElements_nil] using hU1sub)
    (fun g hg => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | htsg) | rfl
      · exact ordered_single a₀
      · exact htr_push.1 g (by
          simp only [xs, List.mem_append, hunwrap_append]
          exact Or.inl (Or.inr htsg))
      · exact hf₂.ordered) hdisj1
  have hPerm : TopTreeTransform
      ((h₁.toBinaryTree :: unwrapRight tail₁) ++
        ([.node a₀ .nil .nil] ++ unwrapLeft ts ++ [f₂.toBinaryTree]))
      (unwrapLeft xs ++ [f₂.toBinaryTree]) ∅ := by
    refine topTreeTransform_of_nonNil_eq hLHS.2.1 htr_push.1 ?_
    ext u
    simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, xs, hunwrap_append]
    have hct := chainToLeft_unwrap h₁ tail₁ a₀ u
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hct
    grind
  have htr := topTreeTransform_trans (topTreeTransform_trans hLHS hPerm) htr_push
  have hK_eq : rdigitKeys tail₁ ∪ ∅ ∪ K_push = rdigitKeys tail₁ ∪ K_push := by simp
  rw [hK_eq] at htr
  have hK_sub : rdigitKeys tail₁ ∪ K_push ⊆
      forestElements ([embedShallow h₁ tail₁, .node a₀ .nil .nil] ++ unwrapLeft ts ++
        [f₂.toBinaryTree]) := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      simp only [forestElements_append, forestElements_cons, forestElements_nil,
        Finset.union_empty, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (hU1sub hx)))
    · rw [← hPerm.2.2.2.2.1, ← hLHS.2.2.2.2.1] at hKpush_sub
      simpa [List.cons_append] using hKpush_sub
  have hK_card : (rdigitKeys tail₁ ∪ K_push).card ≤ 26 * ((pushLeftMany xs f₂).2 + 1) := by
    have c1 := card_rdigitKeys_le tail₁
    have c2 := Finset.card_union_le (rdigitKeys tail₁) K_push
    omega
  refine ⟨hres_val, by simpa [NEFinger.app3, xs, hxs_in] using hres_in,
    by simp [NEFinger.app3], ?_, ?_, rdigitKeys tail₁ ∪ K_push, hK_sub, hK_card,
    by simpa [NEFinger.app3, xs] using htr⟩
  · dsimp only [NEFinger.app3]
    change ((pushLeftMany xs f₂).2 + 1) + 2 * (pushLeftMany xs f₂).1.phi ≤
      2 * 0 + 2 * f₂.phi + 49 + min 0 f₂.depth
    omega
  · dsimp only [NEFinger.app3]
    change (pushLeftMany xs f₂).2 + 1 ≤ 17 * (max 0 f₂.depth + 17)
    have h1 : xs.length * (f₂.depth + xs.length) ≤ 16 * (f₂.depth + 16) :=
      Nat.mul_le_mul hxs_len (Nat.add_le_add_left hxs_len _)
    have h2 : f₂.depth ≤ max 0 f₂.depth := le_max_right _ _
    omega

/-- Right-shallow case of `NEFinger.app3_spec`. -/
private theorem app3_shallow_right [LinearOrder α] {r : ℕ} (sz₁ : ℕ) (l₁ : List (Tree23 α × α))
    (m₁ : NEFinger α) (r₁ : List (α × Tree23 α)) (a₀ : α) (ts : List (Tree23 α × α))
    (sz₂ : ℕ) (h₂ : Tree23 α) (tail₂ : List (α × Tree23 α))
    (hf₁ : (NEFinger.deep sz₁ l₁ m₁ r₁).ValidAt r) (hts : ∀ p ∈ ts, p.1.ValidAt r)
    (hts5 : ts.length ≤ 5) (hf₂ : (NEFinger.shallow sz₂ h₂ tail₂).ValidAt r)
    (hpw : (inOrder (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree ++ a₀ :: ldigitInOrder ts ++
      inOrder (NEFinger.shallow sz₂ h₂ tail₂).toBinaryTree).Pairwise (· < ·)) :
    let f₁ := NEFinger.deep sz₁ l₁ m₁ r₁
    let f₂ := NEFinger.shallow sz₂ h₂ tail₂
    let res := NEFinger.app3 f₁ a₀ ts f₂
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree =
      inOrder f₁.toBinaryTree ++ a₀ :: ldigitInOrder ts ++ inOrder f₂.toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * f₁.phi + 2 * f₂.phi + 49 + min f₁.depth f₂.depth ∧
    res.2 ≤ 17 * (max f₁.depth f₂.depth + 17) ∧
    ∃ K : Finset α,
      K ⊆ forestElements ([f₁.toBinaryTree, .node a₀ .nil .nil] ++ unwrapLeft ts ++
        [f₂.toBinaryTree]) ∧
      K.card ≤ 26 * res.2 ∧
      TopTreeTransform ([f₁.toBinaryTree, .node a₀ .nil .nil] ++ unwrapLeft ts ++
        [f₂.toBinaryTree]) [res.1.toBinaryTree] K := by
  obtain ⟨hh₂, htl₂, hlen₂, _, hord₂⟩ := hf₂
  set mid := chainFromLeft a₀ ts
  set ys := mid.1 ++ (mid.2, h₂) :: tail₂
  have hys_len : ys.length ≤ 16 := by
    simp only [ys, mid, List.length_append, List.length_cons, chainFromLeft_length]; omega
  have hys_val : ∀ p ∈ ys, p.2.ValidAt r := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact chainFromLeft_validAt a₀ hts p hp1
    · rcases List.mem_cons.mp hp2 with rfl | hp3
      · exact hh₂
      · exact htl₂ p hp3
  have hys_in : shallowTailInOrder ys =
      a₀ :: ldigitInOrder ts ++ inOrder (embedShallow h₂ tail₂) := by
    simp only [ys, mid, shallowTailInOrder_append,
      shallowTailInOrder_cons, inOrder_embedShallow]
    have hc := chainFromLeft_inOrder a₀ ts
    have h1 : shallowTailInOrder (chainFromLeft a₀ ts).1 ++
        (chainFromLeft a₀ ts).2 :: (inOrder h₂.toBinaryTree ++ shallowTailInOrder tail₂) =
        (shallowTailInOrder (chainFromLeft a₀ ts).1 ++ [(chainFromLeft a₀ ts).2]) ++
          (inOrder h₂.toBinaryTree ++ shallowTailInOrder tail₂) := by simp [List.append_assoc]
    rw [h1, hc]
  have hpw_ys : (inOrder (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree ++
      shallowTailInOrder ys).Pairwise (· < ·) := by
    simpa [hys_in, List.append_assoc] using hpw
  obtain ⟨hres_val, hres_in, hres_phi, hres_w, _, K_push, hKpush_sub, hKpush_card, htr_push⟩ :=
    pushRightMany_spec (NEFinger.deep sz₁ l₁ m₁ r₁) ys hf₁ hys_val hpw_ys
  obtain ⟨hU2, hU2sub⟩ := topTreeTransform_unwrap_embedShallow h₂ tail₂ hord₂
  have hdisj2 : Disjoint
      (forestElements ([(NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree, .node a₀ .nil .nil] ++
        unwrapLeft ts))
      (forestElements [embedShallow h₂ tail₂]) := by
    refine disjoint_of_pairwise_lt
      (xs := inOrder (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree ++ a₀ :: ldigitInOrder ts)
      (ys := inOrder (embedShallow h₂ tail₂)) hpw ?_
      (fun y hy => mem_inOrder.mpr (by simpa using hy))
    intro x hx
    simp only [forestElements_append, forestElements_cons, forestElements_nil,
      Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
      or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
    simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
  have hLHS := topTreeTransform_frame_right (fun g hg => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | htsg
    · exact hf₁.ordered
    · exact ordered_single a₀
    · have hcf := chainFromLeft_unwrap a₀ ts g
      have hg' : g ∈ unwrapRight mid.1 ++ [.node mid.2 .nil .nil] :=
        hcf.mpr (List.mem_cons_of_mem _ htsg)
      exact htr_push.1 g (by
        simp only [ys, List.mem_cons, unwrapRight_append, unwrapRight_cons,
          List.mem_append]
        simp only [List.mem_append, List.mem_singleton] at hg'
        tauto))
    hU2 (by simpa [forestElements_cons, forestElements_nil] using hU2sub) hdisj2
  have hPerm : TopTreeTransform
      (([(NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree, .node a₀ .nil .nil] ++ unwrapLeft ts) ++
        (h₂.toBinaryTree :: unwrapRight tail₂))
      ((NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree :: unwrapRight ys) ∅ := by
    refine topTreeTransform_of_nonNil_eq hLHS.2.1 htr_push.1 ?_
    ext u
    simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, ys, unwrapRight_append, unwrapRight_cons]
    have hcf := chainFromLeft_unwrap a₀ ts u
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcf
    grind
  have htr := topTreeTransform_trans (topTreeTransform_trans hLHS hPerm) htr_push
  have hK_eq : rdigitKeys tail₂ ∪ ∅ ∪ K_push = rdigitKeys tail₂ ∪ K_push := by simp
  rw [hK_eq] at htr
  have hK_sub : rdigitKeys tail₂ ∪ K_push ⊆
      forestElements ([(NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree, .node a₀ .nil .nil] ++
        unwrapLeft ts ++ [embedShallow h₂ tail₂]) := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      simp only [forestElements_append, forestElements_cons, forestElements_nil,
        Finset.union_empty, Finset.mem_union]
      exact Or.inr (hU2sub hx)
    · rw [← hPerm.2.2.2.2.1, ← hLHS.2.2.2.2.1] at hKpush_sub
      exact hKpush_sub
  have hK_card : (rdigitKeys tail₂ ∪ K_push).card ≤
      26 * ((pushRightMany (NEFinger.deep sz₁ l₁ m₁ r₁) ys).2 + 1) := by
    have c1 := card_rdigitKeys_le tail₂
    have c2 := Finset.card_union_le (rdigitKeys tail₂) K_push
    omega
  refine ⟨hres_val, by simpa [NEFinger.app3, ys, mid, hys_in, List.append_assoc] using hres_in,
    by simp [NEFinger.app3], ?_, ?_,
    rdigitKeys tail₂ ∪ K_push, hK_sub, hK_card,
    by simpa [NEFinger.app3, ys, mid] using htr⟩
  · dsimp only [NEFinger.app3]
    change ((pushRightMany (NEFinger.deep sz₁ l₁ m₁ r₁) ys).2 + 1) +
        2 * (pushRightMany (NEFinger.deep sz₁ l₁ m₁ r₁) ys).1.phi ≤
      2 * (digitPhi l₁.length + m₁.phi + digitPhi r₁.length) + 2 * 0 + 49 +
        min (m₁.depth + 1) 0
    simp only [NEFinger.phi_deep] at hres_phi
    omega
  · dsimp only [NEFinger.app3]
    change (pushRightMany (NEFinger.deep sz₁ l₁ m₁ r₁) ys).2 + 1 ≤
      17 * (max (m₁.depth + 1) 0 + 17)
    have h1 : ys.length * ((m₁.depth + 1) + ys.length) ≤ 16 * ((m₁.depth + 1) + 16) :=
      Nat.mul_le_mul hys_len (Nat.add_le_add_left hys_len _)
    have h2 : m₁.depth + 1 ≤ max (m₁.depth + 1) 0 := le_max_left _ _
    simp only [NEFinger.depth_deep] at hres_w
    omega

/-- Full specification of `NEFinger.app3`: validity, exact in-order concatenation, amortized work
`w + 2 Φ' ≤ 2 Φ₁ + 2 Φ₂ + 49 + min d₁ d₂`, worst-case work/span
`≤ 17 * (max d₁ d₂ + 17)`, and `TopTreeTransform` witness with `K.card ≤ 26 * w`. -/
theorem NEFinger.app3_spec [LinearOrder α] {r : ℕ} (f₁ : NEFinger α) (a₀ : α)
    (ts : List (Tree23 α × α)) (f₂ : NEFinger α)
    (hf₁ : f₁.ValidAt r) (hts : ∀ p ∈ ts, p.1.ValidAt r) (hts5 : ts.length ≤ 5)
    (hf₂ : f₂.ValidAt r)
    (hpw : (inOrder f₁.toBinaryTree ++ a₀ :: ldigitInOrder ts ++
      inOrder f₂.toBinaryTree).Pairwise (· < ·)) :
    let res := NEFinger.app3 f₁ a₀ ts f₂
    res.1.ValidAt r ∧
    inOrder res.1.toBinaryTree =
      inOrder f₁.toBinaryTree ++ a₀ :: ldigitInOrder ts ++ inOrder f₂.toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * f₁.phi + 2 * f₂.phi + 49 + min f₁.depth f₂.depth ∧
    res.2 ≤ 17 * (max f₁.depth f₂.depth + 17) ∧
    ∃ K : Finset α,
      K ⊆ forestElements ([f₁.toBinaryTree, .node a₀ .nil .nil] ++ unwrapLeft ts ++
        [f₂.toBinaryTree]) ∧
      K.card ≤ 26 * res.2 ∧
      TopTreeTransform ([f₁.toBinaryTree, .node a₀ .nil .nil] ++ unwrapLeft ts ++
        [f₂.toBinaryTree]) [res.1.toBinaryTree] K := by
  induction f₁ generalizing r a₀ ts f₂ with
  | shallow sz₁ h₁ tail₁ =>
    exact app3_shallow_left sz₁ h₁ tail₁ a₀ ts f₂ hf₁ hts hts5 hf₂ hpw
  | deep sz₁ l₁ m₁ r₁ ih =>
    cases f₂ with
    | shallow sz₂ h₂ tail₂ =>
      exact app3_shallow_right sz₁ l₁ m₁ r₁ a₀ ts sz₂ h₂ tail₂ hf₁ hts hts5 hf₂ hpw
    | deep sz₂ l₂ m₂ r₂ =>
      obtain ⟨hl₁, hr₁, hl₁_ge, hl₁_le, hr₁_ge, hr₁_le, hm₁, _, hord₁⟩ := hf₁
      obtain ⟨hl₂, hr₂, hl₂_ge, hl₂_le, hr₂_ge, hr₂_le, hm₂, _, hord₂⟩ := hf₂
      have hr₁_ne : r₁.reverse ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_reverse, List.length_nil] at this; omega
      cases hr₁_rev : r₁.reverse with
      | nil => exact (hr₁_ne hr₁_rev).elim
      | cons p r₁_tail =>
        rcases p with ⟨p₁, u₁⟩
        set mid := chainFromLeft a₀ (ts ++ l₂)
        set rest := r₁_tail ++ mid.1
        set packed := packNodes u₁ rest
        set ts' := chainToLeft packed.1 packed.2 mid.2
        have hldigit_append : ∀ (a b : List (Tree23 α × α)),
            ldigitInOrder (a ++ b) = ldigitInOrder a ++ ldigitInOrder b := by
          intro a b; induction a with
          | nil => rfl
          | cons q a ih => rcases q with ⟨t, k⟩; simp [ih, List.append_assoc]
        have hmid_in : p₁ :: (inOrder (embedShallow u₁ rest) ++ [mid.2]) =
            rdigitInOrder r₁ ++ a₀ :: ldigitInOrder ts ++ ldigitInOrder l₂ := by
          rw [rdigitInOrder_eq_shallowTailInOrder_reverse, hr₁_rev]
          simp only [rest, mid, inOrder_embedShallow,
            shallowTailInOrder_cons, shallowTailInOrder_append, List.append_assoc,
            chainFromLeft_inOrder, hldigit_append]
          simp [List.append_assoc]
        have hpw_big : (ldigitInOrder l₁ ++
            (inOrder m₁.toBinaryTree ++ p₁ :: inOrder (embedShallow u₁ rest) ++
              mid.2 :: inOrder m₂.toBinaryTree) ++ rdigitInOrder r₂).Pairwise (· < ·) := by
          have h1 : inOrder (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree ++ a₀ :: ldigitInOrder ts ++
              inOrder (NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree =
              ldigitInOrder l₁ ++
                (inOrder m₁.toBinaryTree ++ p₁ :: inOrder (embedShallow u₁ rest) ++
                  mid.2 :: inOrder m₂.toBinaryTree) ++ rdigitInOrder r₂ := by
            simp only [NEFinger.toBinaryTree_deep,
              inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
            congr 1; congr 1
            have h2 : rdigitInOrder r₁ ++ a₀ :: (ldigitInOrder ts ++ ldigitInOrder l₂) =
                p₁ :: (inOrder (embedShallow u₁ rest) ++ [mid.2]) := by
              simpa [List.append_assoc] using hmid_in.symm
            calc rdigitInOrder r₁ ++ a₀ :: (ldigitInOrder ts ++ (ldigitInOrder l₂ ++
                  (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂)))
                = (rdigitInOrder r₁ ++ a₀ :: (ldigitInOrder ts ++ ldigitInOrder l₂)) ++
                  (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂) := by simp [List.append_assoc]
              _ = (p₁ :: (inOrder (embedShallow u₁ rest) ++ [mid.2])) ++
                  (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂) := by rw [h2]
              _ = p₁ :: (inOrder (embedShallow u₁ rest) ++
                  mid.2 :: (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂)) := by
                  simp [List.append_assoc]
          rwa [← h1]
        have hord_rest : Ordered (embedShallow u₁ rest) := by
          rw [ordered_iff_inOrder_pairwise]
          have h1 := (List.pairwise_append.mp (List.pairwise_append.mp hpw_big).1).2.1
          have h2 := (List.pairwise_append.mp (List.pairwise_append.mp h1).1).2.1
          exact (List.pairwise_cons.mp h2).2
        have hu1_val : u₁.ValidAt r := hr₁ (p₁, u₁) (by
          have : (p₁, u₁) ∈ r₁.reverse := by rw [hr₁_rev]; exact List.mem_cons_self
          exact List.mem_reverse.mp this)
        have hrest_val : ∀ q ∈ rest, q.2.ValidAt r := by
          intro q hq
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact hr₁ q (List.mem_reverse.mp (by rw [hr₁_rev]; exact List.mem_cons_of_mem _ hq1))
          · exact chainFromLeft_validAt a₀ (fun x hx =>
              (List.mem_append.mp hx).elim (hts x) (hl₂ x)) q hq2
        have hrest_len_ge : 1 ≤ rest.length := by
          simp only [rest, mid, List.length_append, chainFromLeft_length]; omega
        have hrest_len_le : rest.length ≤ 14 := by
          have h1 : r₁_tail.length + 1 = r₁.length := by
            have := congrArg List.length hr₁_rev; simp at this; omega
          simp only [rest, mid, List.length_append, chainFromLeft_length]; omega
        obtain ⟨hp1, hp2, hpack_in, hpack_len, hpack_keys, K_pack, hKpack_sub, htr_pack⟩ :=
          packNodes_spec rest u₁ hu1_val hrest_val hrest_len_ge hord_rest
        have hts'_val : ∀ q ∈ ts', q.1.ValidAt (r + 1) :=
          chainToLeft_validAt mid.2 hp1 hp2
        have hts'_len : ts'.length ≤ 5 := by
          simp only [ts', packed, chainToLeft_length]; omega
        have hts'_in : p₁ :: ldigitInOrder ts' =
            rdigitInOrder r₁ ++ a₀ :: ldigitInOrder ts ++ ldigitInOrder l₂ := by
          rw [← hmid_in]; simp [ts', packed, chainToLeft_inOrder, hpack_in]
        have hpw_rec : (inOrder m₁.toBinaryTree ++ p₁ :: ldigitInOrder ts' ++
            inOrder m₂.toBinaryTree).Pairwise (· < ·) := by
          have h1 := (List.pairwise_append.mp (List.pairwise_append.mp hpw_big).1).2.1
          have heq : inOrder m₁.toBinaryTree ++ p₁ :: ldigitInOrder ts' ++
              inOrder m₂.toBinaryTree =
              inOrder m₁.toBinaryTree ++ p₁ :: inOrder (embedShallow u₁ rest) ++
                mid.2 :: inOrder m₂.toBinaryTree := by
            simp [ts', packed, chainToLeft_inOrder, hpack_in, List.append_assoc]
          rwa [heq]
        obtain ⟨hrec_val, hrec_in, hrec_pos, hrec_phi, hrec_w, K_rec, hKrec_sub, hKrec_card,
          htr_rec⟩ := ih p₁ ts' m₂ hm₁ hts'_val hts'_len hm₂ hpw_rec
        set m' := (NEFinger.app3 m₁ p₁ ts' m₂).1
        set w := (NEFinger.app3 m₁ p₁ ts' m₂).2
        set f' := NEFinger.mkDeep l₁ m' r₂
        have hin : inOrder f'.toBinaryTree =
            inOrder (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree ++ a₀ :: ldigitInOrder ts ++
            inOrder (NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree := by
          simp only [f', NEFinger.mkDeep_toBinaryTree,
            NEFinger.toBinaryTree_deep, inOrder_embedLeft, inOrder_embedRight, hrec_in,
            List.append_assoc]
          congr 1; congr 1
          calc p₁ :: (ldigitInOrder ts' ++ (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂))
              = (p₁ :: ldigitInOrder ts') ++ (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂) := by
                simp
            _ = (rdigitInOrder r₁ ++ a₀ :: ldigitInOrder ts ++ ldigitInOrder l₂) ++
                (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂) := by rw [hts'_in]
            _ = rdigitInOrder r₁ ++ a₀ :: (ldigitInOrder ts ++
                (ldigitInOrder l₂ ++ (inOrder m₂.toBinaryTree ++ rdigitInOrder r₂))) := by
                simp [List.append_assoc]
        have hord_f' : Ordered f'.toBinaryTree :=
          ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
        have hf'_val : f'.ValidAt r :=
          ⟨hl₁, hr₂, hl₁_ge, hl₁_le, hr₂_ge, hr₂_le, hrec_val, rfl, hord_f'⟩
        -- Build `TopTreeTransform` via `topTreeTransform_replace_subforest`!
        obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l₁ r₁ m₁.toBinaryTree hord₁
        obtain ⟨hD2, hD2sub⟩ := topTreeTransform_unwrap_deep l₂ r₂ m₂.toBinaryTree hord₂
        have hdisj_12 : Disjoint
            (forestElements [(NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree])
            (forestElements ([.node a₀ .nil .nil] ++ unwrapLeft ts ++
              [(NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree])) := by
          refine disjoint_of_pairwise_lt
            (xs := inOrder (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree)
            (ys := a₀ :: ldigitInOrder ts ++ inOrder (NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree)
            (by simpa [List.append_assoc] using hpw)
            (fun x hx => mem_inOrder.mpr (by simpa using hx)) ?_
          intro y hy
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hy
          simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
        have hdisj_mid2 : Disjoint
            (forestElements ((unwrapLeft l₁ ++ [m₁.toBinaryTree] ++ unwrapRight r₁) ++
              [.node a₀ .nil .nil] ++ unwrapLeft ts))
            (forestElements [(NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree]) := by
          have heq1 : forestElements (unwrapLeft l₁ ++ [m₁.toBinaryTree] ++ unwrapRight r₁) =
              elements (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree := by
            simpa [forestElements_cons, forestElements_nil] using
              hD1.2.2.2.2.1.symm
          refine disjoint_of_pairwise_lt
            (xs := inOrder (NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree ++ a₀ :: ldigitInOrder ts)
            (ys := inOrder (NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree) hpw ?_
            (fun y hy => mem_inOrder.mpr (by simpa using hy))
          intro x hx
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, heq1, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
          simp only [List.mem_append, List.mem_cons, mem_inOrder]; tauto
        have hUnw1 := topTreeTransform_frame_left hD1
          (by simpa [forestElements_cons, forestElements_nil] using hD1sub)
          (fun g hg => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with (rfl | htsg) | rfl
            · exact ordered_single a₀
            · have hcf := chainFromLeft_unwrap a₀ (ts ++ l₂) g
              have htsl2 : ∀ (a b : List (Tree23 α × α)),
                  unwrapLeft (a ++ b) = unwrapLeft a ++ unwrapLeft b := by
                intro a b; induction a with
                | nil => rfl
                | cons q a ih => rcases q with ⟨t, k⟩; simp [ih]
              have hg' : g ∈ unwrapRight mid.1 ++ [.node mid.2 .nil .nil] :=
                hcf.mpr (List.mem_cons_of_mem _ (by rw [htsl2]; exact List.mem_append_left _ htsg))
              rcases List.mem_append.mp hg' with hg1 | hg2
              · exact htr_pack.1 g (List.mem_cons_of_mem _ (by
                  rw [unwrapRight_append]; exact List.mem_append_right _ hg1))
              · simp only [List.mem_singleton] at hg2; subst hg2; exact ordered_single _
            · exact hord₂) hdisj_12
        have hUnw2 := topTreeTransform_frame_right
          (fun g hg => hUnw1.2.1 g (by
            simp only [List.mem_append, List.mem_cons] at hg ⊢; tauto))
          hD2 (by simpa [forestElements_cons, forestElements_nil] using hD2sub) hdisj_mid2
        have hUnw := topTreeTransform_trans (by simpa [List.append_assoc] using hUnw1)
          (by simpa [List.append_assoc] using hUnw2)
        -- Reorder unwrapped forest to `(u₁ :: unwrapRight rest) ++ restFixed`, apply `htr_pack`!
        set G := unwrapLeft l₁ ++ unwrapRight r₂
        set fixedMid := [m₁.toBinaryTree, .node p₁ .nil .nil, .node mid.2 .nil .nil,
          m₂.toBinaryTree] ++ G
        have hunwrap_append : ∀ (a b : List (Tree23 α × α)),
            unwrapLeft (a ++ b) = unwrapLeft a ++ unwrapLeft b := by
          intro a b; induction a with
          | nil => rfl
          | cons q a ih => rcases q with ⟨t, k⟩; simp [ih]
        have hPerm0 : TopTreeTransform
            (unwrapLeft l₁ ++ [m₁.toBinaryTree] ++ unwrapRight r₁ ++
              [.node a₀ .nil .nil] ++ unwrapLeft ts ++
              (unwrapLeft l₂ ++ [m₂.toBinaryTree] ++ unwrapRight r₂))
            ((u₁.toBinaryTree :: unwrapRight rest) ++ fixedMid) ∅ := by
          refine topTreeTransform_of_nonNil_eq (by simpa [List.append_assoc] using hUnw.2.1) ?_ ?_
          · intro u hu
            have hmem : u ∈ unwrapLeft l₁ ++ [m₁.toBinaryTree] ++ unwrapRight r₁ ++
                [.node a₀ .nil .nil] ++ unwrapLeft ts ++
                (unwrapLeft l₂ ++ [m₂.toBinaryTree] ++ unwrapRight r₂) := by
              have hr1 := unwrapRight_reverse r₁ u
              rw [hr₁_rev, unwrapRight_cons] at hr1
              have hcf := chainFromLeft_unwrap a₀ (ts ++ l₂) u
              rw [hunwrap_append] at hcf
              simp only [rest, fixedMid, G, mid, unwrapRight_append, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false] at hu hr1 hcf ⊢
              grind
            have hUnw_ord : ∀ g ∈ unwrapLeft l₁ ++ [m₁.toBinaryTree] ++ unwrapRight r₁ ++
                [.node a₀ .nil .nil] ++ unwrapLeft ts ++
                (unwrapLeft l₂ ++ [m₂.toBinaryTree] ++ unwrapRight r₂), Ordered g := by
              simpa [List.append_assoc] using hUnw.2.1
            exact hUnw_ord u hmem
          · ext u
            have hr1 := unwrapRight_reverse r₁ u
            rw [hr₁_rev, unwrapRight_cons] at hr1
            have hcf := chainFromLeft_unwrap a₀ (ts ++ l₂) u
            rw [hunwrap_append] at hcf
            simp only [rest, fixedMid, G, mid, unwrapRight_append, List.mem_toFinset,
              List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false] at hr1 hcf ⊢
            grind
        have hdisj_pack : Disjoint (forestElements (u₁.toBinaryTree :: unwrapRight rest))
            (forestElements fixedMid) := by
          refine disjoint_of_pairwise_lt_mid
            (xs := ldigitInOrder l₁ ++ inOrder m₁.toBinaryTree ++ [p₁])
            (ms := inOrder (embedShallow u₁ rest))
            (ys := mid.2 :: inOrder m₂.toBinaryTree ++ rdigitInOrder r₂)
            (by simpa [List.append_assoc] using hpw_big) ?_ ?_
          · intro x hx
            simp only [forestElements_cons, Finset.mem_union] at hx
            rcases hx with hxu | hxr
            · rw [inOrder_embedShallow]; exact List.mem_append_left _ (mem_inOrder.mpr hxu)
            · rw [inOrder_embedShallow, ← List.reverse_reverse rest,
                ← rdigitInOrder_eq_shallowTailInOrder_reverse]
              have hx' : x ∈ forestElements (unwrapRight rest.reverse) := by
                rw [mem_forestElements] at hxr ⊢
                obtain ⟨u, hu, hxu⟩ := hxr
                exact ⟨u, (unwrapRight_reverse rest u).mpr hu, hxu⟩
              exact List.mem_append_right _
                ((mem_elements_unwrapRight_iff_mem_rdigitInOrder rest.reverse x).mp hx')
          · intro y hy
            simp only [fixedMid, G, forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert,
              Finset.notMem_empty, or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
              mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_inOrder]
            grind
        have hKpack_sub' : K_pack ⊆ forestElements (u₁.toBinaryTree :: unwrapRight rest) := by
          intro x hx
          have hx' := hKpack_sub hx
          have hmem : ∀ (ys : List (α × Tree23 α)) (z : α),
              z ∈ rdigitKeys ys → z ∈ forestElements (unwrapRight ys) := by
            intro ys z hz
            induction ys with
            | nil => simp at hz
            | cons q ys' ihy =>
              rcases q with ⟨k', s'⟩
              simp only [rdigitKeys_cons, Finset.mem_insert] at hz
              simp only [unwrapRight_cons, forestElements_cons, Finset.mem_union,
                elements, Finset.mem_insert]
              rcases hz with rfl | hz'
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr (Or.inr (ihy hz'))
          simp only [forestElements_cons, Finset.mem_union]
          exact Or.inr (hmem rest x hx')
        have hPackFrame := topTreeTransform_frame_left htr_pack hKpack_sub'
          (fun g hg => hPerm0.2.1 g (List.mem_append_right _ hg)) hdisj_pack
        set A₀ := [m₁.toBinaryTree, .node p₁ .nil .nil] ++ unwrapLeft ts' ++ [m₂.toBinaryTree]
        have hPerm1 : TopTreeTransform
            ((packed.1.toBinaryTree :: unwrapRight packed.2) ++ fixedMid) (A₀ ++ G) ∅ := by
          refine topTreeTransform_of_nonNil_eq hPackFrame.2.1 ?_ ?_
          · intro u hu
            have hct := chainToLeft_unwrap packed.1 packed.2 mid.2 u
            have : u ∈ (packed.1.toBinaryTree :: unwrapRight packed.2) ++ fixedMid := by
              simp only [A₀, fixedMid, G, ts', List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hu hct ⊢
              grind
            exact hPackFrame.2.1 u this
          · ext u
            have hct := chainToLeft_unwrap packed.1 packed.2 mid.2 u
            simp only [A₀, fixedMid, G, ts', List.mem_toFinset, List.mem_filter, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at hct ⊢
            grind
        have hUnw' : TopTreeTransform
            ([(NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree, .node a₀ .nil .nil] ++ unwrapLeft ts ++
              [(NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree])
            (unwrapLeft l₁ ++ [m₁.toBinaryTree] ++ unwrapRight r₁ ++
              [.node a₀ .nil .nil] ++ unwrapLeft ts ++
              (unwrapLeft l₂ ++ [m₂.toBinaryTree] ++ unwrapRight r₂))
            ((ldigitKeys l₁ ∪ rdigitKeys r₁) ∪ (ldigitKeys l₂ ∪ rdigitKeys r₂)) := by
          simpa [List.append_assoc] using hUnw
        have hPrep := topTreeTransform_trans
          (topTreeTransform_trans (topTreeTransform_trans hUnw' hPerm0) hPackFrame) hPerm1
        obtain ⟨hDf', hDf'sub⟩ := topTreeTransform_unwrap_deep l₁ r₂ m'.toBinaryTree hord_f'
        have hPerm2 : TopTreeTransform (unwrapLeft l₁ ++ [m'.toBinaryTree] ++ unwrapRight r₂)
            ([m'.toBinaryTree] ++ G) ∅ := by
          refine topTreeTransform_of_nonNil_eq hDf'.2.1
            (fun u hu => hDf'.2.1 u (by
              simp only [G, List.mem_append, List.mem_cons] at hu ⊢; grind))
            (by ext u; simp only [G, List.mem_toFinset, List.mem_filter, List.mem_append,
                  List.mem_cons]; grind)
        have hPost : TopTreeTransform [f'.toBinaryTree] ([m'.toBinaryTree] ++ G)
            (ldigitKeys l₁ ∪ rdigitKeys r₂) := by
          simpa [f', Finset.union_empty] using
            topTreeTransform_trans hDf' hPerm2
        have hdisj_A0_G : Disjoint (forestElements A₀) (forestElements G) := by
          refine disjoint_of_pairwise_lt_mid
            (xs := ldigitInOrder l₁)
            (ms := inOrder m₁.toBinaryTree ++ p₁ :: ldigitInOrder ts' ++ inOrder m₂.toBinaryTree)
            (ys := rdigitInOrder r₂)
            (by
              have heq : inOrder m₁.toBinaryTree ++ p₁ :: ldigitInOrder ts' ++
                  inOrder m₂.toBinaryTree =
                  inOrder m₁.toBinaryTree ++ p₁ :: inOrder (embedShallow u₁ rest) ++
                    mid.2 :: inOrder m₂.toBinaryTree := by
                simp only [ts', packed, chainToLeft_inOrder, hpack_in, List.append_assoc,
                  List.cons_append, List.nil_append]
              rwa [heq]) ?_ ?_
          · intro x hx
            simp only [A₀, forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert,
              Finset.notMem_empty, or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
            simp only [List.mem_append, List.mem_cons, mem_inOrder]; grind
          · intro y hy
            simp only [G, forestElements_append, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
              mem_elements_unwrapRight_iff_mem_rdigitInOrder, Finset.mem_union] at hy
            exact hy
        have hKprep_sub : (((ldigitKeys l₁ ∪ rdigitKeys r₁) ∪ (ldigitKeys l₂ ∪ rdigitKeys r₂)) ∪
            ∅ ∪ K_pack ∪ ∅) ⊆
            forestElements ([(NEFinger.deep sz₁ l₁ m₁ r₁).toBinaryTree, .node a₀ .nil .nil] ++
              unwrapLeft ts ++ [(NEFinger.deep sz₂ l₂ m₂ r₂).toBinaryTree]) := by
          intro x hx
          simp only [Finset.union_empty, Finset.mem_union] at hx
          rcases hx with (h1 | h2) | hp
          · simp only [forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.mem_union]
            exact Or.inl (Or.inl (Or.inl (hD1sub (Finset.mem_union.mpr h1))))
          · simp only [forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.mem_union]
            exact Or.inr (hD2sub (Finset.mem_union.mpr h2))
          · have hx' : x ∈ forestElements (u₁.toBinaryTree :: unwrapRight rest ++ fixedMid) := by
              rw [forestElements_append]; exact Finset.mem_union_left _ (hKpack_sub' hp)
            rw [← hPerm0.2.2.2.2.1, ← hUnw'.2.2.2.2.1] at hx'
            exact hx'
        obtain ⟨hFinal, hFinal_sub⟩ := topTreeTransform_replace_subforest hPrep hKprep_sub
          htr_rec hKrec_sub hPost
          (by
            simpa [f', forestElements_cons, forestElements_nil] using hDf'sub)
          hdisj_A0_G
        have hK_card : ((((ldigitKeys l₁ ∪ rdigitKeys r₁) ∪ (ldigitKeys l₂ ∪ rdigitKeys r₂)) ∪
            ∅ ∪ K_pack ∪ ∅) ∪ K_rec ∪ (ldigitKeys l₁ ∪ rdigitKeys r₂)).card ≤ 26 * (w + 1) := by
          have hsub : (((ldigitKeys l₁ ∪ rdigitKeys r₁) ∪ (ldigitKeys l₂ ∪ rdigitKeys r₂)) ∪
              ∅ ∪ K_pack ∪ ∅) ∪ K_rec ∪ (ldigitKeys l₁ ∪ rdigitKeys r₂) ⊆
              (ldigitKeys l₁ ∪ rdigitKeys r₁ ∪ ldigitKeys l₂ ∪ rdigitKeys r₂ ∪
                insert a₀ (ldigitKeys ts)) ∪ K_rec := by
            intro x hx
            simp only [Finset.union_empty, Finset.mem_union] at hx ⊢
            rcases hx with ((h1 | h2) | h3) | h4
            · grind
            · have hxr := hKpack_sub h2
              simp only [rest, rdigitKeys_append, Finset.mem_union] at hxr
              rcases hxr with hrt | hm1
              · have : x ∈ rdigitKeys r₁ := by
                  rw [← rdigitKeys_reverse, hr₁_rev, rdigitKeys_cons]
                  exact Finset.mem_insert_of_mem hrt
                grind
              · have : x ∈ insert a₀ (ldigitKeys (ts ++ l₂)) := by
                  rw [← chainFromLeft_keys a₀ (ts ++ l₂)]
                  exact Finset.mem_insert_of_mem hm1
                have hld_app : ∀ (a b : List (Tree23 α × α)),
                    ldigitKeys (a ++ b) = ldigitKeys a ∪ ldigitKeys b := by
                  intro a b; induction a with
                  | nil => simp
                  | cons q a ih => rcases q with ⟨t, k⟩; simp [ih, Finset.insert_union]
                rw [hld_app] at this
                simp only [Finset.mem_insert, Finset.mem_union] at this
                grind
            · exact Or.inr h3
            · grind
          calc _ ≤ ((ldigitKeys l₁ ∪ rdigitKeys r₁ ∪ ldigitKeys l₂ ∪ rdigitKeys r₂ ∪
                insert a₀ (ldigitKeys ts)) ∪ K_rec).card := Finset.card_le_card hsub
            _ ≤ (ldigitKeys l₁ ∪ rdigitKeys r₁ ∪ ldigitKeys l₂ ∪ rdigitKeys r₂ ∪
                insert a₀ (ldigitKeys ts)).card + K_rec.card := Finset.card_union_le _ _
            _ ≤ (l₁.length + r₁.length + l₂.length + r₂.length + (ts.length + 1)) + 26 * w := by
                have c1 := card_ldigitKeys_le l₁
                have c2 := card_rdigitKeys_le r₁
                have c3 := card_ldigitKeys_le l₂
                have c4 := card_rdigitKeys_le r₂
                have c5 := card_ldigitKeys_le ts
                have c6 := Finset.card_insert_le a₀ (ldigitKeys ts)
                have u1 := Finset.card_union_le (ldigitKeys l₁) (rdigitKeys r₁)
                have u2 := Finset.card_union_le (ldigitKeys l₁ ∪ rdigitKeys r₁) (ldigitKeys l₂)
                have u3 := Finset.card_union_le (ldigitKeys l₁ ∪ rdigitKeys r₁ ∪ ldigitKeys l₂)
                  (rdigitKeys r₂)
                have u4 := Finset.card_union_le
                  (ldigitKeys l₁ ∪ rdigitKeys r₁ ∪ ldigitKeys l₂ ∪ rdigitKeys r₂)
                  (insert a₀ (ldigitKeys ts))
                omega
            _ ≤ 26 * (w + 1) := by omega
        have happ_eq : NEFinger.app3 (NEFinger.deep sz₁ l₁ m₁ r₁) a₀ ts
            (NEFinger.deep sz₂ l₂ m₂ r₂) = (f', w + 1) := by
          simp [app3, hr₁_rev, f', m', w, ts', packed, rest, mid]
        rw [happ_eq]
        refine ⟨hf'_val, hin, by omega, ?_, ?_, _, hFinal_sub, hK_card, hFinal⟩
        · simp only [f', NEFinger.mkDeep_phi,
          NEFinger.phi_deep, NEFinger.depth_deep]
          have hmin : min (m₁.depth + 1) (m₂.depth + 1) = min m₁.depth m₂.depth + 1 := by omega
          omega
        · simp only [NEFinger.depth_deep]
          have hmax : max (m₁.depth + 1) (m₂.depth + 1) = max m₁.depth m₂.depth + 1 := by omega
          omega

/-- Rank-0 concatenation `join f₁ f₂` of two key-separated finger trees (`∀ x ∈ f₁, ∀ y ∈ f₂,
x < y`), returning `(result, steps)`. -/
def NEFinger.join (f₁ f₂ : NEFinger α) : NEFinger α × ℕ :=
  match f₁.popRight with
  | none => (f₂, 1)
  | some (f₁', sep, _, w₁) =>
      let res := NEFinger.app3 f₁' sep [] f₂
      (res.1, w₁ + res.2)

/-- Full specification of rank-0 `NEFinger.join`:
* validity and exact in-order concatenation (`inOrder res = inOrder f₁ ++ inOrder f₂`),
* amortized work `w + 2 Φ' ≤ 2 Φ₁ + 2 Φ₂ + 52 + Nat.log 2 (min f₁.size f₂.size + 1)`,
* worst-case work/span `w ≤ 18 * (Nat.log 2 (max f₁.size f₂.size + 1) + 17)`,
* `TopTreeTransform [f₁.toBinaryTree, f₂.toBinaryTree] [res.toBinaryTree] K` with
  `K.card ≤ 26 * w`. -/
theorem NEFinger.join_spec [LinearOrder α] {f₁ f₂ : NEFinger α}
    (hf₁ : f₁.ValidAt 0) (hf₂ : f₂.ValidAt 0)
    (hsep : ∀ x ∈ elements f₁.toBinaryTree, ∀ y ∈ elements f₂.toBinaryTree, x < y) :
    let res := NEFinger.join f₁ f₂
    res.1.ValidAt 0 ∧
    inOrder res.1.toBinaryTree = inOrder f₁.toBinaryTree ++ inOrder f₂.toBinaryTree ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤
      2 * f₁.phi + 2 * f₂.phi + 52 + Nat.log 2 (min f₁.size f₂.size + 1) ∧
    res.2 ≤ 18 * (Nat.log 2 (max f₁.size f₂.size + 1) + 17) ∧
    ∃ K : Finset α,
      K ⊆ forestElements [f₁.toBinaryTree, f₂.toBinaryTree] ∧
      K.card ≤ 26 * res.2 ∧
      TopTreeTransform [f₁.toBinaryTree, f₂.toBinaryTree] [res.1.toBinaryTree] K := by
  have hpw : (inOrder f₁.toBinaryTree ++ inOrder f₂.toBinaryTree).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    exact ⟨pairwise_lt_inOrder hf₁.ordered, pairwise_lt_inOrder hf₂.ordered,
      fun x hx y hy => hsep x (mem_inOrder.mp hx) y (mem_inOrder.mp hy)⟩
  rcases NEFinger.popRight_spec hf₁ with ⟨sz, h, rfl, hpop_none⟩ |
    ⟨f₁', a, t, w₁, hpop_some, hf₁', ht, hpop_in, hw1_pos, hw1_phi, hw1_dep, hdep1',
      K₁, hK1_sub, hK1_card, htr1⟩
  · -- `f₁ = .shallow sz h []` at rank 0 → `h = .leaf`, so `f₁.toBinaryTree = .nil`!
    obtain ⟨hh, _, _, _, _⟩ := hf₁
    cases h with
    | node2 _ _ _ _ => exact hh.elim
    | node3 _ _ _ _ _ _ => exact hh.elim
    | leaf =>
      simp only [join, hpop_none]
      refine ⟨hf₂, by simp, le_rfl,
        by omega, by omega, ∅, Finset.empty_subset _, by simp, ?_⟩
      refine topTreeTransform_of_nonNil_eq
        (by simp [hf₂.ordered, Ordered]) (by simp [hf₂.ordered]) ?_
      ext u; simp
  · cases t with
    | node2 _ _ _ _ => exact ht.elim
    | node3 _ _ _ _ _ _ => exact ht.elim
    | leaf =>
      have hin1 : inOrder f₁.toBinaryTree = inOrder f₁'.toBinaryTree ++ [a] := by
        simpa using hpop_in
      have hpw_app : (inOrder f₁'.toBinaryTree ++ a :: ldigitInOrder ([] : List (Tree23 α × α)) ++
          inOrder f₂.toBinaryTree).Pairwise (· < ·) := by
        simpa [hin1, List.append_assoc] using hpw
      obtain ⟨hres_val, hres_in, hres_pos, hres_phi, hres_w, K₂, hK2_sub, hK2_card, htr2⟩ :=
        NEFinger.app3_spec f₁' a [] f₂ hf₁' (by simp) (by simp) hf₂ hpw_app
      have hdisj12 : Disjoint (forestElements [f₁.toBinaryTree])
          (forestElements [f₂.toBinaryTree]) := by
        refine disjoint_of_pairwise_lt hpw
          (fun x hx => mem_inOrder.mpr (by simpa using hx))
          (fun y hy => mem_inOrder.mpr (by simpa using hy))
      have hStep1 := topTreeTransform_frame_left htr1
        (by simpa [forestElements_cons, forestElements_nil] using hK1_sub)
        (by simp [hf₂.ordered]) hdisj12
      have hDropNil : TopTreeTransform
          ([f₁'.toBinaryTree, .node a .nil .nil, BinaryTree.nil] ++ [f₂.toBinaryTree])
          ([f₁'.toBinaryTree, .node a .nil .nil] ++ unwrapLeft ([] : List (Tree23 α × α)) ++
            [f₂.toBinaryTree]) ∅ := by
        refine topTreeTransform_of_nonNil_eq
          (by simpa using hStep1.2.1) htr2.1 ?_
        ext u
        simp only [unwrapLeft_nil, List.append_nil, List.mem_toFinset,
          List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_true_eq]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | rfl, hne⟩
          · exact ⟨Or.inl (Or.inl rfl), hne⟩
          · exact ⟨Or.inl (Or.inr rfl), hne⟩
          · exact (hne rfl).elim
          · exact ⟨Or.inr rfl, hne⟩
        · rintro ⟨(rfl | rfl) | rfl, hne⟩
          · exact ⟨Or.inl (Or.inl rfl), hne⟩
          · exact ⟨Or.inl (Or.inr (Or.inl rfl)), hne⟩
          · exact ⟨Or.inr rfl, hne⟩
      have hStep1' : TopTreeTransform [f₁.toBinaryTree, f₂.toBinaryTree]
          ([f₁'.toBinaryTree, .node a .nil .nil, BinaryTree.nil] ++ [f₂.toBinaryTree]) K₁ := by
        simpa using hStep1
      have htr := topTreeTransform_trans (topTreeTransform_trans hStep1' hDropNil) htr2
      have hK_eq : K₁ ∪ ∅ ∪ K₂ = K₁ ∪ K₂ := by simp
      rw [hK_eq] at htr
      have hK_sub : K₁ ∪ K₂ ⊆ forestElements [f₁.toBinaryTree, f₂.toBinaryTree] := by
        refine Finset.union_subset ?_ ?_
        · intro x hx
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union]
          exact Or.inl (hK1_sub hx)
        · rw [← hDropNil.2.2.2.2.1, ← hStep1'.2.2.2.2.1] at hK2_sub
          exact hK2_sub
      have hK_card : (K₁ ∪ K₂).card ≤ 26 * (w₁ + (NEFinger.app3 f₁' a [] f₂).2) := by
        have := Finset.card_union_le K₁ K₂
        omega
      have hdep_f1 : f₁.depth ≤ Nat.log 2 (f₁.size + 1) := by
        by_cases h0 : f₁.size = 0
        · have hf1_pos : 1 ≤ f₁.size := by
            have := congrArg List.length hin1
            rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements hf₁.ordered,
              hf₁.card_elements] at this
            simp at this; omega
          omega
        · exact (hf₁.depth_le_log (by omega)).trans (Nat.log_mono_right (by omega))
      have hdep_f2 : f₂.depth ≤ Nat.log 2 (f₂.size + 1) := by
        by_cases h0 : f₂.size = 0
        · cases f₂ with
          | shallow _ _ _ => simp
          | deep sz l mid rgt =>
            obtain ⟨_, _, hl1, _, _, _, _, hsz, _⟩ := hf₂
            cases l with
            | nil => simp at hl1
            | cons p ds =>
              rcases p with ⟨t, k⟩
              simp only [NEFinger.size_deep, ldigitSize_cons] at h0 hsz; omega
        · exact (hf₂.depth_le_log (by omega)).trans (Nat.log_mono_right (by omega))
      have hmin_dep : min f₁'.depth f₂.depth ≤ Nat.log 2 (min f₁.size f₂.size + 1) := by
        by_cases hle : f₁.size ≤ f₂.size
        · rw [min_eq_left hle]
          exact (min_le_left _ _).trans (hdep1'.trans hdep_f1)
        · rw [min_eq_right (le_of_not_ge hle)]
          exact (min_le_right _ _).trans hdep_f2
      have hmax_dep : max f₁'.depth f₂.depth ≤ Nat.log 2 (max f₁.size f₂.size + 1) := by
        refine max_le ?_ ?_
        · exact hdep1'.trans (hdep_f1.trans (Nat.log_mono_right (by omega)))
        · exact hdep_f2.trans (Nat.log_mono_right (by omega))
      have hdep_f1_max : f₁.depth ≤ Nat.log 2 (max f₁.size f₂.size + 1) :=
        hdep_f1.trans (Nat.log_mono_right (by omega))
      simp only [join, hpop_some]
      refine ⟨hres_val, by simpa [hin1, List.append_assoc] using hres_in,
        by omega, by omega, by omega, K₁ ∪ K₂, hK_sub, hK_card, htr⟩

end JoinOps

end Papers.arxiv_2110_11836

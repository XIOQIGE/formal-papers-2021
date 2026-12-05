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

public import Papers.arxiv_2110_11836.FingerTreePush

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous Finger Search Tree: Pop Operations (`popLeft`, `popRight`)

This module implements and verifies `NEFinger.popLeft` and `NEFinger.popRight` under digit lengths
`[1, 5]` (safe `{2, 3, 4}`, unsafe `{1, 5}`) with `O(1)` amortized work (`w + 2 Φ' ≤ 2 Φ + 3`),
`O(depth)` worst-case work, and `TopTreeTransform` witnesses for Section 5 (`apdx: apm`) of
Blelloch and Dobson, *The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`).

## Main definitions

* `NEFinger.popLeft`, `NEFinger.popRight`: extract the leftmost/rightmost rank-`r` 2-3 tree and key.

## Main results

* `NEFinger.popLeft_spec`, `NEFinger.popRight_spec`: validity, exact in-order decomposition,
  amortized work, worst-case depth bound, and `TopTreeTransform` witness.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section PopOps

variable {α : Type*}

/-- Extract the leftmost rank-`r` 2-3 tree and separator key from a rank-`r` `NEFinger`. Returns
`none` iff `f = .shallow _ _ []`. -/
def NEFinger.popLeft : NEFinger α → Option (Tree23 α × α × NEFinger α × ℕ)
  | .shallow _ _ [] => none
  | .shallow _ h ((a, t₁) :: rest) => some (h, a, NEFinger.mkShallow t₁ rest, 1)
  | .deep _ [(t₁, k₁)] mid rgt =>
      match mid.popLeft with
      | none =>
          match mid with
          | .shallow _ (.node2 _ u₁ c₁ u₂) [] =>
              some (t₁, k₁, NEFinger.mkShallow u₁ ((c₁, u₂) :: rgt.reverse), 1)
          | .shallow _ (.node3 _ u₁ c₁ u₂ c₂ u₃) [] =>
              some (t₁, k₁, NEFinger.mkShallow u₁ ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse), 1)
          | _ => none
      | some (.node2 _ u₁ c₁ u₂, c, mid', w) =>
          some (t₁, k₁, NEFinger.mkDeep [(u₁, c₁), (u₂, c)] mid' rgt, w + 1)
      | some (.node3 _ u₁ c₁ u₂ c₂ u₃, c, mid', w) =>
          some (t₁, k₁, NEFinger.mkDeep [(u₁, c₁), (u₂, c₂), (u₃, c)] mid' rgt, w + 1)
      | some (.leaf, _, _, _) => none
  | .deep _ ((t, a) :: ds) mid rgt => some (t, a, NEFinger.mkDeep ds mid rgt, 1)
  | .deep _ [] _ _ => none

/-- Extract the rightmost separator key and rank-`r` 2-3 tree from a rank-`r` `NEFinger`. Returns
`none` iff `f = .shallow _ _ []`. -/
def NEFinger.popRight : NEFinger α → Option (NEFinger α × α × Tree23 α × ℕ)
  | .shallow _ _ [] => none
  | .shallow _ h tail =>
      match tail.dropLast, tail.getLast? with
      | init, some (a, t) => some (NEFinger.mkShallow h init, a, t, 1)
      | _, none => none
  | .deep _ l mid [(k₁, t₁)] =>
      match mid.popRight with
      | none =>
          match mid with
          | .shallow _ (.node2 _ u₁ c₁ u₂) [] =>
              let res := shallowPrependLeft l u₁ [(c₁, u₂)]
              some (NEFinger.mkShallow res.1 res.2, k₁, t₁, 1)
          | .shallow _ (.node3 _ u₁ c₁ u₂ c₂ u₃) [] =>
              let res := shallowPrependLeft l u₁ [(c₁, u₂), (c₂, u₃)]
              some (NEFinger.mkShallow res.1 res.2, k₁, t₁, 1)
          | _ => none
      | some (mid', c, .node2 _ u₁ c₁ u₂, w) =>
          some (NEFinger.mkDeep l mid' [(c₁, u₂), (c, u₁)], k₁, t₁, w + 1)
      | some (mid', c, .node3 _ u₁ c₁ u₂ c₂ u₃, w) =>
          some (NEFinger.mkDeep l mid' [(c₂, u₃), (c₁, u₂), (c, u₁)], k₁, t₁, w + 1)
      | some (_, _, .leaf, _) => none
  | .deep _ l mid ((a, t) :: ds) => some (NEFinger.mkDeep l mid ds, a, t, 1)
  | .deep _ _ _ [] => none

private theorem disjoint_mid_unwrap_lr [LinearOrder α] {l : List (Tree23 α × α)}
    {m : BinaryTree α} {rgt : List (α × Tree23 α)}
    (hpw : (ldigitInOrder l ++ inOrder m ++ rdigitInOrder rgt).Pairwise (· < ·)) :
    Disjoint (forestElements [m]) (forestElements (unwrapLeft l ++ unwrapRight rgt)) := by
  refine disjoint_of_pairwise_lt_mid hpw
    (fun _ hx => mem_inOrder.mpr (by simpa using hx)) fun _ hy => ?_
  rw [forestElements_append, Finset.mem_union,
    mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
    mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
  exact hy

private theorem topTreeTransform_perm_mid_front [LinearOrder α]
    {L R : List (BinaryTree α)} {m : BinaryTree α}
    (ho : ∀ u ∈ L ++ [m] ++ R, Ordered u) :
    TopTreeTransform (L ++ [m] ++ R) ([m] ++ (L ++ R)) ∅ :=
  topTreeTransform_of_nonNil_eq ho
    (fun u hu => ho u (by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto))
    (by ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_append,
      List.mem_cons]; tauto)

private theorem disjoint_tree_key_vs_tree [LinearOrder α] {t₁ t₂ : BinaryTree α} {k : α}
    (hpw : (inOrder t₁ ++ k :: inOrder t₂).Pairwise (· < ·)) :
    Disjoint (forestElements [t₁, .node k .nil .nil]) (forestElements [t₂]) := by
  refine disjoint_of_pairwise_lt (xs := inOrder t₁ ++ [k]) (ys := inOrder t₂)
    (by simpa [List.append_assoc] using hpw) ?_ (fun _ hy => mem_inOrder.mpr (by simpa using hy))
  intro x hx
  simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
    elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
  simp only [List.mem_append, List.mem_singleton, mem_inOrder]; exact hx

private theorem disjoint_tree_vs_key_tree [LinearOrder α] {t₁ t₂ : BinaryTree α} {k : α}
    (hpw : (inOrder t₁ ++ k :: inOrder t₂).Pairwise (· < ·)) :
    Disjoint (forestElements [t₁]) (forestElements [.node k .nil .nil, t₂]) := by
  refine disjoint_of_pairwise_lt (xs := inOrder t₁) (ys := k :: inOrder t₂) hpw
    (fun _ hx => mem_inOrder.mpr (by simpa using hx)) ?_
  intro y hy
  simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
    elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
  simp only [List.mem_cons, mem_inOrder]; exact hy

/-- Full specification of `NEFinger.popLeft`: either `f = .shallow sz h []`, or `popLeft` returns
`some (t, a, f', w)` with validity, exact in-order decomposition, amortized work
`w + 2 Φ' ≤ 2 Φ + 3`, worst-case `w ≤ depth + 1`, and a `TopTreeTransform` witness. -/
private theorem NEFinger.popLeft_deep_none [LinearOrder α] {r sz msz : ℕ}
    {t₁ : Tree23 α} {k₁ : α} {hm : Tree23 α} {rgt : List (α × Tree23 α)}
    (ht1 : t₁.ValidAt r) (hr : ∀ p ∈ rgt, p.2.ValidAt r) (hr5 : rgt.length ≤ 5)
    (hmid : (NEFinger.shallow msz hm []).ValidAt (r + 1))
    (hord : Ordered (embedLeft [(t₁, k₁)]
      (embedRight rgt (NEFinger.shallow msz hm []).toBinaryTree))) :
    ∃ t a f' w, (NEFinger.deep sz [(t₁, k₁)] (.shallow msz hm []) rgt).popLeft =
        some (t, a, f', w) ∧
      t.ValidAt r ∧ f'.ValidAt r ∧
      inOrder (NEFinger.deep sz [(t₁, k₁)] (.shallow msz hm []) rgt).toBinaryTree =
        inOrder t.toBinaryTree ++ a :: inOrder f'.toBinaryTree ∧
      1 ≤ w ∧ w + 2 * f'.phi ≤ 2 * (NEFinger.deep sz [(t₁, k₁)] (.shallow msz hm []) rgt).phi + 3 ∧
      w ≤ (NEFinger.deep sz [(t₁, k₁)] (.shallow msz hm []) rgt).depth + 1 ∧
      f'.depth ≤ (NEFinger.deep sz [(t₁, k₁)] (.shallow msz hm []) rgt).depth ∧
      ∃ K : Finset α,
        K ⊆ elements (NEFinger.deep sz [(t₁, k₁)] (.shallow msz hm []) rgt).toBinaryTree ∧
        K.card ≤ 14 * w ∧
        TopTreeTransform [(NEFinger.deep sz [(t₁, k₁)] (.shallow msz hm []) rgt).toBinaryTree]
          [t.toBinaryTree, .node a .nil .nil, f'.toBinaryTree] K := by
  obtain ⟨hD0, hD0sub⟩ := topTreeTransform_unwrap_deep [(t₁, k₁)] rgt
    (NEFinger.shallow msz hm []).toBinaryTree hord
  obtain ⟨hhm, _, _, _, hord_hm⟩ := hmid
  cases hm with
  | leaf => exact hhm.elim
  | node2 nsz u₁ c₁ u₂ =>
    obtain ⟨hu1, hu2, _, _, _⟩ := hhm
    set f' := NEFinger.mkShallow u₁ ((c₁, u₂) :: rgt.reverse)
    have hin : inOrder (embedLeft [(t₁, k₁)]
        (embedRight rgt (NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree)) =
        inOrder t₁.toBinaryTree ++ k₁ :: inOrder f'.toBinaryTree := by
      simp [f', inOrder_embedRight, inOrder_embedShallow,
        rdigitInOrder_eq_shallowTailInOrder_reverse, List.append_assoc]
    have hord_f' : Ordered f'.toBinaryTree := by
      rw [ordered_iff_inOrder_pairwise]
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
    have hf'_val : f'.ValidAt r := by
      refine ⟨hu1, ?_, by simp; omega, rfl, hord_f'⟩
      intro p hp
      simp only [List.mem_cons, List.mem_reverse] at hp
      rcases hp with rfl | hp'
      · exact hu2
      · exact hr p hp'
    have hU_hm := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree hord_hm
    have hdisj_hm : Disjoint (forestElements [(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree])
        (forestElements (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) := by
      have hpw := pairwise_lt_inOrder hord
      rw [inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
      exact disjoint_mid_unwrap_lr (by simpa using hpw)
    have hPerm0 : TopTreeTransform
        (unwrapLeft [(t₁, k₁)] ++ [(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree] ++
          unwrapRight rgt)
        ([(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree] ++
          (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) ∅ :=
      topTreeTransform_perm_mid_front hD0.2.1
    have hLHS := topTreeTransform_trans (topTreeTransform_trans hD0 hPerm0)
      (topTreeTransform_frame_left hU_hm
        (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
            simp)
        (fun g hg => hPerm0.2.1 g (List.mem_append_right _ hg)) hdisj_hm)
    obtain ⟨hU1, hU1sub⟩ := topTreeTransform_unwrap_embedShallow u₁
      ((c₁, u₂) :: rgt.reverse) hord_f'
    have hdisj_t1 : Disjoint (forestElements [t₁.toBinaryTree, .node k₁ .nil .nil])
        (forestElements [f'.toBinaryTree]) := by
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact disjoint_tree_key_vs_tree hpw
    have hRHS := topTreeTransform_frame_right (by simp [ht1.ordered, ordered_single]) hU1
      (by simpa [forestElements_cons, forestElements_nil] using hU1sub) hdisj_t1
    have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, unwrapLeft_nil, unwrapLeft_cons,
        unwrapRight_cons, unwrapRight_reverse]
      grind)
    have hK_eq : ((ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) ∪ ∅ ∪ {c₁}) ∪
        rdigitKeys ((c₁, u₂) :: rgt.reverse) =
        insert c₁ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) := by
      ext x; simp [rdigitKeys_reverse]; tauto
    rw [hK_eq] at hleaf
    have hK_sub : insert c₁ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) ⊆
        elements (embedLeft [(t₁, k₁)]
          (embedRight rgt
            (NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [elements_embedRight]
      · exact hD0sub hx'
    have hK_card :
        (insert c₁ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)).card ≤ 14 * 1 := by
      have c1 := card_ldigitKeys_le [(t₁, k₁)]
      have c2 := card_rdigitKeys_le rgt
      have c3 := Finset.card_insert_le c₁ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)
      have c4 := Finset.card_union_le (ldigitKeys [(t₁, k₁)]) (rdigitKeys rgt)
      simp only [List.length_cons, List.length_nil] at c1
      omega
    refine ⟨t₁, k₁, f', 1, by simp [popLeft, f'], ht1, hf'_val, hin, le_rfl,
      by simp [f'], by simp,
      by simp [f'], _, hK_sub, hK_card, hleaf⟩
  | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
    obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := hhm
    set f' := NEFinger.mkShallow u₁ ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse)
    have hin : inOrder (embedLeft [(t₁, k₁)]
        (embedRight rgt
          (NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree)) =
        inOrder t₁.toBinaryTree ++ k₁ :: inOrder f'.toBinaryTree := by
      simp [f', inOrder_embedRight, inOrder_embedShallow,
        rdigitInOrder_eq_shallowTailInOrder_reverse, List.append_assoc]
    have hord_f' : Ordered f'.toBinaryTree := by
      rw [ordered_iff_inOrder_pairwise]
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
    have hf'_val : f'.ValidAt r := by
      refine ⟨hu1, ?_, by simp; omega, rfl, hord_f'⟩
      intro p hp
      simp only [List.mem_cons, List.mem_reverse] at hp
      rcases hp with rfl | rfl | hp'
      · exact hu2
      · exact hu3
      · exact hr p hp'
    have hU_hm := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_hm
    have hdisj_hm :
        Disjoint (forestElements [(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree])
          (forestElements (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) := by
      have hpw := pairwise_lt_inOrder hord
      rw [inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
      exact disjoint_mid_unwrap_lr (by simpa using hpw)
    have hPerm0 : TopTreeTransform
        (unwrapLeft [(t₁, k₁)] ++ [(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree] ++
          unwrapRight rgt)
        ([(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree] ++
          (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) ∅ :=
      topTreeTransform_perm_mid_front hD0.2.1
    have hLHS := topTreeTransform_trans (topTreeTransform_trans hD0 hPerm0)
      (topTreeTransform_frame_left hU_hm
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp)
        (fun g hg => hPerm0.2.1 g (List.mem_append_right _ hg)) hdisj_hm)
    obtain ⟨hU1, hU1sub⟩ := topTreeTransform_unwrap_embedShallow u₁
      ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse) hord_f'
    have hdisj_t1 : Disjoint (forestElements [t₁.toBinaryTree, .node k₁ .nil .nil])
        (forestElements [f'.toBinaryTree]) := by
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact disjoint_tree_key_vs_tree hpw
    have hRHS := topTreeTransform_frame_right (by simp [ht1.ordered, ordered_single]) hU1
      (by simpa [forestElements_cons, forestElements_nil] using hU1sub) hdisj_t1
    have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, unwrapLeft_nil, unwrapLeft_cons,
        unwrapRight_cons, unwrapRight_reverse]
      grind)
    have hK_eq : ((ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) ∪ ∅ ∪ {c₁, c₂}) ∪
        rdigitKeys ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse) =
        insert c₁ (insert c₂ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)) := by
      ext x; simp [rdigitKeys_reverse]; tauto
    rw [hK_eq] at hleaf
    have hK_sub : insert c₁ (insert c₂ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)) ⊆
        elements (embedLeft [(t₁, k₁)]
          (embedRight rgt
            (NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [elements_embedRight]
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · simp [elements_embedRight]
        · exact hD0sub hx''
    have hK_card : (insert c₁ (insert c₂
        (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt))).card ≤ 14 * 1 := by
      have c1 := card_ldigitKeys_le [(t₁, k₁)]
      have c2 := card_rdigitKeys_le rgt
      have c3 := Finset.card_insert_le c₁
        (insert c₂ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt))
      have c3' := Finset.card_insert_le c₂ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)
      have c4 := Finset.card_union_le (ldigitKeys [(t₁, k₁)]) (rdigitKeys rgt)
      simp only [List.length_cons, List.length_nil] at c1
      omega
    refine ⟨t₁, k₁, f', 1, by simp [popLeft, f'], ht1, hf'_val, hin, le_rfl,
      by simp [f'], by simp,
      by simp [f'], _, hK_sub, hK_card, hleaf⟩

theorem NEFinger.popLeft_spec [LinearOrder α] {r : ℕ} {f : NEFinger α} (hf : f.ValidAt r) :
    (∃ sz h, f = .shallow sz h [] ∧ f.popLeft = none) ∨
    ∃ t a f' w, f.popLeft = some (t, a, f', w) ∧
      t.ValidAt r ∧ f'.ValidAt r ∧
      inOrder f.toBinaryTree = inOrder t.toBinaryTree ++ a :: inOrder f'.toBinaryTree ∧
      1 ≤ w ∧ w + 2 * f'.phi ≤ 2 * f.phi + 3 ∧ w ≤ f.depth + 1 ∧ f'.depth ≤ f.depth ∧
      ∃ K : Finset α, K ⊆ elements f.toBinaryTree ∧ K.card ≤ 14 * w ∧
        TopTreeTransform [f.toBinaryTree]
          [t.toBinaryTree, .node a .nil .nil, f'.toBinaryTree] K := by
  induction f generalizing r with
  | shallow sz h tail =>
    obtain ⟨hh, htl, hlen, hsz, hord⟩ := hf
    cases tail with
    | nil => exact Or.inl ⟨sz, h, rfl, rfl⟩
    | cons p rest =>
      rcases p with ⟨a, t₁⟩
      right
      refine ⟨h, a, NEFinger.mkShallow t₁ rest, 1, rfl, hh,
        ⟨htl _ List.mem_cons_self, fun q hq => htl q (List.mem_cons_of_mem _ hq),
          by simp at hlen; omega, rfl, hord.2.1⟩,
        by simp, le_rfl,
        by simp, by simp, by simp,
        {a}, by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp, by simp,
        topTreeTransform_unwrap_node a h.toBinaryTree (embedShallow t₁ rest) hord⟩
  | deep sz l mid rgt ih =>
    right
    obtain ⟨hl, hr, hl1, hl5, hr1, hr5, hmid, hsz, hord⟩ := hf
    by_cases h1 : l.length = 1
    · rcases l with _ | ⟨⟨t₁, k₁⟩, l_rem⟩
      · simp at h1
      · cases l_rem with
        | cons _ _ => simp at h1
        | nil =>
          have ht1 : t₁.ValidAt r := hl (t₁, k₁) (by simp)
          obtain ⟨hD0, hD0sub⟩ := topTreeTransform_unwrap_deep [(t₁, k₁)] rgt mid.toBinaryTree hord
          rcases ih hmid with ⟨msz, hm, rfl, hpop_none⟩ |
            ⟨hm, c, mid', w, hpop_some, hhm, hmid', hmid_in, hw_pos, hw_phi, hw_dep, hdep',
              K_mid, hK_mid_sub, hK_mid_card, htr_mid⟩
          · exact popLeft_deep_none ht1 hr hr5 hmid hord
          · have hdisj_mid : Disjoint (forestElements [mid.toBinaryTree])
                (forestElements (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) := by
              have hpw := pairwise_lt_inOrder hord
              rw [inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
              exact disjoint_mid_unwrap_lr hpw
            have hPerm0 : TopTreeTransform
                (unwrapLeft [(t₁, k₁)] ++ [mid.toBinaryTree] ++ unwrapRight rgt)
                ([mid.toBinaryTree] ++ (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) ∅ :=
              topTreeTransform_perm_mid_front hD0.2.1
            have hPrep : TopTreeTransform [embedLeft [(t₁, k₁)] (embedRight rgt mid.toBinaryTree)]
                ([mid.toBinaryTree] ++ (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt))
                (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) := by
              simpa [Finset.union_empty] using topTreeTransform_trans hD0 hPerm0
            cases hm with
            | leaf => exact hhm.elim
            | node2 nsz u₁ c₁ u₂ =>
              have hord_hm := hhm.ordered
              obtain ⟨hu1, hu2, _, _, _⟩ := hhm
              set l' := [(u₁, c₁), (u₂, c)]
              set f' := NEFinger.mkDeep l' mid' rgt
              have hin : inOrder (embedLeft [(t₁, k₁)] (embedRight rgt mid.toBinaryTree)) =
                  inOrder t₁.toBinaryTree ++ k₁ :: inOrder f'.toBinaryTree := by
                simp [f', l', inOrder_embedRight, hmid_in, List.append_assoc]
              have hord_f' : Ordered f'.toBinaryTree := by
                rw [ordered_iff_inOrder_pairwise]
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
              have hf'_val : f'.ValidAt r := by
                refine ⟨?_, hr, by simp [l'], by simp [l'], hr1, hr5, hmid', rfl, hord_f'⟩
                intro p hp; simp only [l', List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> assumption
              have htr_hm := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree
                hord_hm
              have hdisj_hm_mid' : Disjoint
                  (forestElements [(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree])
                  (forestElements [.node c .nil .nil, mid'.toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hmid.ordered
                rw [hmid_in] at hpw
                exact disjoint_tree_vs_key_tree hpw
              have htr_mid2 := topTreeTransform_trans htr_mid
                (topTreeTransform_frame_left htr_hm
                  (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp)
                  (by simp [ordered_single, hmid'.ordered]) hdisj_hm_mid')
              have hKmid2_sub : K_mid ∪ {c₁} ⊆ forestElements [mid.toBinaryTree] := by
                refine Finset.union_subset (by simpa using hK_mid_sub) ?_
                intro x hx; rw [Finset.mem_singleton.mp hx]
                have : c₁ ∈ inOrder mid.toBinaryTree := by rw [hmid_in]; simp
                simpa [mem_inOrder] using this
              obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l' rgt mid'.toBinaryTree hord_f'
              have hdisj_t1 : Disjoint (forestElements [t₁.toBinaryTree, .node k₁ .nil .nil])
                  (forestElements [f'.toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact disjoint_tree_key_vs_tree hpw
              have hRHS0 := topTreeTransform_frame_right (by simp [ht1.ordered, ordered_single]) hD1
                (by simpa [forestElements_cons, forestElements_nil] using hD1sub) hdisj_t1
              have hPerm1 : TopTreeTransform
                  ([t₁.toBinaryTree, .node k₁ .nil .nil] ++
                    (unwrapLeft l' ++ [mid'.toBinaryTree] ++ unwrapRight rgt))
                  (([u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree] ++
                      [.node c .nil .nil, mid'.toBinaryTree]) ++
                    (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) ∅ := by
                refine topTreeTransform_of_nonNil_eq hRHS0.2.1
                  (fun u hu => hRHS0.2.1 u (by
                    simp only [l', unwrapLeft_nil, unwrapLeft_cons, List.mem_append,
                      List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; grind))
                  (by
                    ext u
                    simp only [l', unwrapLeft_nil, unwrapLeft_cons, List.mem_toFinset,
                      List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                    grind)
              have hPost : TopTreeTransform [t₁.toBinaryTree, .node k₁ .nil .nil, f'.toBinaryTree]
                  (([u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree] ++
                      [.node c .nil .nil, mid'.toBinaryTree]) ++
                    (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt))
                  (ldigitKeys l' ∪ rdigitKeys rgt) := by
                simpa [f', Finset.union_empty] using
                  topTreeTransform_trans hRHS0 hPerm1
              obtain ⟨hFinal, hFinal_sub⟩ := topTreeTransform_replace_subforest hPrep
                (by simpa [forestElements_cons, forestElements_nil] using hD0sub)
                htr_mid2 hKmid2_sub hPost
                (by
                  intro x hx
                  simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                    Finset.mem_union]
                  exact Or.inr (Or.inr (hD1sub hx)))
                hdisj_mid
              have hK_card : ((ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) ∪
                  (K_mid ∪ {c₁}) ∪ (ldigitKeys l' ∪ rdigitKeys rgt)).card ≤ 14 * (w + 1) := by
                have hsub : (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) ∪
                    (K_mid ∪ {c₁}) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
                    insert c (insert c₁ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)) ∪ K_mid := by
                  intro x hx
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, l',
                    ldigitKeys_nil, ldigitKeys_cons, Finset.notMem_empty, or_false] at hx ⊢; grind
                calc _ ≤ (insert c (insert c₁
                      (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)) ∪ K_mid).card :=
                      Finset.card_le_card hsub
                  _ ≤ (insert c (insert c₁
                      (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt))).card + K_mid.card :=
                      Finset.card_union_le _ _
                  _ ≤ (2 + (1 + rgt.length)) + 14 * w := by
                      have c1 := card_ldigitKeys_le [(t₁, k₁)]
                      have c2 := card_rdigitKeys_le rgt
                      have c3 := Finset.card_insert_le c
                        (insert c₁ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt))
                      have c3' := Finset.card_insert_le c₁
                        (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)
                      have c4 := Finset.card_union_le (ldigitKeys [(t₁, k₁)]) (rdigitKeys rgt)
                      simp only [List.length_cons, List.length_nil] at c1
                      omega
                  _ ≤ 14 * (w + 1) := by omega
              refine ⟨t₁, k₁, f', w + 1, by simp [popLeft, hpop_some, f', l'], ht1, hf'_val, hin,
                by omega, ?_, by simp; omega, by simp [f']; omega,
                _, by
                  simpa [forestElements_cons, forestElements_nil] using hFinal_sub,
                hK_card, hFinal⟩
              simp [f', l']; omega
            | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
              have hord_hm := hhm.ordered
              obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := hhm
              set l' := [(u₁, c₁), (u₂, c₂), (u₃, c)]
              set f' := NEFinger.mkDeep l' mid' rgt
              have hin : inOrder (embedLeft [(t₁, k₁)] (embedRight rgt mid.toBinaryTree)) =
                  inOrder t₁.toBinaryTree ++ k₁ :: inOrder f'.toBinaryTree := by
                simp [f', l', inOrder_embedRight, hmid_in, List.append_assoc]
              have hord_f' : Ordered f'.toBinaryTree := by
                rw [ordered_iff_inOrder_pairwise]
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
              have hf'_val : f'.ValidAt r := by
                refine ⟨?_, hr, by simp [l'], by simp [l'], hr1, hr5, hmid', rfl, hord_f'⟩
                intro p hp; simp only [l', List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;> assumption
              have htr_hm := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_hm
              have hdisj_hm_mid' : Disjoint
                  (forestElements [(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree])
                  (forestElements [.node c .nil .nil, mid'.toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hmid.ordered
                rw [hmid_in] at hpw
                exact disjoint_tree_vs_key_tree hpw
              have htr_mid2 := topTreeTransform_trans htr_mid
                (topTreeTransform_frame_left htr_hm
                  (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> simp)
                  (by simp [ordered_single, hmid'.ordered]) hdisj_hm_mid')
              have hKmid2_sub : K_mid ∪ {c₁, c₂} ⊆ forestElements [mid.toBinaryTree] := by
                refine Finset.union_subset (by simpa using hK_mid_sub) ?_
                intro x hx
                rcases Finset.mem_insert.mp hx with h | h
                · rw [h]
                  have : c₁ ∈ inOrder mid.toBinaryTree := by
                    rw [hmid_in]; simp
                  simpa [mem_inOrder] using this
                · rw [Finset.mem_singleton.mp h]
                  have : c₂ ∈ inOrder mid.toBinaryTree := by
                    rw [hmid_in]; simp
                  simpa [mem_inOrder] using this
              obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l' rgt mid'.toBinaryTree hord_f'
              have hdisj_t1 : Disjoint (forestElements [t₁.toBinaryTree, .node k₁ .nil .nil])
                  (forestElements [f'.toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact disjoint_tree_key_vs_tree hpw
              have hRHS0 := topTreeTransform_frame_right (by simp [ht1.ordered, ordered_single]) hD1
                (by simpa [forestElements_cons, forestElements_nil] using hD1sub) hdisj_t1
              have hPerm1 : TopTreeTransform
                  ([t₁.toBinaryTree, .node k₁ .nil .nil] ++
                    (unwrapLeft l' ++ [mid'.toBinaryTree] ++ unwrapRight rgt))
                  (([u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree,
                      .node c₂ .nil .nil, u₃.toBinaryTree] ++
                      [.node c .nil .nil, mid'.toBinaryTree]) ++
                    (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt)) ∅ := by
                refine topTreeTransform_of_nonNil_eq hRHS0.2.1
                  (fun u hu => hRHS0.2.1 u (by
                    simp only [l', unwrapLeft_nil, unwrapLeft_cons, List.mem_append,
                      List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; grind))
                  (by
                    ext u
                    simp only [l', unwrapLeft_nil, unwrapLeft_cons, List.mem_toFinset,
                      List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                    grind)
              have hPost : TopTreeTransform [t₁.toBinaryTree, .node k₁ .nil .nil, f'.toBinaryTree]
                  (([u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree,
                      .node c₂ .nil .nil, u₃.toBinaryTree] ++
                      [.node c .nil .nil, mid'.toBinaryTree]) ++
                    (unwrapLeft [(t₁, k₁)] ++ unwrapRight rgt))
                  (ldigitKeys l' ∪ rdigitKeys rgt) := by
                simpa [f', Finset.union_empty] using
                  topTreeTransform_trans hRHS0 hPerm1
              obtain ⟨hFinal, hFinal_sub⟩ := topTreeTransform_replace_subforest hPrep
                (by simpa [forestElements_cons, forestElements_nil] using hD0sub)
                htr_mid2 hKmid2_sub hPost
                (by
                  intro x hx
                  simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                    Finset.mem_union]
                  exact Or.inr (Or.inr (hD1sub hx)))
                hdisj_mid
              have hK_card : ((ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) ∪
                  (K_mid ∪ {c₁, c₂}) ∪ (ldigitKeys l' ∪ rdigitKeys rgt)).card ≤ 14 * (w + 1) := by
                have hsub : (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt) ∪
                    (K_mid ∪ {c₁, c₂}) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
                    insert c (insert c₁ (insert c₂ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt))) ∪
                      K_mid := by
                  intro x hx
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, l',
                    ldigitKeys_nil, ldigitKeys_cons, Finset.notMem_empty, or_false] at hx ⊢; grind
                calc _ ≤ (insert c (insert c₁ (insert c₂
                      (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt))) ∪ K_mid).card :=
                      Finset.card_le_card hsub
                  _ ≤ (insert c (insert c₁ (insert c₂
                      (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)))).card + K_mid.card :=
                      Finset.card_union_le _ _
                  _ ≤ (3 + (1 + rgt.length)) + 14 * w := by
                      have c1 := card_ldigitKeys_le [(t₁, k₁)]
                      have c2 := card_rdigitKeys_le rgt
                      have c3 := Finset.card_insert_le c
                        (insert c₁ (insert c₂ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)))
                      have c3' := Finset.card_insert_le c₁
                        (insert c₂ (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt))
                      have c3'' := Finset.card_insert_le c₂
                        (ldigitKeys [(t₁, k₁)] ∪ rdigitKeys rgt)
                      have c4 := Finset.card_union_le (ldigitKeys [(t₁, k₁)]) (rdigitKeys rgt)
                      simp only [List.length_cons, List.length_nil] at c1
                      omega
                  _ ≤ 14 * (w + 1) := by omega
              refine ⟨t₁, k₁, f', w + 1, by simp [popLeft, hpop_some, f', l'], ht1, hf'_val, hin,
                by omega, ?_, by simp; omega, by simp [f']; omega,
                _, by
                  simpa [forestElements_cons, forestElements_nil] using hFinal_sub,
                hK_card, hFinal⟩
              simp [f', l']; omega
    · -- `l.length ≥ 2`: peel head `(t, a)` directly!
      rcases l with _ | ⟨⟨t, a⟩, ds⟩
      · simp at hl1
      · have hds_len : 1 ≤ ds.length ∧ ds.length ≤ 4 := by
          simp only [List.length_cons] at hl5 h1; omega
        have hpop_eq : (NEFinger.deep sz ((t, a) :: ds) mid rgt).popLeft =
            some (t, a, NEFinger.mkDeep ds mid rgt, 1) := by
          cases ds with
          | nil => simp at hds_len
          | cons _ _ => rfl
        have hphi : 1 + 2 * (NEFinger.mkDeep ds mid rgt).phi ≤
            2 * (NEFinger.deep sz ((t, a) :: ds) mid rgt).phi + 3 := by
          simp only [NEFinger.mkDeep_phi, NEFinger.phi_deep, List.length_cons]
          have : ds.length = 1 ∨ ds.length = 2 ∨ ds.length = 3 ∨ ds.length = 4 := by omega
          rcases this with h | h | h | h <;> simp [h] <;> omega
        refine ⟨t, a, NEFinger.mkDeep ds mid rgt, 1, hpop_eq,
          hl _ List.mem_cons_self,
          ⟨fun q hq => hl q (List.mem_cons_of_mem _ hq), hr, hds_len.1, by omega,
            hr1, hr5, hmid, rfl, hord.2.1⟩,
          by simp, le_rfl, hphi,
          by simp, by simp,
          {a}, by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
                  simp, by simp,
          topTreeTransform_unwrap_node a t.toBinaryTree
            (embedLeft ds (embedRight rgt mid.toBinaryTree)) hord⟩

/-- Full specification of `NEFinger.popRight`: symmetric mirror of `popLeft_spec`. -/
private theorem NEFinger.popRight_deep_none [LinearOrder α] {r sz msz : ℕ}
    {l : List (Tree23 α × α)} {hm : Tree23 α} {k₁ : α} {t₁ : Tree23 α}
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hl5 : l.length ≤ 5) (ht1 : t₁.ValidAt r)
    (hmid : (NEFinger.shallow msz hm []).ValidAt (r + 1))
    (hord : Ordered (embedLeft l
      (embedRight [(k₁, t₁)] (NEFinger.shallow msz hm []).toBinaryTree))) :
    ∃ f' a t w, (NEFinger.deep sz l (.shallow msz hm []) [(k₁, t₁)]).popRight =
        some (f', a, t, w) ∧
      f'.ValidAt r ∧ t.ValidAt r ∧
      inOrder (NEFinger.deep sz l (.shallow msz hm []) [(k₁, t₁)]).toBinaryTree =
        inOrder f'.toBinaryTree ++ a :: inOrder t.toBinaryTree ∧
      1 ≤ w ∧ w + 2 * f'.phi ≤ 2 * (NEFinger.deep sz l (.shallow msz hm []) [(k₁, t₁)]).phi + 3 ∧
      w ≤ (NEFinger.deep sz l (.shallow msz hm []) [(k₁, t₁)]).depth + 1 ∧
      f'.depth ≤ (NEFinger.deep sz l (.shallow msz hm []) [(k₁, t₁)]).depth ∧
      ∃ K : Finset α,
        K ⊆ elements (NEFinger.deep sz l (.shallow msz hm []) [(k₁, t₁)]).toBinaryTree ∧
        K.card ≤ 14 * w ∧
        TopTreeTransform [(NEFinger.deep sz l (.shallow msz hm []) [(k₁, t₁)]).toBinaryTree]
          [f'.toBinaryTree, .node a .nil .nil, t.toBinaryTree] K := by
  obtain ⟨hD0, hD0sub⟩ := topTreeTransform_unwrap_deep l [(k₁, t₁)]
    (NEFinger.shallow msz hm []).toBinaryTree hord
  obtain ⟨hhm, _, _, _, hord_hm⟩ := hmid
  cases hm with
  | leaf => exact hhm.elim
  | node2 nsz u₁ c₁ u₂ =>
    obtain ⟨hu1, hu2, _, _, _⟩ := hhm
    set res := shallowPrependLeft l u₁ [(c₁, u₂)]
    set f' := NEFinger.mkShallow res.1 res.2
    have hin : inOrder (embedLeft l (embedRight [(k₁, t₁)]
        (NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree)) =
        inOrder f'.toBinaryTree ++ k₁ :: inOrder t₁.toBinaryTree := by
      simp [f', res, shallowPrependLeft_inOrder, inOrder_embedLeft,
        List.append_assoc]
    have hord_f' : Ordered f'.toBinaryTree := by
      rw [ordered_iff_inOrder_pairwise]
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact (List.pairwise_append.mp hpw).1
    have hres_val := shallowPrependLeft_validAt (tail := [(c₁, u₂)]) hl hu1 (by
      intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hu2)
    have hf'_val : f'.ValidAt r :=
      ⟨hres_val.1, hres_val.2, by rw [shallowPrependLeft_length]; simp; omega, rfl,
        hord_f'⟩
    have hU_hm := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree hord_hm
    have hdisj_hm : Disjoint (forestElements [(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree])
        (forestElements (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) := by
      have hpw := pairwise_lt_inOrder hord
      rw [inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
      exact disjoint_mid_unwrap_lr (by simpa using hpw)
    have hPerm0 : TopTreeTransform
        (unwrapLeft l ++ [(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree] ++
          unwrapRight [(k₁, t₁)])
        ([(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree] ++
          (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) ∅ :=
      topTreeTransform_perm_mid_front hD0.2.1
    have hLHS := topTreeTransform_trans (topTreeTransform_trans hD0 hPerm0)
      (topTreeTransform_frame_left hU_hm
        (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
            simp)
        (fun g hg => hPerm0.2.1 g (List.mem_append_right _ hg)) hdisj_hm)
    obtain ⟨hU1, hU1sub⟩ := topTreeTransform_unwrap_embedShallow res.1 res.2 hord_f'
    have hdisj_t1 : Disjoint (forestElements [f'.toBinaryTree])
        (forestElements [.node k₁ .nil .nil, t₁.toBinaryTree]) := by
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact disjoint_tree_vs_key_tree hpw
    have hRHS := topTreeTransform_frame_left hU1
      (by simpa [forestElements_cons, forestElements_nil] using hU1sub)
      (by simp [ordered_single, ht1.ordered]) hdisj_t1
    have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      have hsp := shallowPrependLeft_unwrap l u₁ [(c₁, u₂)] u
      simp only [res, unwrapRight_nil, unwrapRight_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hsp ⊢
      grind)
    have hK_eq : ((ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) ∪ ∅ ∪ {c₁}) ∪
        rdigitKeys res.2 =
        insert c₁ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) := by
      ext x
      simp only [res, shallowPrependLeft_rdigitKeys, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, rdigitKeys_nil, rdigitKeys_cons, or_false]
      tauto
    rw [hK_eq] at hleaf
    have hK_sub : insert c₁ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) ⊆
        elements (embedLeft l (embedRight [(k₁, t₁)]
          (NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [elements_embedLeft]
      · exact hD0sub hx'
    have hK_card : (insert c₁ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])).card ≤ 14 * 1 := by
      have c1 := card_ldigitKeys_le l
      have c2 := card_rdigitKeys_le [(k₁, t₁)]
      have c3 := Finset.card_insert_le c₁ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])
      have c4 := Finset.card_union_le (ldigitKeys l) (rdigitKeys [(k₁, t₁)])
      simp only [List.length_cons, List.length_nil] at c2
      omega
    refine ⟨f', k₁, t₁, 1, by simp [popRight, f', res], hf'_val, ht1, hin,
      le_rfl, by simp [f'], by simp,
      by simp [f'], _, hK_sub, hK_card, hleaf⟩
  | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
    obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := hhm
    set res := shallowPrependLeft l u₁ [(c₁, u₂), (c₂, u₃)]
    set f' := NEFinger.mkShallow res.1 res.2
    have hin : inOrder (embedLeft l (embedRight [(k₁, t₁)]
        (NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree)) =
        inOrder f'.toBinaryTree ++ k₁ :: inOrder t₁.toBinaryTree := by
      simp [f', res, shallowPrependLeft_inOrder, inOrder_embedLeft,
        List.append_assoc]
    have hord_f' : Ordered f'.toBinaryTree := by
      rw [ordered_iff_inOrder_pairwise]
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact (List.pairwise_append.mp hpw).1
    have hres_val := shallowPrependLeft_validAt (tail := [(c₁, u₂), (c₂, u₃)]) hl hu1 (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption)
    have hf'_val : f'.ValidAt r :=
      ⟨hres_val.1, hres_val.2, by rw [shallowPrependLeft_length]; simp; omega, rfl,
        hord_f'⟩
    have hU_hm := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_hm
    have hdisj_hm :
        Disjoint (forestElements [(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree])
          (forestElements (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) := by
      have hpw := pairwise_lt_inOrder hord
      rw [inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
      exact disjoint_mid_unwrap_lr (by simpa using hpw)
    have hPerm0 : TopTreeTransform
        (unwrapLeft l ++ [(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree] ++
          unwrapRight [(k₁, t₁)])
        ([(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree] ++
          (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) ∅ :=
      topTreeTransform_perm_mid_front hD0.2.1
    have hLHS := topTreeTransform_trans (topTreeTransform_trans hD0 hPerm0)
      (topTreeTransform_frame_left hU_hm
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp)
        (fun g hg => hPerm0.2.1 g (List.mem_append_right _ hg)) hdisj_hm)
    obtain ⟨hU1, hU1sub⟩ := topTreeTransform_unwrap_embedShallow res.1 res.2 hord_f'
    have hdisj_t1 : Disjoint (forestElements [f'.toBinaryTree])
        (forestElements [.node k₁ .nil .nil, t₁.toBinaryTree]) := by
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      exact disjoint_tree_vs_key_tree hpw
    have hRHS := topTreeTransform_frame_left hU1
      (by simpa [forestElements_cons, forestElements_nil] using hU1sub)
      (by simp [ordered_single, ht1.ordered]) hdisj_t1
    have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      have hsp := shallowPrependLeft_unwrap l u₁ [(c₁, u₂), (c₂, u₃)] u
      simp only [res, unwrapRight_nil, unwrapRight_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hsp ⊢
      grind)
    have hK_eq : ((ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) ∪ ∅ ∪ {c₁, c₂}) ∪
        rdigitKeys res.2 =
        insert c₁ (insert c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])) := by
      ext x
      simp only [res, shallowPrependLeft_rdigitKeys, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, rdigitKeys_nil, rdigitKeys_cons, or_false]
      tauto
    rw [hK_eq] at hleaf
    have hK_sub : insert c₁ (insert c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])) ⊆
        elements (embedLeft l (embedRight [(k₁, t₁)]
          (NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [elements_embedLeft]
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · simp [elements_embedLeft]
        · exact hD0sub hx''
    have hK_card : (insert c₁ (insert c₂
        (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]))).card ≤ 14 * 1 := by
      have c1 := card_ldigitKeys_le l
      have c2 := card_rdigitKeys_le [(k₁, t₁)]
      have c3 := Finset.card_insert_le c₁
        (insert c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]))
      have c3' := Finset.card_insert_le c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])
      have c4 := Finset.card_union_le (ldigitKeys l) (rdigitKeys [(k₁, t₁)])
      simp only [List.length_cons, List.length_nil] at c2
      omega
    refine ⟨f', k₁, t₁, 1, by simp [popRight, f', res], hf'_val, ht1, hin,
      le_rfl, by simp [f'], by simp,
      by simp [f'], _, hK_sub, hK_card, hleaf⟩

theorem NEFinger.popRight_spec [LinearOrder α] {r : ℕ} {f : NEFinger α} (hf : f.ValidAt r) :
    (∃ sz h, f = .shallow sz h [] ∧ f.popRight = none) ∨
    ∃ f' a t w, f.popRight = some (f', a, t, w) ∧
      f'.ValidAt r ∧ t.ValidAt r ∧
      inOrder f.toBinaryTree = inOrder f'.toBinaryTree ++ a :: inOrder t.toBinaryTree ∧
      1 ≤ w ∧ w + 2 * f'.phi ≤ 2 * f.phi + 3 ∧ w ≤ f.depth + 1 ∧ f'.depth ≤ f.depth ∧
      ∃ K : Finset α, K ⊆ elements f.toBinaryTree ∧ K.card ≤ 14 * w ∧
        TopTreeTransform [f.toBinaryTree]
          [f'.toBinaryTree, .node a .nil .nil, t.toBinaryTree] K := by
  induction f generalizing r with
  | shallow sz h tail =>
    obtain ⟨hh, htl, hlen, hsz, hord⟩ := hf
    by_cases htail_nil : tail = []
    · subst htail_nil; exact Or.inl ⟨sz, h, rfl, rfl⟩
    · right
      rcases List.eq_nil_or_concat tail with rfl | ⟨init, ⟨a, t⟩, hsplit⟩
      · exact (htail_nil rfl).elim
      rw [List.concat_eq_append] at hsplit
      have hdl : tail.dropLast = init := by simp [hsplit]
      have hgl : tail.getLast? = some (a, t) := by simp [hsplit]
      have hpop_eq : (NEFinger.shallow sz h tail).popRight =
          some (NEFinger.mkShallow h init, a, t, 1) := by
        cases htail_eq : tail with
        | nil => exact (htail_nil htail_eq).elim
        | cons p rest =>
          simp only [popRight]
          rw [← htail_eq, hdl, hgl]
      have hin : inOrder (embedShallow h tail) =
          inOrder (embedShallow h init) ++ a :: inOrder t.toBinaryTree := by
        simp [hsplit, inOrder_embedShallow, shallowTailInOrder_append, List.append_assoc]
      have hpw := pairwise_lt_inOrder hord
      rw [hin] at hpw
      have hord_f' : Ordered (embedShallow h init) :=
        ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp hpw).1
      have ht_val : t.ValidAt r := htl (a, t) (by rw [hsplit]; simp)
      have hf'_val : (NEFinger.mkShallow h init).ValidAt r :=
        ⟨hh, fun q hq => htl q (by rw [hsplit]; exact List.mem_append_left _ hq),
          by rw [hsplit, List.length_append, List.length_singleton] at hlen; omega, rfl, hord_f'⟩
      obtain ⟨hU0, hU0sub⟩ := topTreeTransform_unwrap_embedShallow h tail hord
      obtain ⟨hU1, hU1sub⟩ := topTreeTransform_unwrap_embedShallow h init hord_f'
      have hdisj : Disjoint (forestElements [embedShallow h init])
          (forestElements [.node a .nil .nil, t.toBinaryTree]) := by
        refine disjoint_of_pairwise_lt (xs := inOrder (embedShallow h init))
          (ys := a :: inOrder t.toBinaryTree) hpw
          (fun x hx => mem_inOrder.mpr (by simpa using hx)) ?_
        intro y hy
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
        simp only [List.mem_cons, mem_inOrder]; exact hy
      have hRHS := topTreeTransform_frame_left hU1
        (by simpa [forestElements_cons, forestElements_nil] using hU1sub)
        (by simp [ordered_single, ht_val.ordered]) hdisj
      have hleaf := topTreeTransform_from_leaves hU0 hRHS (by
        ext u
        simp only [hsplit, List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, unwrapRight_append, unwrapRight_nil, unwrapRight_cons]
        tauto)
      have hK_eq : rdigitKeys tail ∪ rdigitKeys init = rdigitKeys tail := by
        ext x; simp [hsplit, rdigitKeys_append]
      rw [hK_eq] at hleaf
      refine ⟨NEFinger.mkShallow h init, a, t, 1, hpop_eq, hf'_val, ht_val, hin, le_rfl,
        by simp, by simp, by simp,
        rdigitKeys tail, hU0sub, (card_rdigitKeys_le tail).trans (by omega), hleaf⟩
  | deep sz l mid rgt ih =>
    right
    obtain ⟨hl, hr, hl1, hl5, hr1, hr5, hmid, hsz, hord⟩ := hf
    by_cases h1 : rgt.length = 1
    · rcases rgt with _ | ⟨⟨k₁, t₁⟩, r_rem⟩
      · simp at h1
      · cases r_rem with
        | cons _ _ => simp at h1
        | nil =>
          have ht1 : t₁.ValidAt r := hr (k₁, t₁) (by simp)
          obtain ⟨hD0, hD0sub⟩ := topTreeTransform_unwrap_deep l [(k₁, t₁)] mid.toBinaryTree hord
          rcases ih hmid with ⟨msz, hm, rfl, hpop_none⟩ |
            ⟨mid', c, hm, w, hpop_some, hmid', hhm, hmid_in, hw_pos, hw_phi, hw_dep, hdep',
              K_mid, hK_mid_sub, hK_mid_card, htr_mid⟩
          · exact popRight_deep_none hl hl5 ht1 hmid hord
          · have hdisj_mid : Disjoint (forestElements [mid.toBinaryTree])
                (forestElements (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) := by
              have hpw := pairwise_lt_inOrder hord
              rw [inOrder_embedLeft, inOrder_embedRight, ← List.append_assoc] at hpw
              exact disjoint_mid_unwrap_lr hpw
            have hPerm0 : TopTreeTransform
                (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight [(k₁, t₁)])
                ([mid.toBinaryTree] ++ (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) ∅ :=
              topTreeTransform_perm_mid_front hD0.2.1
            have hPrep : TopTreeTransform [embedLeft l (embedRight [(k₁, t₁)] mid.toBinaryTree)]
                ([mid.toBinaryTree] ++ (unwrapLeft l ++ unwrapRight [(k₁, t₁)]))
                (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) := by
              simpa [Finset.union_empty] using topTreeTransform_trans hD0 hPerm0
            cases hm with
            | leaf => exact hhm.elim
            | node2 nsz u₁ c₁ u₂ =>
              have hord_hm := hhm.ordered
              obtain ⟨hu1, hu2, _, _, _⟩ := hhm
              set rgt' := [(c₁, u₂), (c, u₁)]
              set f' := NEFinger.mkDeep l mid' rgt'
              have hin : inOrder (embedLeft l (embedRight [(k₁, t₁)] mid.toBinaryTree)) =
                  inOrder f'.toBinaryTree ++ k₁ :: inOrder t₁.toBinaryTree := by
                simp [f', rgt', inOrder_embedLeft, hmid_in, List.append_assoc]
              have hord_f' : Ordered f'.toBinaryTree := by
                rw [ordered_iff_inOrder_pairwise]
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact (List.pairwise_append.mp hpw).1
              have hf'_val : f'.ValidAt r := by
                refine ⟨hl, ?_, hl1, hl5, by simp [rgt'], by simp [rgt'], hmid', rfl, hord_f'⟩
                intro p hp; simp only [rgt', List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> assumption
              have htr_hm := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree
                hord_hm
              have hdisj_mid'_hm : Disjoint (forestElements [mid'.toBinaryTree, .node c .nil .nil])
                  (forestElements [(Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hmid.ordered
                rw [hmid_in] at hpw
                exact disjoint_tree_key_vs_tree hpw
              have htr_mid2 := topTreeTransform_trans htr_mid
                (topTreeTransform_frame_right (by simp [hmid'.ordered, ordered_single]) htr_hm
                  (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp) hdisj_mid'_hm)
              have hKmid2_sub : K_mid ∪ {c₁} ⊆ forestElements [mid.toBinaryTree] := by
                refine Finset.union_subset (by simpa using hK_mid_sub) ?_
                intro x hx; rw [Finset.mem_singleton.mp hx]
                have : c₁ ∈ inOrder mid.toBinaryTree := by rw [hmid_in]; simp
                simpa [mem_inOrder] using this
              obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l rgt' mid'.toBinaryTree hord_f'
              have hdisj_t1 : Disjoint (forestElements [f'.toBinaryTree])
                  (forestElements [.node k₁ .nil .nil, t₁.toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact disjoint_tree_vs_key_tree hpw
              have hRHS0 := topTreeTransform_frame_left hD1
                (by simpa [forestElements_cons, forestElements_nil] using hD1sub)
                (by simp [ordered_single, ht1.ordered]) hdisj_t1
              have hPerm1 : TopTreeTransform
                  ((unwrapLeft l ++ [mid'.toBinaryTree] ++ unwrapRight rgt') ++
                    [.node k₁ .nil .nil, t₁.toBinaryTree])
                  (([mid'.toBinaryTree, .node c .nil .nil] ++
                      [u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree]) ++
                    (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) ∅ := by
                refine topTreeTransform_of_nonNil_eq hRHS0.2.1
                  (fun u hu => hRHS0.2.1 u (by
                    simp only [rgt', unwrapRight_nil, unwrapRight_cons, List.mem_append,
                      List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; grind))
                  (by ext u; simp only [rgt', unwrapRight_nil, unwrapRight_cons,
                    List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
                    List.not_mem_nil, or_false]; grind)
              have hPost : TopTreeTransform [f'.toBinaryTree, .node k₁ .nil .nil, t₁.toBinaryTree]
                  (([mid'.toBinaryTree, .node c .nil .nil] ++
                      [u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree]) ++
                    (unwrapLeft l ++ unwrapRight [(k₁, t₁)]))
                  (ldigitKeys l ∪ rdigitKeys rgt') := by
                simpa [f', Finset.union_empty] using
                  topTreeTransform_trans hRHS0 hPerm1
              obtain ⟨hFinal, hFinal_sub⟩ := topTreeTransform_replace_subforest hPrep
                (by simpa [forestElements_cons, forestElements_nil] using hD0sub)
                htr_mid2 hKmid2_sub hPost
                (by
                  intro x hx
                  simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                    Finset.mem_union]
                  exact Or.inl (hD1sub hx))
                hdisj_mid
              have hK_card : ((ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) ∪
                  (K_mid ∪ {c₁}) ∪ (ldigitKeys l ∪ rdigitKeys rgt')).card ≤ 14 * (w + 1) := by
                have hsub : (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) ∪
                    (K_mid ∪ {c₁}) ∪ (ldigitKeys l ∪ rdigitKeys rgt') ⊆
                    insert c (insert c₁ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])) ∪ K_mid := by
                  intro x hx
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, rgt',
                    rdigitKeys_nil, rdigitKeys_cons, Finset.notMem_empty, or_false] at hx ⊢; grind
                calc _ ≤ (insert c (insert c₁
                      (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])) ∪ K_mid).card :=
                      Finset.card_le_card hsub
                  _ ≤ (insert c (insert c₁
                      (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]))).card + K_mid.card :=
                      Finset.card_union_le _ _
                  _ ≤ (2 + (l.length + 1)) + 14 * w := by
                      have c1 := card_ldigitKeys_le l
                      have c2 := card_rdigitKeys_le [(k₁, t₁)]
                      have c3 := Finset.card_insert_le c
                        (insert c₁ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]))
                      have c3' := Finset.card_insert_le c₁ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])
                      have c4 := Finset.card_union_le (ldigitKeys l) (rdigitKeys [(k₁, t₁)])
                      simp only [List.length_cons, List.length_nil] at c2
                      omega
                  _ ≤ 14 * (w + 1) := by omega
              refine ⟨f', k₁, t₁, w + 1, by simp [popRight, hpop_some, f', rgt'], hf'_val, ht1, hin,
                by omega, ?_, by simp; omega, by simp [f']; omega,
                _, by
                  simpa [forestElements_cons, forestElements_nil] using hFinal_sub,
                hK_card, hFinal⟩
              simp [f', rgt']; omega
            | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
              have hord_hm := hhm.ordered
              obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := hhm
              set rgt' := [(c₂, u₃), (c₁, u₂), (c, u₁)]
              set f' := NEFinger.mkDeep l mid' rgt'
              have hin : inOrder (embedLeft l (embedRight [(k₁, t₁)] mid.toBinaryTree)) =
                  inOrder f'.toBinaryTree ++ k₁ :: inOrder t₁.toBinaryTree := by
                simp [f', rgt', inOrder_embedLeft, hmid_in, List.append_assoc]
              have hord_f' : Ordered f'.toBinaryTree := by
                rw [ordered_iff_inOrder_pairwise]
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact (List.pairwise_append.mp hpw).1
              have hf'_val : f'.ValidAt r := by
                refine ⟨hl, ?_, hl1, hl5, by simp [rgt'], by simp [rgt'], hmid', rfl, hord_f'⟩
                intro p hp; simp only [rgt', List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;> assumption
              have htr_hm := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_hm
              have hdisj_mid'_hm : Disjoint (forestElements [mid'.toBinaryTree, .node c .nil .nil])
                  (forestElements [(Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hmid.ordered
                rw [hmid_in] at hpw
                exact disjoint_tree_key_vs_tree hpw
              have htr_mid2 := topTreeTransform_trans htr_mid
                (topTreeTransform_frame_right (by simp [hmid'.ordered, ordered_single]) htr_hm
                  (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> simp) hdisj_mid'_hm)
              have hKmid2_sub : K_mid ∪ {c₁, c₂} ⊆ forestElements [mid.toBinaryTree] := by
                refine Finset.union_subset (by simpa using hK_mid_sub) ?_
                intro x hx
                rcases Finset.mem_insert.mp hx with h | h
                · rw [h]
                  have : c₁ ∈ inOrder mid.toBinaryTree := by
                    rw [hmid_in]; simp
                  simpa [mem_inOrder] using this
                · rw [Finset.mem_singleton.mp h]
                  have : c₂ ∈ inOrder mid.toBinaryTree := by
                    rw [hmid_in]; simp
                  simpa [mem_inOrder] using this
              obtain ⟨hD1, hD1sub⟩ := topTreeTransform_unwrap_deep l rgt' mid'.toBinaryTree hord_f'
              have hdisj_t1 : Disjoint (forestElements [f'.toBinaryTree])
                  (forestElements [.node k₁ .nil .nil, t₁.toBinaryTree]) := by
                have hpw := pairwise_lt_inOrder hord
                rw [hin] at hpw
                exact disjoint_tree_vs_key_tree hpw
              have hRHS0 := topTreeTransform_frame_left hD1
                (by simpa [forestElements_cons, forestElements_nil] using hD1sub)
                (by simp [ordered_single, ht1.ordered]) hdisj_t1
              have hPerm1 : TopTreeTransform
                  ((unwrapLeft l ++ [mid'.toBinaryTree] ++ unwrapRight rgt') ++
                    [.node k₁ .nil .nil, t₁.toBinaryTree])
                  (([mid'.toBinaryTree, .node c .nil .nil] ++
                      [u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree,
                        .node c₂ .nil .nil, u₃.toBinaryTree]) ++
                    (unwrapLeft l ++ unwrapRight [(k₁, t₁)])) ∅ := by
                refine topTreeTransform_of_nonNil_eq hRHS0.2.1
                  (fun u hu => hRHS0.2.1 u (by
                    simp only [rgt', unwrapRight_nil, unwrapRight_cons, List.mem_append,
                      List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; grind))
                  (by ext u; simp only [rgt', unwrapRight_nil, unwrapRight_cons,
                    List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
                    List.not_mem_nil, or_false]; grind)
              have hPost : TopTreeTransform [f'.toBinaryTree, .node k₁ .nil .nil, t₁.toBinaryTree]
                  (([mid'.toBinaryTree, .node c .nil .nil] ++
                      [u₁.toBinaryTree, .node c₁ .nil .nil, u₂.toBinaryTree,
                        .node c₂ .nil .nil, u₃.toBinaryTree]) ++
                    (unwrapLeft l ++ unwrapRight [(k₁, t₁)]))
                  (ldigitKeys l ∪ rdigitKeys rgt') := by
                simpa [f', Finset.union_empty] using
                  topTreeTransform_trans hRHS0 hPerm1
              obtain ⟨hFinal, hFinal_sub⟩ := topTreeTransform_replace_subforest hPrep
                (by simpa [forestElements_cons, forestElements_nil] using hD0sub)
                htr_mid2 hKmid2_sub hPost
                (by
                  intro x hx
                  simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                    Finset.mem_union]
                  exact Or.inl (hD1sub hx))
                hdisj_mid
              have hK_card : ((ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) ∪
                  (K_mid ∪ {c₁, c₂}) ∪ (ldigitKeys l ∪ rdigitKeys rgt')).card ≤ 14 * (w + 1) := by
                have hsub : (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]) ∪
                    (K_mid ∪ {c₁, c₂}) ∪ (ldigitKeys l ∪ rdigitKeys rgt') ⊆
                    insert c (insert c₁ (insert c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]))) ∪
                      K_mid := by
                  intro x hx
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, rgt',
                    rdigitKeys_nil, rdigitKeys_cons, Finset.notMem_empty, or_false] at hx ⊢; grind
                calc _ ≤ (insert c (insert c₁ (insert c₂
                      (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]))) ∪ K_mid).card :=
                      Finset.card_le_card hsub
                  _ ≤ (insert c (insert c₁ (insert c₂
                      (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])))).card + K_mid.card :=
                      Finset.card_union_le _ _
                  _ ≤ (3 + (l.length + 1)) + 14 * w := by
                      have c1 := card_ldigitKeys_le l
                      have c2 := card_rdigitKeys_le [(k₁, t₁)]
                      have c3 := Finset.card_insert_le c
                        (insert c₁ (insert c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])))
                      have c3' := Finset.card_insert_le c₁
                        (insert c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)]))
                      have c3'' := Finset.card_insert_le c₂ (ldigitKeys l ∪ rdigitKeys [(k₁, t₁)])
                      have c4 := Finset.card_union_le (ldigitKeys l) (rdigitKeys [(k₁, t₁)])
                      simp only [List.length_cons, List.length_nil] at c2
                      omega
                  _ ≤ 14 * (w + 1) := by omega
              refine ⟨f', k₁, t₁, w + 1, by simp [popRight, hpop_some, f', rgt'], hf'_val, ht1, hin,
                by omega, ?_, by simp; omega, by simp [f']; omega,
                _, by
                  simpa [forestElements_cons, forestElements_nil] using hFinal_sub,
                hK_card, hFinal⟩
              simp [f', rgt']; omega
    · -- `rgt.length ≥ 2`: peel head `(a, t)` from `rgt`!
      rcases rgt with _ | ⟨⟨a, t⟩, ds⟩
      · simp at hr1
      · have hds_len : 1 ≤ ds.length ∧ ds.length ≤ 4 := by
          simp only [List.length_cons] at hr5 h1; omega
        have hpop_eq : (NEFinger.deep sz l mid ((a, t) :: ds)).popRight =
            some (NEFinger.mkDeep l mid ds, a, t, 1) := by
          cases ds with
          | nil => simp at hds_len
          | cons _ _ => rfl
        have hin : inOrder (embedLeft l (embedRight ((a, t) :: ds) mid.toBinaryTree)) =
            inOrder (embedLeft l (embedRight ds mid.toBinaryTree)) ++
            a :: inOrder t.toBinaryTree := by
          simp [inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
        have hpw := pairwise_lt_inOrder hord
        rw [hin] at hpw
        have hord_f' : Ordered (embedLeft l (embedRight ds mid.toBinaryTree)) :=
          ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp hpw).1
        have ht_val : t.ValidAt r := hr _ List.mem_cons_self
        obtain ⟨hU0, hU0sub⟩ := topTreeTransform_unwrap_embedLeft l
          (embedRight ((a, t) :: ds) mid.toBinaryTree) hord
        have hUnwrapA := topTreeTransform_unwrap_node a (embedRight ds mid.toBinaryTree)
          t.toBinaryTree (hU0.2.1 _ (by simp))
        have hdisj_l : Disjoint (forestElements (unwrapLeft l))
            (forestElements [embedRight ((a, t) :: ds) mid.toBinaryTree]) := by
          have hpw0 := pairwise_lt_inOrder hord
          rw [inOrder_embedLeft] at hpw0
          exact disjoint_of_pairwise_lt hpw0
            (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mp hx)
            (fun y hy => mem_inOrder.mpr (by simpa using hy))
        have hLHS := topTreeTransform_trans hU0
          (topTreeTransform_frame_right (fun g hg => hU0.2.1 g (by simp [hg])) hUnwrapA
            (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp)
            hdisj_l)
        obtain ⟨hU1, hU1sub⟩ := topTreeTransform_unwrap_embedLeft l
          (embedRight ds mid.toBinaryTree) hord_f'
        have hdisj_at : Disjoint (forestElements [embedLeft l (embedRight ds mid.toBinaryTree)])
            (forestElements [.node a .nil .nil, t.toBinaryTree]) := by
          refine disjoint_of_pairwise_lt
            (xs := inOrder (embedLeft l (embedRight ds mid.toBinaryTree)))
            (ys := a :: inOrder t.toBinaryTree) hpw
            (fun x hx => mem_inOrder.mpr (by simpa using hx)) ?_
          intro y hy
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
          simp only [List.mem_cons, mem_inOrder]; exact hy
        have hRHS := topTreeTransform_frame_left hU1
          (by simpa [forestElements_cons, forestElements_nil] using hU1sub)
          (by simp [ordered_single, ht_val.ordered]) hdisj_at
        have hleaf := topTreeTransform_from_leaves hLHS hRHS (by
          ext u
          simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false]; tauto)
        have hK_eq : (ldigitKeys l ∪ {a}) ∪ ldigitKeys l = insert a (ldigitKeys l) := by
          ext x; simp
        rw [hK_eq] at hleaf
        have hK_sub : insert a (ldigitKeys l) ⊆
            elements (embedLeft l (embedRight ((a, t) :: ds) mid.toBinaryTree)) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp [elements_embedLeft, elements_embedRight]
          · exact hU0sub hx'
        have hphi : 1 + 2 * (NEFinger.mkDeep l mid ds).phi ≤
            2 * (NEFinger.deep sz l mid ((a, t) :: ds)).phi + 3 := by
          simp only [NEFinger.mkDeep_phi, NEFinger.phi_deep, List.length_cons]
          have : ds.length = 1 ∨ ds.length = 2 ∨ ds.length = 3 ∨ ds.length = 4 := by omega
          rcases this with h | h | h | h <;> simp [h] <;> omega
        refine ⟨NEFinger.mkDeep l mid ds, a, t, 1, hpop_eq,
          ⟨hl, fun q hq => hr q (List.mem_cons_of_mem _ hq), hl1, hl5,
            hds_len.1, by omega, hmid, rfl, hord_f'⟩,
          ht_val, hin, le_rfl, hphi, by simp, by simp,
          insert a (ldigitKeys l), hK_sub, ?_, hleaf⟩
        calc (insert a (ldigitKeys l)).card ≤ (ldigitKeys l).card + 1 := Finset.card_insert_le _ _
          _ ≤ l.length + 1 := Nat.add_le_add_right (card_ldigitKeys_le l) 1
          _ ≤ 14 * 1 := by omega

end PopOps

end Papers.arxiv_2110_11836

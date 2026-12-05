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

public import Papers.arxiv_2110_11836.FingerTreeDemote

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous Finger Search Tree: Stopping-Level Split Assembly

This module provides the stopping-level assembly helpers `buildRightOfRem` and `buildLeftOfRem`
used by `FingerTreeSplit` when a `splitAt` call terminates inside an outer left or right digit.
Each performs at most one `popLeft`/`popRight` on the inner spine `mid`, yielding `O(1)` amortized
work, `O(mid.depth + 2)` worst-case span, and a `TopTreeTransform` witness.

## Main definitions

* `buildRightOfRem`, `buildLeftOfRem`: stopping-level assembly from a `0..4`-element remainder
  digit, an arbitrary valid rank-`(r + 1)` spine `mid`, and a valid opposite digit.

## Main results

* `buildRightOfRem_spec`, `buildLeftOfRem_spec`: validity, `LeftSafe`/`RightSafe`, exact in-order
  traversal, amortized work `w + 2 Φ' ≤ 2 Φ_mid + 2 digitPhi + 4`, worst-case `w ≤ mid.depth + 2`,
  and `TopTreeTransform` with `K.card ≤ 18 * w`.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section BuildOfRem

variable {α : Type*}

/-- Combine `0..2` extra `(Tree23, key)` pairs `extra`, a `LeftSafe` rank-`(r + 1)` finger tree
`m`, and a rank-`r` right digit `rgt` (`1..5`) into a `LeftSafe` rank-`r` finger tree in `O(1)`
worst-case time. -/
@[expose] def demoteLeft (extra : List (Tree23 α × α)) (m : NEFinger α)
    (rgt : List (α × Tree23 α)) : NEFinger α :=
  if extra.length = 2 then
    NEFinger.mkDeep extra m rgt
  else
    match m with
    | .shallow _ h [] =>
        match h with
        | .node2 _ u₁ c₁ u₂ =>
            let res := shallowPrependLeft extra u₁ ((c₁, u₂) :: rgt.reverse)
            NEFinger.mkShallow res.1 res.2
        | .node3 _ u₁ c₁ u₂ c₂ u₃ =>
            let res := shallowPrependLeft extra u₁ ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse)
            NEFinger.mkShallow res.1 res.2
        | .leaf =>
            let res := shallowPrependLeft extra .leaf rgt.reverse
            NEFinger.mkShallow res.1 res.2
    | .shallow _ h ((b, t₁) :: rest) =>
        NEFinger.mkDeep (extra ++ unpackToLeftDigit h b) (NEFinger.mkShallow t₁ rest) rgt
    | .deep _ ((h_first, b) :: lm') mm rm =>
        NEFinger.mkDeep (extra ++ unpackToLeftDigit h_first b) (NEFinger.mkDeep lm' mm rm) rgt
    | .deep _ [] _ _ => NEFinger.mkDeep extra m rgt

private theorem topTreeTransform_refl_three [LinearOrder α]
    {L R : List (BinaryTree α)} {m : BinaryTree α}
    (hL : ∀ u ∈ L, Ordered u) (hm : Ordered m) (hR : ∀ u ∈ R, Ordered u) :
    TopTreeTransform (L ++ [m] ++ R) (L ++ [m] ++ R) ∅ :=
  topTreeTransform_refl fun u hu => by
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (h1 | rfl) | h2
    · exact hL u h1
    · exact hm
    · exact hR u h2

/-- Full specification of `demoteLeft`: `O(1)` worst-case assembly preserving `ValidAt r`,
`LeftSafe`, exact in-order traversal, `2 * res.phi ≤ 2 * m.phi + 2 * digitPhi rgt.length + 2`,
and `TopTreeTransform` with `K.card ≤ 18`. -/
theorem demoteLeft_spec [LinearOrder α] {r : ℕ} {extra : List (Tree23 α × α)} {m : NEFinger α}
    {rgt : List (α × Tree23 α)}
    (he : ∀ p ∈ extra, p.1.ValidAt r) (he2 : extra.length ≤ 2)
    (hm : m.ValidAt (r + 1)) (hmL : m.LeftSafe)
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) (hr1 : 1 ≤ rgt.length) (hr5 : rgt.length ≤ 5)
    (hpw : (ldigitInOrder extra ++ inOrder m.toBinaryTree ++ rdigitInOrder rgt).Pairwise
      (· < ·)) :
    let res := demoteLeft extra m rgt
    res.ValidAt r ∧
    res.LeftSafe ∧
    inOrder res.toBinaryTree =
      ldigitInOrder extra ++ inOrder m.toBinaryTree ++ rdigitInOrder rgt ∧
    2 * res.phi ≤ 2 * m.phi + 2 * digitPhi rgt.length + 2 ∧
    res.depth ≤ m.depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (unwrapLeft extra ++ [m.toBinaryTree] ++ unwrapRight rgt) ∧
      K.card ≤ 18 ∧
      TopTreeTransform (unwrapLeft extra ++ [m.toBinaryTree] ++ unwrapRight rgt)
        [res.toBinaryTree] K := by
  have hord_e : ∀ u ∈ unwrapLeft extra, Ordered u := ordered_unwrapLeft he
  have hord_r : ∀ u ∈ unwrapRight rgt, Ordered u := ordered_unwrapRight hr
  obtain ⟨hdisj_e_mr, _, hdisj_m_r⟩ := disjoint_unwrap_three_left hpw
  by_cases hex2 : extra.length = 2
  · set res := NEFinger.mkDeep extra m rgt
    have hres_eq : demoteLeft extra m rgt = res := by simp [demoteLeft, hex2, res]
    have hin : inOrder res.toBinaryTree =
        ldigitInOrder extra ++ inOrder m.toBinaryTree ++ rdigitInOrder rgt := by
      simp [res, inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
    have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_deep extra rgt m.toBinaryTree hord_res
    have hLHS : TopTreeTransform (unwrapLeft extra ++ [m.toBinaryTree] ++ unwrapRight rgt)
        (unwrapLeft extra ++ [m.toBinaryTree] ++ unwrapRight rgt) ∅ :=
      topTreeTransform_refl_three hord_e hm.ordered hord_r
    have htr := topTreeTransform_from_leaves hLHS hU (by
      ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false])
    simp only [Finset.empty_union] at htr
    have hKsub : ldigitKeys extra ∪ rdigitKeys rgt ⊆
        forestElements (unwrapLeft extra ++ [m.toBinaryTree] ++ unwrapRight rgt) :=
      fun _ hx => mem_forestElements_three_left (hin ▸ mem_inOrder.mpr (hUsub hx))
    have hKcard : (ldigitKeys extra ∪ rdigitKeys rgt).card ≤ 18 := by
      calc (ldigitKeys extra ∪ rdigitKeys rgt).card
          ≤ (ldigitKeys extra).card + (rdigitKeys rgt).card := Finset.card_union_le _ _
        _ ≤ extra.length + rgt.length :=
            Nat.add_le_add (card_ldigitKeys_le extra) (card_rdigitKeys_le rgt)
        _ ≤ 18 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
    · rw [hres_eq]; exact ⟨he, hr, by omega, by omega, hr1, hr5, hm, rfl, hord_res⟩
    · rw [hres_eq]; simp [res, hex2]
    · rw [hres_eq]; exact hin
    · rw [hres_eq]
      have : digitPhi extra.length = 0 := by simp [hex2]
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
          set sp := shallowPrependLeft extra u₁ ((c₁, u₂) :: rgt.reverse)
          set res := NEFinger.mkShallow sp.1 sp.2
          have hres_eq : demoteLeft extra (.shallow msz (.node2 nsz u₁ c₁ u₂) []) rgt = res := by
            simp [demoteLeft, hex2, res, sp]
          have hin : inOrder res.toBinaryTree =
              ldigitInOrder extra ++
                inOrder (NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree ++
                rdigitInOrder rgt := by
            simp only [res, sp, NEFinger.mkShallow_toBinaryTree, NEFinger.toBinaryTree_shallow]
            rw [shallowPrependLeft_inOrder]
            simp [inOrder_embedShallow, rdigitInOrder_eq_shallowTailInOrder_reverse,
              List.append_assoc]
          have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
          have hsp_val := shallowPrependLeft_validAt (tail := (c₁, u₂) :: rgt.reverse)
            he hu1 (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hu2
            · exact hr p (List.mem_reverse.mp hp'))
          have htr_h := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree hord_hh
          have hLHS1 := topTreeTransform_frame_left htr_h
            (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp)
            hord_r hdisj_m_r
          have hLHS := topTreeTransform_frame_right hord_e hLHS1
            (by intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp)
            hdisj_e_mr
          obtain ⟨hRHS, hRHSsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_res
          have htr := topTreeTransform_from_leaves hLHS hRHS (by
            ext u
            simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false]
            have hsp := shallowPrependLeft_unwrap extra u₁ ((c₁, u₂) :: rgt.reverse) u
            simp only [sp, unwrapRight_cons, List.mem_append, List.mem_cons,
              unwrapRight_reverse] at hsp ⊢
            grind)
          have hKsub : {c₁} ∪ rdigitKeys sp.2 ⊆
              forestElements (unwrapLeft extra ++
                [(NEFinger.shallow msz (.node2 nsz u₁ c₁ u₂) []).toBinaryTree] ++
                unwrapRight rgt) := by
            intro x hx
            refine mem_forestElements_three_left (hin ▸ ?_)
            rcases Finset.mem_union.mp hx with h1 | h2
            · simp only [Finset.mem_singleton] at h1; subst h1
              rw [hin]; simp
            · exact mem_inOrder.mpr (hRHSsub h2)
          have hKcard : ({c₁} ∪ rdigitKeys sp.2).card ≤ 18 := by
            have hsp_len : sp.2.length = extra.length + (rgt.length + 1) := by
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
          set sp := shallowPrependLeft extra u₁ ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse)
          set res := NEFinger.mkShallow sp.1 sp.2
          have hres_eq :
              demoteLeft extra (.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []) rgt = res := by
            simp [demoteLeft, hex2, res, sp]
          have hin : inOrder res.toBinaryTree =
              ldigitInOrder extra ++
                inOrder (NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree ++
                rdigitInOrder rgt := by
            simp only [res, sp, NEFinger.mkShallow_toBinaryTree, NEFinger.toBinaryTree_shallow]
            rw [shallowPrependLeft_inOrder]
            simp [inOrder_embedShallow, rdigitInOrder_eq_shallowTailInOrder_reverse,
              List.append_assoc]
          have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
          have hsp_val := shallowPrependLeft_validAt (tail := (c₁, u₂) :: (c₂, u₃) :: rgt.reverse)
            he hu1 (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hu2
            · rcases List.mem_cons.mp hp' with rfl | hp''
              · exact hu3
              · exact hr p (List.mem_reverse.mp hp''))
          have htr_h := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord_hh
          have hLHS1 := topTreeTransform_frame_left htr_h
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp)
            hord_r hdisj_m_r
          have hLHS := topTreeTransform_frame_right hord_e hLHS1
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp)
            hdisj_e_mr
          obtain ⟨hRHS, hRHSsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_res
          have htr := topTreeTransform_from_leaves hLHS hRHS (by
            ext u
            simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false]
            have hsp := shallowPrependLeft_unwrap extra u₁ ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse) u
            simp only [sp, unwrapRight_cons, List.mem_append, List.mem_cons,
              unwrapRight_reverse] at hsp ⊢
            grind)
          have hKsub : {c₁, c₂} ∪ rdigitKeys sp.2 ⊆
              forestElements (unwrapLeft extra ++
                [(NEFinger.shallow msz (.node3 nsz u₁ c₁ u₂ c₂ u₃) []).toBinaryTree] ++
                unwrapRight rgt) := by
            intro x hx
            refine mem_forestElements_three_left (hin ▸ ?_)
            rcases Finset.mem_union.mp hx with h1 | h2
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rw [hin]
              rcases h1 with rfl | rfl <;>
                simp
            · exact mem_inOrder.mpr (hRHSsub h2)
          have hKcard : ({c₁, c₂} ∪ rdigitKeys sp.2).card ≤ 18 := by
            have hsp_len : sp.2.length = extra.length + (rgt.length + 2) := by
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
      | cons p0 rest =>
        rcases p0 with ⟨b, t₁⟩
        have ht1 : t₁.ValidAt (r + 1) := htl _ List.mem_cons_self
        have hrest_val : ∀ q ∈ rest, q.2.ValidAt (r + 1) := fun q hq =>
          htl q (List.mem_cons_of_mem _ hq)
        have hsep_hb : ∀ x ∈ elements h.toBinaryTree, x < b := hmord.2.2.1
        obtain ⟨hu_val, ⟨hu2, hu3⟩, hu_in, K_u, hKu_sub, hKu_card, hKu_keys, htr_u⟩ :=
          unpackToLeftDigit_spec b hh hsep_hb
        set m' := NEFinger.mkShallow t₁ rest
        set l' := extra ++ unpackToLeftDigit h b
        set res := NEFinger.mkDeep l' m' rgt
        have hres_eq : demoteLeft extra (.shallow msz h ((b, t₁) :: rest)) rgt = res := by
          simp [demoteLeft, hex2, res, m', l']
        have hin : inOrder res.toBinaryTree =
            ldigitInOrder extra ++
              inOrder (embedShallow h ((b, t₁) :: rest)) ++ rdigitInOrder rgt := by
          simp [res, m', l', inOrder_embedLeft, inOrder_embedRight, ldigitInOrder_append, hu_in,
            inOrder_node, List.append_assoc]
        have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
        have hord_m' : Ordered m'.toBinaryTree := hmord.2.1
        have hm'_val : m'.ValidAt (r + 1) :=
          ⟨ht1, hrest_val, by simp at hlen_t; omega, rfl, hord_m'⟩
        have hl'_len : 2 ≤ l'.length ∧ l'.length ≤ 4 := by
          simp only [l', List.length_append]; omega
        -- TopTreeTransform: unwrap root `b` of `m`, unpack `[h, b]` to `unwrapLeft u`, match `res`!
        have hUnwrapB := topTreeTransform_unwrap_node b h.toBinaryTree m'.toBinaryTree hmord
        have hdisj_hb_m' : Disjoint (forestElements [h.toBinaryTree, .node b .nil .nil])
            (forestElements [m'.toBinaryTree]) := by
          have hpw_m := pairwise_lt_inOrder hmord
          simp only [embedShallow_cons, inOrder_node] at hpw_m
          refine disjoint_of_pairwise_lt (xs := inOrder h.toBinaryTree ++ [b])
            (ys := inOrder m'.toBinaryTree)
            (by simpa [m', List.append_assoc] using
              hpw_m) ?_
            (fun y hy => mem_inOrder.mpr (by simpa using hy))
          intro x hx
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          simp only [List.mem_append, List.mem_singleton, mem_inOrder]; exact hx
        have hM_unpack := topTreeTransform_trans hUnwrapB
          (topTreeTransform_frame_left htr_u
            (by intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union]
                exact Or.inl (hKu_sub hx))
            (by simp [hord_m']) hdisj_hb_m')
        have hKu_sub_m : K_u ⊆ elements (embedShallow h ((b, t₁) :: rest)) := by
          intro x hx
          simp only [embedShallow_cons, mem_elements_node]
          exact Or.inr (Or.inl (hKu_sub hx))
        have hKM_sub_m : {b} ∪ K_u ⊆ elements (embedShallow h ((b, t₁) :: rest)) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · simp only [Finset.mem_singleton] at h1; subst h1; simp
          · exact hKu_sub_m h2
        have hLHS1 := topTreeTransform_frame_left hM_unpack
          (by simpa [m', forestElements_cons, forestElements_nil] using hKM_sub_m)
          hord_r hdisj_m_r
        have hLHS := topTreeTransform_frame_right hord_e hLHS1
          (by intro x hx; simp only [forestElements_append, forestElements_cons,
                forestElements_nil, Finset.union_empty, Finset.mem_union]
              exact Or.inl (by
                simpa [m'] using
                  hKM_sub_m hx))
          (by simpa [m'] using hdisj_e_mr)
        obtain ⟨hRHS, hRHS_sub⟩ := topTreeTransform_unwrap_deep l' rgt m'.toBinaryTree hord_res
        have htr := topTreeTransform_from_leaves hLHS hRHS (by
          ext u
          simp only [l', unwrapLeft_append, List.mem_toFinset, List.mem_filter, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false]
          tauto)
        have hK_inc : ({b} ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
            (ldigitKeys extra ∪ rdigitKeys rgt) ∪ insert b K_u := by
          intro x hx
          simp only [l', ldigitKeys_append, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          rcases hx with (h1 | h2) | ((h3 | h4) | h5)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inl h3)
          · rcases Finset.mem_insert.mp (hKu_keys h4) with rfl | hku
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hku)
          · exact Or.inl (Or.inr h5)
        have hKsub : ({b} ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
            forestElements (unwrapLeft extra ++ [embedShallow h ((b, t₁) :: rest)] ++
              unwrapRight rgt) := by
          intro x hx
          have hx' := hK_inc hx
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union]
          rcases Finset.mem_union.mp hx' with her | hbu
          · rcases Finset.mem_union.mp her with hex | hrx
            · exact Or.inl (Or.inl ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder extra x).mpr
                (mem_ldigitInOrder_of_mem_ldigitKeys extra hex)))
            · exact Or.inr ((mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt x).mpr
                (mem_rdigitInOrder_of_mem_rdigitKeys rgt hrx))
          · rcases Finset.mem_insert.mp hbu with rfl | hku
            · exact Or.inl (Or.inr (by simp))
            · exact Or.inl (Or.inr (hKu_sub_m hku))
        have hKcard : (({b} ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt)).card ≤ 18 := by
          calc _ ≤ ((ldigitKeys extra ∪ rdigitKeys rgt) ∪ insert b K_u).card :=
                Finset.card_le_card hK_inc
            _ ≤ (ldigitKeys extra ∪ rdigitKeys rgt).card + (insert b K_u).card :=
                Finset.card_union_le _ _
            _ ≤ (extra.length + rgt.length) + (1 + 2) := by
                have c1 := (Finset.card_union_le (ldigitKeys extra) (rdigitKeys rgt)).trans
                  (Nat.add_le_add (card_ldigitKeys_le extra) (card_rdigitKeys_le rgt))
                have c2 := (Finset.card_insert_le b K_u).trans (Nat.add_le_add_right hKu_card 1)
                omega
            _ ≤ 18 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
        · rw [hres_eq]
          exact ⟨fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact he p h1
            · exact hu_val p h2,
            hr, by omega, by omega, hr1, hr5, hm'_val, rfl, hord_res⟩
        · rw [hres_eq]; exact hl'_len.1
        · rw [hres_eq]; exact hin
        · rw [hres_eq]
          simp only [res, m', NEFinger.mkDeep_phi, NEFinger.mkShallow_phi, NEFinger.phi_shallow]
          have : l'.length = 2 ∨ l'.length = 3 ∨ l'.length = 4 := by omega
          rcases this with h | h | h <;> simp [h]
        · rw [hres_eq]; simp [res, m']
        · rw [hres_eq]
          simpa [res, m', List.append_assoc] using htr
    | deep msz lm mm rm =>
      obtain ⟨hlm, hrm, hlm1, hlm5, hrm1, hrm5, hmm, hmsz, hmord⟩ := hm
      rcases lm with _ | ⟨⟨h_first, b⟩, lm'⟩
      · simp at hmL
      · have hlm'_len : 1 ≤ lm'.length ∧ lm'.length ≤ 4 := by
          simp at hmL hlm5; omega
        have hh_first : h_first.ValidAt (r + 1) := hlm _ List.mem_cons_self
        have hlm'_val : ∀ p ∈ lm', p.1.ValidAt (r + 1) := fun p hp =>
          hlm p (List.mem_cons_of_mem _ hp)
        set m' := NEFinger.mkDeep lm' mm rm
        have hsep_hb : ∀ x ∈ elements h_first.toBinaryTree, x < b := hmord.2.2.1
        obtain ⟨hu_val, ⟨hu2, hu3⟩, hu_in, K_u, hKu_sub, hKu_card, hKu_keys, htr_u⟩ :=
          unpackToLeftDigit_spec b hh_first hsep_hb
        set l' := extra ++ unpackToLeftDigit h_first b
        set res := NEFinger.mkDeep l' m' rgt
        have hres_eq : demoteLeft extra (.deep msz ((h_first, b) :: lm') mm rm) rgt = res := by
          simp [demoteLeft, hex2, res, m', l']
        have hin : inOrder res.toBinaryTree =
            ldigitInOrder extra ++
              inOrder (NEFinger.deep msz ((h_first, b) :: lm') mm rm).toBinaryTree ++
              rdigitInOrder rgt := by
          simp [res, m', l', inOrder_embedLeft, inOrder_embedRight, ldigitInOrder_append, hu_in,
            List.append_assoc]
        have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
        have hord_m' : Ordered m'.toBinaryTree := hmord.2.1
        have hm'_val : m'.ValidAt (r + 1) :=
          ⟨hlm'_val, hrm, hlm'_len.1, by omega, hrm1, hrm5, hmm, rfl, hord_m'⟩
        have hl'_len : 2 ≤ l'.length ∧ l'.length ≤ 4 := by
          simp only [l', List.length_append]; omega
        have hUnwrapB := topTreeTransform_unwrap_node b h_first.toBinaryTree m'.toBinaryTree hmord
        have hdisj_hb_m' : Disjoint (forestElements [h_first.toBinaryTree, .node b .nil .nil])
            (forestElements [m'.toBinaryTree]) := by
          have hpw_m := pairwise_lt_inOrder hmord
          simp only [embedLeft_cons, inOrder_node] at hpw_m
          refine disjoint_of_pairwise_lt (xs := inOrder h_first.toBinaryTree ++ [b])
            (ys := inOrder m'.toBinaryTree)
            (by simpa [m', List.append_assoc] using
              hpw_m) ?_
            (fun y hy => mem_inOrder.mpr (by simpa using hy))
          intro x hx
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          simp only [List.mem_append, List.mem_singleton, mem_inOrder]; exact hx
        have hM_unpack := topTreeTransform_trans hUnwrapB
          (topTreeTransform_frame_left htr_u
            (by intro x hx
                simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                  Finset.mem_union]
                exact Or.inl (hKu_sub hx))
            (by simp [hord_m']) hdisj_hb_m')
        have hKu_sub_m : K_u ⊆
            elements (NEFinger.deep msz ((h_first, b) :: lm') mm rm).toBinaryTree := by
          intro x hx
          simp only [NEFinger.toBinaryTree_deep,
            embedLeft_cons, mem_elements_node]
          exact Or.inr (Or.inl (hKu_sub hx))
        have hKM_sub_m : {b} ∪ K_u ⊆
            elements (NEFinger.deep msz ((h_first, b) :: lm') mm rm).toBinaryTree := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · simp only [Finset.mem_singleton] at h1; subst h1
            simp
          · exact hKu_sub_m h2
        have hLHS1 := topTreeTransform_frame_left hM_unpack
          (by simpa [m', forestElements_cons, forestElements_nil] using hKM_sub_m)
          hord_r hdisj_m_r
        have hLHS := topTreeTransform_frame_right hord_e hLHS1
          (by intro x hx; simp only [forestElements_append, forestElements_cons,
                forestElements_nil, Finset.union_empty, Finset.mem_union]
              exact Or.inl (by
                simpa [m'] using
                  hKM_sub_m hx))
          (by simpa [m'] using hdisj_e_mr)
        obtain ⟨hRHS, hRHS_sub⟩ := topTreeTransform_unwrap_deep l' rgt m'.toBinaryTree hord_res
        have htr := topTreeTransform_from_leaves hLHS hRHS (by
          ext u
          simp only [l', unwrapLeft_append, List.mem_toFinset, List.mem_filter, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false]
          tauto)
        have hK_inc : ({b} ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
            (ldigitKeys extra ∪ rdigitKeys rgt) ∪ insert b K_u := by
          intro x hx
          simp only [l', ldigitKeys_append, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          rcases hx with (h1 | h2) | ((h3 | h4) | h5)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inl h3)
          · rcases Finset.mem_insert.mp (hKu_keys h4) with rfl | hku
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hku)
          · exact Or.inl (Or.inr h5)
        have hKsub : ({b} ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
            forestElements (unwrapLeft extra ++
              [(NEFinger.deep msz ((h_first, b) :: lm') mm rm).toBinaryTree] ++
              unwrapRight rgt) := by
          intro x hx
          have hx' := hK_inc hx
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union]
          rcases Finset.mem_union.mp hx' with her | hbu
          · rcases Finset.mem_union.mp her with hex | hrx
            · exact Or.inl (Or.inl ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder extra x).mpr
                (mem_ldigitInOrder_of_mem_ldigitKeys extra hex)))
            · exact Or.inr ((mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt x).mpr
                (mem_rdigitInOrder_of_mem_rdigitKeys rgt hrx))
          · rcases Finset.mem_insert.mp hbu with rfl | hku
            · exact Or.inl (Or.inr (by simp))
            · exact Or.inl (Or.inr (hKu_sub_m hku))
        have hKcard : (({b} ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt)).card ≤ 18 := by
          calc _ ≤ ((ldigitKeys extra ∪ rdigitKeys rgt) ∪ insert b K_u).card :=
                Finset.card_le_card hK_inc
            _ ≤ (ldigitKeys extra ∪ rdigitKeys rgt).card + (insert b K_u).card :=
                Finset.card_union_le _ _
            _ ≤ (extra.length + rgt.length) + (1 + 2) := by
                have c1 := (Finset.card_union_le (ldigitKeys extra) (rdigitKeys rgt)).trans
                  (Nat.add_le_add (card_ldigitKeys_le extra) (card_rdigitKeys_le rgt))
                have c2 := (Finset.card_insert_le b K_u).trans (Nat.add_le_add_right hKu_card 1)
                omega
            _ ≤ 18 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, _, hKsub, hKcard, ?_⟩
        · rw [hres_eq]
          exact ⟨fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact he p h1
            · exact hu_val p h2,
            hr, by omega, by omega, hr1, hr5, hm'_val, rfl, hord_res⟩
        · rw [hres_eq]; exact hl'_len.1
        · rw [hres_eq]; exact hin
        · rw [hres_eq]
          have hphi_l : digitPhi l'.length = 0 := by
            have : l'.length = 2 ∨ l'.length = 3 ∨ l'.length = 4 := by omega
            rcases this with h | h | h <;> simp [h]
          have hphi_lm : digitPhi lm'.length ≤ 1 := digitPhi_le_one _
          simp only [res, m', NEFinger.mkDeep_phi, NEFinger.phi_deep,
            hphi_l]; omega
        · rw [hres_eq]; simp [res, m']
        · rw [hres_eq]
          simpa [res, m', List.append_assoc] using htr


/-- Assemble a `LeftSafe` rank-`r` finger tree from a remaining left prefix `rem` (`0..4` pairs),
an arbitrary valid rank-`(r + 1)` spine `mid`, and a valid right digit `rgt` (`1..5` pairs),
using at most one `mid.popLeft` (`O(1)` amortized, `O(mid.depth + 2)` worst-case). -/
@[expose] def buildRightOfRem (rem : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : NEFinger α × ℕ :=
  if 2 ≤ rem.length then
    (NEFinger.mkDeep rem mid rgt, 1)
  else
    match mid.popLeft with
    | none =>
        match mid with
        | .shallow _ h [] =>
            match h with
            | .node2 _ u₁ c₁ u₂ =>
                let sp := shallowPrependLeft rem u₁ ((c₁, u₂) :: rgt.reverse)
                (NEFinger.mkShallow sp.1 sp.2, 1)
            | .node3 _ u₁ c₁ u₂ c₂ u₃ =>
                let sp := shallowPrependLeft rem u₁ ((c₁, u₂) :: (c₂, u₃) :: rgt.reverse)
                (NEFinger.mkShallow sp.1 sp.2, 1)
            | .leaf =>
                let sp := shallowPrependLeft rem .leaf rgt.reverse
                (NEFinger.mkShallow sp.1 sp.2, 1)
        | _ => (NEFinger.mkDeep rem mid rgt, 1)
    | some (h_first, b, mid', w_pop) =>
        (NEFinger.mkDeep (rem ++ unpackToLeftDigit h_first b) mid' rgt, w_pop + 1)

/-- Assemble a `RightSafe` rank-`r` finger tree from a valid left digit `l` (`1..5` pairs),
an arbitrary valid rank-`(r + 1)` spine `mid`, and a remaining right suffix `rem` (`0..4` pairs,
leftmost-first!), using at most one `mid.popRight`. -/
@[expose] def buildLeftOfRem (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rem : List (α × Tree23 α)) : NEFinger α × ℕ :=
  if 2 ≤ rem.length then
    (NEFinger.mkDeep l mid rem.reverse, 1)
  else
    match mid.popRight with
    | none =>
        match mid with
        | .shallow _ h [] =>
            match h with
            | .node2 _ u₁ c₁ u₂ =>
                let sp := shallowPrependLeft l u₁ ((c₁, u₂) :: rem)
                (NEFinger.mkShallow sp.1 sp.2, 1)
            | .node3 _ u₁ c₁ u₂ c₂ u₃ =>
                let sp := shallowPrependLeft l u₁ ((c₁, u₂) :: (c₂, u₃) :: rem)
                (NEFinger.mkShallow sp.1 sp.2, 1)
            | .leaf =>
                let sp := shallowPrependLeft l .leaf rem
                (NEFinger.mkShallow sp.1 sp.2, 1)
        | _ => (NEFinger.mkDeep l mid rem.reverse, 1)
    | some (mid', b, h_last, w_pop) =>
        (NEFinger.mkDeep l mid' (rem.reverse ++ unpackToRightDigit b h_last), w_pop + 1)

/-- Full specification of `buildRightOfRem`: validity, `LeftSafe`, exact in-order traversal,
`O(1)` amortized work (`w + 2 Φ' ≤ 2 Φ_mid + 2 digitPhi rgt.length + 4`), worst-case
`w ≤ mid.depth + 2`, and `TopTreeTransform` with `K.card ≤ 18 * w`. -/
theorem buildRightOfRem_spec [LinearOrder α] {r : ℕ} {rem : List (Tree23 α × α)} {mid : NEFinger α}
    {rgt : List (α × Tree23 α)}
    (hrem : ∀ p ∈ rem, p.1.ValidAt r) (hrem4 : rem.length ≤ 4)
    (hmid : mid.ValidAt (r + 1))
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) (hr1 : 1 ≤ rgt.length) (hr5 : rgt.length ≤ 5)
    (hpw : (ldigitInOrder rem ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt).Pairwise
      (· < ·)) :
    let res := buildRightOfRem rem mid rgt
    res.1.ValidAt r ∧
    res.1.LeftSafe ∧
    inOrder res.1.toBinaryTree =
      ldigitInOrder rem ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * mid.phi + 2 * digitPhi rgt.length + 4 ∧
    res.2 ≤ mid.depth + 2 ∧
    res.1.depth ≤ mid.depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (unwrapLeft rem ++ [mid.toBinaryTree] ++ unwrapRight rgt) ∧
      K.card ≤ 18 * res.2 ∧
      TopTreeTransform (unwrapLeft rem ++ [mid.toBinaryTree] ++ unwrapRight rgt)
        [res.1.toBinaryTree] K := by
  have hord_rem : ∀ u ∈ unwrapLeft rem, Ordered u := ordered_unwrapLeft hrem
  have hord_r : ∀ u ∈ unwrapRight rgt, Ordered u := ordered_unwrapRight hr
  obtain ⟨hdisj_rem_mr, _, hdisj_m_r⟩ := disjoint_unwrap_three_left hpw
  by_cases hrem2 : 2 ≤ rem.length
  · set res := NEFinger.mkDeep rem mid rgt
    have hres_eq : buildRightOfRem rem mid rgt = (res, 1) := by
      simp [buildRightOfRem, hrem2, res]
    have hin : inOrder res.toBinaryTree =
        ldigitInOrder rem ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt := by
      simp [res, inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
    have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_deep rem rgt mid.toBinaryTree hord_res
    have hLHS : TopTreeTransform (unwrapLeft rem ++ [mid.toBinaryTree] ++ unwrapRight rgt)
        (unwrapLeft rem ++ [mid.toBinaryTree] ++ unwrapRight rgt) ∅ :=
      topTreeTransform_refl_three hord_rem hmid.ordered hord_r
    have htr := topTreeTransform_from_leaves hLHS hU (by
      ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false])
    simp only [Finset.empty_union] at htr
    have hKsub : ldigitKeys rem ∪ rdigitKeys rgt ⊆
        forestElements (unwrapLeft rem ++ [mid.toBinaryTree] ++ unwrapRight rgt) :=
      fun _ hx => mem_forestElements_three_left (hin ▸ mem_inOrder.mpr (hUsub hx))
    have hKcard : (ldigitKeys rem ∪ rdigitKeys rgt).card ≤ 18 * 1 := by
      calc (ldigitKeys rem ∪ rdigitKeys rgt).card
          ≤ (ldigitKeys rem).card + (rdigitKeys rgt).card := Finset.card_union_le _ _
        _ ≤ rem.length + rgt.length :=
            Nat.add_le_add (card_ldigitKeys_le rem) (card_rdigitKeys_le rgt)
        _ ≤ 18 * 1 := by omega
    rw [hres_eq]
    refine ⟨⟨hrem, hr, by omega, by omega, hr1, hr5, hmid, rfl, hord_res⟩,
      hrem2, hin, le_rfl, ?_, by omega, by simp [res],
      _, hKsub, hKcard, htr⟩
    have hphi_rem : digitPhi rem.length = 0 := by
      have : rem.length = 2 ∨ rem.length = 3 ∨ rem.length = 4 := by omega
      rcases this with h | h | h <;> simp [h]
    simp only [res, NEFinger.mkDeep_phi, hphi_rem]; omega
  · have hrem1 : rem.length ≤ 1 := by omega
    rcases mid.popLeft_spec hmid with
      ⟨sz_m, hm_h, hm_eq, hpop_none⟩ |
      ⟨h_first, b, mid', w_pop, hpop_some, hh_first, hmid'_val, hmid_in, hw1, hphi_pop, hw_dep,
        hdep_pop, K_pop, hKpop_sub, hKpop_card, htr_pop⟩
    · have hm_ls : mid.LeftSafe := by rw [hm_eq]; trivial
      have hdem := demoteLeft_spec hrem (by omega) hmid hm_ls hr hr1 hr5 hpw
      have hres_eq : buildRightOfRem rem mid rgt = (demoteLeft rem mid rgt, 1) := by
        rw [hm_eq] at hpop_none ⊢
        cases hm_h <;> simp [buildRightOfRem, demoteLeft, hrem2, hpop_none,
          show ¬rem.length = 2 by omega]
      rw [hres_eq]
      dsimp only
      obtain ⟨hval, hls, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ := hdem
      exact ⟨hval, hls, hin, le_rfl, by omega, by omega, hdep, K, hKsub, by omega, htr⟩
    · have hsep_hb : ∀ x ∈ elements h_first.toBinaryTree, x < b := by
        intro x hx
        have hpw_m := pairwise_lt_inOrder hmid.ordered
        rw [hmid_in] at hpw_m
        exact (List.pairwise_append.mp hpw_m).2.2 x (mem_inOrder.mpr hx) b List.mem_cons_self
      obtain ⟨hu_val, ⟨hu2, hu3⟩, hu_in, K_u, hKu_sub, hKu_card, hKu_keys, htr_u⟩ :=
        unpackToLeftDigit_spec b hh_first hsep_hb
      set l' := rem ++ unpackToLeftDigit h_first b
      set res := NEFinger.mkDeep l' mid' rgt
      have hres_eq : buildRightOfRem rem mid rgt = (res, w_pop + 1) := by
        simp [buildRightOfRem, hrem2, hpop_some, res, l']
      have hin : inOrder res.toBinaryTree =
          ldigitInOrder rem ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt := by
        simp [res, l', inOrder_embedLeft, inOrder_embedRight, ldigitInOrder_append, hu_in,
          hmid_in, List.append_assoc]
      have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
      have hl'_len : 2 ≤ l'.length ∧ l'.length ≤ 4 := by
        simp only [l', List.length_append]; omega
      have hdisj_hb_mid' : Disjoint (forestElements [h_first.toBinaryTree, .node b .nil .nil])
          (forestElements [mid'.toBinaryTree]) := by
        have hpw_m := pairwise_lt_inOrder hmid.ordered
        rw [hmid_in] at hpw_m
        refine disjoint_of_pairwise_lt (xs := inOrder h_first.toBinaryTree ++ [b])
          (ys := inOrder mid'.toBinaryTree) (by simpa [List.append_assoc] using hpw_m) ?_
          (fun y hy => mem_inOrder.mpr (by simpa using hy))
        intro x hx
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        simp only [List.mem_append, List.mem_singleton, mem_inOrder]; exact hx
      have hM_unpack := topTreeTransform_trans htr_pop
        (topTreeTransform_frame_left htr_u
          (by intro x hx
              simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                Finset.mem_union]
              exact Or.inl (hKu_sub hx))
          (by simp [hmid'_val.ordered]) hdisj_hb_mid')
      have hKu_sub_m : K_u ⊆ elements mid.toBinaryTree := by
        intro x hx
        have : x ∈ inOrder mid.toBinaryTree := by
          rw [hmid_in]; exact List.mem_append_left _ (mem_inOrder.mpr (hKu_sub hx))
        exact mem_inOrder.mp this
      have hb_sub_m : b ∈ elements mid.toBinaryTree := by
        have : b ∈ inOrder mid.toBinaryTree := by rw [hmid_in]; simp
        exact mem_inOrder.mp this
      have hKM_sub_m : K_pop ∪ K_u ⊆ elements mid.toBinaryTree :=
        Finset.union_subset hKpop_sub hKu_sub_m
      have hLHS1 := topTreeTransform_frame_left hM_unpack
        (by simpa [forestElements_cons, forestElements_nil] using hKM_sub_m)
        hord_r hdisj_m_r
      have hLHS := topTreeTransform_frame_right hord_rem hLHS1
        (by intro x hx; simp only [forestElements_append, forestElements_cons,
              forestElements_nil, Finset.union_empty, Finset.mem_union]
            exact Or.inl (hKM_sub_m hx))
        hdisj_rem_mr
      obtain ⟨hRHS, _⟩ := topTreeTransform_unwrap_deep l' rgt mid'.toBinaryTree hord_res
      have htr := topTreeTransform_from_leaves hLHS hRHS (by
        ext u
        simp only [l', unwrapLeft_append, List.mem_toFinset, List.mem_filter, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]
        tauto)
      have hK_inc : (K_pop ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
          (ldigitKeys rem ∪ rdigitKeys rgt) ∪ (insert b K_u ∪ K_pop) := by
        intro x hx
        simp only [l', ldigitKeys_append, Finset.mem_union, Finset.mem_insert] at hx ⊢
        rcases hx with (h1 | h2) | ((h3 | h4) | h5)
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inl h3)
        · rcases Finset.mem_insert.mp (hKu_keys h4) with rfl | hku
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr hku))
        · exact Or.inl (Or.inr h5)
      have hKsub : (K_pop ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt) ⊆
          forestElements (unwrapLeft rem ++ [mid.toBinaryTree] ++ unwrapRight rgt) := by
        intro x hx
        have hx' := hK_inc hx
        simp only [forestElements_append, forestElements_cons, forestElements_nil,
          Finset.union_empty, Finset.mem_union]
        rcases Finset.mem_union.mp hx' with hrr | hmp
        · rcases Finset.mem_union.mp hrr with hrx | hrgx
          · exact Or.inl (Or.inl ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder rem x).mpr
              (mem_ldigitInOrder_of_mem_ldigitKeys rem hrx)))
          · exact Or.inr ((mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt x).mpr
              (mem_rdigitInOrder_of_mem_rdigitKeys rgt hrgx))
        · rcases Finset.mem_union.mp hmp with hbu | hkp
          · rcases Finset.mem_insert.mp hbu with rfl | hku
            · exact Or.inl (Or.inr hb_sub_m)
            · exact Or.inl (Or.inr (hKu_sub_m hku))
          · exact Or.inl (Or.inr (hKpop_sub hkp))
      have hKcard : ((K_pop ∪ K_u) ∪ (ldigitKeys l' ∪ rdigitKeys rgt)).card ≤
          18 * (w_pop + 1) := by
        calc _ ≤ ((ldigitKeys rem ∪ rdigitKeys rgt) ∪ (insert b K_u ∪ K_pop)).card :=
              Finset.card_le_card hK_inc
          _ ≤ (ldigitKeys rem ∪ rdigitKeys rgt).card + (insert b K_u ∪ K_pop).card :=
              Finset.card_union_le _ _
          _ ≤ (rem.length + rgt.length) + ((1 + 2) + 14 * w_pop) := by
              have c1 := (Finset.card_union_le (ldigitKeys rem) (rdigitKeys rgt)).trans
                (Nat.add_le_add (card_ldigitKeys_le rem) (card_rdigitKeys_le rgt))
              have c2 := (Finset.card_union_le (insert b K_u) K_pop).trans
                (Nat.add_le_add ((Finset.card_insert_le b K_u).trans
                  (Nat.add_le_add_right hKu_card 1)) hKpop_card)
              omega
          _ ≤ 18 * (w_pop + 1) := by omega
      rw [hres_eq]
      dsimp only
      refine ⟨⟨fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact hrem p h1
          · exact hu_val p h2,
        hr, by omega, by omega, hr1, hr5, hmid'_val, rfl, hord_res⟩,
        hl'_len.1, hin, by omega, ?_, by omega,
        by simp [res]; omega,
        _, hKsub, hKcard,
        by simpa [res, List.append_assoc] using htr⟩
      have hphi_l' : digitPhi l'.length = 0 := by
        have : l'.length = 2 ∨ l'.length = 3 ∨ l'.length = 4 := by omega
        rcases this with h | h | h <;> simp [h]
      simp only [res, NEFinger.mkDeep_phi, hphi_l']; omega

/-- Full specification of `buildLeftOfRem`: symmetric mirror of `buildRightOfRem_spec`. -/
theorem buildLeftOfRem_spec [LinearOrder α] {r : ℕ} {l : List (Tree23 α × α)} {mid : NEFinger α}
    {rem : List (α × Tree23 α)}
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hl1 : 1 ≤ l.length) (hl5 : l.length ≤ 5)
    (hmid : mid.ValidAt (r + 1))
    (hrem : ∀ p ∈ rem, p.2.ValidAt r) (hrem4 : rem.length ≤ 4)
    (hpw : (ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder rem).Pairwise
      (· < ·)) :
    let res := buildLeftOfRem l mid rem
    res.1.ValidAt r ∧
    res.1.RightSafe ∧
    inOrder res.1.toBinaryTree =
      ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder rem ∧
    1 ≤ res.2 ∧
    res.2 + 2 * res.1.phi ≤ 2 * digitPhi l.length + 2 * mid.phi + 4 ∧
    res.2 ≤ mid.depth + 2 ∧
    res.1.depth ≤ mid.depth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rem) ∧
      K.card ≤ 18 * res.2 ∧
      TopTreeTransform (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rem)
        [res.1.toBinaryTree] K := by
  have hord_l : ∀ u ∈ unwrapLeft l, Ordered u := ordered_unwrapLeft hl
  have hord_rem : ∀ u ∈ unwrapRight rem, Ordered u := ordered_unwrapRight hrem
  obtain ⟨hdisj_l_mrem, _, hdisj_m_rem⟩ := disjoint_unwrap_three_right hpw
  by_cases hrem2 : 2 ≤ rem.length
  · set res := NEFinger.mkDeep l mid rem.reverse
    have hres_eq : buildLeftOfRem l mid rem = (res, 1) := by
      simp [buildLeftOfRem, hrem2, res]
    have hin : inOrder res.toBinaryTree =
        ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder rem := by
      simp [res, inOrder_embedLeft, inOrder_embedRight, rdigitInOrder_reverse, List.append_assoc]
    have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_deep l rem.reverse mid.toBinaryTree hord_res
    have hLHS : TopTreeTransform (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rem)
        (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rem) ∅ :=
      topTreeTransform_refl_three hord_l hmid.ordered hord_rem
    have htr := topTreeTransform_from_leaves hLHS hU (by
      ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, unwrapRight_reverse])
    simp only [Finset.empty_union] at htr
    have hKsub : ldigitKeys l ∪ rdigitKeys rem.reverse ⊆
        forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rem) :=
      fun _ hx => mem_forestElements_three_right (hin ▸ mem_inOrder.mpr (hUsub hx))
    have hKcard : (ldigitKeys l ∪ rdigitKeys rem.reverse).card ≤ 18 * 1 := by
      calc (ldigitKeys l ∪ rdigitKeys rem.reverse).card
          ≤ (ldigitKeys l).card + (rdigitKeys rem.reverse).card := Finset.card_union_le _ _
        _ ≤ l.length + rem.reverse.length :=
            Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le _)
        _ ≤ 18 * 1 := by simp; omega
    rw [hres_eq]
    refine ⟨⟨hl, fun p hp => hrem p (List.mem_reverse.mp hp), hl1, hl5, by simp; omega,
      by simp; omega, hmid, rfl, hord_res⟩,
      by simp [res, hrem2], hin, le_rfl, ?_, by omega,
      by simp [res], _, hKsub, hKcard, htr⟩
    have hphi_rem : digitPhi rem.reverse.length = 0 := by
      have : rem.length = 2 ∨ rem.length = 3 ∨ rem.length = 4 := by omega
      rcases this with h | h | h <;> simp [h]
    simp only [res, NEFinger.mkDeep_phi, hphi_rem]; omega
  · have hrem1 : rem.length ≤ 1 := by omega
    rcases mid.popRight_spec hmid with
      ⟨sz_m, hm_h, hm_eq, hpop_none⟩ |
      ⟨mid', b, h_last, w_pop, hpop_some, hmid'_val, hh_last, hmid_in, hw1, hphi_pop, hw_dep,
        hdep_pop, K_pop, hKpop_sub, hKpop_card, htr_pop⟩
    · have hm_rs : mid.RightSafe := by rw [hm_eq]; trivial
      have hdem := demoteRight_spec hl hl1 hl5 hmid hm_rs hrem (by omega) hpw
      have hres_eq : buildLeftOfRem l mid rem = (demoteRight l mid rem, 1) := by
        rw [hm_eq] at hpop_none ⊢
        have hne2 : rem.length ≠ 2 := by omega
        cases hm_h with
        | leaf => simp [buildLeftOfRem, demoteRight_shallow_nil_leaf _ _ _ hne2, hrem2, hpop_none]
        | node2 _ _ _ _ =>
          simp [buildLeftOfRem, demoteRight_shallow_nil_node2 _ _ _ _ _ _ _ hne2, hrem2, hpop_none]
        | node3 _ _ _ _ _ _ =>
          simp [buildLeftOfRem, demoteRight_shallow_nil_node3 _ _ _ _ _ _ _ _ _ hne2,
            hrem2, hpop_none]
      rw [hres_eq]
      dsimp only
      obtain ⟨hval, hrs, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ := hdem
      exact ⟨hval, hrs, hin, le_rfl, by omega, by omega, hdep, K, hKsub, by omega, htr⟩
    · have hsep_bh : ∀ x ∈ elements h_last.toBinaryTree, b < x := by
        intro x hx
        have hpw_m := pairwise_lt_inOrder hmid.ordered
        rw [hmid_in] at hpw_m
        exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw_m).2.1).1 x (mem_inOrder.mpr hx)
      obtain ⟨hu_val, ⟨hu2, hu3⟩, hu_in, K_u, hKu_sub, hKu_card, hKu_keys, htr_u⟩ :=
        unpackToRightDigit_spec b hh_last hsep_bh
      set rgt' := rem.reverse ++ unpackToRightDigit b h_last
      set res := NEFinger.mkDeep l mid' rgt'
      have hres_eq : buildLeftOfRem l mid rem = (res, w_pop + 1) := by
        simp [buildLeftOfRem, hrem2, hpop_some, res, rgt']
      have hin : inOrder res.toBinaryTree =
          ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder rem := by
        simp [res, rgt', inOrder_embedLeft, inOrder_embedRight, rdigitInOrder_append,
          rdigitInOrder_reverse, hu_in, hmid_in, List.append_assoc]
      have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
      have hrgt'_len : 2 ≤ rgt'.length ∧ rgt'.length ≤ 4 := by
        simp only [rgt', List.length_append, List.length_reverse]; omega
      have hdisj_mid'_bh : Disjoint (forestElements [mid'.toBinaryTree])
          (forestElements [.node b .nil .nil, h_last.toBinaryTree]) := by
        have hpw_m := pairwise_lt_inOrder hmid.ordered
        rw [hmid_in] at hpw_m
        refine disjoint_of_pairwise_lt (xs := inOrder mid'.toBinaryTree)
          (ys := b :: inOrder h_last.toBinaryTree) hpw_m
          (fun x hx => mem_inOrder.mpr (by simpa using hx)) ?_
        intro y hy
        simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
          elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
        simp only [List.mem_cons, mem_inOrder]; exact hy
      have hM_unpack := topTreeTransform_trans htr_pop
        (topTreeTransform_frame_right (by simp [hmid'_val.ordered]) htr_u
          (by intro x hx
              simp only [forestElements_cons, forestElements_nil, Finset.union_empty,
                Finset.mem_union]
              exact Or.inr (hKu_sub hx))
          hdisj_mid'_bh)
      have hKu_sub_m : K_u ⊆ elements mid.toBinaryTree := by
        intro x hx
        have : x ∈ inOrder mid.toBinaryTree := by
          rw [hmid_in]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_inOrder.mpr (hKu_sub hx)))
        exact mem_inOrder.mp this
      have hb_sub_m : b ∈ elements mid.toBinaryTree := by
        have : b ∈ inOrder mid.toBinaryTree := by rw [hmid_in]; simp
        exact mem_inOrder.mp this
      have hKM_sub_m : K_pop ∪ K_u ⊆ elements mid.toBinaryTree :=
        Finset.union_subset hKpop_sub hKu_sub_m
      have hLHS1 := topTreeTransform_frame_left hM_unpack
        (by simpa [forestElements_cons, forestElements_nil] using hKM_sub_m)
        hord_rem hdisj_m_rem
      have hLHS := topTreeTransform_frame_right hord_l hLHS1
        (by intro x hx; simp only [forestElements_append, forestElements_cons,
              forestElements_nil, Finset.union_empty, Finset.mem_union]
            exact Or.inl (hKM_sub_m hx))
        hdisj_l_mrem
      obtain ⟨hRHS, _⟩ := topTreeTransform_unwrap_deep l rgt' mid'.toBinaryTree hord_res
      have htr := topTreeTransform_from_leaves hLHS hRHS (by
        ext u
        simp only [rgt', unwrapRight_append, List.mem_toFinset, List.mem_filter, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, unwrapRight_reverse]
        tauto)
      have hK_inc : (K_pop ∪ K_u) ∪ (ldigitKeys l ∪ rdigitKeys rgt') ⊆
          (ldigitKeys l ∪ rdigitKeys rem) ∪ (insert b K_u ∪ K_pop) := by
        intro x hx
        simp only [rgt', rdigitKeys_append, rdigitKeys_reverse, Finset.mem_union,
          Finset.mem_insert] at hx ⊢
        rcases hx with (h1 | h2) | (h3 | (h4 | h5))
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inl h3)
        · exact Or.inl (Or.inr h4)
        · rcases Finset.mem_insert.mp (hKu_keys h5) with rfl | hku
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr hku))
      have hKsub : (K_pop ∪ K_u) ∪ (ldigitKeys l ∪ rdigitKeys rgt') ⊆
          forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rem) := by
        intro x hx
        have hx' := hK_inc hx
        simp only [forestElements_append, forestElements_cons, forestElements_nil,
          Finset.union_empty, Finset.mem_union]
        rcases Finset.mem_union.mp hx' with hlr | hmp
        · rcases Finset.mem_union.mp hlr with hlx | hrx
          · exact Or.inl (Or.inl ((mem_elements_unwrapLeft_iff_mem_ldigitInOrder l x).mpr
              (mem_ldigitInOrder_of_mem_ldigitKeys l hlx)))
          · exact Or.inr ((mem_elements_unwrapRight_iff_mem_shallowTailInOrder rem x).mpr
              (mem_shallowTailInOrder_of_mem_rdigitKeys rem hrx))
        · rcases Finset.mem_union.mp hmp with hbu | hkp
          · rcases Finset.mem_insert.mp hbu with rfl | hku
            · exact Or.inl (Or.inr hb_sub_m)
            · exact Or.inl (Or.inr (hKu_sub_m hku))
          · exact Or.inl (Or.inr (hKpop_sub hkp))
      have hKcard : ((K_pop ∪ K_u) ∪ (ldigitKeys l ∪ rdigitKeys rgt')).card ≤
          18 * (w_pop + 1) := by
        calc _ ≤ ((ldigitKeys l ∪ rdigitKeys rem) ∪ (insert b K_u ∪ K_pop)).card :=
              Finset.card_le_card hK_inc
          _ ≤ (ldigitKeys l ∪ rdigitKeys rem).card + (insert b K_u ∪ K_pop).card :=
              Finset.card_union_le _ _
          _ ≤ (l.length + rem.length) + ((1 + 2) + 14 * w_pop) := by
              have c1 := (Finset.card_union_le (ldigitKeys l) (rdigitKeys rem)).trans
                (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le rem))
              have c2 := (Finset.card_union_le (insert b K_u) K_pop).trans
                (Nat.add_le_add ((Finset.card_insert_le b K_u).trans
                  (Nat.add_le_add_right hKu_card 1)) hKpop_card)
              omega
          _ ≤ 18 * (w_pop + 1) := by omega
      rw [hres_eq]
      dsimp only
      refine ⟨⟨hl, fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact hrem p (List.mem_reverse.mp h1)
          · exact hu_val p h2,
        hl1, hl5, by omega, by omega, hmid'_val, rfl, hord_res⟩,
        hrgt'_len.1, hin, by omega, ?_, by omega,
        by simp [res]; omega,
        _, hKsub, hKcard,
        by simpa [res, List.append_assoc] using htr⟩
      have hphi_r' : digitPhi rgt'.length = 0 := by
        have : rgt'.length = 2 ∨ rgt'.length = 3 ∨ rgt'.length = 4 := by omega
        rcases this with h | h | h <;> simp [h]
      simp only [res, NEFinger.mkDeep_phi, hphi_r']; omega

end BuildOfRem

end Papers.arxiv_2110_11836

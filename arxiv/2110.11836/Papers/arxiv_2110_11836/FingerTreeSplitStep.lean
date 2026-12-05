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

public import Papers.arxiv_2110_11836.FingerTreeSplitAux

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous Finger Search Tree: Rank-Demotion Split Step

This module proves the specifications of the `O(1)` worst-case rank-demotion assemblers
(`assembleLeft_spec`, `assembleRight_spec`, `assembleLeftSep_spec`, `assembleRightSep_spec`)
and combines them into `demoteSplitStep` / `demoteSplitStep_spec`, which lifts a rank-`(r + 1)`
split result `SplitRes` from the inner spine `mid` of a `deep` node back to rank `r`.

## Main definitions

* `optLForest`, `optRForest`, `optLInOrder`, `optRInOrder`: forest and in-order views of optional
  rank-`(r + 1)` side results.
* `demoteSplitStep`: `O(1)` worst-case rank `(r + 1) → r` ascent of a `SplitRes`.

## Main results

* `topTreeTransform_frame_mid`, `topTreeTransform_frame_sides`: 3-way forest framing combinators.
* `assembleLeft_spec`, `assembleRight_spec`, `assembleLeftSep_spec`, `assembleRightSep_spec`.
* `demoteSplitStep_spec`: validity, safety, exact in-order preservation, size monotonicity,
  potential bound `2 * Φ' ≤ 2 * digitPhi l + 2 * Φ_m + 2 * digitPhi rgt + 4`, depth bound,
  and `TopTreeTransform` with `K.card ≤ 38`.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section SplitStepHelpers

variable {α : Type*}

/-- Forest view of an optional `(NEFinger, separator)` on the left. -/
@[expose] def optLForest : Option (NEFinger α × α) → List (BinaryTree α)
  | none => []
  | some (L, a) => [L.toBinaryTree, .node a .nil .nil]

/-- Forest view of an optional `(separator, NEFinger)` on the right. -/
@[expose] def optRForest : Option (α × NEFinger α) → List (BinaryTree α)
  | none => []
  | some (b, R) => [.node b .nil .nil, R.toBinaryTree]

/-- In-order list of an optional `(NEFinger, separator)` on the left. -/
@[expose] def optLInOrder : Option (NEFinger α × α) → List α
  | none => []
  | some (L, a) => inOrder L.toBinaryTree ++ [a]

/-- In-order list of an optional `(separator, NEFinger)` on the right. -/
@[expose] def optRInOrder : Option (α × NEFinger α) → List α
  | none => []
  | some (b, R) => b :: inOrder R.toBinaryTree

@[simp] theorem optLForest_none : optLForest (none : Option (NEFinger α × α)) = [] := rfl

@[simp] theorem optLForest_some (L : NEFinger α) (a : α) :
    optLForest (some (L, a)) = [L.toBinaryTree, .node a .nil .nil] := rfl

@[simp] theorem optRForest_none : optRForest (none : Option (α × NEFinger α)) = [] := rfl

@[simp] theorem optRForest_some (b : α) (R : NEFinger α) :
    optRForest (some (b, R)) = [.node b .nil .nil, R.toBinaryTree] := rfl

@[simp] theorem optLInOrder_none : optLInOrder (none : Option (NEFinger α × α)) = [] := rfl

@[simp] theorem optLInOrder_some (L : NEFinger α) (a : α) :
    optLInOrder (some (L, a)) = inOrder L.toBinaryTree ++ [a] := rfl

@[simp] theorem optRInOrder_none : optRInOrder (none : Option (α × NEFinger α)) = [] := rfl

@[simp] theorem optRInOrder_some (b : α) (R : NEFinger α) :
    optRInOrder (some (b, R)) = b :: inOrder R.toBinaryTree := rfl

theorem mem_forestElements_optLForest [LinearOrder α] (L? : Option (NEFinger α × α)) (x : α) :
    x ∈ forestElements (optLForest L?) ↔ x ∈ optLInOrder L? := by
  cases L? with
  | none => simp [optLForest, optLInOrder]
  | some p =>
    rcases p with ⟨L, a⟩
    simp [optLForest, optLInOrder, elements, mem_inOrder, or_comm]

theorem mem_forestElements_optRForest [LinearOrder α] (R? : Option (α × NEFinger α)) (x : α) :
    x ∈ forestElements (optRForest R?) ↔ x ∈ optRInOrder R? := by
  cases R? with
  | none => simp [optRForest, optRInOrder]
  | some p =>
    rcases p with ⟨b, R⟩
    simp [optRForest, optRInOrder, elements, mem_inOrder]

/-- Frame a `TopTreeTransform` in the middle of a 3-part forest `FL ++ M ++ FR`. -/
theorem topTreeTransform_frame_mid [LinearOrder α]
    {FL M M' FR : List (BinaryTree α)} {K : Finset α}
    (hL : ∀ u ∈ FL, Ordered u) (hM : TopTreeTransform M M' K) (hK : K ⊆ forestElements M)
    (hR : ∀ u ∈ FR, Ordered u)
    (hd1 : Disjoint (forestElements FL) (forestElements (M ++ FR)))
    (hd2 : Disjoint (forestElements M) (forestElements FR)) :
    TopTreeTransform (FL ++ M ++ FR) (FL ++ M' ++ FR) K ∧
      K ⊆ forestElements (FL ++ M ++ FR) := by
  have h1 := topTreeTransform_frame_left hM hK hR hd2
  have hK1 : K ⊆ forestElements (M ++ FR) := by
    intro x hx; rw [forestElements_append]; exact Finset.mem_union_left _ (hK hx)
  have h2 := topTreeTransform_frame_right hL h1 hK1 hd1
  refine ⟨by simpa [List.append_assoc] using h2, fun x hx => ?_⟩
  rw [forestElements_append, forestElements_append]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (hK hx))

/-- Frame two independent `TopTreeTransform`s on the left and right of a middle forest `M`. -/
theorem topTreeTransform_frame_sides [LinearOrder α]
    {FL GL M FR GR : List (BinaryTree α)} {KL KR : Finset α}
    (hL : TopTreeTransform FL GL KL) (hKL : KL ⊆ forestElements FL)
    (hM : ∀ u ∈ M, Ordered u)
    (hR : TopTreeTransform FR GR KR) (hKR : KR ⊆ forestElements FR)
    (hd1 : Disjoint (forestElements FL) (forestElements (M ++ FR)))
    (hd2 : Disjoint (forestElements (FL ++ M)) (forestElements FR)) :
    TopTreeTransform (FL ++ M ++ FR) (GL ++ M ++ GR) (KL ∪ KR) ∧
      KL ∪ KR ⊆ forestElements (FL ++ M ++ FR) := by
  have hMR : ∀ u ∈ M ++ FR, Ordered u := fun u hu =>
    (List.mem_append.mp hu).elim (hM u) (hR.1 u)
  have hStep1 := topTreeTransform_frame_left hL hKL hMR hd1
  have hGM : ∀ u ∈ GL ++ M, Ordered u := fun u hu =>
    (List.mem_append.mp hu).elim (hL.2.1 u) (hM u)
  have hd2' : Disjoint (forestElements (GL ++ M)) (forestElements FR) := by
    rw [forestElements_append, ← hL.2.2.2.2.1, ← forestElements_append]
    exact hd2
  have hStep2 := topTreeTransform_frame_right hGM hR hKR hd2'
  have htr := topTreeTransform_trans (by simpa [List.append_assoc] using hStep1) hStep2
  refine ⟨by simpa [List.append_assoc] using htr, Finset.union_subset ?_ ?_⟩
  · intro x hx
    rw [forestElements_append, forestElements_append]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hKL hx))
  · intro x hx
    rw [forestElements_append]
    exact Finset.mem_union_right _ (hKR hx)

/-- Specification of `assembleLeft`: `O(1)` rank-`r` `RightSafe` assembly with `K.card ≤ 18`. -/
theorem assembleLeft_spec [LinearOrder α] {r : ℕ}
    {l : List (Tree23 α × α)} {L? : Option (NEFinger α × α)}
    {pre : List (Tree23 α × α)} {u : Tree23 α}
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hl1 : 1 ≤ l.length) (hl5 : l.length ≤ 5)
    (hL : match L? with | none => True | some (L, _) => L.ValidAt (r + 1) ∧ L.RightSafe)
    (hpre : ∀ p ∈ pre, p.1.ValidAt r) (hpre1 : pre.length ≤ 1) (hu : u.ValidAt r)
    (hpw : (ldigitInOrder l ++ optLInOrder L? ++ ldigitInOrder pre ++
      inOrder u.toBinaryTree).Pairwise (· < ·)) :
    let res := assembleLeft l L? pre u
    res.ValidAt r ∧ res.RightSafe ∧
    inOrder res.toBinaryTree =
      ldigitInOrder l ++ optLInOrder L? ++ ldigitInOrder pre ++ inOrder u.toBinaryTree ∧
    2 * res.phi ≤ 2 * digitPhi l.length + 2 * (L?.map (·.1.phi)).getD 0 + 2 ∧
    res.depth ≤ (L?.map (·.1.depth)).getD 0 + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (unwrapLeft l ++ optLForest L? ++ unwrapLeft pre ++ [u.toBinaryTree]) ∧
      K.card ≤ 18 ∧
      TopTreeTransform (unwrapLeft l ++ optLForest L? ++ unwrapLeft pre ++ [u.toBinaryTree])
        [res.toBinaryTree] K := by
  cases L? with
  | none =>
    set sp := shallowPrependLeft (l ++ pre) u []
    set res := NEFinger.mkShallow sp.1 sp.2
    have hin : inOrder res.toBinaryTree =
        ldigitInOrder l ++ optLInOrder (none : Option (NEFinger α × α)) ++
        ldigitInOrder pre ++ inOrder u.toBinaryTree := by
      simp only [res, sp, NEFinger.mkShallow_toBinaryTree,
        optLInOrder, List.append_nil]
      rw [shallowPrependLeft_inOrder]
      simp [ldigitInOrder_append, List.append_assoc]
    have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
    have hlp : ∀ p ∈ l ++ pre, p.1.ValidAt r := fun p hp =>
      (List.mem_append.mp hp).elim (hl p) (hpre p)
    have hsp_val := shallowPrependLeft_validAt (tail := []) hlp hu (by simp)
    have hval : res.ValidAt r := ⟨hsp_val.1, hsp_val.2, by
      simp [sp, shallowPrependLeft_length]; omega, rfl, hord_res⟩
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_res
    have hLHS : TopTreeTransform (unwrapLeft l ++ optLForest (none : Option (NEFinger α × α)) ++
        unwrapLeft pre ++ [u.toBinaryTree])
        (unwrapLeft l ++ optLForest (none : Option (NEFinger α × α)) ++
          unwrapLeft pre ++ [u.toBinaryTree]) ∅ :=
      topTreeTransform_refl (fun g hg => by
        simp only [optLForest, List.append_nil, List.mem_append, List.mem_singleton] at hg
        rcases hg with (h1 | h2) | rfl
        · exact ordered_unwrapLeft hl g h1
        · exact ordered_unwrapLeft hpre g h2
        · exact hu.ordered)
    have htr := topTreeTransform_from_leaves hLHS hU (by
      ext g
      simp only [optLForest, List.append_nil, List.mem_toFinset, List.mem_filter, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false]
      have hsp := shallowPrependLeft_unwrap (l ++ pre) u [] g
      simp only [sp, unwrapLeft_append, unwrapRight_nil, List.mem_append,
        List.mem_cons] at hsp ⊢
      grind)
    simp only [Finset.empty_union] at htr
    have hKsub : rdigitKeys sp.2 ⊆
        forestElements (unwrapLeft l ++ optLForest (none : Option (NEFinger α × α)) ++
          unwrapLeft pre ++ [u.toBinaryTree]) := by
      intro x hx
      have hmem : x ∈ ldigitInOrder l ++ ldigitInOrder pre ++ inOrder u.toBinaryTree := by
        have h1 : x ∈ inOrder res.toBinaryTree := mem_inOrder.mpr (hUsub hx)
        rw [hin] at h1
        simpa [optLInOrder] using h1
      simp only [optLForest, List.append_nil, forestElements_append, forestElements_cons,
        forestElements_nil, Finset.union_empty, Finset.mem_union,
        mem_elements_unwrapLeft_iff_mem_ldigitInOrder, List.mem_append] at hmem ⊢
      rcases hmem with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (mem_inOrder.mp h3)
    have hKcard : (rdigitKeys sp.2).card ≤ 18 := by
      have hlen : sp.2.length = l.length + pre.length := by
        simp [sp, shallowPrependLeft_length]
      exact (card_rdigitKeys_le _).trans (by omega)
    refine ⟨hval, trivial, hin, by simp,
      by simp, rdigitKeys sp.2, hKsub, hKcard,
      by simpa [res, sp] using htr⟩
  | some p =>
    rcases p with ⟨L, a⟩
    obtain ⟨hLv, hLR⟩ := hL
    rcases pre with _ | ⟨⟨v, d⟩, pre_rem⟩
    · have he : ∀ q ∈ [(a, u)], q.2.ValidAt r := fun q hq => by
        rcases List.mem_singleton.mp hq with rfl; exact hu
      have hpw' : (ldigitInOrder l ++ inOrder L.toBinaryTree ++
          shallowTailInOrder [(a, u)]).Pairwise (· < ·) := by
        simpa [optLInOrder, List.append_assoc] using hpw
      obtain ⟨hval, hrs, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ :=
        demoteRight_spec hl hl1 hl5 hLv hLR he (by simp) hpw'
      refine ⟨hval, hrs, by simpa [optLInOrder, List.append_assoc] using hin, by simpa using hphi,
        by simpa using hdep,
        K, by simpa [optLForest, List.append_assoc] using hKsub,
        hKcard, by simpa [optLForest, List.append_assoc] using htr⟩
    · cases pre_rem with
      | cons _ _ => simp at hpre1
      | nil =>
        have hv : v.ValidAt r := hpre (v, d) (by simp)
        have he : ∀ q ∈ [(a, v), (d, u)], q.2.ValidAt r := fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> assumption
        have hpw' : (ldigitInOrder l ++ inOrder L.toBinaryTree ++
            shallowTailInOrder [(a, v), (d, u)]).Pairwise (· < ·) := by
          simpa [optLInOrder, List.append_assoc] using hpw
        obtain ⟨hval, hrs, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ :=
          demoteRight_spec hl hl1 hl5 hLv hLR he (by simp) hpw'
        refine ⟨hval, hrs, by simpa [optLInOrder, List.append_assoc] using hin, by simpa using hphi,
          by simpa using hdep,
          K, by simpa [optLForest, List.append_assoc] using hKsub,
          hKcard, by simpa [optLForest, List.append_assoc] using htr⟩

/-- Specification of `assembleRight`: symmetric mirror of `assembleLeft_spec`. -/
theorem assembleRight_spec [LinearOrder α] {r : ℕ}
    {u : Tree23 α} {suf : List (α × Tree23 α)}
    {R? : Option (α × NEFinger α)} {rgt : List (α × Tree23 α)}
    (hu : u.ValidAt r) (hsuf : ∀ p ∈ suf, p.2.ValidAt r) (hsuf1 : suf.length ≤ 1)
    (hR : match R? with | none => True | some (_, R) => R.ValidAt (r + 1) ∧ R.LeftSafe)
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) (hr1 : 1 ≤ rgt.length) (hr5 : rgt.length ≤ 5)
    (hpw : (inOrder u.toBinaryTree ++ shallowTailInOrder suf ++ optRInOrder R? ++
      rdigitInOrder rgt).Pairwise (· < ·)) :
    let res := assembleRight u suf R? rgt
    res.ValidAt r ∧ res.LeftSafe ∧
    inOrder res.toBinaryTree =
      inOrder u.toBinaryTree ++ shallowTailInOrder suf ++ optRInOrder R? ++ rdigitInOrder rgt ∧
    2 * res.phi ≤ 2 * (R?.map (·.2.phi)).getD 0 + 2 * digitPhi rgt.length + 2 ∧
    res.depth ≤ (R?.map (·.2.depth)).getD 0 + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements ([u.toBinaryTree] ++ unwrapRight suf ++ optRForest R? ++
        unwrapRight rgt) ∧
      K.card ≤ 18 ∧
      TopTreeTransform ([u.toBinaryTree] ++ unwrapRight suf ++ optRForest R? ++ unwrapRight rgt)
        [res.toBinaryTree] K := by
  cases R? with
  | none =>
    set res := NEFinger.mkShallow u (suf ++ rgt.reverse)
    have hin : inOrder res.toBinaryTree =
        inOrder u.toBinaryTree ++ shallowTailInOrder suf ++
        optRInOrder (none : Option (α × NEFinger α)) ++ rdigitInOrder rgt := by
      simp [res, inOrder_embedShallow, shallowTailInOrder_append,
        rdigitInOrder_eq_shallowTailInOrder_reverse, optRInOrder, List.append_assoc]
    have hord_res : Ordered res.toBinaryTree := ordered_iff_inOrder_pairwise.mpr (hin ▸ hpw)
    have hval : res.ValidAt r := ⟨hu, fun p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · exact hsuf p h1
      · exact hr p (List.mem_reverse.mp h2),
      by simp; omega, rfl, hord_res⟩
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow u (suf ++ rgt.reverse) hord_res
    have hLHS : TopTreeTransform ([u.toBinaryTree] ++ unwrapRight suf ++
        optRForest (none : Option (α × NEFinger α)) ++ unwrapRight rgt)
        ([u.toBinaryTree] ++ unwrapRight suf ++
          optRForest (none : Option (α × NEFinger α)) ++ unwrapRight rgt) ∅ :=
      topTreeTransform_refl (fun g hg => by
        simp only [optRForest, List.append_nil, List.mem_append, List.mem_singleton] at hg
        rcases hg with (rfl | h1) | h2
        · exact hu.ordered
        · exact ordered_unwrapRight hsuf g h1
        · exact ordered_unwrapRight hr g h2)
    have htr := topTreeTransform_from_leaves hLHS hU (by
      ext g
      simp only [optRForest, List.append_nil, unwrapRight_append, List.mem_toFinset,
        List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        unwrapRight_reverse]
      grind)
    simp only [Finset.empty_union] at htr
    have hKsub : rdigitKeys (suf ++ rgt.reverse) ⊆
        forestElements ([u.toBinaryTree] ++ unwrapRight suf ++
          optRForest (none : Option (α × NEFinger α)) ++ unwrapRight rgt) := by
      intro x hx
      have hmem : x ∈ inOrder u.toBinaryTree ++ shallowTailInOrder suf ++ rdigitInOrder rgt := by
        have h1 : x ∈ inOrder res.toBinaryTree := mem_inOrder.mpr (hUsub hx)
        rw [hin] at h1
        simpa [optRInOrder] using h1
      simp only [optRForest, List.append_nil, forestElements_append, forestElements_cons,
        forestElements_nil, Finset.union_empty, Finset.mem_union, List.mem_append] at hmem ⊢
      rcases hmem with (h1 | h2) | h3
      · exact Or.inl (Or.inl (mem_inOrder.mp h1))
      · exact Or.inl (Or.inr ((mem_elements_unwrapRight_iff_mem_shallowTailInOrder suf x).mpr h2))
      · exact Or.inr ((mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt x).mpr h3)
    have hKcard : (rdigitKeys (suf ++ rgt.reverse)).card ≤ 18 :=
      (card_rdigitKeys_le _).trans (by simp; omega)
    refine ⟨hval, trivial, hin, by simp,
      by simp, rdigitKeys (suf ++ rgt.reverse),
      hKsub, hKcard, by simpa [res]
        using htr⟩
  | some p =>
    rcases p with ⟨b, R⟩
    obtain ⟨hRv, hRL⟩ := hR
    rcases suf with _ | ⟨⟨d, v⟩, suf_rem⟩
    · have he : ∀ q ∈ [(u, b)], q.1.ValidAt r := fun q hq => by
        rcases List.mem_singleton.mp hq with rfl; exact hu
      have hpw' : (ldigitInOrder [(u, b)] ++ inOrder R.toBinaryTree ++
          rdigitInOrder rgt).Pairwise (· < ·) := by
        simpa [optRInOrder, List.append_assoc] using hpw
      obtain ⟨hval, hls, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ :=
        demoteLeft_spec he (by simp) hRv hRL hr hr1 hr5 hpw'
      refine ⟨hval, hls, by simpa [optRInOrder, List.append_assoc] using hin, by simpa using hphi,
        by simpa using hdep,
        K, by simpa [optRForest, List.append_assoc] using hKsub,
        hKcard, by simpa [optRForest, List.append_assoc] using htr⟩
    · cases suf_rem with
      | cons _ _ => simp at hsuf1
      | nil =>
        have hv : v.ValidAt r := hsuf (d, v) (by simp)
        have he : ∀ q ∈ [(u, d), (v, b)], q.1.ValidAt r := fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> assumption
        have hpw' : (ldigitInOrder [(u, d), (v, b)] ++ inOrder R.toBinaryTree ++
            rdigitInOrder rgt).Pairwise (· < ·) := by
          simpa [optRInOrder, List.append_assoc] using hpw
        obtain ⟨hval, hls, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ :=
          demoteLeft_spec he (by simp) hRv hRL hr hr1 hr5 hpw'
        refine ⟨hval, hls, by simpa [optRInOrder, List.append_assoc] using hin, by simpa using hphi,
          by simpa using hdep,
          K, by simpa [optRForest, List.append_assoc] using hKsub,
          hKcard, by simpa [optRForest, List.append_assoc] using htr⟩

/-- Specification of `assembleLeftSep`: `O(1)` rank-`r` `(RightSafe NEFinger, separator)`
assembly. -/
theorem assembleLeftSep_spec [LinearOrder α] {r : ℕ}
    {l : List (Tree23 α × α)} {L? : Option (NEFinger α × α)} (fb : α)
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hl1 : 1 ≤ l.length) (hl5 : l.length ≤ 5)
    (hL : match L? with | none => True | some (L, _) => L.ValidAt (r + 1) ∧ L.RightSafe)
    (hpw : (ldigitInOrder l ++ optLInOrder L?).Pairwise (· < ·)) :
    let res := assembleLeftSep l L? fb
    res.1.ValidAt r ∧ res.1.RightSafe ∧
    inOrder res.1.toBinaryTree ++ [res.2] = ldigitInOrder l ++ optLInOrder L? ∧
    2 * res.1.phi ≤ 2 * digitPhi l.length + 2 * (L?.map (·.1.phi)).getD 0 + 2 ∧
    res.1.depth ≤ (L?.map (·.1.depth)).getD 0 + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (unwrapLeft l ++ optLForest L?) ∧
      K.card ≤ 18 ∧
      TopTreeTransform (unwrapLeft l ++ optLForest L?)
        [res.1.toBinaryTree, .node res.2 .nil .nil] K := by
  cases L? with
  | none =>
    have hl_ne : l ≠ [] := by intro h; subst h; simp at hl1
    obtain ⟨init, ⟨t_last, a_last⟩, hl_eq⟩ := (List.eq_nil_or_concat l).resolve_left hl_ne
    rw [List.concat_eq_append] at hl_eq
    have hdl : l.dropLast = init := by rw [hl_eq]; simp
    have hgl : l.getLast? = some (t_last, a_last) := by rw [hl_eq]; simp
    set sp := shallowPrependLeft init t_last []
    set res := NEFinger.mkShallow sp.1 sp.2
    have hres_eq : assembleLeftSep l none fb = (res, a_last) :=
      assembleLeftSep_none_of_getLast hdl hgl
    have hin : inOrder res.toBinaryTree ++ [a_last] =
        ldigitInOrder l ++ optLInOrder (none : Option (NEFinger α × α)) := by
      rw [hl_eq]
      simp only [res, sp, NEFinger.mkShallow_toBinaryTree,
        optLInOrder, List.append_nil]
      rw [shallowPrependLeft_inOrder]
      simp [ldigitInOrder_append, List.append_assoc]
    have hpw_res : (inOrder res.toBinaryTree ++ [a_last]).Pairwise (· < ·) := hin ▸ hpw
    have hord_res : Ordered res.toBinaryTree :=
      ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp hpw_res).1
    have hinit_val : ∀ p ∈ init, p.1.ValidAt r := fun p hp =>
      hl p (by rw [hl_eq]; exact List.mem_append_left _ hp)
    have ht_last_val : t_last.ValidAt r := hl (t_last, a_last) (by rw [hl_eq]; simp)
    have hsp_val := shallowPrependLeft_validAt (tail := []) hinit_val ht_last_val (by simp)
    have hinit_len : init.length ≤ 4 := by
      rw [hl_eq, List.length_append, List.length_singleton] at hl5; omega
    have hval : res.ValidAt r := ⟨hsp_val.1, hsp_val.2, by
      simp [sp, shallowPrependLeft_length]; omega, rfl, hord_res⟩
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_res
    have hdisj : Disjoint (forestElements [res.toBinaryTree])
        (forestElements [.node a_last .nil .nil]) := by
      refine disjoint_of_pairwise_lt hpw_res
        (fun x hx => mem_inOrder.mpr (by simpa using hx))
        (fun y hy => by simpa [elements] using hy)
    have hRHS := topTreeTransform_frame_left hU
      (by simpa [forestElements_cons, forestElements_nil] using hUsub)
      (by simp [ordered_single_key]) hdisj
    have hLHS : TopTreeTransform (unwrapLeft l ++ optLForest (none : Option (NEFinger α × α)))
        (unwrapLeft l ++ optLForest (none : Option (NEFinger α × α))) ∅ :=
      topTreeTransform_refl (by simpa [optLForest] using ordered_unwrapLeft hl)
    have htr := topTreeTransform_from_leaves hLHS hRHS (by
      ext g
      simp only [optLForest, List.append_nil, hl_eq, unwrapLeft_append, unwrapLeft_nil,
        unwrapLeft_cons, List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      have hsp := shallowPrependLeft_unwrap init t_last [] g
      simp only [sp, unwrapRight_nil, List.mem_append, List.mem_cons] at hsp ⊢
      grind)
    simp only [Finset.empty_union] at htr
    have hKsub : rdigitKeys sp.2 ⊆
        forestElements (unwrapLeft l ++ optLForest (none : Option (NEFinger α × α))) := by
      intro x hx
      have hmem : x ∈ ldigitInOrder l := by
        have := mem_inOrder.mpr (hUsub hx)
        have h1 : x ∈ inOrder res.toBinaryTree ++ [a_last] := List.mem_append_left _ this
        simpa [hin, optLInOrder] using h1
      simpa [optLForest, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] using hmem
    have hKcard : (rdigitKeys sp.2).card ≤ 18 :=
      (card_rdigitKeys_le _).trans (by simp [sp, shallowPrependLeft_length]; omega)
    rw [hres_eq]
    refine ⟨hval, trivial, hin, by simp [res],
      by simp [res], rdigitKeys sp.2, hKsub, hKcard,
      by simpa [res] using htr⟩
  | some p =>
    rcases p with ⟨L, a⟩
    obtain ⟨hLv, hLR⟩ := hL
    have hpw_L : (ldigitInOrder l ++ inOrder L.toBinaryTree ++
        shallowTailInOrder ([] : List (α × Tree23 α))).Pairwise (· < ·) := by
      have h1 : ((ldigitInOrder l ++ inOrder L.toBinaryTree) ++ [a]).Pairwise (· < ·) := by
        simpa [optLInOrder, List.append_assoc] using hpw
      simpa using (List.pairwise_append.mp h1).1
    obtain ⟨hval, hrs, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ :=
      demoteRight_spec hl hl1 hl5 hLv hLR (by simp) (by simp) hpw_L
    have hdisj : Disjoint (forestElements (unwrapLeft l ++ [L.toBinaryTree]))
        (forestElements [.node a .nil .nil]) := by
      have h1 : ((ldigitInOrder l ++ inOrder L.toBinaryTree) ++ [a]).Pairwise (· < ·) := by
        simpa [optLInOrder, List.append_assoc] using hpw
      refine disjoint_of_pairwise_lt h1 ?_ (fun y hy => by simpa [elements] using hy)
      intro x hx
      simp only [forestElements_append, forestElements_cons, forestElements_nil,
        Finset.union_empty, Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
      rcases hx with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (mem_inOrder.mpr h2)
    have htr' := topTreeTransform_frame_left (by simpa using htr)
      (by simpa using hKsub) (by simp [ordered_single_key]) hdisj
    have hKsub' : K ⊆ forestElements (unwrapLeft l ++ optLForest (some (L, a))) := by
      intro x hx
      have hx' : x ∈ forestElements (unwrapLeft l ++ [L.toBinaryTree]) := by
        simpa using hKsub hx
      simp only [optLForest, forestElements_append, forestElements_cons, forestElements_nil,
        Finset.union_empty, Finset.mem_union] at hx' ⊢
      rcases hx' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    refine ⟨hval, hrs, by
        simp only [assembleLeftSep_some, optLInOrder_some]
        rw [hin]; simp,
      by simpa using hphi, by simpa using hdep,
      K, hKsub', hKcard, by simpa [List.append_assoc] using htr'⟩

/-- Specification of `assembleRightSep`: symmetric mirror of `assembleLeftSep_spec`. -/
theorem assembleRightSep_spec [LinearOrder α] {r : ℕ}
    {R? : Option (α × NEFinger α)} {rgt : List (α × Tree23 α)} (fb : α)
    (hR : match R? with | none => True | some (_, R) => R.ValidAt (r + 1) ∧ R.LeftSafe)
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) (hr1 : 1 ≤ rgt.length) (hr5 : rgt.length ≤ 5)
    (hpw : (optRInOrder R? ++ rdigitInOrder rgt).Pairwise (· < ·)) :
    let res := assembleRightSep R? rgt fb
    res.2.ValidAt r ∧ res.2.LeftSafe ∧
    res.1 :: inOrder res.2.toBinaryTree = optRInOrder R? ++ rdigitInOrder rgt ∧
    2 * res.2.phi ≤ 2 * (R?.map (·.2.phi)).getD 0 + 2 * digitPhi rgt.length + 2 ∧
    res.2.depth ≤ (R?.map (·.2.depth)).getD 0 + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (optRForest R? ++ unwrapRight rgt) ∧
      K.card ≤ 18 ∧
      TopTreeTransform (optRForest R? ++ unwrapRight rgt)
        [.node res.1 .nil .nil, res.2.toBinaryTree] K := by
  cases R? with
  | none =>
    have hr_ne : rgt.reverse ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_reverse, List.length_nil] at this; omega
    cases hr_rev : rgt.reverse with
    | nil => exact (hr_ne hr_rev).elim
    | cons p rest =>
      rcases p with ⟨b_first, s_first⟩
      set res := NEFinger.mkShallow s_first rest
      have hres_eq : assembleRightSep none rgt fb = (b_first, res) :=
        assembleRightSep_none_of_reverse hr_rev
      have hin : b_first :: inOrder res.toBinaryTree =
          optRInOrder (none : Option (α × NEFinger α)) ++ rdigitInOrder rgt := by
        rw [optRInOrder, List.nil_append, rdigitInOrder_eq_shallowTailInOrder_reverse, hr_rev]
        simp [res, inOrder_embedShallow]
      have hpw_res : (b_first :: inOrder res.toBinaryTree).Pairwise (· < ·) := hin ▸ hpw
      have hord_res : Ordered res.toBinaryTree :=
        ordered_iff_inOrder_pairwise.mpr (List.pairwise_cons.mp hpw_res).2
      have hs_val : s_first.ValidAt r := hr (b_first, s_first)
        (List.mem_reverse.mp (by rw [hr_rev]; exact List.mem_cons_self))
      have hrest_val : ∀ q ∈ rest, q.2.ValidAt r := fun q hq =>
        hr q (List.mem_reverse.mp (by rw [hr_rev]; exact List.mem_cons_of_mem _ hq))
      have hrest_len : rest.length ≤ 4 := by
        have := congrArg List.length hr_rev; simp at this; omega
      have hval : res.ValidAt r := ⟨hs_val, hrest_val, by omega, rfl, hord_res⟩
      obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow s_first rest hord_res
      have hdisj : Disjoint (forestElements [.node b_first .nil .nil])
          (forestElements [res.toBinaryTree]) := by
        refine disjoint_of_pairwise_lt (xs := [b_first]) (ys := inOrder res.toBinaryTree)
          (by simpa using hpw_res) (fun x hx => by simpa [elements] using hx)
          (fun y hy => mem_inOrder.mpr (by simpa using hy))
      have hRHS := topTreeTransform_frame_right (by simp [ordered_single_key]) hU
        (by simpa [forestElements_cons, forestElements_nil] using hUsub) hdisj
      have hLHS : TopTreeTransform (optRForest (none : Option (α × NEFinger α)) ++ unwrapRight rgt)
          (optRForest (none : Option (α × NEFinger α)) ++ unwrapRight rgt) ∅ :=
        topTreeTransform_refl (by simpa [optRForest] using ordered_unwrapRight hr)
      have htr := topTreeTransform_from_leaves hLHS hRHS (by
        ext g
        have hrev := unwrapRight_reverse rgt g
        rw [hr_rev, unwrapRight_cons] at hrev
        simp only [optRForest, List.nil_append, List.mem_toFinset, List.mem_filter,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrev ⊢
        grind)
      simp only [Finset.empty_union] at htr
      have hKsub : rdigitKeys rest ⊆
          forestElements (optRForest (none : Option (α × NEFinger α)) ++ unwrapRight rgt) := by
        intro x hx
        have hmem : x ∈ rdigitInOrder rgt := by
          have := mem_inOrder.mpr (hUsub hx)
          have h1 : x ∈ b_first :: inOrder res.toBinaryTree := List.mem_cons_of_mem _ this
          simpa [hin, optRInOrder] using h1
        simpa [optRForest, mem_elements_unwrapRight_iff_mem_rdigitInOrder] using hmem
      have hKcard : (rdigitKeys rest).card ≤ 18 := (card_rdigitKeys_le _).trans (by omega)
      rw [hres_eq]
      refine ⟨hval, trivial, hin, by simp [res],
        by simp [res], rdigitKeys rest, hKsub, hKcard,
        by simpa [res] using htr⟩
  | some p =>
    rcases p with ⟨b, R⟩
    obtain ⟨hRv, hRL⟩ := hR
    have hpw_R : (ldigitInOrder ([] : List (Tree23 α × α)) ++ inOrder R.toBinaryTree ++
        rdigitInOrder rgt).Pairwise (· < ·) := by
      have h1 : (b :: (inOrder R.toBinaryTree ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
        simpa [optRInOrder, List.append_assoc] using hpw
      simpa using (List.pairwise_cons.mp h1).2
    obtain ⟨hval, hls, hin, hphi, hdep, K, hKsub, hKcard, htr⟩ :=
      demoteLeft_spec (by simp) (by simp) hRv hRL hr hr1 hr5 hpw_R
    have hdisj : Disjoint (forestElements [.node b .nil .nil])
        (forestElements ([R.toBinaryTree] ++ unwrapRight rgt)) := by
      have h1 : ([b] ++ (inOrder R.toBinaryTree ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
        simpa [optRInOrder, List.append_assoc] using hpw
      refine disjoint_of_pairwise_lt h1 (fun x hx => by simpa [elements] using hx) ?_
      intro y hy
      simp only [forestElements_append, forestElements_cons, forestElements_nil,
        Finset.union_empty, Finset.mem_union, mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
      rcases hy with h1 | h2
      · exact List.mem_append_left _ (mem_inOrder.mpr h1)
      · exact List.mem_append_right _ h2
    have htr' := topTreeTransform_frame_right (by simp [ordered_single_key])
      (by simpa using htr) (by simpa using hKsub) hdisj
    have hKsub' : K ⊆ forestElements (optRForest (some (b, R)) ++ unwrapRight rgt) := by
      intro x hx
      have hx' : x ∈ forestElements ([R.toBinaryTree] ++ unwrapRight rgt) := by
        simpa using hKsub hx
      simp only [optRForest, forestElements_append, forestElements_cons, forestElements_nil,
        Finset.union_empty, Finset.mem_union] at hx' ⊢
      rcases hx' with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    refine ⟨hval, hls, by
        simp only [assembleRightSep_some, optRInOrder_some]
        rw [hin]; simp,
      by simpa using hphi, by simpa using hdep,
      K, hKsub', hKcard, by simpa [List.append_assoc] using htr'⟩

/-- `O(1)` worst-case rank-`(r + 1) → r` ascent of a `SplitRes` across a `deep` level. -/
@[expose] def demoteSplitStep [LinearOrder α] (l : List (Tree23 α × α)) (res_m : SplitRes α)
    (rgt : List (α × Tree23 α)) (k : α) : SplitRes α :=
  match res_m with
  | .hit L k' R => .hit (demoteRight l L []) k' (demoteLeft [] R rgt)
  | .inTree L? mid_t R? =>
      match splitTree23 k mid_t with
      | .hit pre uL c uR suf =>
          .hit (assembleLeft l L? pre uL) c (assembleRight uR suf R? rgt)
      | .inFirst u c uR suf =>
          .inTree (some (assembleLeftSep l L? k)) u (some (c, assembleRight uR suf R? rgt))
      | .inMid uL c₁ u c₂ uR =>
          .inTree (some (assembleLeft l L? [] uL, c₁)) u (some (c₂, assembleRight uR [] R? rgt))
      | .inLast pre uL c u =>
          .inTree (some (assembleLeft l L? pre uL, c)) u (some (assembleRightSep R? rgt k))

private theorem disjoint_of_three_lists [LinearOrder α] {A B C : List α}
    {FA FB FC : List (BinaryTree α)}
    (hpw : (A ++ B ++ C).Pairwise (· < ·))
    (hA : ∀ x ∈ forestElements FA, x ∈ A)
    (hB : ∀ x ∈ forestElements FB, x ∈ B)
    (hC : ∀ x ∈ forestElements FC, x ∈ C) :
    Disjoint (forestElements FA) (forestElements (FB ++ FC)) ∧
    Disjoint (forestElements (FA ++ FB)) (forestElements FC) ∧
    Disjoint (forestElements FB) (forestElements FC) := by
  have hd1 : Disjoint (forestElements FA) (forestElements (FB ++ FC)) :=
    disjoint_of_pairwise_lt (by simpa [List.append_assoc] using hpw) hA (fun y hy => by
      rw [forestElements_append, Finset.mem_union] at hy
      exact hy.elim (fun h => List.mem_append_left _ (hB y h))
        (fun h => List.mem_append_right _ (hC y h)))
  have hd2 : Disjoint (forestElements (FA ++ FB)) (forestElements FC) :=
    disjoint_of_pairwise_lt hpw (fun x hx => by
      rw [forestElements_append, Finset.mem_union] at hx
      exact hx.elim (fun h => List.mem_append_left _ (hA x h))
        (fun h => List.mem_append_right _ (hB x h))) hC
  exact ⟨hd1, hd2, Disjoint.mono_left (by simp [forestElements_append]) hd2⟩

private theorem optL_clean [LinearOrder α] {r : ℕ} {k : α}
    (L? : Option (NEFinger α × α))
    (h : match L? with
      | none => True
      | some (L, a) => L.ValidAt (r + 1) ∧ L.RightSafe ∧ a < k ∧
          (∀ x ∈ inOrder L.toBinaryTree, x < k)) :
    match (generalizing := false) L? with
    | none => True
    | some (L, _) => L.ValidAt (r + 1) ∧ L.RightSafe := by
  cases L? with
  | none => trivial
  | some p => exact ⟨h.1, h.2.1⟩

private theorem optR_clean [LinearOrder α] {r : ℕ} {k : α}
    (R? : Option (α × NEFinger α))
    (h : match R? with
      | none => True
      | some (b, R) => R.ValidAt (r + 1) ∧ R.LeftSafe ∧ k < b ∧
          (∀ y ∈ inOrder R.toBinaryTree, k < y)) :
    match (generalizing := false) R? with
    | none => True
    | some (_, R) => R.ValidAt (r + 1) ∧ R.LeftSafe := by
  cases R? with
  | none => trivial
  | some p => exact ⟨h.1, h.2.1⟩

/-- Full specification of `demoteSplitStep`: preserves `ValidAt r k`, exact `inOrder`,
left/right size monotonicity, amortized potential bound, depth bound, and `TopTreeTransform`
with `K.card ≤ 38`. -/
theorem demoteSplitStep_spec [LinearOrder α] {r : ℕ}
    {l : List (Tree23 α × α)} {res_m : SplitRes α} {rgt : List (α × Tree23 α)} {k : α}
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hl1 : 1 ≤ l.length) (hl5 : l.length ≤ 5)
    (hm : res_m.ValidAt (r + 1) k)
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) (hr1 : 1 ≤ rgt.length) (hr5 : rgt.length ≤ 5)
    (hpw : (ldigitInOrder l ++ res_m.inOrder ++ rdigitInOrder rgt).Pairwise (· < ·))
    (hl_lt : ∀ x ∈ ldigitInOrder l, x < k) (hr_gt : ∀ y ∈ rdigitInOrder rgt, k < y) :
    let res' := demoteSplitStep l res_m rgt k
    res'.ValidAt r k ∧
    res'.inOrder = ldigitInOrder l ++ res_m.inOrder ++ rdigitInOrder rgt ∧
    (ldigitInOrder l).length + res_m.leftInOrder.length ≤ res'.leftInOrder.length ∧
    res_m.rightInOrder.length + (rdigitInOrder rgt).length ≤ res'.rightInOrder.length ∧
    2 * res'.phiSum ≤
      2 * digitPhi l.length + 2 * res_m.phiSum + 2 * digitPhi rgt.length + 4 ∧
    res'.maxDepth ≤ res_m.maxDepth + 1 ∧
    ∃ K : Finset α,
      K ⊆ forestElements (unwrapLeft l ++ res_m.toForest ++ unwrapRight rgt) ∧
      K.card ≤ 38 ∧
      TopTreeTransform (unwrapLeft l ++ res_m.toForest ++ unwrapRight rgt) res'.toForest K := by
  cases res_m with
  | hit L k' R =>
    obtain ⟨rfl, hLv, hLR, hRv, hRL, hL_lt, hR_gt⟩ := hm
    have hpw3 : ((ldigitInOrder l ++ inOrder L.toBinaryTree) ++ [k'] ++
        (inOrder R.toBinaryTree ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpw
    have hpwL : (ldigitInOrder l ++ inOrder L.toBinaryTree ++
        shallowTailInOrder ([] : List (α × Tree23 α))).Pairwise (· < ·) := by
      simpa using (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
    have hpwR : (ldigitInOrder ([] : List (Tree23 α × α)) ++ inOrder R.toBinaryTree ++
        rdigitInOrder rgt).Pairwise (· < ·) := by
      simpa using (List.pairwise_append.mp hpw3).2.1
    obtain ⟨hL'v, hL'R, hL'in, hL'phi, hL'dep, KL, hKLsub, hKLcard, htrL⟩ :=
      demoteRight_spec hl hl1 hl5 hLv hLR (by simp) (by simp) hpwL
    obtain ⟨hR'v, hR'L, hR'in, hR'phi, hR'dep, KR, hKRsub, hKRcard, htrR⟩ :=
      demoteLeft_spec (by simp) (by simp) hRv hRL hr hr1 hr5 hpwR
    obtain ⟨hd1, hd2, _⟩ := disjoint_of_three_lists hpw3
      (FA := unwrapLeft l ++ [L.toBinaryTree]) (FB := [.node k' .nil .nil])
      (FC := [R.toBinaryTree] ++ unwrapRight rgt)
      (fun x hx => by
        simp only [forestElements_append, forestElements_cons, forestElements_nil,
          Finset.union_empty, Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
        exact hx.elim (List.mem_append_left _)
          (fun h => List.mem_append_right _ (mem_inOrder.mpr h)))
      (fun x hx => by simpa [elements] using hx)
      (fun x hx => by
        simp only [forestElements_append, forestElements_cons, forestElements_nil,
          Finset.union_empty, Finset.mem_union,
          mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hx
        exact hx.elim (fun h => List.mem_append_left _ (mem_inOrder.mpr h))
          (List.mem_append_right _))
    obtain ⟨htr, hKsub⟩ := topTreeTransform_frame_sides
      (by simpa using htrL) (by simpa using hKLsub)
      (by simp [ordered_single_key])
      (by simpa using htrR) (by simpa using hKRsub) hd1 hd2
    have hKL' : ∀ x ∈ inOrder (demoteRight l L []).toBinaryTree, x < k' := by
      rw [hL'in]; intro x hx
      simp only [shallowTailInOrder_nil, List.append_nil,
        List.mem_append] at hx
      exact hx.elim (hl_lt x) (hL_lt x)
    have hKR' : ∀ y ∈ inOrder (demoteLeft [] R rgt).toBinaryTree, k' < y := by
      rw [hR'in]; intro y hy
      simp only [ldigitInOrder_nil, List.nil_append, List.mem_append] at hy
      exact hy.elim (hR_gt y) (hr_gt y)
    refine ⟨⟨rfl, hL'v, hL'R, hR'v, hR'L, hKL', hKR'⟩,
      by simp [demoteSplitStep, hL'in, hR'in, List.append_assoc],
      by simp [demoteSplitStep, hL'in],
      by simp [demoteSplitStep, hR'in],
      by simp [demoteSplitStep]; omega,
      by simp only [demoteSplitStep, SplitRes.maxDepth_hit]; omega,
      KL ∪ KR, by simpa [List.append_assoc] using hKsub,
      (Finset.card_union_le _ _).trans (by omega),
      by simpa [demoteSplitStep, List.append_assoc] using htr⟩
  | inTree L? mid_t R? =>
    obtain ⟨hmid_v, hLv_opt, hRv_opt⟩ := hm
    have hL_lt_all : ∀ x ∈ ldigitInOrder l ++ optLInOrder L?, x < k := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hl_lt x hx1
      · cases L? with
        | none => simp [optLInOrder] at hx2
        | some p =>
          rcases p with ⟨L, a⟩
          simp only [optLInOrder, List.mem_append, List.mem_singleton] at hx2
          rcases hx2 with h1 | rfl
          · exact hLv_opt.2.2.2 x h1
          · exact hLv_opt.2.2.1
    have hR_gt_all : ∀ y ∈ optRInOrder R? ++ rdigitInOrder rgt, k < y := by
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · cases R? with
        | none => simp [optRInOrder] at hy1
        | some p =>
          rcases p with ⟨b, R⟩
          simp only [optRInOrder, List.mem_cons] at hy1
          rcases hy1 with rfl | h1
          · exact hRv_opt.2.2.1
          · exact hRv_opt.2.2.2 y h1
      · exact hr_gt y hy2
    have hLv_clean := optL_clean L? hLv_opt
    have hRv_clean := optR_clean R? hRv_opt
    have hL_in_eq : SplitRes.leftInOrder (.inTree L? mid_t R?) = optLInOrder L? := by
      cases L? <;> rfl
    have hR_in_eq : SplitRes.rightInOrder (.inTree L? mid_t R?) = optRInOrder R? := by
      cases R? <;> rfl
    have hF_eq : SplitRes.toForest (.inTree L? mid_t R?) =
        optLForest L? ++ [mid_t.toBinaryTree] ++ optRForest R? := by
      cases L? <;> cases R? <;> rfl
    have hord_FL : ∀ u ∈ unwrapLeft l ++ optLForest L?, Ordered u := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact ordered_unwrapLeft hl u h1
      · cases L? with
        | none => simp [optLForest] at h2
        | some p =>
          simp only [optLForest, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · exact hLv_opt.1.ordered
          · exact ordered_single_key _
    have hord_FR : ∀ u ∈ optRForest R? ++ unwrapRight rgt, Ordered u := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · cases R? with
        | none => simp [optRForest] at h1
        | some p =>
          simp only [optRForest, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact ordered_single_key _
          · exact hRv_opt.1.ordered
      · exact ordered_unwrapRight hr u h2
    have hpw_mid : ((ldigitInOrder l ++ optLInOrder L?) ++ inOrder mid_t.toBinaryTree ++
        (optRInOrder R? ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
      simpa [hL_in_eq, hR_in_eq, List.append_assoc] using hpw
    have hmem_FL : ∀ x ∈ forestElements (unwrapLeft l ++ optLForest L?),
        x ∈ ldigitInOrder l ++ optLInOrder L? := by
      intro x hx
      rw [forestElements_append, Finset.mem_union,
        mem_elements_unwrapLeft_iff_mem_ldigitInOrder, mem_forestElements_optLForest] at hx
      exact List.mem_append.mpr hx
    have hmem_FR : ∀ x ∈ forestElements (optRForest R? ++ unwrapRight rgt),
        x ∈ optRInOrder R? ++ rdigitInOrder rgt := by
      intro x hx
      rw [forestElements_append, Finset.mem_union, mem_forestElements_optRForest,
        mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hx
      exact List.mem_append.mpr hx
    obtain ⟨hd_FL, _, hd_mid_FR⟩ := disjoint_of_three_lists hpw_mid
      (FA := unwrapLeft l ++ optLForest L?) (FB := [mid_t.toBinaryTree])
      (FC := optRForest R? ++ unwrapRight rgt) hmem_FL
      (fun x hx => mem_inOrder.mpr (by simpa using hx)) hmem_FR
    have hsp := splitTree23_spec k hmid_v
    cases hst : splitTree23 k mid_t with
    | hit pre uL c uR suf =>
      rw [hst] at hsp
      obtain ⟨rfl, hpre1, hsuf1, hpre, huL, huR, hsuf, ht_in, Kt, hKt_sub, hKt_card, htr_t⟩ := hsp
      obtain ⟨htr_mid, hKt_mid_sub⟩ := topTreeTransform_frame_mid hord_FL htr_t
        (by simpa [forestElements_cons, forestElements_nil] using hKt_sub) hord_FR hd_FL hd_mid_FR
      have hpw3 : ((ldigitInOrder l ++ optLInOrder L? ++ ldigitInOrder pre ++
            inOrder uL.toBinaryTree) ++ [c] ++
          (inOrder uR.toBinaryTree ++ shallowTailInOrder suf ++ optRInOrder R? ++
            rdigitInOrder rgt)).Pairwise (· < ·) := by
        simpa [ht_in, List.append_assoc] using hpw_mid
      have hpwL := (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
      have hpwR := (List.pairwise_append.mp hpw3).2.1
      obtain ⟨hLv', hLR', hLin', hLphi', hLdep', KL, hKLsub, hKLcard, htrL⟩ :=
        assembleLeft_spec hl hl1 hl5 hLv_clean hpre hpre1 huL hpwL
      obtain ⟨hRv', hRL', hRin', hRphi', hRdep', KR, hKRsub, hKRcard, htrR⟩ :=
        assembleRight_spec huR hsuf hsuf1 hRv_clean hr hr1 hr5 hpwR
      obtain ⟨hd1, hd2, _⟩ := disjoint_of_three_lists hpw3
        (FA := unwrapLeft l ++ optLForest L? ++ unwrapLeft pre ++ [uL.toBinaryTree])
        (FB := [.node c .nil .nil])
        (FC := [uR.toBinaryTree] ++ unwrapRight suf ++ optRForest R? ++ unwrapRight rgt)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_forestElements_optLForest] at hx
          simp only [List.mem_append, mem_inOrder]; grind)
        (fun x hx => by simpa [elements] using hx)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union] at hx
          simp only [List.mem_append]
          rcases hx with ((h1 | h2) | h3) | h4
          · exact Or.inl (Or.inl (Or.inl (mem_inOrder.mpr h1)))
          · exact Or.inl (Or.inl (Or.inr
              ((mem_elements_unwrapRight_iff_mem_shallowTailInOrder suf x).mp h2)))
          · exact Or.inl (Or.inr ((mem_forestElements_optRForest R? x).mp h3))
          · exact Or.inr ((mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt x).mp h4))
      obtain ⟨htr_sides, hKsides_sub⟩ := topTreeTransform_frame_sides htrL hKLsub
        (by simp [ordered_single_key]) htrR hKRsub hd1 hd2
      have htr := topTreeTransform_trans
        (by simpa [List.append_assoc] using htr_mid)
        (by simpa [List.append_assoc] using htr_sides)
      have hKsub : Kt ∪ (KL ∪ KR) ⊆
          forestElements (unwrapLeft l ++ SplitRes.toForest (.inTree L? mid_t R?) ++
            unwrapRight rgt) := by
        rw [hF_eq]
        refine Finset.union_subset (by simpa [List.append_assoc] using hKt_mid_sub) ?_
        intro x hx
        have hx' : x ∈ forestElements ((unwrapLeft l ++ optLForest L?) ++
            (unwrapLeft pre ++ [uL.toBinaryTree, .node c .nil .nil, uR.toBinaryTree] ++
              unwrapRight suf) ++ (optRForest R? ++ unwrapRight rgt)) := by
          simpa [forestElements_append, List.append_assoc] using hKsides_sub hx
        rw [← htr_mid.2.2.2.2.1] at hx'
        simpa [List.append_assoc] using hx'
      have hL_lt' : ∀ x ∈ inOrder (assembleLeft l L? pre uL).toBinaryTree, x < c := fun x hx =>
        (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).2.2 x (hLin' ▸ hx) c
          (List.mem_singleton_self c)
      have hR_gt' : ∀ y ∈ inOrder (assembleRight uR suf R? rgt).toBinaryTree, c < y := fun y hy =>
        (List.pairwise_append.mp hpw3).2.2 c (by simp) y (hRin' ▸ hy)
      dsimp only
      simp only [demoteSplitStep, hst, hF_eq, hL_in_eq, hR_in_eq]
      refine ⟨⟨rfl, hLv', hLR', hRv', hRL', hL_lt', hR_gt'⟩,
        by simp [hL_in_eq, hR_in_eq, hLin', hRin', ht_in, List.append_assoc],
        by simp [hLin'],
        by simp [hRin']; omega,
        by simp; omega,
        by simp only [SplitRes.maxDepth_hit, SplitRes.maxDepth_inTree]; omega,
        Kt ∪ (KL ∪ KR), by rw [← hF_eq]; exact hKsub,
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)).trans
          (by omega),
        by simpa [List.append_assoc] using htr⟩
    | inFirst u c uR suf =>
      rw [hst] at hsp
      obtain ⟨hkc, hsuf1, hu, huR, hsuf, ht_in, Kt, hKt_sub, hKt_card, htr_t⟩ := hsp
      obtain ⟨htr_mid, hKt_mid_sub⟩ := topTreeTransform_frame_mid hord_FL htr_t
        (by simpa [forestElements_cons, forestElements_nil] using hKt_sub) hord_FR hd_FL hd_mid_FR
      have hpw3 : ((ldigitInOrder l ++ optLInOrder L?) ++ inOrder u.toBinaryTree ++
          (c :: (inOrder uR.toBinaryTree ++ shallowTailInOrder suf ++ optRInOrder R? ++
            rdigitInOrder rgt))).Pairwise (· < ·) := by
        simpa [ht_in, List.append_assoc] using hpw_mid
      have hpwL := (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
      have hpwR := (List.pairwise_cons.mp (List.pairwise_append.mp hpw3).2.1).2
      obtain ⟨hLv', hLR', hLin', hLphi', hLdep', KL, hKLsub, hKLcard, htrL⟩ :=
        assembleLeftSep_spec k hl hl1 hl5 hLv_clean hpwL
      obtain ⟨hRv', hRL', hRin', hRphi', hRdep', KR, hKRsub, hKRcard, htrR⟩ :=
        assembleRight_spec huR hsuf hsuf1 hRv_clean hr hr1 hr5 hpwR
      have hpw3' : ((ldigitInOrder l ++ optLInOrder L?) ++
          (inOrder u.toBinaryTree ++ [c]) ++
          (inOrder uR.toBinaryTree ++ shallowTailInOrder suf ++ optRInOrder R? ++
            rdigitInOrder rgt)).Pairwise (· < ·) := by
        simpa [List.append_assoc] using hpw3
      obtain ⟨hd1, hd2, _⟩ := disjoint_of_three_lists hpw3'
        (FA := unwrapLeft l ++ optLForest L?) (FB := [u.toBinaryTree, .node c .nil .nil])
        (FC := [uR.toBinaryTree] ++ unwrapRight suf ++ optRForest R? ++ unwrapRight rgt)
        hmem_FL
        (fun x hx => by
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          simp only [List.mem_append, List.mem_singleton, mem_inOrder]; exact hx)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union] at hx
          simp only [List.mem_append]
          rcases hx with ((h1 | h2) | h3) | h4
          · exact Or.inl (Or.inl (Or.inl (mem_inOrder.mpr h1)))
          · exact Or.inl (Or.inl (Or.inr
              ((mem_elements_unwrapRight_iff_mem_shallowTailInOrder suf x).mp h2)))
          · exact Or.inl (Or.inr ((mem_forestElements_optRForest R? x).mp h3))
          · exact Or.inr ((mem_elements_unwrapRight_iff_mem_rdigitInOrder rgt x).mp h4))
      obtain ⟨htr_sides, hKsides_sub⟩ := topTreeTransform_frame_sides htrL hKLsub
        (by simp [hu.ordered, ordered_single_key]) htrR hKRsub hd1 hd2
      have htr := topTreeTransform_trans
        (by simpa [List.append_assoc] using htr_mid)
        (by simpa [List.append_assoc] using htr_sides)
      have hKsub : Kt ∪ (KL ∪ KR) ⊆
          forestElements (unwrapLeft l ++ SplitRes.toForest (.inTree L? mid_t R?) ++
            unwrapRight rgt) := by
        rw [hF_eq]
        refine Finset.union_subset (by simpa [List.append_assoc] using hKt_mid_sub) ?_
        intro x hx
        have hx' : x ∈ forestElements ((unwrapLeft l ++ optLForest L?) ++
            ([u.toBinaryTree, .node c .nil .nil, uR.toBinaryTree] ++ unwrapRight suf) ++
            (optRForest R? ++ unwrapRight rgt)) := by
          simpa [forestElements_append, List.append_assoc] using hKsides_sub hx
        rw [← htr_mid.2.2.2.2.1] at hx'
        simpa [List.append_assoc] using hx'
      have ha_lt_k : (assembleLeftSep l L? k).2 < k :=
        hL_lt_all _ (hLin' ▸ List.mem_append_right _ (List.mem_singleton_self _))
      have hL_lt' : ∀ x ∈ inOrder (assembleLeftSep l L? k).1.toBinaryTree, x < k := fun x hx =>
        hL_lt_all x (hLin' ▸ List.mem_append_left _ hx)
      have hR_gt' : ∀ y ∈ inOrder (assembleRight uR suf R? rgt).toBinaryTree, k < y := fun y hy =>
        lt_trans hkc ((List.pairwise_cons.mp (List.pairwise_append.mp hpw3).2.1).1 y (hRin' ▸ hy))
      dsimp only
      simp only [demoteSplitStep, hst, hF_eq, hL_in_eq, hR_in_eq]
      refine ⟨⟨hu, ⟨hLv', hLR', ha_lt_k, hL_lt'⟩, ⟨hRv', hRL', hkc, hR_gt'⟩⟩,
        by rw [SplitRes.inOrder_inTree, SplitRes.inOrder_inTree, hL_in_eq, hR_in_eq]
           simp [hLin', hRin', ht_in, List.append_assoc],
        by simp [hLin'],
        by simp [hRin']; omega,
        by simp; omega,
        by simp only [SplitRes.maxDepth_inTree, Option.map_some,
          Option.getD_some]; omega,
        Kt ∪ (KL ∪ KR), by rw [← hF_eq]; exact hKsub,
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)).trans
          (by omega),
        by simpa [List.append_assoc] using htr⟩
    | inMid uL c₁ u c₂ uR =>
      rw [hst] at hsp
      obtain ⟨hc1k, hkc2, huL, hu, huR, ht_in, Kt, hKt_sub, hKt_card, htr_t⟩ := hsp
      obtain ⟨htr_mid, hKt_mid_sub⟩ := topTreeTransform_frame_mid hord_FL htr_t
        (by simpa [forestElements_cons, forestElements_nil] using hKt_sub) hord_FR hd_FL hd_mid_FR
      have hpw3 : ((ldigitInOrder l ++ optLInOrder L? ++ ldigitInOrder ([] : List (Tree23 α × α)) ++
            inOrder uL.toBinaryTree) ++
          (c₁ :: inOrder u.toBinaryTree ++ [c₂]) ++
          (inOrder uR.toBinaryTree ++ shallowTailInOrder ([] : List (α × Tree23 α)) ++
            optRInOrder R? ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
        simpa [ht_in, List.append_assoc] using hpw_mid
      have hpwL := (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
      have hpwR := (List.pairwise_append.mp hpw3).2.1
      obtain ⟨hLv', hLR', hLin', hLphi', hLdep', KL, hKLsub, hKLcard, htrL⟩ :=
        assembleLeft_spec hl hl1 hl5 hLv_clean (by simp) (by simp) huL hpwL
      obtain ⟨hRv', hRL', hRin', hRphi', hRdep', KR, hKRsub, hKRcard, htrR⟩ :=
        assembleRight_spec huR (by simp) (by simp) hRv_clean hr hr1 hr5 hpwR
      obtain ⟨hd1, hd2, _⟩ := disjoint_of_three_lists hpw3
        (FA := unwrapLeft l ++ optLForest L? ++ unwrapLeft ([] : List (Tree23 α × α)) ++
          [uL.toBinaryTree])
        (FB := [.node c₁ .nil .nil, u.toBinaryTree, .node c₂ .nil .nil])
        (FC := [uR.toBinaryTree] ++ unwrapRight ([] : List (α × Tree23 α)) ++ optRForest R? ++
          unwrapRight rgt)
        (fun x hx => by
          simp only [unwrapLeft_nil, List.append_nil, forestElements_append,
            forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            mem_elements_unwrapLeft_iff_mem_ldigitInOrder, mem_forestElements_optLForest] at hx
          simp only [ldigitInOrder_nil, List.append_nil, List.mem_append,
            mem_inOrder]; grind)
        (fun x hx => by
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          simp only [List.mem_cons, List.mem_append, mem_inOrder]; grind)
        (fun x hx => by
          simp only [unwrapRight_nil, List.append_nil, forestElements_append,
            forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            mem_forestElements_optRForest, mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hx
          simp only [shallowTailInOrder_nil, List.append_nil,
            List.mem_append, mem_inOrder]; grind)
      obtain ⟨htr_sides, hKsides_sub⟩ := topTreeTransform_frame_sides htrL hKLsub
        (by simp [ordered_single_key, hu.ordered]) htrR hKRsub hd1 hd2
      have htr := topTreeTransform_trans
        (by simpa [List.append_assoc] using htr_mid)
        (by simpa [List.append_assoc] using htr_sides)
      have hKsub : Kt ∪ (KL ∪ KR) ⊆
          forestElements (unwrapLeft l ++ SplitRes.toForest (.inTree L? mid_t R?) ++
            unwrapRight rgt) := by
        rw [hF_eq]
        refine Finset.union_subset (by simpa [List.append_assoc] using hKt_mid_sub) ?_
        intro x hx
        have hx' : x ∈ forestElements ((unwrapLeft l ++ optLForest L?) ++
            [uL.toBinaryTree, .node c₁ .nil .nil, u.toBinaryTree, .node c₂ .nil .nil,
              uR.toBinaryTree] ++ (optRForest R? ++ unwrapRight rgt)) := by
          simpa [forestElements_append, List.append_assoc] using
            hKsides_sub hx
        rw [← htr_mid.2.2.2.2.1] at hx'
        simpa [List.append_assoc] using hx'
      have hL_lt' : ∀ x ∈ inOrder (assembleLeft l L? [] uL).toBinaryTree, x < k := fun x hx =>
        lt_trans ((List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).2.2 x (hLin' ▸ hx) c₁
          (by simp)) hc1k
      have hR_gt' : ∀ y ∈ inOrder (assembleRight uR [] R? rgt).toBinaryTree, k < y := fun y hy =>
        lt_trans hkc2 ((List.pairwise_append.mp hpw3).2.2 c₂ (by simp) y (hRin' ▸ hy))
      dsimp only
      simp only [demoteSplitStep, hst, hF_eq, hL_in_eq, hR_in_eq]
      refine ⟨⟨hu, ⟨hLv', hLR', hc1k, hL_lt'⟩, ⟨hRv', hRL', hkc2, hR_gt'⟩⟩,
        by rw [SplitRes.inOrder_inTree, SplitRes.inOrder_inTree, hL_in_eq, hR_in_eq]
           simp [hLin', hRin', ht_in, List.append_assoc],
        by simp [hLin'],
        by simp [hRin']; omega,
        by simp; omega,
        by simp only [SplitRes.maxDepth_inTree, Option.map_some,
          Option.getD_some]; omega,
        Kt ∪ (KL ∪ KR), by rw [← hF_eq]; exact hKsub,
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)).trans
          (by omega),
        by simpa [List.append_assoc] using htr⟩
    | inLast pre uL c u =>
      rw [hst] at hsp
      obtain ⟨hck, hpre1, hpre, huL, hu, ht_in, Kt, hKt_sub, hKt_card, htr_t⟩ := hsp
      obtain ⟨htr_mid, hKt_mid_sub⟩ := topTreeTransform_frame_mid hord_FL htr_t
        (by simpa [forestElements_cons, forestElements_nil] using hKt_sub) hord_FR hd_FL hd_mid_FR
      have hpw3 : ((ldigitInOrder l ++ optLInOrder L? ++ ldigitInOrder pre ++
            inOrder uL.toBinaryTree) ++
          (c :: inOrder u.toBinaryTree) ++
          (optRInOrder R? ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
        simpa [ht_in, List.append_assoc] using hpw_mid
      have hpwL := (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
      have hpwR := (List.pairwise_append.mp hpw3).2.1
      obtain ⟨hLv', hLR', hLin', hLphi', hLdep', KL, hKLsub, hKLcard, htrL⟩ :=
        assembleLeft_spec hl hl1 hl5 hLv_clean hpre hpre1 huL hpwL
      obtain ⟨hRv', hRL', hRin', hRphi', hRdep', KR, hKRsub, hKRcard, htrR⟩ :=
        assembleRightSep_spec k hRv_clean hr hr1 hr5 hpwR
      obtain ⟨hd1, hd2, _⟩ := disjoint_of_three_lists hpw3
        (FA := unwrapLeft l ++ optLForest L? ++ unwrapLeft pre ++ [uL.toBinaryTree])
        (FB := [.node c .nil .nil, u.toBinaryTree])
        (FC := optRForest R? ++ unwrapRight rgt)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_forestElements_optLForest] at hx
          simp only [List.mem_append, mem_inOrder]; grind)
        (fun x hx => by
          simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
            elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          simp only [List.mem_cons, mem_inOrder]; exact hx)
        hmem_FR
      obtain ⟨htr_sides, hKsides_sub⟩ := topTreeTransform_frame_sides htrL hKLsub
        (by simp [ordered_single_key, hu.ordered]) htrR hKRsub hd1 hd2
      have htr := topTreeTransform_trans
        (by simpa [List.append_assoc] using htr_mid)
        (by simpa [List.append_assoc] using htr_sides)
      have hKsub : Kt ∪ (KL ∪ KR) ⊆
          forestElements (unwrapLeft l ++ SplitRes.toForest (.inTree L? mid_t R?) ++
            unwrapRight rgt) := by
        rw [hF_eq]
        refine Finset.union_subset (by simpa [List.append_assoc] using hKt_mid_sub) ?_
        intro x hx
        have hx' : x ∈ forestElements ((unwrapLeft l ++ optLForest L?) ++
            (unwrapLeft pre ++ [uL.toBinaryTree, .node c .nil .nil, u.toBinaryTree]) ++
            (optRForest R? ++ unwrapRight rgt)) := by
          simpa [forestElements_append, List.append_assoc] using hKsides_sub hx
        rw [← htr_mid.2.2.2.2.1] at hx'
        simpa [List.append_assoc] using hx'
      have hL_lt' : ∀ x ∈ inOrder (assembleLeft l L? pre uL).toBinaryTree, x < k := fun x hx =>
        lt_trans ((List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).2.2 x (hLin' ▸ hx) c
          List.mem_cons_self) hck
      have hb_gt_k : k < (assembleRightSep R? rgt k).1 :=
        hR_gt_all _ (hRin' ▸ List.mem_cons_self)
      have hR_gt' : ∀ y ∈ inOrder (assembleRightSep R? rgt k).2.toBinaryTree, k < y := fun y hy =>
        hR_gt_all y (hRin' ▸ List.mem_cons_of_mem _ hy)
      dsimp only
      simp only [demoteSplitStep, hst, hF_eq, hL_in_eq, hR_in_eq]
      refine ⟨⟨hu, ⟨hLv', hLR', hck, hL_lt'⟩, ⟨hRv', hRL', hb_gt_k, hR_gt'⟩⟩,
        by rw [SplitRes.inOrder_inTree, SplitRes.inOrder_inTree, hL_in_eq, hR_in_eq]
           simp [hLin', hRin', ht_in, List.append_assoc],
        by simp [hLin'],
        by simp [hRin'],
        by simp; omega,
        by simp only [SplitRes.maxDepth_inTree, Option.map_some,
          Option.getD_some]; omega,
        Kt ∪ (KL ∪ KR), by rw [← hF_eq]; exact hKsub,
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)).trans
          (by omega),
        by simpa [List.append_assoc] using htr⟩

end SplitStepHelpers

end Papers.arxiv_2110_11836

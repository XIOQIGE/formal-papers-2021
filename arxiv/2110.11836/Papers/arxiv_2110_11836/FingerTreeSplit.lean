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

public import Papers.arxiv_2110_11836.FingerTreeSplitStep

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous Finger Search Tree: Logarithmic Amortized Split and Endpoint Touch

This module completes the Tarjan–Van Wyk heterogeneous finger search tree interface for
Section 5 (`apdx: apm`, `main.tex:604-828`) of Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`):

* `NEFinger.splitAt`: recursive finger search split at arbitrary rank `r`, ascending via
  `demoteSplitStep` (`O(1)` worst-case per level).
* `NEFinger.split`: rank-0 BST split returning `(L, k?, R, w)` with amortized work
  `w + 2 Φ_L + 2 Φ_R ≤ 2 Φ + 6 * Nat.log 2 (min |L| |R| + 1) + 17`, worst-case span
  `w ≤ 3 * Nat.log 2 (|T| + 1) + 4`, and a `TopTreeTransform` witness touching `≤ 50 * w` keys.
* `NEFinger.topTreeTransform_touch_min_max`: `O(1)` top-tree witness touching both extreme keys
  of a non-empty rank-0 finger tree.

## Main definitions

* `NEFinger.splitAt`: rank-`r` recursive split returning `(SplitRes, work, recursionDepth)`.
* `NEFinger.split`: rank-0 BST split returning `(L, foundKey?, R, work)`.

## Main results

* `NEFinger.splitAt_spec`: full validity, in-order partition, potential, depth, size lower bound
  `2 ^ (r + d - 1) ≤ min |L| |R|`, and `TopTreeTransform` specification.
* `NEFinger.split_spec`, `NEFinger.split_disjoint_spec`: amortized `O(log(min(|L|, |R|) + 1))`
  work, worst-case `O(log(|T| + 1))` span, and `TopTreeTransform` witnesses.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section SplitCore

variable {α : Type*}

/-- Build an optional right `(separator, shallow NEFinger)` from a leftmost-first tail. -/
@[expose] def optROfTail : List (α × Tree23 α) → Option (α × NEFinger α)
  | [] => none
  | (b, s) :: rest => some (b, NEFinger.mkShallow s rest)

/-- Build an optional left `(shallow NEFinger, separator)` from a left digit prefix. -/
@[expose] def optLOfPre (pre : List (Tree23 α × α)) : Option (NEFinger α × α) :=
  match pre.dropLast, pre.getLast? with
  | init, some (t_last, a_last) =>
      let sp := shallowPrependLeft init t_last []
      some (NEFinger.mkShallow sp.1 sp.2, a_last)
  | _, none => none

/-- Recursive rank-`r` split of a finger search tree at key `k`, returning
`(result, work, recursionDepth)`. -/
def NEFinger.splitAt [LinearOrder α] : NEFinger α → α → SplitRes α × ℕ × ℕ
  | .shallow _ h tail, k =>
      match splitRightDigit k tail with
      | .before _ => (.inTree none h (optROfTail tail), 1, 0)
      | .hit pre k' t suf =>
          (.hit (NEFinger.mkShallow h pre) k' (NEFinger.mkShallow t suf), 1, 0)
      | .inTree pre a t suf =>
          (.inTree (some (NEFinger.mkShallow h pre, a)) t (optROfTail suf), 1, 0)
  | .deep _ l mid rgt, k =>
      match splitLeftDigit k l with
      | .hit pre t k' suf =>
          let sp := shallowPrependLeft pre t []
          let rRes := buildRightOfRem suf mid rgt
          (.hit (NEFinger.mkShallow sp.1 sp.2) k' rRes.1, rRes.2, 0)
      | .inTree pre t a suf =>
          let rRes := buildRightOfRem suf mid rgt
          (.inTree (optLOfPre pre) t (some (a, rRes.1)), rRes.2, 0)
      | .after _ =>
          match splitRightDigit k rgt.reverse with
          | .hit pre k' t suf =>
              let lRes := buildLeftOfRem l mid pre
              (.hit lRes.1 k' (NEFinger.mkShallow t suf), lRes.2, 0)
          | .inTree pre a t suf =>
              let lRes := buildLeftOfRem l mid pre
              (.inTree (some (lRes.1, a)) t (optROfTail suf), lRes.2, 0)
          | .before _ =>
              let mRes := mid.splitAt k
              (demoteSplitStep l mRes.1 rgt k, mRes.2.1 + 1, mRes.2.2 + 1)

private theorem length_ldigitInOrder_ge_pow [LinearOrder α] {r : ℕ} {l : List (Tree23 α × α)}
    (hl : ∀ p ∈ l, p.1.ValidAt r) (hl1 : 1 ≤ l.length) :
    2 ^ r ≤ (ldigitInOrder l).length := by
  cases l with
  | nil => simp at hl1
  | cons p ds =>
    rcases p with ⟨t, a⟩
    have ht : t.ValidAt r := hl (t, a) List.mem_cons_self
    have hsz := ht.size_lower_bound
    have hlen : (inOrder t.toBinaryTree).length = t.size := by
      rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements ht.ordered,
        ht.card_elements]
    simp only [ldigitInOrder_cons, List.length_append, List.length_cons]
    omega

private theorem length_rdigitInOrder_ge_pow [LinearOrder α] {r : ℕ} {rgt : List (α × Tree23 α)}
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) (hr1 : 1 ≤ rgt.length) :
    2 ^ r ≤ (rdigitInOrder rgt).length := by
  cases rgt with
  | nil => simp at hr1
  | cons p ds =>
    rcases p with ⟨a, s⟩
    have hs : s.ValidAt r := hr (a, s) List.mem_cons_self
    have hsz := hs.size_lower_bound
    have hlen : (inOrder s.toBinaryTree).length = s.size := by
      rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements hs.ordered,
        hs.card_elements]
    simp only [rdigitInOrder_cons, List.length_append, List.length_cons]
    omega

private theorem unwrap_optROfTail [LinearOrder α] {r : ℕ} {suf : List (α × Tree23 α)}
    (hsuf : ∀ p ∈ suf, p.2.ValidAt r) (hsuf10 : suf.length ≤ 10)
    (hpw : (shallowTailInOrder suf).Pairwise (· < ·)) :
    (match optROfTail suf with | none => True | some (_, R) => R.ValidAt r ∧ R.LeftSafe) ∧
    optRInOrder (optROfTail suf) = shallowTailInOrder suf ∧
    ((optROfTail suf).map (·.2.phi)).getD 0 = 0 ∧
    ((optROfTail suf).map (·.2.depth)).getD 0 = 0 ∧
    ∃ K : Finset α, K ⊆ rdigitKeys suf ∧
      TopTreeTransform (optRForest (optROfTail suf)) (unwrapRight suf) K := by
  cases suf with
  | nil =>
    exact ⟨trivial, rfl, rfl, rfl, ∅, Finset.empty_subset _,
      topTreeTransform_refl (by simp [optROfTail])⟩
  | cons p rest =>
    rcases p with ⟨b, s⟩
    set R := NEFinger.mkShallow s rest
    have hs : s.ValidAt r := hsuf (b, s) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2.ValidAt r := fun q hq => hsuf q (List.mem_cons_of_mem _ hq)
    have hpw_c : (b :: (inOrder s.toBinaryTree ++ shallowTailInOrder rest)).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpw
    have hord_R : Ordered R.toBinaryTree := by
      rw [ordered_iff_inOrder_pairwise]
      simpa [R, inOrder_embedShallow] using
        (List.pairwise_cons.mp hpw_c).2
    have hRval : R.ValidAt r := ⟨hs, hrest, by simp at hsuf10; omega, rfl, hord_R⟩
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow s rest hord_R
    have hdisj : Disjoint (forestElements [.node b .nil .nil]) (forestElements [R.toBinaryTree]) :=
      disjoint_of_pairwise_lt (xs := [b]) (ys := inOrder R.toBinaryTree)
        (by simpa [R, inOrder_embedShallow] using hpw_c)
        (fun x hx => by simpa [elements] using hx)
        (fun y hy => mem_inOrder.mpr (by simpa using hy))
    have htr := topTreeTransform_frame_right (by simp [ordered_single_key]) hU
      (by simpa [forestElements_cons, forestElements_nil] using hUsub) hdisj
    refine ⟨⟨hRval, trivial⟩,
      by simp [optROfTail, inOrder_embedShallow],
      rfl, rfl, rdigitKeys rest,
      fun x hx => Finset.mem_insert_of_mem hx,
      by simpa [optROfTail, R] using htr⟩

private theorem optROfTail_valid [LinearOrder α] {r : ℕ} {k : α} {suf : List (α × Tree23 α)}
    (hRval : match optROfTail suf with | none => True | some (_, R) => R.ValidAt r ∧ R.LeftSafe)
    (hRin : optRInOrder (optROfTail suf) = shallowTailInOrder suf)
    (hgt : ∀ y ∈ shallowTailInOrder suf, k < y) :
    match (generalizing := false) optROfTail suf with
    | none => True
    | some (b, R) => R.ValidAt r ∧ R.LeftSafe ∧ k < b ∧
        (∀ y ∈ inOrder R.toBinaryTree, k < y) := by
  cases suf with
  | nil => trivial
  | cons p rest =>
    rcases p with ⟨b, s⟩
    simp only [optROfTail] at hRval hRin ⊢
    refine ⟨hRval.1, hRval.2, hgt b (by simp), fun y hy => ?_⟩
    exact hgt y (by rw [← hRin]; exact List.mem_cons_of_mem _ hy)

private theorem unwrap_optLOfPre [LinearOrder α] {r : ℕ} {pre : List (Tree23 α × α)}
    (hpre : ∀ p ∈ pre, p.1.ValidAt r) (hpre10 : pre.length ≤ 10)
    (hpw : (ldigitInOrder pre).Pairwise (· < ·)) :
    (match optLOfPre pre with | none => True | some (L, _) => L.ValidAt r ∧ L.RightSafe) ∧
    optLInOrder (optLOfPre pre) = ldigitInOrder pre ∧
    ((optLOfPre pre).map (·.1.phi)).getD 0 = 0 ∧
    ((optLOfPre pre).map (·.1.depth)).getD 0 = 0 ∧
    ∃ K : Finset α, K ⊆ forestElements (unwrapLeft pre) ∧ K.card ≤ pre.length ∧
      TopTreeTransform (optLForest (optLOfPre pre)) (unwrapLeft pre) K := by
  by_cases hnil : pre = []
  · subst hnil
    exact ⟨trivial, rfl, rfl, rfl, ∅, Finset.empty_subset _, by simp,
      topTreeTransform_refl (by simp [optLOfPre])⟩
  · obtain ⟨init, ⟨t_last, a_last⟩, hpre_eq⟩ := (List.eq_nil_or_concat pre).resolve_left hnil
    rw [List.concat_eq_append] at hpre_eq
    have hdl : pre.dropLast = init := by rw [hpre_eq]; simp
    have hgl : pre.getLast? = some (t_last, a_last) := by rw [hpre_eq]; simp
    set sp := shallowPrependLeft init t_last []
    set L := NEFinger.mkShallow sp.1 sp.2
    have hL_eq : optLOfPre pre = some (L, a_last) := by simp [optLOfPre, hdl, hgl, L, sp]
    have hin : inOrder L.toBinaryTree ++ [a_last] = ldigitInOrder pre := by
      rw [hpre_eq]
      simp only [L, sp, NEFinger.mkShallow_toBinaryTree]
      rw [shallowPrependLeft_inOrder]
      simp [ldigitInOrder_append, List.append_assoc]
    have hpw_L : (inOrder L.toBinaryTree ++ [a_last]).Pairwise (· < ·) := hin ▸ hpw
    have hord_L : Ordered L.toBinaryTree :=
      ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp hpw_L).1
    have hinit_val : ∀ p ∈ init, p.1.ValidAt r := fun p hp =>
      hpre p (by rw [hpre_eq]; exact List.mem_append_left _ hp)
    have ht_val : t_last.ValidAt r := hpre (t_last, a_last) (by rw [hpre_eq]; simp)
    have hsp_val := shallowPrependLeft_validAt (tail := []) hinit_val ht_val (by simp)
    have hinit_len : init.length ≤ 9 := by
      rw [hpre_eq, List.length_append, List.length_singleton] at hpre10; omega
    have hLval : L.ValidAt r := ⟨hsp_val.1, hsp_val.2, by
      simp [sp, shallowPrependLeft_length]; omega, rfl, hord_L⟩
    obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_L
    have hdisj : Disjoint (forestElements [L.toBinaryTree])
        (forestElements [.node a_last .nil .nil]) :=
      disjoint_of_pairwise_lt hpw_L (fun x hx => mem_inOrder.mpr (by simpa using hx))
        (fun y hy => by simpa [elements] using hy)
    have hU' := topTreeTransform_frame_left hU
      (by simpa [forestElements_cons, forestElements_nil] using hUsub)
      (by simp [ordered_single_key]) hdisj
    have hPerm : TopTreeTransform ((sp.1.toBinaryTree :: unwrapRight sp.2) ++
        [.node a_last .nil .nil]) (unwrapLeft pre) ∅ := by
      refine topTreeTransform_of_nonNil_eq hU'.2.1 (ordered_unwrapLeft hpre) ?_
      ext u
      rw [hpre_eq, unwrapLeft_append, unwrapLeft_cons, unwrapLeft_nil]
      have hsp := shallowPrependLeft_unwrap init t_last [] u
      simp only [sp, unwrapRight_nil, List.mem_toFinset, List.mem_filter,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsp ⊢
      grind
    have htr : TopTreeTransform [L.toBinaryTree, .node a_last .nil .nil] (unwrapLeft pre)
        (rdigitKeys sp.2) := by
      simpa [L, Finset.union_empty] using
        topTreeTransform_trans hU' hPerm
    have hKsub : rdigitKeys sp.2 ⊆ forestElements (unwrapLeft pre) := fun x hx => by
      have hx1 : x ∈ inOrder L.toBinaryTree := mem_inOrder.mpr (hUsub hx)
      have hx2 : x ∈ ldigitInOrder pre := by rw [← hin]; exact List.mem_append_left _ hx1
      exact (mem_elements_unwrapLeft_iff_mem_ldigitInOrder pre x).mpr hx2
    have hKcard : (rdigitKeys sp.2).card ≤ pre.length := by
      have hlen : init.length + 1 = pre.length := by
        rw [hpre_eq, List.length_append, List.length_singleton]
      exact (card_rdigitKeys_le _).trans (by simp [sp, shallowPrependLeft_length]; omega)
    rw [hL_eq]
    exact ⟨⟨hLval, trivial⟩, by simpa using hin, rfl, rfl, rdigitKeys sp.2, hKsub,
      hKcard, by simpa using htr⟩

private theorem optLOfPre_valid [LinearOrder α] {r : ℕ} {k : α} {pre : List (Tree23 α × α)}
    (hLval : match optLOfPre pre with | none => True | some (L, _) => L.ValidAt r ∧ L.RightSafe)
    (hLin : optLInOrder (optLOfPre pre) = ldigitInOrder pre)
    (hlt : ∀ x ∈ ldigitInOrder pre, x < k) :
    match (generalizing := false) optLOfPre pre with
    | none => True
    | some (L, a') => L.ValidAt r ∧ L.RightSafe ∧ a' < k ∧
        (∀ x ∈ inOrder L.toBinaryTree, x < k) := by
  generalize h : optLOfPre pre = o at hLval hLin ⊢
  cases o with
  | none => trivial
  | some p =>
    rcases p with ⟨L, a'⟩
    refine ⟨hLval.1, hLval.2, hlt a' (by rw [← hLin]; simp), fun x hx => ?_⟩
    exact hlt x (by rw [← hLin]; simp [hx])

private def SplitAtGoal [LinearOrder α] (r : ℕ) (f : NEFinger α) (k : α) : Prop :=
  let out := f.splitAt k
  let res := out.1; let w := out.2.1; let d := out.2.2
  res.ValidAt r k ∧
  res.inOrder = inOrder f.toBinaryTree ∧
  1 ≤ w ∧
  w + 2 * res.phiSum ≤ 2 * f.phi + 6 * d + 5 ∧
  w ≤ f.depth + 2 ∧
  res.maxDepth ≤ f.depth ∧
  (1 ≤ d → 2 ^ (r + d - 1) ≤ min res.leftInOrder.length res.rightInOrder.length) ∧
  ∃ K : Finset α,
    K ⊆ elements f.toBinaryTree ∧
    K.card ≤ 50 * w ∧
    TopTreeTransform [f.toBinaryTree] res.toForest K

/-- Shallow case of `NEFinger.splitAt_spec`. -/
private theorem splitAt_shallow_spec [LinearOrder α] {r : ℕ} (sz : ℕ) (h : Tree23 α)
    (tail : List (α × Tree23 α)) (k : α) (hf : (NEFinger.shallow sz h tail).ValidAt r) :
    SplitAtGoal r (NEFinger.shallow sz h tail) k := by
  unfold SplitAtGoal
  obtain ⟨hh, htl, hlen, _, hord⟩ := hf
  have hpw : (inOrder h.toBinaryTree ++ shallowTailInOrder tail).Pairwise (· < ·) := by
    simpa [inOrder_embedShallow] using pairwise_lt_inOrder hord
  have hpw_tail := (List.pairwise_append.mp hpw).2.1
  obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow h tail hord
  have hsr := splitRightDigit_spec k tail hpw_tail
  cases hsp : splitRightDigit k tail with
  | before all =>
    rw [hsp] at hsr
    obtain ⟨_, hgt_tail⟩ := hsr
    obtain ⟨hRval, hRin, hRphi, hRdep, KR, hKRsub, htrR⟩ := unwrap_optROfTail htl hlen hpw_tail
    have hdisj : Disjoint (forestElements [h.toBinaryTree]) (forestElements (unwrapRight tail)) :=
      disjoint_of_pairwise_lt hpw (fun x hx => mem_inOrder.mpr (by simpa using hx))
        (fun y hy => (mem_elements_unwrapRight_iff_mem_shallowTailInOrder tail y).mp hy)
    have hKR_sub_f : KR ⊆ forestElements (unwrapRight tail) := fun x hx =>
      (mem_elements_unwrapRight_iff_mem_shallowTailInOrder tail x).mpr
        (mem_shallowTailInOrder_of_mem_rdigitKeys tail (hKRsub hx))
    have hFrame := topTreeTransform_frame_right (by simp [hh.ordered])
      (topTreeTransform_symm htrR) hKR_sub_f hdisj
    have htr_full : TopTreeTransform [embedShallow h tail]
        ([h.toBinaryTree] ++ optRForest (optROfTail tail)) (rdigitKeys tail) := by
      have h1 := topTreeTransform_trans (by simpa using hU) hFrame
      rwa [Finset.union_eq_left.mpr hKRsub] at h1
    have hRvalid := optROfTail_valid hRval hRin hgt_tail
    have hSplit_eq : (NEFinger.shallow sz h tail).splitAt k =
        (.inTree none h (optROfTail tail), 1, 0) := by simp [NEFinger.splitAt, hsp]
    dsimp only; rw [hSplit_eq]; dsimp only
    have hR_in_eq : SplitRes.rightInOrder (.inTree none h (optROfTail tail)) =
        optRInOrder (optROfTail tail) := by cases optROfTail tail <;> rfl
    have hF_eq : SplitRes.toForest (.inTree none h (optROfTail tail)) =
        [h.toBinaryTree] ++ optRForest (optROfTail tail) := by cases optROfTail tail <;> rfl
    refine ⟨⟨hh, trivial, hRvalid⟩, ?_, le_rfl, ?_, by simp, ?_,
      by omega, rdigitKeys tail, hUsub, (card_rdigitKeys_le _).trans (by omega), ?_⟩
    · rw [SplitRes.inOrder_inTree, hR_in_eq, hRin, SplitRes.leftInOrder_inTree_none,
        List.nil_append, NEFinger.toBinaryTree_shallow, inOrder_embedShallow]
    · simp only [SplitRes.phiSum_inTree, Option.map_none, Option.getD_none,
      hRphi]; simp
    · simp only [SplitRes.maxDepth_inTree, Option.map_none,
      Option.getD_none, hRdep]; simp
    · rw [hF_eq]; simpa using htr_full
  | hit pre k' t suf =>
    rw [hsp] at hsr
    obtain ⟨rfl, htail_eq, _, _, _⟩ := hsr
    set L := NEFinger.mkShallow h pre
    set R := NEFinger.mkShallow t suf
    have hin_eq : inOrder (embedShallow h tail) =
        inOrder L.toBinaryTree ++ k' :: inOrder R.toBinaryTree := by
      rw [htail_eq]
      simp [L, R, inOrder_embedShallow, shallowTailInOrder_append, List.append_assoc]
    have hpw_LR : (inOrder L.toBinaryTree ++ k' :: inOrder R.toBinaryTree).Pairwise (· < ·) := by
      rw [← inOrder_embedShallow] at hpw; rwa [← hin_eq]
    have hord_L : Ordered L.toBinaryTree :=
      ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp hpw_LR).1
    have hord_R : Ordered R.toBinaryTree :=
      ordered_iff_inOrder_pairwise.mpr
        (List.pairwise_cons.mp (List.pairwise_append.mp hpw_LR).2.1).2
    have hpre_val : ∀ q ∈ pre, q.2.ValidAt r := fun q hq =>
      htl q (by rw [htail_eq]; exact List.mem_append_left _ hq)
    have ht_val : t.ValidAt r := htl (k', t) (by rw [htail_eq]; simp)
    have hsuf_val : ∀ q ∈ suf, q.2.ValidAt r := fun q hq =>
      htl q (by rw [htail_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hlen_ps : pre.length + suf.length + 1 = tail.length := by
      rw [htail_eq, List.length_append, List.length_cons]; omega
    have hLval : L.ValidAt r := ⟨hh, hpre_val, by omega, rfl, hord_L⟩
    have hRval : R.ValidAt r := ⟨ht_val, hsuf_val, by omega, rfl, hord_R⟩
    obtain ⟨hUL, hULsub⟩ := topTreeTransform_unwrap_embedShallow h pre hord_L
    obtain ⟨hUR, hURsub⟩ := topTreeTransform_unwrap_embedShallow t suf hord_R
    have hpw3 : (inOrder L.toBinaryTree ++ [k'] ++ inOrder R.toBinaryTree).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpw_LR
    have hd1 : Disjoint (forestElements [L.toBinaryTree])
        (forestElements ([.node k' .nil .nil] ++ [R.toBinaryTree])) :=
      disjoint_of_pairwise_lt (by simpa [List.append_assoc] using hpw3)
        (fun x hx => mem_inOrder.mpr (by simpa using hx))
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false] at hy
          simp only [List.mem_cons, mem_inOrder]; exact hy)
    have hd2 : Disjoint (forestElements ([L.toBinaryTree] ++ [.node k' .nil .nil]))
        (forestElements [R.toBinaryTree]) :=
      disjoint_of_pairwise_lt hpw3
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false] at hx
          simp only [List.mem_append, List.mem_singleton, mem_inOrder]; exact hx)
        (fun y hy => mem_inOrder.mpr (by simpa using hy))
    obtain ⟨hRHS, _⟩ := topTreeTransform_frame_sides (M := [.node k' .nil .nil]) hUL
      (by simpa [forestElements_cons, forestElements_nil] using hULsub)
      (by simp [ordered_single_key]) hUR
      (by simpa [forestElements_cons, forestElements_nil] using hURsub)
      (by simpa [L, R] using hd1)
      (by simpa [L, R] using hd2)
    have htr := topTreeTransform_from_leaves hU hRHS (by
      ext u
      rw [htail_eq, unwrapRight_append, unwrapRight_cons]
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      grind)
    have hKeq : rdigitKeys tail ∪ (rdigitKeys pre ∪ rdigitKeys suf) = rdigitKeys tail := by
      refine Finset.union_eq_left.mpr (Finset.union_subset ?_ ?_)
      · intro x hx; rw [htail_eq, rdigitKeys_append]; exact Finset.mem_union_left _ hx
      · intro x hx; rw [htail_eq, rdigitKeys_append, rdigitKeys_cons]
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hx)
    rw [hKeq] at htr
    have hL_lt : ∀ x ∈ inOrder L.toBinaryTree, x < k' := fun x hx =>
      (List.pairwise_append.mp hpw_LR).2.2 x hx k' List.mem_cons_self
    have hR_gt : ∀ y ∈ inOrder R.toBinaryTree, k' < y := fun y hy =>
      (List.pairwise_cons.mp (List.pairwise_append.mp hpw_LR).2.1).1 y hy
    dsimp only; simp only [NEFinger.splitAt, hsp]
    refine ⟨⟨rfl, hLval, trivial, hRval, trivial, hL_lt, hR_gt⟩,
      by simpa [L, R] using hin_eq.symm,
      le_rfl, by simp,
      by simp, by simp,
      by omega, rdigitKeys tail, hUsub, (card_rdigitKeys_le _).trans (by omega),
      by simpa [L, R] using htr⟩
  | inTree pre a t suf =>
    rw [hsp] at hsr
    obtain ⟨hak, htail_eq, _, hsuf_gt⟩ := hsr
    set L := NEFinger.mkShallow h pre
    have hpw_split : (inOrder L.toBinaryTree ++ [a] ++
        inOrder t.toBinaryTree ++ shallowTailInOrder suf).Pairwise (· < ·) := by
      have h1 : inOrder (embedShallow h tail) =
          inOrder L.toBinaryTree ++ [a] ++ inOrder t.toBinaryTree ++ shallowTailInOrder suf := by
        rw [htail_eq]
        simp [L, inOrder_embedShallow, shallowTailInOrder_append, List.append_assoc]
      rw [← inOrder_embedShallow] at hpw; rwa [← h1]
    have hpw_La := (List.pairwise_append.mp (List.pairwise_append.mp hpw_split).1).1
    have hpw_suf := (List.pairwise_append.mp hpw_split).2.1
    have hord_L : Ordered L.toBinaryTree :=
      ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp hpw_La).1
    have hpre_val : ∀ q ∈ pre, q.2.ValidAt r := fun q hq =>
      htl q (by rw [htail_eq]; exact List.mem_append_left _ hq)
    have ht_val : t.ValidAt r := htl (a, t) (by rw [htail_eq]; simp)
    have hsuf_val : ∀ q ∈ suf, q.2.ValidAt r := fun q hq =>
      htl q (by rw [htail_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hlen_ps : pre.length + suf.length + 1 = tail.length := by
      rw [htail_eq, List.length_append, List.length_cons]; omega
    have hLval : L.ValidAt r := ⟨hh, hpre_val, by omega, rfl, hord_L⟩
    obtain ⟨hRval, hRin, hRphi, hRdep, KR, hKRsub, htrR⟩ :=
      unwrap_optROfTail hsuf_val (by omega) hpw_suf
    obtain ⟨hUL, hULsub⟩ := topTreeTransform_unwrap_embedShallow h pre hord_L
    have hpw3 : (inOrder L.toBinaryTree ++ (a :: inOrder t.toBinaryTree) ++
        optRInOrder (optROfTail suf)).Pairwise (· < ·) := by
      simpa [hRin, List.append_assoc] using hpw_split
    have hd1 : Disjoint (forestElements [L.toBinaryTree])
        (forestElements ([.node a .nil .nil, t.toBinaryTree] ++ optRForest (optROfTail suf))) :=
      disjoint_of_pairwise_lt (by simpa [List.append_assoc] using hpw3)
        (fun x hx => mem_inOrder.mpr (by simpa using hx))
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_forestElements_optRForest] at hy
          simp only [List.mem_append, List.mem_cons, mem_inOrder]; grind)
    have hd2 : Disjoint (forestElements ([L.toBinaryTree] ++ [.node a .nil .nil, t.toBinaryTree]))
        (forestElements (optRForest (optROfTail suf))) :=
      disjoint_of_pairwise_lt hpw3
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false] at hx
          simp only [List.mem_append, List.mem_cons, mem_inOrder]; grind)
        (fun y hy => (mem_forestElements_optRForest (optROfTail suf) y).mp hy)
    have hKR_sub_R : KR ⊆ forestElements (optRForest (optROfTail suf)) := fun x hx =>
      (mem_forestElements_optRForest (optROfTail suf) x).mpr (by
        rw [hRin]; exact mem_shallowTailInOrder_of_mem_rdigitKeys suf (hKRsub hx))
    obtain ⟨hRHS, _⟩ := topTreeTransform_frame_sides (M := [.node a .nil .nil, t.toBinaryTree]) hUL
      (by simpa [forestElements_cons, forestElements_nil] using hULsub)
      (by simp [ordered_single_key, ht_val.ordered]) htrR hKR_sub_R
      (by simpa [L] using hd1)
      (by simpa [L] using hd2)
    have htr := topTreeTransform_from_leaves hU hRHS (by
      ext u
      rw [htail_eq, unwrapRight_append, unwrapRight_cons]
      simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      grind)
    have hKeq : rdigitKeys tail ∪ (rdigitKeys pre ∪ KR) = rdigitKeys tail := by
      refine Finset.union_eq_left.mpr (Finset.union_subset ?_ ?_)
      · intro x hx; rw [htail_eq, rdigitKeys_append]; exact Finset.mem_union_left _ hx
      · intro x hx; rw [htail_eq, rdigitKeys_append, rdigitKeys_cons]
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (hKRsub hx))
    rw [hKeq] at htr
    have hL_lt : ∀ x ∈ inOrder L.toBinaryTree, x < k := fun x hx =>
      lt_trans ((List.pairwise_append.mp hpw_La).2.2 x hx a (List.mem_singleton_self a)) hak
    have hRvalid := optROfTail_valid hRval hRin hsuf_gt
    have hSplit_eq : (NEFinger.shallow sz h tail).splitAt k =
        (.inTree (some (L, a)) t (optROfTail suf), 1, 0) := by simp [NEFinger.splitAt, hsp, L]
    dsimp only; rw [hSplit_eq]; dsimp only
    have hR_in_eq : SplitRes.rightInOrder (.inTree (some (L, a)) t (optROfTail suf)) =
        optRInOrder (optROfTail suf) := by cases optROfTail suf <;> rfl
    have hF_eq : SplitRes.toForest (.inTree (some (L, a)) t (optROfTail suf)) =
        [L.toBinaryTree, .node a .nil .nil, t.toBinaryTree] ++ optRForest (optROfTail suf) := by
      cases optROfTail suf <;> rfl
    refine ⟨⟨ht_val, ⟨hLval, trivial, hak, hL_lt⟩, hRvalid⟩, ?_, le_rfl, ?_,
      by simp, ?_, by omega, rdigitKeys tail, hUsub,
      (card_rdigitKeys_le _).trans (by omega), ?_⟩
    · rw [SplitRes.inOrder_inTree, hR_in_eq, hRin, SplitRes.leftInOrder_inTree_some,
        NEFinger.toBinaryTree_shallow, inOrder_embedShallow, htail_eq]
      simp [L, inOrder_embedShallow, shallowTailInOrder_append, List.append_assoc]
    · simp only [SplitRes.phiSum_inTree, Option.map_some, Option.getD_some,
      hRphi]
      simp [L]
    · simp only [SplitRes.maxDepth_inTree, Option.map_some,
      Option.getD_some, hRdep]
      simp [L]
    · rw [hF_eq]; simpa [L, List.append_assoc] using htr

/-- Left-digit hit/inTree cases of `NEFinger.splitAt_spec` on a `deep` node. -/
private theorem splitAt_deep_left_spec [LinearOrder α] {r : ℕ} (sz : ℕ)
    (l : List (Tree23 α × α)) (mid : NEFinger α) (rgt : List (α × Tree23 α)) (k : α)
    (hf : (NEFinger.deep sz l mid rgt).ValidAt r)
    (hnotAfter : ∀ all, splitLeftDigit k l ≠ .after all) :
    SplitAtGoal r (NEFinger.deep sz l mid rgt) k := by
  unfold SplitAtGoal
  obtain ⟨hl, hr, hl1, hl5, hr1, hr5, hmid, _, hord⟩ := hf
  have hpw : (ldigitInOrder l ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt).Pairwise
      (· < ·) := by
    simpa [inOrder_embedLeft, inOrder_embedRight, List.append_assoc] using
      pairwise_lt_inOrder hord
  have hpw_l := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).1
  obtain ⟨hD, hDsub⟩ := topTreeTransform_unwrap_deep l rgt mid.toBinaryTree hord
  have hsl := splitLeftDigit_spec k l hpw_l
  cases hsp : splitLeftDigit k l with
  | after all => exact (hnotAfter all hsp).elim
  | hit pre t k' suf =>
    rw [hsp] at hsl
    obtain ⟨rfl, hl_eq, _, _, _⟩ := hsl
    set sp := shallowPrependLeft pre t []
    set L := NEFinger.mkShallow sp.1 sp.2
    have hpre_val : ∀ p ∈ pre, p.1.ValidAt r := fun p hp =>
      hl p (by rw [hl_eq]; exact List.mem_append_left _ hp)
    have ht_val : t.ValidAt r := hl (t, k') (by rw [hl_eq]; simp)
    have hsuf_val : ∀ p ∈ suf, p.1.ValidAt r := fun p hp =>
      hl p (by rw [hl_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp))
    have hlen_ps : pre.length + suf.length + 1 = l.length := by
      rw [hl_eq, List.length_append, List.length_cons]; omega
    have hin_L : inOrder L.toBinaryTree = ldigitInOrder pre ++ inOrder t.toBinaryTree := by
      simp only [L, sp, NEFinger.mkShallow_toBinaryTree]
      rw [shallowPrependLeft_inOrder]; simp
    have hpw3 : (inOrder L.toBinaryTree ++ [k'] ++
        (ldigitInOrder suf ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
      rw [hin_L]
      simpa [hl_eq, ldigitInOrder_append, List.append_assoc] using hpw
    have hpw_R := (List.pairwise_append.mp hpw3).2.1
    have hord_L : Ordered L.toBinaryTree :=
      ordered_iff_inOrder_pairwise.mpr
        (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
    have hsp_val := shallowPrependLeft_validAt (tail := []) hpre_val ht_val (by simp)
    have hLval : L.ValidAt r := ⟨hsp_val.1, hsp_val.2, by
      simp [sp, shallowPrependLeft_length]; omega, rfl, hord_L⟩
    obtain ⟨hRval, hRLS, hRin, hw_pos, hw_phi, hw_dep, hRdep, KR, hKRsub, hKRcard, htrR⟩ :=
      buildRightOfRem_spec hsuf_val (by omega) hmid hr hr1 hr5 hpw_R
    obtain ⟨hUL, hULsub⟩ := topTreeTransform_unwrap_embedShallow sp.1 sp.2 hord_L
    have hL_to_u : TopTreeTransform [L.toBinaryTree] (unwrapLeft pre ++ [t.toBinaryTree])
        (rdigitKeys sp.2) := by
      have hPerm : TopTreeTransform (sp.1.toBinaryTree :: unwrapRight sp.2)
          (unwrapLeft pre ++ [t.toBinaryTree]) ∅ := by
        refine topTreeTransform_of_nonNil_eq hUL.2.1 (fun g hg => ?_) ?_
        · rcases List.mem_append.mp hg with h1 | h2
          · exact ordered_unwrapLeft hpre_val g h1
          · rcases List.mem_singleton.mp h2 with rfl; exact ht_val.ordered
        · ext u
          have hspu := shallowPrependLeft_unwrap pre t [] u
          simp only [sp, unwrapRight_nil, List.mem_toFinset, List.mem_filter,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hspu ⊢
          grind
      simpa [L, Finset.union_empty] using
        topTreeTransform_trans hUL hPerm
    have hL_from_u : TopTreeTransform (unwrapLeft pre ++ [t.toBinaryTree]) [L.toBinaryTree]
        (rdigitKeys sp.2) := topTreeTransform_symm hL_to_u
    have hKL_sub_u : rdigitKeys sp.2 ⊆ forestElements (unwrapLeft pre ++ [t.toBinaryTree]) := by
      rw [← hL_to_u.2.2.2.2.1]; simpa [L] using hULsub
    have hd1 : Disjoint (forestElements (unwrapLeft pre ++ [t.toBinaryTree]))
        (forestElements ([.node k' .nil .nil] ++
          (unwrapLeft suf ++ [mid.toBinaryTree] ++ unwrapRight rgt))) :=
      disjoint_of_pairwise_lt (xs := ldigitInOrder pre ++ inOrder t.toBinaryTree)
        (ys := k' :: (ldigitInOrder suf ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt))
        (by simpa [hin_L, List.append_assoc] using hpw3)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union,
            mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
          simp only [List.mem_append, mem_inOrder]; exact hx)
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
          simp only [List.mem_cons, List.mem_append, mem_inOrder]; grind)
    have hd2 : Disjoint (forestElements ((unwrapLeft pre ++ [t.toBinaryTree]) ++
        [.node k' .nil .nil]))
        (forestElements (unwrapLeft suf ++ [mid.toBinaryTree] ++ unwrapRight rgt)) :=
      disjoint_of_pairwise_lt (xs := (ldigitInOrder pre ++ inOrder t.toBinaryTree) ++ [k'])
        (ys := ldigitInOrder suf ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt)
        (by simpa [hin_L] using hpw3)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
          simp only [List.mem_append, List.mem_singleton, mem_inOrder]; grind)
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union,
            mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
          simp only [List.mem_append, mem_inOrder]; grind)
    obtain ⟨hSides, hSides_sub⟩ := topTreeTransform_frame_sides (M := [.node k' .nil .nil])
      hL_from_u hKL_sub_u (by simp [ordered_single_key]) htrR hKRsub hd1 hd2
    have htr : TopTreeTransform [(NEFinger.deep sz l mid rgt).toBinaryTree]
        [L.toBinaryTree, .node k' .nil .nil, (buildRightOfRem suf mid rgt).1.toBinaryTree]
        ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (rdigitKeys sp.2 ∪ KR)) := by
      have h1 := topTreeTransform_trans
        (by simpa [hl_eq, unwrapLeft_append, List.append_assoc] using hD)
        (by simpa [List.append_assoc] using hSides)
      simpa [hl_eq] using h1
    have hKsub : (ldigitKeys l ∪ rdigitKeys rgt) ∪ (rdigitKeys sp.2 ∪ KR) ⊆
        elements (NEFinger.deep sz l mid rgt).toBinaryTree := by
      refine Finset.union_subset hDsub ?_
      intro x hx
      have hx' : x ∈ forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rgt) := by
        simpa [hl_eq, unwrapLeft_append, forestElements_append, List.append_assoc] using
          hSides_sub hx
      rw [← hD.2.2.2.2.1] at hx'
      simpa using hx'
    have hKcard : ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (rdigitKeys sp.2 ∪ KR)).card ≤
        50 * (buildRightOfRem suf mid rgt).2 := by
      calc _ ≤ (ldigitKeys l ∪ rdigitKeys rgt).card + (rdigitKeys sp.2 ∪ KR).card :=
            Finset.card_union_le _ _
        _ ≤ (l.length + rgt.length) + (pre.length + 18 * (buildRightOfRem suf mid rgt).2) := by
            have c1 := (Finset.card_union_le (ldigitKeys l) (rdigitKeys rgt)).trans
              (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le rgt))
            have c2 : (rdigitKeys sp.2 ∪ KR).card ≤ pre.length +
                18 * (buildRightOfRem suf mid rgt).2 := by
              have h1 := Finset.card_union_le (rdigitKeys sp.2) KR
              have h2 := card_rdigitKeys_le sp.2
              have h3 : sp.2.length = pre.length := by simp [sp, shallowPrependLeft_length]
              omega
            omega
        _ ≤ 50 * (buildRightOfRem suf mid rgt).2 := by omega
    have hL_lt : ∀ x ∈ inOrder L.toBinaryTree, x < k' := fun x hx =>
      (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).2.2 x hx k'
        (List.mem_singleton_self k')
    have hR_gt : ∀ y ∈ inOrder (buildRightOfRem suf mid rgt).1.toBinaryTree, k' < y := fun y hy =>
      (List.pairwise_append.mp hpw3).2.2 k' (by simp) y (hRin ▸ hy)
    have hSplit_eq : (NEFinger.deep sz l mid rgt).splitAt k' =
        (.hit L k' (buildRightOfRem suf mid rgt).1, (buildRightOfRem suf mid rgt).2, 0) := by
      simp [NEFinger.splitAt, hsp, L, sp]
    dsimp only; rw [hSplit_eq]; dsimp only
    refine ⟨⟨rfl, hLval, trivial, hRval, hRLS, hL_lt, hR_gt⟩,
      by simp [hin_L, hRin, inOrder_embedLeft, inOrder_embedRight, hl_eq, ldigitInOrder_append,
        List.append_assoc],
      hw_pos,
      by simp only [SplitRes.phiSum_hit, L, NEFinger.mkShallow_phi,
        NEFinger.phi_deep]; omega,
      by simp only [NEFinger.depth_deep]; omega,
      by simp only [SplitRes.maxDepth_hit, L, NEFinger.mkShallow_depth,
        NEFinger.depth_deep]; omega,
      by omega, _, hKsub, hKcard, by simpa using htr⟩
  | inTree pre t a suf =>
    rw [hsp] at hsl
    obtain ⟨hka, hl_eq, hpre_lt, _⟩ := hsl
    have hpre_val : ∀ p ∈ pre, p.1.ValidAt r := fun p hp =>
      hl p (by rw [hl_eq]; exact List.mem_append_left _ hp)
    have ht_val : t.ValidAt r := hl (t, a) (by rw [hl_eq]; simp)
    have hsuf_val : ∀ p ∈ suf, p.1.ValidAt r := fun p hp =>
      hl p (by rw [hl_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp))
    have hlen_ps : pre.length + suf.length + 1 = l.length := by
      rw [hl_eq, List.length_append, List.length_cons]; omega
    have hpw3 : (ldigitInOrder pre ++ (inOrder t.toBinaryTree ++ [a]) ++
        (ldigitInOrder suf ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt)).Pairwise (· < ·) := by
      simpa [hl_eq, ldigitInOrder_append, List.append_assoc] using hpw
    have hpw_pre := (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
    have hpw_R := (List.pairwise_append.mp hpw3).2.1
    obtain ⟨hLval, hLin, hLphi, hLdep, KL, hKLsub, hKLcard, htrL⟩ :=
      unwrap_optLOfPre hpre_val (by omega) hpw_pre
    obtain ⟨hRval, hRLS, hRin, hw_pos, hw_phi, hw_dep, hRdep, KR, hKRsub, hKRcard, htrR⟩ :=
      buildRightOfRem_spec hsuf_val (by omega) hmid hr hr1 hr5 hpw_R
    have hd1 : Disjoint (forestElements (unwrapLeft pre))
        (forestElements ([t.toBinaryTree, .node a .nil .nil] ++
          (unwrapLeft suf ++ [mid.toBinaryTree] ++ unwrapRight rgt))) :=
      disjoint_of_pairwise_lt (by simpa [List.append_assoc] using hpw3)
        (fun x hx => (mem_elements_unwrapLeft_iff_mem_ldigitInOrder pre x).mp hx)
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
          simp only [List.mem_append, List.mem_cons, mem_inOrder]; grind)
    have hd2 : Disjoint (forestElements (unwrapLeft pre ++ [t.toBinaryTree, .node a .nil .nil]))
        (forestElements (unwrapLeft suf ++ [mid.toBinaryTree] ++ unwrapRight rgt)) :=
      disjoint_of_pairwise_lt hpw3
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder] at hx
          simp only [List.mem_append, List.mem_singleton, mem_inOrder]; grind)
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union,
            mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_rdigitInOrder] at hy
          simp only [List.mem_append, mem_inOrder]; grind)
    obtain ⟨hSides, hSides_sub⟩ := topTreeTransform_frame_sides
      (M := [t.toBinaryTree, .node a .nil .nil]) (topTreeTransform_symm htrL) hKLsub
      (by simp [ht_val.ordered, ordered_single_key]) htrR hKRsub hd1 hd2
    have htr : TopTreeTransform [(NEFinger.deep sz l mid rgt).toBinaryTree]
        (optLForest (optLOfPre pre) ++
          [t.toBinaryTree, .node a .nil .nil, (buildRightOfRem suf mid rgt).1.toBinaryTree])
        ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ KR)) := by
      have h1 := topTreeTransform_trans
        (by simpa [hl_eq, unwrapLeft_append, List.append_assoc] using hD)
        (by simpa [List.append_assoc] using hSides)
      simpa [hl_eq, List.append_assoc] using h1
    have hKsub : (ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ KR) ⊆
        elements (NEFinger.deep sz l mid rgt).toBinaryTree := by
      refine Finset.union_subset hDsub ?_
      intro x hx
      have hx' : x ∈ forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rgt) := by
        simpa [hl_eq, unwrapLeft_append, forestElements_append, List.append_assoc] using
          hSides_sub hx
      rw [← hD.2.2.2.2.1] at hx'
      simpa using hx'
    have hKcard : ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ KR)).card ≤
        50 * (buildRightOfRem suf mid rgt).2 := by
      calc _ ≤ (ldigitKeys l ∪ rdigitKeys rgt).card + (KL ∪ KR).card := Finset.card_union_le _ _
        _ ≤ (l.length + rgt.length) + (pre.length + 18 * (buildRightOfRem suf mid rgt).2) := by
            have c1 := (Finset.card_union_le (ldigitKeys l) (rdigitKeys rgt)).trans
              (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le rgt))
            have c2 := (Finset.card_union_le KL KR).trans (Nat.add_le_add hKLcard hKRcard)
            omega
        _ ≤ 50 * (buildRightOfRem suf mid rgt).2 := by omega
    have hLvalid := optLOfPre_valid hLval hLin hpre_lt
    have hR_gt : ∀ y ∈ inOrder (buildRightOfRem suf mid rgt).1.toBinaryTree, k < y := fun y hy =>
      lt_trans hka ((List.pairwise_append.mp hpw3).2.2 a (by simp) y (hRin ▸ hy))
    have hSplit_eq : (NEFinger.deep sz l mid rgt).splitAt k =
        (.inTree (optLOfPre pre) t (some (a, (buildRightOfRem suf mid rgt).1)),
          (buildRightOfRem suf mid rgt).2, 0) := by simp [NEFinger.splitAt, hsp]
    dsimp only; rw [hSplit_eq]; dsimp only
    have hL_in_eq :
        SplitRes.leftInOrder (.inTree (optLOfPre pre) t
          (some (a, (buildRightOfRem suf mid rgt).1))) = optLInOrder (optLOfPre pre) := by
      cases optLOfPre pre <;> rfl
    have hF_eq : SplitRes.toForest (.inTree (optLOfPre pre) t
        (some (a, (buildRightOfRem suf mid rgt).1))) =
        optLForest (optLOfPre pre) ++
          [t.toBinaryTree, .node a .nil .nil, (buildRightOfRem suf mid rgt).1.toBinaryTree] := by
      cases optLOfPre pre <;> rfl
    refine ⟨⟨ht_val, hLvalid, ⟨hRval, hRLS, hka, hR_gt⟩⟩, ?_, hw_pos, ?_,
      by simp only [NEFinger.depth_deep]; omega, ?_, by omega, _, hKsub, hKcard, ?_⟩
    · rw [SplitRes.inOrder_inTree, hL_in_eq, hLin, SplitRes.rightInOrder_inTree_some, hRin,
        NEFinger.toBinaryTree_deep, inOrder_embedLeft, inOrder_embedRight, hl_eq,
        ldigitInOrder_append, ldigitInOrder_cons]
      simp [List.append_assoc]
    · simp only [SplitRes.phiSum_inTree, Option.map_some, Option.getD_some,
      hLphi, NEFinger.phi_deep]; omega
    · simp only [SplitRes.maxDepth_inTree, Option.map_some,
      Option.getD_some, hLdep, NEFinger.depth_deep]; omega
    · rw [hF_eq]; exact htr

/-- Right-digit hit/inTree cases of `NEFinger.splitAt_spec` on a `deep` node. -/
private theorem splitAt_deep_right_spec [LinearOrder α] {r : ℕ} (sz : ℕ)
    (l : List (Tree23 α × α)) (mid : NEFinger α) (rgt : List (α × Tree23 α)) (k : α)
    (hf : (NEFinger.deep sz l mid rgt).ValidAt r)
    (hAfter : ∃ all, splitLeftDigit k l = .after all)
    (hnotBefore : ∀ all, splitRightDigit k rgt.reverse ≠ .before all) :
    SplitAtGoal r (NEFinger.deep sz l mid rgt) k := by
  unfold SplitAtGoal
  obtain ⟨hl, hr, hl1, hl5, hr1, hr5, hmid, _, hord⟩ := hf
  obtain ⟨allL, hspL⟩ := hAfter
  have hpw : (ldigitInOrder l ++ inOrder mid.toBinaryTree ++
      shallowTailInOrder rgt.reverse).Pairwise (· < ·) := by
    simpa [inOrder_embedLeft, inOrder_embedRight, rdigitInOrder_eq_shallowTailInOrder_reverse,
      List.append_assoc] using pairwise_lt_inOrder hord
  have hpw_r := (List.pairwise_append.mp hpw).2.1
  obtain ⟨hD, hDsub⟩ := topTreeTransform_unwrap_deep l rgt mid.toBinaryTree hord
  have hD_rev : TopTreeTransform [(NEFinger.deep sz l mid rgt).toBinaryTree]
      (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rgt.reverse)
      (ldigitKeys l ∪ rdigitKeys rgt) := by
    have hP : TopTreeTransform (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rgt)
        (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight rgt.reverse) ∅ := by
      refine topTreeTransform_of_nonNil_eq hD.2.1 (fun g hg => ?_) ?_
      · simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (h1 | rfl) | h2
        · exact ordered_unwrapLeft hl g h1
        · exact hmid.ordered
        · exact ordered_unwrapRight (fun p hp => hr p (List.mem_reverse.mp hp)) g h2
      · ext u
        simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_singleton,
          unwrapRight_reverse]
    simpa [Finset.union_empty] using topTreeTransform_trans hD hP
  have hsr := splitRightDigit_spec k rgt.reverse hpw_r
  cases hspR : splitRightDigit k rgt.reverse with
  | before all => exact (hnotBefore all hspR).elim
  | hit pre k' t suf =>
    rw [hspR] at hsr
    obtain ⟨rfl, hr_eq, _, _, _⟩ := hsr
    set R := NEFinger.mkShallow t suf
    have hpre_val : ∀ p ∈ pre, p.2.ValidAt r := fun p hp =>
      hr p (List.mem_reverse.mp (by rw [hr_eq]; exact List.mem_append_left _ hp))
    have ht_val : t.ValidAt r := hr (k', t) (List.mem_reverse.mp (by rw [hr_eq]; simp))
    have hsuf_val : ∀ p ∈ suf, p.2.ValidAt r := fun p hp =>
      hr p (List.mem_reverse.mp
        (by rw [hr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
    have hlen_ps : pre.length + suf.length + 1 = rgt.length := by
      have := congrArg List.length hr_eq; simp at this; omega
    have hin_R : inOrder R.toBinaryTree = inOrder t.toBinaryTree ++ shallowTailInOrder suf := by
      simp [R, inOrder_embedShallow]
    have hpw3 : ((ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder pre) ++ [k'] ++
        inOrder R.toBinaryTree).Pairwise (· < ·) := by
      rw [hin_R]
      simpa [hr_eq, shallowTailInOrder_append, List.append_assoc] using hpw
    have hpw_L := (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
    have hord_R : Ordered R.toBinaryTree :=
      ordered_iff_inOrder_pairwise.mpr (List.pairwise_append.mp hpw3).2.1
    have hRval : R.ValidAt r := ⟨ht_val, hsuf_val, by omega, rfl, hord_R⟩
    obtain ⟨hLval, hLRS, hLin, hw_pos, hw_phi, hw_dep, hLdep, KL, hKLsub, hKLcard, htrL⟩ :=
      buildLeftOfRem_spec hl hl1 hl5 hmid hpre_val (by omega) hpw_L
    obtain ⟨hUR, hURsub⟩ := topTreeTransform_unwrap_embedShallow t suf hord_R
    have hKR_sub_u : rdigitKeys suf ⊆ forestElements (t.toBinaryTree :: unwrapRight suf) := by
      rw [← hUR.2.2.2.2.1]; simpa using hURsub
    have hd1 : Disjoint (forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight pre))
        (forestElements ([.node k' .nil .nil] ++ (t.toBinaryTree :: unwrapRight suf))) :=
      disjoint_of_pairwise_lt (xs := ldigitInOrder l ++ inOrder mid.toBinaryTree ++
          shallowTailInOrder pre)
        (ys := k' :: (inOrder t.toBinaryTree ++ shallowTailInOrder suf))
        (by simpa [hin_R, List.append_assoc] using hpw3)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union,
            mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hx
          simp only [List.mem_append, mem_inOrder]; grind)
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hy
          simp only [List.mem_cons, List.mem_append, mem_inOrder]; grind)
    have hd2 : Disjoint (forestElements ((unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight pre) ++
        [.node k' .nil .nil]))
        (forestElements (t.toBinaryTree :: unwrapRight suf)) :=
      disjoint_of_pairwise_lt
        (xs := (ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder pre) ++ [k'])
        (ys := inOrder t.toBinaryTree ++ shallowTailInOrder suf)
        (by simpa [hin_R] using hpw3)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hx
          simp only [List.mem_append, List.mem_singleton, mem_inOrder]; grind)
        (fun y hy => by
          simp only [forestElements_cons, Finset.mem_union,
            mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hy
          simp only [List.mem_append, mem_inOrder]; exact hy)
    obtain ⟨hSides, hSides_sub⟩ := topTreeTransform_frame_sides (M := [.node k' .nil .nil])
      htrL hKLsub (by simp [ordered_single_key]) (topTreeTransform_symm hUR) hKR_sub_u hd1 hd2
    have htr : TopTreeTransform [(NEFinger.deep sz l mid rgt).toBinaryTree]
        [(buildLeftOfRem l mid pre).1.toBinaryTree, .node k' .nil .nil, R.toBinaryTree]
        ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ rdigitKeys suf)) := by
      have h1 := topTreeTransform_trans
        (by simpa [hr_eq, unwrapRight_append, List.append_assoc] using hD_rev)
        (by simpa [List.append_assoc] using hSides)
      simpa [R] using h1
    have hK_inc : (ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ rdigitKeys suf) ⊆
        (ldigitKeys l ∪ rdigitKeys rgt) ∪ KL := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_union_left _ h1
      · rcases Finset.mem_union.mp h2 with h21 | h22
        · exact Finset.mem_union_right _ h21
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
            rw [← rdigitKeys_reverse, hr_eq, rdigitKeys_append, rdigitKeys_cons]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h22)))
    have hKsub : (ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ rdigitKeys suf) ⊆
        elements (NEFinger.deep sz l mid rgt).toBinaryTree := by
      refine Finset.union_subset hDsub ?_
      intro x hx
      have hx' : x ∈ forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++
          unwrapRight rgt.reverse) := by
        simpa [hr_eq, unwrapRight_append, forestElements_append, List.append_assoc]
          using hSides_sub hx
      rw [← hD_rev.2.2.2.2.1] at hx'
      simpa using hx'
    have hKcard : ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ rdigitKeys suf)).card ≤
        50 * (buildLeftOfRem l mid pre).2 := by
      calc _ ≤ ((ldigitKeys l ∪ rdigitKeys rgt) ∪ KL).card := Finset.card_le_card hK_inc
        _ ≤ (ldigitKeys l ∪ rdigitKeys rgt).card + KL.card := Finset.card_union_le _ _
        _ ≤ (l.length + rgt.length) + 18 * (buildLeftOfRem l mid pre).2 := by
            have := (Finset.card_union_le (ldigitKeys l) (rdigitKeys rgt)).trans
              (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le rgt))
            omega
        _ ≤ 50 * (buildLeftOfRem l mid pre).2 := by omega
    have hL_lt : ∀ x ∈ inOrder (buildLeftOfRem l mid pre).1.toBinaryTree, x < k' := fun x hx =>
      (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).2.2 x (hLin ▸ hx) k'
        (List.mem_singleton_self k')
    have hR_gt : ∀ y ∈ inOrder R.toBinaryTree, k' < y := fun y hy =>
      (List.pairwise_append.mp hpw3).2.2 k' (by simp) y hy
    have hSplit_eq : (NEFinger.deep sz l mid rgt).splitAt k' =
        (.hit (buildLeftOfRem l mid pre).1 k' R, (buildLeftOfRem l mid pre).2, 0) := by
      simp [NEFinger.splitAt, hspL, hspR, R]
    dsimp only; rw [hSplit_eq]; dsimp only
    refine ⟨⟨rfl, hLval, hLRS, hRval, trivial, hL_lt, hR_gt⟩,
      by simp [hLin, hin_R, inOrder_embedLeft, inOrder_embedRight,
        rdigitInOrder_eq_shallowTailInOrder_reverse, hr_eq, shallowTailInOrder_append,
        List.append_assoc],
      hw_pos,
      by simp only [SplitRes.phiSum_hit, R, NEFinger.mkShallow_phi,
        NEFinger.phi_deep]; omega,
      by simp only [NEFinger.depth_deep]; omega,
      by simp only [SplitRes.maxDepth_hit, R, NEFinger.mkShallow_depth,
        NEFinger.depth_deep]; omega,
      by omega, _, hKsub, hKcard, by simpa using htr⟩
  | inTree pre a t suf =>
    rw [hspR] at hsr
    obtain ⟨hak, hr_eq, _, hsuf_gt⟩ := hsr
    have hpre_val : ∀ p ∈ pre, p.2.ValidAt r := fun p hp =>
      hr p (List.mem_reverse.mp (by rw [hr_eq]; exact List.mem_append_left _ hp))
    have ht_val : t.ValidAt r := hr (a, t) (List.mem_reverse.mp (by rw [hr_eq]; simp))
    have hsuf_val : ∀ p ∈ suf, p.2.ValidAt r := fun p hp =>
      hr p (List.mem_reverse.mp
        (by rw [hr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
    have hlen_ps : pre.length + suf.length + 1 = rgt.length := by
      have := congrArg List.length hr_eq; simp at this; omega
    have hpw3 : ((ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder pre) ++
        (a :: inOrder t.toBinaryTree) ++ shallowTailInOrder suf).Pairwise (· < ·) := by
      simpa [hr_eq, shallowTailInOrder_append, List.append_assoc] using hpw
    have hpw_L := (List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).1
    have hpw_suf := (List.pairwise_append.mp hpw3).2.1
    obtain ⟨hLval, hLRS, hLin, hw_pos, hw_phi, hw_dep, hLdep, KL, hKLsub, hKLcard, htrL⟩ :=
      buildLeftOfRem_spec hl hl1 hl5 hmid hpre_val (by omega) hpw_L
    obtain ⟨hRval, hRin, hRphi, hRdep, KR, hKRsub, htrR⟩ :=
      unwrap_optROfTail hsuf_val (by omega) hpw_suf
    have hKR_sub_u : KR ⊆ forestElements (unwrapRight suf) := fun x hx =>
      (mem_elements_unwrapRight_iff_mem_shallowTailInOrder suf x).mpr
        (mem_shallowTailInOrder_of_mem_rdigitKeys suf (hKRsub hx))
    have hd1 : Disjoint (forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight pre))
        (forestElements ([.node a .nil .nil, t.toBinaryTree] ++ unwrapRight suf)) :=
      disjoint_of_pairwise_lt
        (xs := ldigitInOrder l ++ inOrder mid.toBinaryTree ++ shallowTailInOrder pre)
        (ys := (a :: inOrder t.toBinaryTree) ++ shallowTailInOrder suf)
        (by simpa [List.append_assoc] using hpw3)
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union,
            mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hx
          simp only [List.mem_append, mem_inOrder]; grind)
        (fun y hy => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hy
          simp only [List.mem_append, List.mem_cons, mem_inOrder]; grind)
    have hd2 : Disjoint (forestElements ((unwrapLeft l ++ [mid.toBinaryTree] ++ unwrapRight pre) ++
        [.node a .nil .nil, t.toBinaryTree]))
        (forestElements (unwrapRight suf)) :=
      disjoint_of_pairwise_lt hpw3
        (fun x hx => by
          simp only [forestElements_append, forestElements_cons, forestElements_nil,
            Finset.union_empty, Finset.mem_union, elements, Finset.mem_insert, Finset.notMem_empty,
            or_false, mem_elements_unwrapLeft_iff_mem_ldigitInOrder,
            mem_elements_unwrapRight_iff_mem_shallowTailInOrder] at hx
          simp only [List.mem_append, List.mem_cons, mem_inOrder]; grind)
        (fun y hy => (mem_elements_unwrapRight_iff_mem_shallowTailInOrder suf y).mp hy)
    obtain ⟨hSides, hSides_sub⟩ := topTreeTransform_frame_sides
      (M := [.node a .nil .nil, t.toBinaryTree]) htrL hKLsub
      (by simp [ordered_single_key, ht_val.ordered]) (topTreeTransform_symm htrR) hKR_sub_u hd1 hd2
    have htr : TopTreeTransform [(NEFinger.deep sz l mid rgt).toBinaryTree]
        ([(buildLeftOfRem l mid pre).1.toBinaryTree, .node a .nil .nil, t.toBinaryTree] ++
          optRForest (optROfTail suf))
        ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ KR)) := by
      have h1 := topTreeTransform_trans
        (by simpa [hr_eq, unwrapRight_append, List.append_assoc] using hD_rev)
        (by simpa [List.append_assoc] using hSides)
      simpa [List.append_assoc] using h1
    have hK_inc : (ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ KR) ⊆
        (ldigitKeys l ∪ rdigitKeys rgt) ∪ KL := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_union_left _ h1
      · rcases Finset.mem_union.mp h2 with h21 | h22
        · exact Finset.mem_union_right _ h21
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
            rw [← rdigitKeys_reverse, hr_eq, rdigitKeys_append, rdigitKeys_cons]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (hKRsub h22))))
    have hKsub : (ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ KR) ⊆
        elements (NEFinger.deep sz l mid rgt).toBinaryTree := by
      refine Finset.union_subset hDsub ?_
      intro x hx
      have hx' : x ∈ forestElements (unwrapLeft l ++ [mid.toBinaryTree] ++
          unwrapRight rgt.reverse) := by
        simpa [hr_eq, unwrapRight_append, forestElements_append, List.append_assoc]
          using hSides_sub hx
      rw [← hD_rev.2.2.2.2.1] at hx'
      simpa using hx'
    have hKcard : ((ldigitKeys l ∪ rdigitKeys rgt) ∪ (KL ∪ KR)).card ≤
        50 * (buildLeftOfRem l mid pre).2 := by
      calc _ ≤ ((ldigitKeys l ∪ rdigitKeys rgt) ∪ KL).card := Finset.card_le_card hK_inc
        _ ≤ (ldigitKeys l ∪ rdigitKeys rgt).card + KL.card := Finset.card_union_le _ _
        _ ≤ (l.length + rgt.length) + 18 * (buildLeftOfRem l mid pre).2 := by
            have := (Finset.card_union_le (ldigitKeys l) (rdigitKeys rgt)).trans
              (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le rgt))
            omega
        _ ≤ 50 * (buildLeftOfRem l mid pre).2 := by omega
    have hL_lt : ∀ x ∈ inOrder (buildLeftOfRem l mid pre).1.toBinaryTree, x < k := fun x hx =>
      lt_trans ((List.pairwise_append.mp (List.pairwise_append.mp hpw3).1).2.2 x (hLin ▸ hx) a
        List.mem_cons_self) hak
    have hRvalid := optROfTail_valid hRval hRin hsuf_gt
    have hSplit_eq : (NEFinger.deep sz l mid rgt).splitAt k =
        (.inTree (some ((buildLeftOfRem l mid pre).1, a)) t (optROfTail suf),
          (buildLeftOfRem l mid pre).2, 0) := by simp [NEFinger.splitAt, hspL, hspR]
    dsimp only; rw [hSplit_eq]; dsimp only
    have hR_in_eq :
        SplitRes.rightInOrder (.inTree (some ((buildLeftOfRem l mid pre).1, a)) t
          (optROfTail suf)) = optRInOrder (optROfTail suf) := by cases optROfTail suf <;> rfl
    have hF_eq : SplitRes.toForest (.inTree (some ((buildLeftOfRem l mid pre).1, a)) t
        (optROfTail suf)) =
        [(buildLeftOfRem l mid pre).1.toBinaryTree, .node a .nil .nil, t.toBinaryTree] ++
          optRForest (optROfTail suf) := by cases optROfTail suf <;> rfl
    refine ⟨⟨ht_val, ⟨hLval, hLRS, hak, hL_lt⟩, hRvalid⟩, ?_, hw_pos, ?_,
      by simp only [NEFinger.depth_deep]; omega, ?_, by omega, _, hKsub, hKcard, ?_⟩
    · rw [SplitRes.inOrder_inTree, hR_in_eq, hRin, SplitRes.leftInOrder_inTree_some, hLin,
        NEFinger.toBinaryTree_deep, inOrder_embedLeft, inOrder_embedRight,
        rdigitInOrder_eq_shallowTailInOrder_reverse, hr_eq, shallowTailInOrder_append,
        shallowTailInOrder_cons]
      simp [List.append_assoc]
    · simp only [SplitRes.phiSum_inTree, Option.map_some, Option.getD_some,
      hRphi, NEFinger.phi_deep]; omega
    · simp only [SplitRes.maxDepth_inTree, Option.map_some,
      Option.getD_some, hRdep, NEFinger.depth_deep]; omega
    · rw [hF_eq]; exact htr

/-- Full specification of `NEFinger.splitAt` at arbitrary rank `r`. -/
theorem NEFinger.splitAt_spec [LinearOrder α] {r : ℕ} (f : NEFinger α) (k : α)
    (hf : f.ValidAt r) :
    let out := f.splitAt k
    let res := out.1; let w := out.2.1; let d := out.2.2
    res.ValidAt r k ∧
    res.inOrder = inOrder f.toBinaryTree ∧
    1 ≤ w ∧
    w + 2 * res.phiSum ≤ 2 * f.phi + 6 * d + 5 ∧
    w ≤ f.depth + 2 ∧
    res.maxDepth ≤ f.depth ∧
    (1 ≤ d → 2 ^ (r + d - 1) ≤ min res.leftInOrder.length res.rightInOrder.length) ∧
    ∃ K : Finset α,
      K ⊆ elements f.toBinaryTree ∧
      K.card ≤ 50 * w ∧
      TopTreeTransform [f.toBinaryTree] res.toForest K := by
  induction f generalizing r with
  | shallow sz h tail =>
    exact splitAt_shallow_spec sz h tail k hf
  | deep sz l mid rgt ih =>
    by_cases hA : ∃ all, splitLeftDigit k l = .after all
    · by_cases hB : ∃ all, splitRightDigit k rgt.reverse = .before all
      · obtain ⟨allL, hspL⟩ := hA
        obtain ⟨allR, hspR⟩ := hB
        obtain ⟨hl, hr, hl1, hl5, hr1, hr5, hmid, _, hord⟩ := hf
        have hpw : (ldigitInOrder l ++ inOrder mid.toBinaryTree ++ rdigitInOrder rgt).Pairwise
            (· < ·) := by
          simpa [inOrder_embedLeft, inOrder_embedRight, List.append_assoc]
            using pairwise_lt_inOrder hord
        have hpw_l := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).1
        have hpw_r : (shallowTailInOrder rgt.reverse).Pairwise (· < ·) := by
          rw [← rdigitInOrder_eq_shallowTailInOrder_reverse]
          exact (List.pairwise_append.mp hpw).2.1
        have hl_lt : ∀ x ∈ ldigitInOrder l, x < k := by
          have hsl := splitLeftDigit_spec k l hpw_l; rw [hspL] at hsl; exact hsl.2
        have hr_gt : ∀ y ∈ rdigitInOrder rgt, k < y := by
          rw [rdigitInOrder_eq_shallowTailInOrder_reverse]
          have hsr := splitRightDigit_spec k rgt.reverse hpw_r; rw [hspR] at hsr; exact hsr.2
        obtain ⟨hm_val, hm_in, hwm_pos, hwm_phi, hwm_dep, hm_maxdep, hm_pow,
          Km, hKm_sub, hKm_card, htr_m⟩ := ih hmid
        set mRes := mid.splitAt k
        have hpw_dem : (ldigitInOrder l ++ mRes.1.inOrder ++ rdigitInOrder rgt).Pairwise (· < ·) :=
          hm_in.symm ▸ hpw
        obtain ⟨hd_val, hd_in, hd_lsize, hd_rsize, hd_phi, hd_dep, Kd, hKd_sub, hKd_card, htr_d⟩ :=
          demoteSplitStep_spec hl hl1 hl5 hm_val hr hr1 hr5 hpw_dem hl_lt hr_gt
        obtain ⟨hD, hDsub⟩ := topTreeTransform_unwrap_deep l rgt mid.toBinaryTree hord
        obtain ⟨hdisj_l_mr, _, hdisj_m_r⟩ := disjoint_unwrap_three_left hpw
        obtain ⟨hMidFrame, hKm_frame_sub⟩ := topTreeTransform_frame_mid
          (ordered_unwrapLeft hl) htr_m
          (by simpa [forestElements_cons, forestElements_nil] using hKm_sub)
          (ordered_unwrapRight hr) hdisj_l_mr hdisj_m_r
        have htr := topTreeTransform_trans
          (topTreeTransform_trans hD hMidFrame) htr_d
        have hKsub : ((ldigitKeys l ∪ rdigitKeys rgt) ∪ Km ∪ Kd) ⊆
            elements (NEFinger.deep sz l mid rgt).toBinaryTree := by
          refine Finset.union_subset (Finset.union_subset hDsub ?_) ?_
          · intro x hx
            have hx' := hKm_frame_sub hx
            rw [← hD.2.2.2.2.1] at hx'; simpa using hx'
          · intro x hx
            have hx' := hKd_sub hx
            rw [← hMidFrame.2.2.2.2.1, ← hD.2.2.2.2.1] at hx'
            simpa using hx'
        have hKcard : ((ldigitKeys l ∪ rdigitKeys rgt) ∪ Km ∪ Kd).card ≤
            50 * (mRes.2.1 + 1) := by
          calc _ ≤ ((ldigitKeys l ∪ rdigitKeys rgt) ∪ Km).card + Kd.card := Finset.card_union_le _ _
            _ ≤ (ldigitKeys l ∪ rdigitKeys rgt).card + Km.card + Kd.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ (l.length + rgt.length) + 50 * mRes.2.1 + 38 := by
                have c1 := (Finset.card_union_le (ldigitKeys l) (rdigitKeys rgt)).trans
                  (Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le rgt))
                omega
            _ ≤ 50 * (mRes.2.1 + 1) := by omega
        have hpow : 2 ^ (r + (mRes.2.2 + 1) - 1) ≤
            min (demoteSplitStep l mRes.1 rgt k).leftInOrder.length
              (demoteSplitStep l mRes.1 rgt k).rightInOrder.length := by
          by_cases hdm0 : mRes.2.2 = 0
          · have h1 := length_ldigitInOrder_ge_pow hl hl1
            have h2 := length_rdigitInOrder_ge_pow hr hr1
            rw [hdm0]
            simp only [Nat.add_sub_cancel]
            exact le_min (by omega) (by omega)
          · have hIH := hm_pow (by omega)
            have hexp : r + (mRes.2.2 + 1) - 1 = r + 1 + mRes.2.2 - 1 := by omega
            rw [hexp]
            exact le_min (le_trans (le_trans hIH (min_le_left _ _)) (by omega))
              (le_trans (le_trans hIH (min_le_right _ _)) (by omega))
        have hSplit_eq : (NEFinger.deep sz l mid rgt).splitAt k =
            (demoteSplitStep l mRes.1 rgt k, mRes.2.1 + 1, mRes.2.2 + 1) := by
          simp [NEFinger.splitAt, hspL, hspR, mRes]
        dsimp only; rw [hSplit_eq]; dsimp only
        refine ⟨hd_val,
          by simp [hd_in, hm_in, inOrder_embedLeft, inOrder_embedRight, List.append_assoc],
          by omega, by simp only [NEFinger.phi_deep]; omega,
          by simp only [NEFinger.depth_deep]; omega,
          by simp only [NEFinger.depth_deep]; omega, fun _ => hpow,
          _, hKsub, hKcard, by simpa using htr⟩
      · exact splitAt_deep_right_spec sz l mid rgt k hf hA (fun all h => hB ⟨all, h⟩)
    · exact splitAt_deep_left_spec sz l mid rgt k hf (fun all h => hA ⟨all, h⟩)

/-- Rank-0 BST split `split f k` returning `(L, found?, R, steps)`. -/
def NEFinger.split [LinearOrder α] (f : NEFinger α) (k : α) :
    NEFinger α × Option α × NEFinger α × ℕ :=
  let out := f.splitAt k
  match out.1 with
  | .hit L k' R => (L, some k', R, out.2.1)
  | .inTree L? _ R? =>
      let lOut := match L? with
        | none => (NEFinger.empty, 0)
        | some (L, a) => L.pushRight a .leaf
      let rOut := match R? with
        | none => (NEFinger.empty, 0)
        | some (b, R) => R.pushLeft .leaf b
      (lOut.1, none, rOut.1, out.2.1 + lOut.2 + rOut.2)

private theorem validAt_empty_zero [LinearOrder α] : (NEFinger.empty : NEFinger α).ValidAt 0 :=
  ⟨trivial, by simp, by simp, rfl, by simp [Ordered]⟩

private theorem optL_pushRight_spec [LinearOrder α] {k : α}
    (L? : Option (NEFinger α × α))
    (hL : match L? with
      | none => True
      | some (L, a) => L.ValidAt 0 ∧ L.RightSafe ∧ a < k ∧
          (∀ x ∈ inOrder L.toBinaryTree, x < k))
    (hpw : (optLInOrder L?).Pairwise (· < ·)) :
    let out := match L? with
      | none => (NEFinger.empty, 0)
      | some (L, a) => L.pushRight a .leaf
    out.1.ValidAt 0 ∧
    inOrder out.1.toBinaryTree = optLInOrder L? ∧
    (∀ x ∈ elements out.1.toBinaryTree, x < k) ∧
    out.2 + 2 * out.1.phi ≤ 2 * (L?.map (·.1.phi)).getD 0 + 3 ∧
    out.2 ≤ (L?.map (·.1.depth)).getD 0 + 1 ∧
    ∃ K : Finset α, K ⊆ forestElements (optLForest L?) ∧ K.card ≤ 14 * out.2 ∧
      TopTreeTransform (optLForest L?) [out.1.toBinaryTree] K := by
  cases L? with
  | none =>
    refine ⟨validAt_empty_zero, by simp, by simp [elements], by simp,
      by simp, ∅, Finset.empty_subset _, by simp, ?_⟩
    refine topTreeTransform_of_nonNil_eq (by simp)
      (by simp [Ordered])
      ?_
    ext u; simp
  | some p =>
    rcases p with ⟨L, a⟩
    obtain ⟨hLv, _, hak, hL_lt⟩ := hL
    have hLa : ∀ x ∈ elements L.toBinaryTree, x < a := fun x hx =>
      (List.pairwise_append.mp hpw).2.2 x (mem_inOrder.mpr hx) a (List.mem_singleton_self a)
    obtain ⟨hval, hin, _, hphi, hwdep, _, K, hKsub, hKcard, htr⟩ :=
      NEFinger.pushRight_spec (r := 0) (f := L) (a := a) (t := .leaf) hLv trivial hLa
        (by simp [elements])
    have hAddNil : TopTreeTransform [L.toBinaryTree, .node a .nil .nil]
        [L.toBinaryTree, .node a .nil .nil, BinaryTree.nil] ∅ := by
      refine topTreeTransform_of_nonNil_eq (by simp [hLv.ordered, ordered_single_key])
        (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact hLv.ordered
            · exact ordered_single_key a
            · exact trivial) ?_
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq]
      grind
    have htr' : TopTreeTransform [L.toBinaryTree, .node a .nil .nil]
        [(L.pushRight a .leaf).1.toBinaryTree] K := by
      simpa [Finset.empty_union] using topTreeTransform_trans hAddNil htr
    have hKsub' : K ⊆ forestElements [L.toBinaryTree, .node a .nil .nil] := by
      intro x hx
      have hx' := hKsub hx
      simpa [elements] using hx'
    refine ⟨hval, by simpa using hin, fun x hx => ?_,
      by simpa using hphi, by simpa using hwdep, K, hKsub', hKcard, htr'⟩
    have hx' : x ∈ inOrder L.toBinaryTree ++ [a] := by
      rw [← show inOrder (L.pushRight a .leaf).1.toBinaryTree = inOrder L.toBinaryTree ++ [a] by
        simpa using hin]
      exact mem_inOrder.mpr hx
    rcases List.mem_append.mp hx' with h1 | h2
    · exact hL_lt x h1
    · rcases List.mem_singleton.mp h2 with rfl; exact hak

private theorem optR_pushLeft_spec [LinearOrder α] {k : α}
    (R? : Option (α × NEFinger α))
    (hR : match R? with
      | none => True
      | some (b, R) => R.ValidAt 0 ∧ R.LeftSafe ∧ k < b ∧
          (∀ y ∈ inOrder R.toBinaryTree, k < y))
    (hpw : (optRInOrder R?).Pairwise (· < ·)) :
    let out := match R? with
      | none => (NEFinger.empty, 0)
      | some (b, R) => R.pushLeft .leaf b
    out.1.ValidAt 0 ∧
    inOrder out.1.toBinaryTree = optRInOrder R? ∧
    (∀ y ∈ elements out.1.toBinaryTree, k < y) ∧
    out.2 + 2 * out.1.phi ≤ 2 * (R?.map (·.2.phi)).getD 0 + 3 ∧
    out.2 ≤ (R?.map (·.2.depth)).getD 0 + 1 ∧
    ∃ K : Finset α, K ⊆ forestElements (optRForest R?) ∧ K.card ≤ 14 * out.2 ∧
      TopTreeTransform (optRForest R?) [out.1.toBinaryTree] K := by
  cases R? with
  | none =>
    refine ⟨validAt_empty_zero, by simp, by simp [elements], by simp,
      by simp, ∅, Finset.empty_subset _, by simp, ?_⟩
    refine topTreeTransform_of_nonNil_eq (by simp)
      (by simp [Ordered])
      ?_
    ext u; simp
  | some p =>
    rcases p with ⟨b, R⟩
    obtain ⟨hRv, _, hkb, hR_gt⟩ := hR
    have hbR : ∀ y ∈ elements R.toBinaryTree, b < y := fun y hy =>
      (List.pairwise_cons.mp hpw).1 y (mem_inOrder.mpr hy)
    obtain ⟨hval, hin, _, hphi, hwdep, _, K, hKsub, hKcard, htr⟩ :=
      NEFinger.pushLeft_spec (r := 0) (t := .leaf) (a := b) (f := R) trivial hRv
        (by simp [elements]) hbR
    have hAddNil : TopTreeTransform [.node b .nil .nil, R.toBinaryTree]
        [BinaryTree.nil, .node b .nil .nil, R.toBinaryTree] ∅ := by
      refine topTreeTransform_of_nonNil_eq (by simp [hRv.ordered, ordered_single_key])
        (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact trivial
            · exact ordered_single_key b
            · exact hRv.ordered) ?_
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq]
      grind
    have htr' : TopTreeTransform [.node b .nil .nil, R.toBinaryTree]
        [(R.pushLeft .leaf b).1.toBinaryTree] K := by
      simpa [Finset.empty_union] using topTreeTransform_trans hAddNil htr
    have hKsub' : K ⊆ forestElements [.node b .nil .nil, R.toBinaryTree] := by
      intro x hx
      have hx' := hKsub hx
      simpa [elements] using hx'
    refine ⟨hval, by simpa using hin, fun y hy => ?_,
      by simpa using hphi, by simpa using hwdep, K, hKsub', hKcard, htr'⟩
    have hy' : y ∈ b :: inOrder R.toBinaryTree := by
      rw [← show inOrder (R.pushLeft .leaf b).1.toBinaryTree = b :: inOrder R.toBinaryTree by
        simpa using hin]
      exact mem_inOrder.mpr hy
    rcases List.mem_cons.mp hy' with rfl | h2
    · exact hkb
    · exact hR_gt y h2

/-- Full specification of rank-0 `NEFinger.split`:
* exact key-ordered partition into `(L, found?, R)`,
* amortized work `w + 2 Φ_L + 2 Φ_R ≤ 2 Φ + 6 * Nat.log 2 (min L.size R.size + 1) + 17`,
* worst-case work/span `w ≤ 3 * Nat.log 2 (f.size + 1) + 4`,
* `TopTreeTransform` witness touching `≤ 50 * w` keys. -/
theorem NEFinger.split_spec [LinearOrder α] {f : NEFinger α} (hf : f.ValidAt 0) (k : α) :
    let out := f.split k
    let L := out.1; let k? := out.2.1; let R := out.2.2.1; let w := out.2.2.2
    L.ValidAt 0 ∧ R.ValidAt 0 ∧
    inOrder f.toBinaryTree =
      inOrder L.toBinaryTree ++ (match k? with | none => [] | some a => [a]) ++
        inOrder R.toBinaryTree ∧
    (∀ x ∈ elements L.toBinaryTree, x < k) ∧
    (∀ y ∈ elements R.toBinaryTree, k < y) ∧
    (∀ a, k? = some a → a = k) ∧
    1 ≤ w ∧
    w + 2 * L.phi + 2 * R.phi ≤ 2 * f.phi + 6 * Nat.log 2 (min L.size R.size + 1) + 17 ∧
    w ≤ 3 * Nat.log 2 (f.size + 1) + 4 ∧
    ∃ K : Finset α,
      K ⊆ elements f.toBinaryTree ∧
      K.card ≤ 50 * w ∧
      TopTreeTransform [f.toBinaryTree]
        (match k? with
          | none => [L.toBinaryTree, R.toBinaryTree]
          | some a => [L.toBinaryTree, .node a .nil .nil, R.toBinaryTree]) K := by
  have hsp := f.splitAt_spec k hf
  dsimp only at hsp
  have hdep_f : f.depth ≤ Nat.log 2 (f.size + 1) := by
    by_cases h0 : f.size = 0
    · cases f with
      | shallow _ _ _ => simp
      | deep sz l mid rgt =>
        obtain ⟨_, _, hl1, _, _, _, _, hsz, _⟩ := hf
        cases l with
        | nil => simp at hl1
        | cons p ds =>
          rcases p with ⟨t, k⟩
          simp only [NEFinger.size_deep, ldigitSize_cons] at h0 hsz; omega
    · exact (hf.depth_le_log (by omega)).trans (Nat.log_mono_right (by omega))
  have hlog_of_pow : ∀ (d m : ℕ), (1 ≤ d → 2 ^ (0 + d - 1) ≤ m) →
      d ≤ Nat.log 2 (m + 1) + 1 := by
    intro d m hpow
    by_cases hd : d = 0
    · omega
    · have h1 : 2 ^ (d - 1) ≤ m + 1 := by simpa using (hpow (by omega)).trans (Nat.le_succ m)
      have h2 : d - 1 ≤ Nat.log 2 (m + 1) := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h1
      omega
  cases hres : (f.splitAt k).1 with
  | hit L k' R =>
    rw [hres] at hsp
    obtain ⟨⟨rfl, hLv, _, hRv, _, hL_lt, hR_gt⟩, hin, hw_pos, hw_phi, hw_dep, _, hpow,
      K, hKsub, hKcard, htr⟩ := hsp
    have hLsz : (inOrder L.toBinaryTree).length = L.size := by
      rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements hLv.ordered,
        hLv.card_elements]
    have hRsz : (inOrder R.toBinaryTree).length = R.size := by
      rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements hRv.ordered,
        hRv.card_elements]
    have hd_log : (f.splitAt k').2.2 ≤ Nat.log 2 (min L.size R.size + 1) + 1 :=
      hlog_of_pow _ _ fun h1 => by
        simpa [hLsz, hRsz] using hpow h1
    have hSplit_eq : f.split k' = (L, some k', R, (f.splitAt k').2.1) := by
      simp [NEFinger.split, hres]
    dsimp only; rw [hSplit_eq]; dsimp only
    refine ⟨hLv, hRv, by simpa [List.append_assoc] using hin.symm,
      fun x hx => hL_lt x (mem_inOrder.mpr hx), fun y hy => hR_gt y (mem_inOrder.mpr hy),
      fun a ha => Option.some.inj ha.symm, hw_pos,
      by simp only [SplitRes.phiSum_hit] at hw_phi; omega, by omega,
      K, hKsub, hKcard, by simpa using htr⟩
  | inTree L? mid_t R? =>
    rw [hres] at hsp
    obtain ⟨⟨hmid_v, hLvalid, hRvalid⟩, hin, hw_pos, hw_phi, hw_dep, hmaxdep, hpow,
      K, hKsub, hKcard, htr⟩ := hsp
    cases mid_t with
    | node2 _ _ _ _ => exact hmid_v.elim
    | node3 _ _ _ _ _ _ => exact hmid_v.elim
    | leaf =>
      have hL_in_eq : SplitRes.leftInOrder (.inTree L? .leaf R?) = optLInOrder L? := by
        cases L? <;> rfl
      have hR_in_eq : SplitRes.rightInOrder (.inTree L? .leaf R?) = optRInOrder R? := by
        cases R? <;> rfl
      have hF_eq : SplitRes.toForest (.inTree L? .leaf R?) =
          optLForest L? ++ [.nil] ++ optRForest R? := by
        cases L? <;> cases R? <;> rfl
      have hpw_f : (optLInOrder L? ++ optRInOrder R?).Pairwise (· < ·) := by
        have := pairwise_lt_inOrder hf.ordered
        rw [← hin, SplitRes.inOrder_inTree, hL_in_eq, hR_in_eq] at this
        simpa using this
      obtain ⟨hL'v, hL'in, hL'lt, hL'phi, hL'w, KL, hKLsub, hKLcard, htrL⟩ :=
        optL_pushRight_spec L? hLvalid (List.pairwise_append.mp hpw_f).1
      obtain ⟨hR'v, hR'in, hR'gt, hR'phi, hR'w, KR, hKRsub, hKRcard, htrR⟩ :=
        optR_pushLeft_spec R? hRvalid (List.pairwise_append.mp hpw_f).2.1
      set lOut := match L? with | none => (NEFinger.empty, 0) | some (L, a) => L.pushRight a .leaf
      set rOut := match R? with | none => (NEFinger.empty, 0) | some (b, R) => R.pushLeft .leaf b
      have hLsz : (optLInOrder L?).length = lOut.1.size := by
        rw [← hL'in, length_inOrder,
          ← Cslib.DataStructure.SearchTree.card_elements hL'v.ordered, hL'v.card_elements]
      have hRsz : (optRInOrder R?).length = rOut.1.size := by
        rw [← hR'in, length_inOrder,
          ← Cslib.DataStructure.SearchTree.card_elements hR'v.ordered, hR'v.card_elements]
      have hd_log : (f.splitAt k).2.2 ≤ Nat.log 2 (min lOut.1.size rOut.1.size + 1) + 1 :=
        hlog_of_pow _ _ (fun h1 => by simpa [hL_in_eq, hR_in_eq, hLsz, hRsz] using hpow h1)
      have hd1 : Disjoint (forestElements (optLForest L?))
          (forestElements ([BinaryTree.nil] ++ optRForest R?)) :=
        disjoint_of_pairwise_lt hpw_f (fun x hx => (mem_forestElements_optLForest L? x).mp hx)
          (fun y hy => by
            simp only [forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, Finset.empty_union, elements,
              mem_forestElements_optRForest] at hy
            exact hy)
      have hd2 : Disjoint (forestElements (optLForest L? ++ [BinaryTree.nil]))
          (forestElements (optRForest R?)) :=
        disjoint_of_pairwise_lt hpw_f
          (fun x hx => by
            simp only [forestElements_append, forestElements_cons, forestElements_nil,
              Finset.union_empty, elements, mem_forestElements_optLForest] at hx
            exact hx)
          (fun y hy => (mem_forestElements_optRForest R? y).mp hy)
      obtain ⟨hSides, hSides_sub⟩ := topTreeTransform_frame_sides (M := [BinaryTree.nil])
        htrL hKLsub (by simp [Ordered]) htrR hKRsub hd1 hd2
      have hDropNil : TopTreeTransform ([lOut.1.toBinaryTree] ++ [BinaryTree.nil] ++
          [rOut.1.toBinaryTree]) [lOut.1.toBinaryTree, rOut.1.toBinaryTree] ∅ := by
        refine topTreeTransform_of_nonNil_eq (by simp [hL'v.ordered, hR'v.ordered, Ordered])
          (by simp [hL'v.ordered, hR'v.ordered]) ?_
        ext u
        simp only [List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, decide_eq_true_eq]
        grind
      have htr_full : TopTreeTransform [f.toBinaryTree] [lOut.1.toBinaryTree, rOut.1.toBinaryTree]
          (K ∪ (KL ∪ KR)) := by
        rw [hF_eq] at htr
        simpa [Finset.union_empty] using
          topTreeTransform_trans (topTreeTransform_trans htr hSides) hDropNil
      have hK_all_sub : K ∪ (KL ∪ KR) ⊆ elements f.toBinaryTree := by
        refine Finset.union_subset hKsub ?_
        intro x hx
        have hx' := hSides_sub hx
        rw [hF_eq] at htr
        rw [← htr.2.2.2.2.1] at hx'; simpa using hx'
      have hK_all_card : (K ∪ (KL ∪ KR)).card ≤ 50 * ((f.splitAt k).2.1 + lOut.2 + rOut.2) := by
        calc _ ≤ K.card + (KL ∪ KR).card := Finset.card_union_le _ _
          _ ≤ K.card + (KL.card + KR.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ 50 * ((f.splitAt k).2.1 + lOut.2 + rOut.2) := by omega
      have hSplit_eq : f.split k = (lOut.1, none, rOut.1, (f.splitAt k).2.1 + lOut.2 + rOut.2) := by
        simp [NEFinger.split, hres, lOut, rOut]
      dsimp only; rw [hSplit_eq]; dsimp only
      refine ⟨hL'v, hR'v, ?_, hL'lt, hR'gt, by simp, by omega, ?_, ?_,
        K ∪ (KL ∪ KR), hK_all_sub, hK_all_card, htr_full⟩
      · rw [← hin, SplitRes.inOrder_inTree, hL_in_eq, hR_in_eq, hL'in, hR'in]
        simp
      · simp only [SplitRes.phiSum_inTree] at hw_phi; omega
      · simp only [SplitRes.maxDepth_inTree] at hmaxdep; omega

/-- Specialization of `NEFinger.split_spec` when `k ∉ elements f.toBinaryTree`. -/
theorem NEFinger.split_disjoint_spec [LinearOrder α] {f : NEFinger α} (hf : f.ValidAt 0) {k : α}
    (hk : k ∉ elements f.toBinaryTree) :
    let out := f.split k
    let L := out.1; let R := out.2.2.1; let w := out.2.2.2
    out.2.1 = none ∧
    L.ValidAt 0 ∧ R.ValidAt 0 ∧
    inOrder f.toBinaryTree = inOrder L.toBinaryTree ++ inOrder R.toBinaryTree ∧
    (∀ x ∈ elements L.toBinaryTree, x < k) ∧
    (∀ y ∈ elements R.toBinaryTree, k < y) ∧
    1 ≤ w ∧
    w + 2 * L.phi + 2 * R.phi ≤ 2 * f.phi + 6 * Nat.log 2 (min L.size R.size + 1) + 17 ∧
    w ≤ 3 * Nat.log 2 (f.size + 1) + 4 ∧
    ∃ K : Finset α,
      K ⊆ elements f.toBinaryTree ∧
      K.card ≤ 50 * w ∧
      TopTreeTransform [f.toBinaryTree] [L.toBinaryTree, R.toBinaryTree] K := by
  obtain ⟨hLv, hRv, hin, hLlt, hRgt, hkeq, hw1, hphi, hwdep, K, hKsub, hKcard, htr⟩ :=
    f.split_spec hf k
  have hk_none : (f.split k).2.1 = none := by
    cases h : (f.split k).2.1 with
    | none => rfl
    | some a =>
      have ha := hkeq a h; subst ha
      exact (hk (mem_inOrder.mp (by rw [hin, h]; simp))).elim
  rw [hk_none] at hin htr
  exact ⟨hk_none, hLv, hRv, by simpa using hin, hLlt, hRgt, hw1, hphi, hwdep, K, hKsub, hKcard, htr⟩

end SplitCore

end Papers.arxiv_2110_11836

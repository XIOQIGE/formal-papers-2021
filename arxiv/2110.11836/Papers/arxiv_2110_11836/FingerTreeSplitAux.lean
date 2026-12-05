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

public import Papers.arxiv_2110_11836.FingerTreeRem

import Mathlib.Tactic.Linarith

/-!
# Heterogeneous Finger Search Tree: Digit Split and Rank-Demotion Assembly

This module supplies the building blocks for `FingerTreeSplit`:
* Left/right digit scanners (`splitLeftDigit`, `splitRightDigit`) over `≤ 10`-element digits.
* Single-node `Tree23` splitting (`splitTree23`) at rank `r + 1 → r`.
* The rank-`r` split result type `SplitRes` and `O(1)` worst-case rank-demotion assemblers
  (`assembleLeft`, `assembleRight`, `assembleLeftSep`, `assembleRightSep`, `demoteSplitStep`)
  preserving `RightSafe`/`LeftSafe`, potential bounds, depth bounds, and `TopTreeTransform`.

## Main definitions

* `DigitSplitL`, `splitLeftDigit`, `DigitSplitR`, `splitRightDigit`: linear digit splitters.
* `Tree23Split`, `splitTree23`: `O(1)` rank-`(r + 1)` 2-3 node splitter.
* `SplitRes`, `demoteSplitStep`: split result carrier and `O(1)` worst-case ascent step.

## Main results

* `splitLeftDigit_spec`, `splitRightDigit_spec`, `splitTree23_spec`: exact decomposition and
  order invariants.
* `assembleLeft_spec`, `assembleRight_spec`, `assembleLeftSep_spec`, `assembleRightSep_spec`,
  `demoteSplitStep_spec`: validity, safety, exact in-order preservation, potential/depth bounds,
  and `TopTreeTransform` witnesses.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section DigitSplitters

variable {α : Type*}

/-- Result of scanning a left digit `l : List (Tree23 α × α)` for key `k`. -/
inductive DigitSplitL (α : Type*) where
  | hit (pre : List (Tree23 α × α)) (t : Tree23 α) (k : α) (suf : List (Tree23 α × α))
  | inTree (pre : List (Tree23 α × α)) (t : Tree23 α) (a : α) (suf : List (Tree23 α × α))
  | after (all : List (Tree23 α × α))

/-- Scan a left digit `l` from left to right for key `k`. -/
@[expose] def splitLeftDigit [LinearOrder α] (k : α) : List (Tree23 α × α) → DigitSplitL α
  | [] => .after []
  | (t, a) :: ds =>
      if k < a then .inTree [] t a ds
      else if k = a then .hit [] t a ds
      else
        match splitLeftDigit k ds with
        | .hit pre t' k' suf => .hit ((t, a) :: pre) t' k' suf
        | .inTree pre t' b suf => .inTree ((t, a) :: pre) t' b suf
        | .after all => .after ((t, a) :: all)

/-- Specification of `splitLeftDigit` on a strictly increasing left digit. -/
theorem splitLeftDigit_spec [LinearOrder α] (k : α) (l : List (Tree23 α × α))
    (hpw : (ldigitInOrder l).Pairwise (· < ·)) :
    match splitLeftDigit k l with
    | .hit pre t a suf =>
        a = k ∧ l = pre ++ (t, a) :: suf ∧
        (∀ x ∈ ldigitInOrder pre, x < k) ∧
        (∀ x ∈ inOrder t.toBinaryTree, x < k) ∧
        (∀ y ∈ ldigitInOrder suf, k < y)
    | .inTree pre t a suf =>
        k < a ∧ l = pre ++ (t, a) :: suf ∧
        (∀ x ∈ ldigitInOrder pre, x < k) ∧
        (∀ y ∈ ldigitInOrder suf, k < y)
    | .after all =>
        all = l ∧ ∀ x ∈ ldigitInOrder l, x < k := by
  induction l with
  | nil => simp [splitLeftDigit]
  | cons p ds ih =>
    rcases p with ⟨t, a⟩
    have hpw_s : ((inOrder t.toBinaryTree ++ [a]) ++ ldigitInOrder ds).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpw
    have hpw_ta := (List.pairwise_append.mp hpw_s).1
    have hpw_ds := (List.pairwise_append.mp hpw_s).2.1
    have hrel_ds := (List.pairwise_append.mp hpw_s).2.2
    have ht_lt_a : ∀ x ∈ inOrder t.toBinaryTree, x < a := fun x hx =>
      (List.pairwise_append.mp hpw_ta).2.2 x hx a (List.mem_singleton_self a)
    have ha_lt_ds : ∀ y ∈ ldigitInOrder ds, a < y := fun y hy => hrel_ds a (by simp) y hy
    simp only [splitLeftDigit]
    split_ifs with hlt heq
    · refine ⟨hlt, rfl, by simp, fun y hy => lt_trans hlt (ha_lt_ds y hy)⟩
    · subst heq
      exact ⟨rfl, rfl, by simp, ht_lt_a, ha_lt_ds⟩
    · have ha_lt_k : a < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have ih_ds := ih hpw_ds
      cases hsp : splitLeftDigit k ds with
      | hit pre t' k' suf =>
        rw [hsp] at ih_ds
        obtain ⟨hk', hds_eq, hpre, ht', hsuf⟩ := ih_ds
        refine ⟨hk', by simp [hds_eq], ?_, ht', hsuf⟩
        intro x hx
        simp only [ldigitInOrder_cons, List.mem_append, List.mem_cons] at hx
        rcases hx with hxt | rfl | hxpre
        · exact lt_trans (ht_lt_a x hxt) ha_lt_k
        · exact ha_lt_k
        · exact hpre x hxpre
      | inTree pre t' b suf =>
        rw [hsp] at ih_ds
        obtain ⟨hkb, hds_eq, hpre, hsuf⟩ := ih_ds
        refine ⟨hkb, by simp [hds_eq], ?_, hsuf⟩
        intro x hx
        simp only [ldigitInOrder_cons, List.mem_append, List.mem_cons] at hx
        rcases hx with hxt | rfl | hxpre
        · exact lt_trans (ht_lt_a x hxt) ha_lt_k
        · exact ha_lt_k
        · exact hpre x hxpre
      | after all =>
        rw [hsp] at ih_ds
        obtain ⟨rfl, hall⟩ := ih_ds
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [ldigitInOrder_cons, List.mem_append, List.mem_cons] at hx
        rcases hx with hxt | rfl | hxds
        · exact lt_trans (ht_lt_a x hxt) ha_lt_k
        · exact ha_lt_k
        · exact hall x hxds

/-- Result of scanning a leftmost-first tail `tail : List (α × Tree23 α)` for key `k`. -/
inductive DigitSplitR (α : Type*) where
  | before (all : List (α × Tree23 α))
  | hit (pre : List (α × Tree23 α)) (k : α) (t : Tree23 α) (suf : List (α × Tree23 α))
  | inTree (pre : List (α × Tree23 α)) (a : α) (t : Tree23 α) (suf : List (α × Tree23 α))

/-- Scan a leftmost-first tail `tail` for key `k`. -/
@[expose] def splitRightDigit [LinearOrder α] (k : α) : List (α × Tree23 α) → DigitSplitR α
  | [] => .before []
  | (a, t) :: ds =>
      if k < a then .before ((a, t) :: ds)
      else if k = a then .hit [] a t ds
      else
        match splitRightDigit k ds with
        | .before _ => .inTree [] a t ds
        | .hit pre k' t' suf => .hit ((a, t) :: pre) k' t' suf
        | .inTree pre b t' suf => .inTree ((a, t) :: pre) b t' suf

/-- Specification of `splitRightDigit` on a strictly increasing tail. -/
theorem splitRightDigit_spec [LinearOrder α] (k : α) (tail : List (α × Tree23 α))
    (hpw : (shallowTailInOrder tail).Pairwise (· < ·)) :
    match splitRightDigit k tail with
    | .before all =>
        all = tail ∧ ∀ y ∈ shallowTailInOrder tail, k < y
    | .hit pre a t suf =>
        a = k ∧ tail = pre ++ (a, t) :: suf ∧
        (∀ x ∈ shallowTailInOrder pre, x < k) ∧
        (∀ y ∈ inOrder t.toBinaryTree, k < y) ∧
        (∀ y ∈ shallowTailInOrder suf, k < y)
    | .inTree pre a t suf =>
        a < k ∧ tail = pre ++ (a, t) :: suf ∧
        (∀ x ∈ shallowTailInOrder pre, x < k) ∧
        (∀ y ∈ shallowTailInOrder suf, k < y) := by
  induction tail with
  | nil => simp [splitRightDigit]
  | cons p ds ih =>
    rcases p with ⟨a, t⟩
    have hpw_c : (a :: (inOrder t.toBinaryTree ++ shallowTailInOrder ds)).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpw
    have ha_lt_rest : ∀ y ∈ inOrder t.toBinaryTree ++ shallowTailInOrder ds, a < y :=
      (List.pairwise_cons.mp hpw_c).1
    have hpw_rest := List.pairwise_append.mp (List.pairwise_cons.mp hpw_c).2
    have hpw_ds := hpw_rest.2.1
    have ht_lt_ds := hpw_rest.2.2
    simp only [splitRightDigit]
    split_ifs with hlt heq
    · refine ⟨rfl, ?_⟩
      intro y hy
      simp only [shallowTailInOrder_cons, List.mem_cons,
        List.mem_append] at hy
      rcases hy with rfl | hyt | hyds
      · exact hlt
      · exact lt_trans hlt (ha_lt_rest y (List.mem_append_left _ hyt))
      · exact lt_trans hlt (ha_lt_rest y (List.mem_append_right _ hyds))
    · subst heq
      exact ⟨rfl, rfl, by simp,
        fun y hy => ha_lt_rest y (List.mem_append_left _ hy),
        fun y hy => ha_lt_rest y (List.mem_append_right _ hy)⟩
    · have ha_lt_k : a < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have ih_ds := ih hpw_ds
      cases hsp : splitRightDigit k ds with
      | before all =>
        rw [hsp] at ih_ds
        exact ⟨ha_lt_k, rfl, by simp, ih_ds.2⟩
      | hit pre k' t' suf =>
        rw [hsp] at ih_ds
        obtain ⟨hk', hds_eq, hpre, ht', hsuf⟩ := ih_ds
        refine ⟨hk', by simp [hds_eq], ?_, ht', hsuf⟩
        intro x hx
        simp only [shallowTailInOrder_cons, List.mem_cons,
          List.mem_append] at hx
        rcases hx with rfl | hxt | hxpre
        · exact ha_lt_k
        · have hk_mem : k ∈ shallowTailInOrder ds := by
            rw [hds_eq, shallowTailInOrder_append, shallowTailInOrder_cons, hk']; simp
          exact ht_lt_ds x hxt k hk_mem
        · exact hpre x hxpre
      | inTree pre b t' suf =>
        rw [hsp] at ih_ds
        obtain ⟨hbk, hds_eq, hpre, hsuf⟩ := ih_ds
        refine ⟨hbk, by simp [hds_eq], ?_, hsuf⟩
        intro x hx
        simp only [shallowTailInOrder_cons, List.mem_cons,
          List.mem_append] at hx
        rcases hx with rfl | hxt | hxpre
        · exact ha_lt_k
        · have hb_mem : b ∈ shallowTailInOrder ds := by
            rw [hds_eq, shallowTailInOrder_append, shallowTailInOrder_cons]; simp
          exact lt_trans (ht_lt_ds x hxt b hb_mem) hbk
        · exact hpre x hxpre

end DigitSplitters

/-! ### Rank-`(r + 1)` single-node `Tree23` split -/

section Tree23SplitStep

variable {α : Type*}

/-- Result of splitting a rank-`(r + 1)` `Tree23` node against key `k`. -/
inductive Tree23Split (α : Type*) where
  | hit (pre : List (Tree23 α × α)) (uL : Tree23 α) (c : α) (uR : Tree23 α)
      (suf : List (α × Tree23 α))
  | inFirst (u : Tree23 α) (c : α) (uR : Tree23 α) (suf : List (α × Tree23 α))
  | inMid (uL : Tree23 α) (c₁ : α) (u : Tree23 α) (c₂ : α) (uR : Tree23 α)
  | inLast (pre : List (Tree23 α × α)) (uL : Tree23 α) (c : α) (u : Tree23 α)

/-- Split a rank-`(r + 1)` 2-3 node against `k` in `O(1)` time. -/
@[expose] def splitTree23 [LinearOrder α] (k : α) : Tree23 α → Tree23Split α
  | .node2 _ u₁ c₁ u₂ =>
      if k < c₁ then .inFirst u₁ c₁ u₂ []
      else if k = c₁ then .hit [] u₁ c₁ u₂ []
      else .inLast [] u₁ c₁ u₂
  | .node3 _ u₁ c₁ u₂ c₂ u₃ =>
      if k < c₁ then .inFirst u₁ c₁ u₂ [(c₂, u₃)]
      else if k = c₁ then .hit [] u₁ c₁ u₂ [(c₂, u₃)]
      else if k < c₂ then .inMid u₁ c₁ u₂ c₂ u₃
      else if k = c₂ then .hit [(u₁, c₁)] u₂ c₂ u₃ []
      else .inLast [(u₁, c₁)] u₂ c₂ u₃
  | .leaf => .inFirst .leaf k .leaf []

/-- Specification of `splitTree23` on a valid rank-`(r + 1)` `Tree23`. -/
theorem splitTree23_spec [LinearOrder α] {r : ℕ} (k : α) {t : Tree23 α} (ht : t.ValidAt (r + 1)) :
    match splitTree23 k t with
    | .hit pre uL c uR suf =>
        c = k ∧ pre.length ≤ 1 ∧ suf.length ≤ 1 ∧
        (∀ p ∈ pre, p.1.ValidAt r) ∧ uL.ValidAt r ∧ uR.ValidAt r ∧ (∀ p ∈ suf, p.2.ValidAt r) ∧
        inOrder t.toBinaryTree =
          ldigitInOrder pre ++ inOrder uL.toBinaryTree ++ c ::
            (inOrder uR.toBinaryTree ++ shallowTailInOrder suf) ∧
        ∃ K : Finset α, K ⊆ elements t.toBinaryTree ∧ K.card ≤ 2 ∧
          TopTreeTransform [t.toBinaryTree]
            (unwrapLeft pre ++ [uL.toBinaryTree, .node c .nil .nil, uR.toBinaryTree] ++
              unwrapRight suf) K
    | .inFirst u c uR suf =>
        k < c ∧ suf.length ≤ 1 ∧
        u.ValidAt r ∧ uR.ValidAt r ∧ (∀ p ∈ suf, p.2.ValidAt r) ∧
        inOrder t.toBinaryTree =
          inOrder u.toBinaryTree ++ c :: (inOrder uR.toBinaryTree ++ shallowTailInOrder suf) ∧
        ∃ K : Finset α, K ⊆ elements t.toBinaryTree ∧ K.card ≤ 2 ∧
          TopTreeTransform [t.toBinaryTree]
            ([u.toBinaryTree, .node c .nil .nil, uR.toBinaryTree] ++ unwrapRight suf) K
    | .inMid uL c₁ u c₂ uR =>
        c₁ < k ∧ k < c₂ ∧
        uL.ValidAt r ∧ u.ValidAt r ∧ uR.ValidAt r ∧
        inOrder t.toBinaryTree =
          inOrder uL.toBinaryTree ++ c₁ :: inOrder u.toBinaryTree ++
            c₂ :: inOrder uR.toBinaryTree ∧
        ∃ K : Finset α, K ⊆ elements t.toBinaryTree ∧ K.card ≤ 2 ∧
          TopTreeTransform [t.toBinaryTree]
            [uL.toBinaryTree, .node c₁ .nil .nil, u.toBinaryTree,
              .node c₂ .nil .nil, uR.toBinaryTree] K
    | .inLast pre uL c u =>
        c < k ∧ pre.length ≤ 1 ∧
        (∀ p ∈ pre, p.1.ValidAt r) ∧ uL.ValidAt r ∧ u.ValidAt r ∧
        inOrder t.toBinaryTree =
          ldigitInOrder pre ++ inOrder uL.toBinaryTree ++ c :: inOrder u.toBinaryTree ∧
        ∃ K : Finset α, K ⊆ elements t.toBinaryTree ∧ K.card ≤ 2 ∧
          TopTreeTransform [t.toBinaryTree]
            (unwrapLeft pre ++ [uL.toBinaryTree, .node c .nil .nil, u.toBinaryTree]) K := by
  have hord := ht.ordered
  cases t with
  | leaf => exact ht.elim
  | node2 nsz u₁ c₁ u₂ =>
    obtain ⟨hu1, hu2, _, _, _⟩ := ht
    have htr := topTreeTransform_unwrap_node c₁ u₁.toBinaryTree u₂.toBinaryTree hord
    have hKsub : ({c₁} : Finset α) ⊆ elements (Tree23.node2 nsz u₁ c₁ u₂).toBinaryTree := by
      intro x hx; rcases Finset.mem_singleton.mp hx with rfl; simp
    simp only [splitTree23]
    split_ifs with h1 h2
    · exact ⟨h1, by simp, hu1, hu2, by simp,
        by simp,
        {c₁}, hKsub, by simp, by simpa using htr⟩
    · exact ⟨h2.symm, by simp, by simp, by simp, hu1, hu2, by simp,
        by simp,
        {c₁}, hKsub, by simp, by simpa using htr⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2), by simp, by simp, hu1, hu2,
        by simp,
        {c₁}, hKsub, by simp, by simpa using htr⟩
  | node3 nsz u₁ c₁ u₂ c₂ u₃ =>
    obtain ⟨hu1, hu2, hu3, _, _, _, _, _⟩ := ht
    have htr := topTreeTransform_unwrap_node3 nsz u₁ u₂ u₃ c₁ c₂ hord
    have hKsub :
        ({c₁, c₂} : Finset α) ⊆ elements (Tree23.node3 nsz u₁ c₁ u₂ c₂ u₃).toBinaryTree := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · rcases Finset.mem_singleton.mp hx' with rfl; simp
    have hKcard : ({c₁, c₂} : Finset α).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    simp only [splitTree23]
    split_ifs with h1 h2 h3 h4
    · exact ⟨h1, by simp, hu1, hu2,
        by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hu3,
        by simp,
        {c₁, c₂}, hKsub, hKcard, by simpa using htr⟩
    · exact ⟨h2.symm, by simp, by simp, by simp, hu1, hu2,
        by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hu3,
        by simp,
        {c₁, c₂}, hKsub, hKcard, by simpa using htr⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2), h3, hu1, hu2, hu3,
        by simp [List.append_assoc],
        {c₁, c₂}, hKsub, hKcard, htr⟩
    · exact ⟨h4.symm, by simp, by simp,
        by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hu1, hu2, hu3, by simp,
        by simp [List.append_assoc],
        {c₁, c₂}, hKsub, hKcard, by simpa using htr⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h4), by simp,
        by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact hu1, hu2, hu3,
        by simp [List.append_assoc],
        {c₁, c₂}, hKsub, hKcard, by simpa using htr⟩

end Tree23SplitStep

/-! ### `SplitRes` carrier and `O(1)` rank-demotion assemblers -/

section DemoteAssemblers

variable {α : Type*}

/-- Result of splitting a rank-`r` `NEFinger` at key `k`. -/
inductive SplitRes (α : Type*) where
  | hit (L : NEFinger α) (k : α) (R : NEFinger α)
  | inTree (L? : Option (NEFinger α × α)) (mid : Tree23 α) (R? : Option (α × NEFinger α))

/-- Combined potential of the left and right output finger trees in a `SplitRes`. -/
@[expose] def SplitRes.phiSum : SplitRes α → ℕ
  | .hit L _ R => L.phi + R.phi
  | .inTree L? _ R? => (L?.map (·.1.phi)).getD 0 + (R?.map (·.2.phi)).getD 0

/-- Maximum depth among the output finger trees in a `SplitRes`. -/
@[expose] def SplitRes.maxDepth : SplitRes α → ℕ
  | .hit L _ R => max L.depth R.depth
  | .inTree L? _ R? => max ((L?.map (·.1.depth)).getD 0) ((R?.map (·.2.depth)).getD 0)

/-- In-order keys strictly to the left of the split point. -/
@[expose] def SplitRes.leftInOrder : SplitRes α → List α
  | .hit L _ _ => inOrder L.toBinaryTree
  | .inTree none _ _ => []
  | .inTree (some (L, a)) _ _ => inOrder L.toBinaryTree ++ [a]

/-- In-order keys strictly to the right of the split point. -/
@[expose] def SplitRes.rightInOrder : SplitRes α → List α
  | .hit _ _ R => inOrder R.toBinaryTree
  | .inTree _ _ none => []
  | .inTree _ _ (some (b, R)) => b :: inOrder R.toBinaryTree

/-- Full in-order sequence reconstructed from a `SplitRes`. -/
@[expose] def SplitRes.inOrder : SplitRes α → List α
  | .hit L k R => _root_.Papers.arxiv_2110_11836.inOrder L.toBinaryTree ++
      k :: _root_.Papers.arxiv_2110_11836.inOrder R.toBinaryTree
  | .inTree L? mid R? =>
      SplitRes.leftInOrder (.inTree L? mid R?) ++
      _root_.Papers.arxiv_2110_11836.inOrder mid.toBinaryTree ++
      SplitRes.rightInOrder (.inTree L? mid R?)

/-- Forest representation of a `SplitRes` for `TopTreeTransform` tracking. -/
@[expose] def SplitRes.toForest : SplitRes α → List (BinaryTree α)
  | .hit L k R => [L.toBinaryTree, .node k .nil .nil, R.toBinaryTree]
  | .inTree L? mid R? =>
      (match L? with | none => [] | some (L, a) => [L.toBinaryTree, .node a .nil .nil]) ++
      [mid.toBinaryTree] ++
      (match R? with | none => [] | some (b, R) => [.node b .nil .nil, R.toBinaryTree])

/-- Validity and ordering invariants of a rank-`r` `SplitRes` for split key `k`. -/
@[expose] def SplitRes.ValidAt [LinearOrder α] (r : ℕ) (k : α) : SplitRes α → Prop
  | .hit L k' R =>
      k' = k ∧ L.ValidAt r ∧ L.RightSafe ∧ R.ValidAt r ∧ R.LeftSafe ∧
      (∀ x ∈ _root_.Papers.arxiv_2110_11836.inOrder L.toBinaryTree, x < k) ∧
      (∀ y ∈ _root_.Papers.arxiv_2110_11836.inOrder R.toBinaryTree, k < y)
  | .inTree L? mid R? =>
      mid.ValidAt r ∧
      (match L? with
        | none => True
        | some (L, a) => L.ValidAt r ∧ L.RightSafe ∧ a < k ∧
            (∀ x ∈ _root_.Papers.arxiv_2110_11836.inOrder L.toBinaryTree, x < k)) ∧
      (match R? with
        | none => True
        | some (b, R) => R.ValidAt r ∧ R.LeftSafe ∧ k < b ∧
            (∀ y ∈ _root_.Papers.arxiv_2110_11836.inOrder R.toBinaryTree, k < y))

/-- Assemble a `RightSafe` rank-`r` finger tree from `l` (`1..5`), `L?` (`Option` rank-`r+1`),
`pre` (`0..1` rank-`r` pairs), and trailing rank-`r` tree `u`. -/
@[expose] def assembleLeft (l : List (Tree23 α × α)) (L? : Option (NEFinger α × α))
    (pre : List (Tree23 α × α)) (u : Tree23 α) : NEFinger α :=
  match L? with
  | none =>
      let sp := shallowPrependLeft (l ++ pre) u []
      NEFinger.mkShallow sp.1 sp.2
  | some (L, a) =>
      match pre with
      | [] => demoteRight l L [(a, u)]
      | [(v, d)] => demoteRight l L [(a, v), (d, u)]
      | _ => demoteRight l L [(a, u)]

/-- Assemble a `LeftSafe` rank-`r` finger tree from leading rank-`r` tree `u`,
`suf` (`0..1` rank-`r` pairs), `R?` (`Option` rank-`r+1`), and `rgt` (`1..5`). -/
@[expose] def assembleRight (u : Tree23 α) (suf : List (α × Tree23 α))
    (R? : Option (α × NEFinger α)) (rgt : List (α × Tree23 α)) : NEFinger α :=
  match R? with
  | none => NEFinger.mkShallow u (suf ++ rgt.reverse)
  | some (b, R) =>
      match suf with
      | [] => demoteLeft [(u, b)] R rgt
      | [(d, v)] => demoteLeft [(u, d), (v, b)] R rgt
      | _ => demoteLeft [(u, b)] R rgt

/-- Assemble a `(RightSafe rank-r finger tree, trailing separator key)` from `l` (`1..5`)
and `L?` (`Option` rank-`r+1`). -/
@[expose] def assembleLeftSep (l : List (Tree23 α × α)) (L? : Option (NEFinger α × α))
    (fallback : α) : NEFinger α × α :=
  match L? with
  | none =>
      match l.dropLast, l.getLast? with
      | init, some (t_last, a_last) =>
          let sp := shallowPrependLeft init t_last []
          (NEFinger.mkShallow sp.1 sp.2, a_last)
      | _, none => (NEFinger.empty, fallback)
  | some (L, a) => (demoteRight l L [], a)

/-- Assemble a `(leading separator key, LeftSafe rank-r finger tree)` from `R?` (`Option`
rank-`r+1`) and `rgt` (`1..5`). -/
@[expose] def assembleRightSep (R? : Option (α × NEFinger α)) (rgt : List (α × Tree23 α))
    (fallback : α) : α × NEFinger α :=
  match R? with
  | none =>
      match rgt.reverse with
      | (b_first, s_first) :: rest => (b_first, NEFinger.mkShallow s_first rest)
      | [] => (fallback, NEFinger.empty)
  | some (b, R) => (b, demoteLeft [] R rgt)

@[simp] theorem SplitRes.phiSum_hit (L : NEFinger α) (k : α) (R : NEFinger α) :
    (SplitRes.hit L k R).phiSum = L.phi + R.phi := rfl

@[simp] theorem SplitRes.phiSum_inTree (L? : Option (NEFinger α × α)) (mid : Tree23 α)
    (R? : Option (α × NEFinger α)) :
    (SplitRes.inTree L? mid R?).phiSum =
      (L?.map (·.1.phi)).getD 0 + (R?.map (·.2.phi)).getD 0 := rfl

@[simp] theorem SplitRes.maxDepth_hit (L : NEFinger α) (k : α) (R : NEFinger α) :
    (SplitRes.hit L k R).maxDepth = max L.depth R.depth := rfl

@[simp] theorem SplitRes.maxDepth_inTree (L? : Option (NEFinger α × α)) (mid : Tree23 α)
    (R? : Option (α × NEFinger α)) :
    (SplitRes.inTree L? mid R?).maxDepth =
      max ((L?.map (·.1.depth)).getD 0) ((R?.map (·.2.depth)).getD 0) := rfl

@[simp] theorem SplitRes.leftInOrder_hit (L : NEFinger α) (k : α) (R : NEFinger α) :
    (SplitRes.hit L k R).leftInOrder =
      _root_.Papers.arxiv_2110_11836.inOrder L.toBinaryTree := rfl

@[simp] theorem SplitRes.leftInOrder_inTree_none (mid : Tree23 α)
    (R? : Option (α × NEFinger α)) :
    (SplitRes.inTree none mid R?).leftInOrder = [] := rfl

@[simp] theorem SplitRes.leftInOrder_inTree_some (p : NEFinger α × α) (mid : Tree23 α)
    (R? : Option (α × NEFinger α)) :
    (SplitRes.inTree (some p) mid R?).leftInOrder =
      _root_.Papers.arxiv_2110_11836.inOrder p.1.toBinaryTree ++ [p.2] := rfl

@[simp] theorem SplitRes.rightInOrder_hit (L : NEFinger α) (k : α) (R : NEFinger α) :
    (SplitRes.hit L k R).rightInOrder =
      _root_.Papers.arxiv_2110_11836.inOrder R.toBinaryTree := rfl

@[simp] theorem SplitRes.rightInOrder_inTree_none (L? : Option (NEFinger α × α))
    (mid : Tree23 α) :
    (SplitRes.inTree L? mid none).rightInOrder = [] := rfl

@[simp] theorem SplitRes.rightInOrder_inTree_some (L? : Option (NEFinger α × α))
    (mid : Tree23 α) (p : α × NEFinger α) :
    (SplitRes.inTree L? mid (some p)).rightInOrder =
      p.1 :: _root_.Papers.arxiv_2110_11836.inOrder p.2.toBinaryTree := rfl

@[simp] theorem SplitRes.inOrder_hit (L : NEFinger α) (k : α) (R : NEFinger α) :
    (SplitRes.hit L k R).inOrder =
      _root_.Papers.arxiv_2110_11836.inOrder L.toBinaryTree ++
        k :: _root_.Papers.arxiv_2110_11836.inOrder R.toBinaryTree := rfl

@[simp] theorem SplitRes.inOrder_inTree (L? : Option (NEFinger α × α)) (mid : Tree23 α)
    (R? : Option (α × NEFinger α)) :
    (SplitRes.inTree L? mid R?).inOrder =
      (SplitRes.inTree L? mid R?).leftInOrder ++
        _root_.Papers.arxiv_2110_11836.inOrder mid.toBinaryTree ++
        (SplitRes.inTree L? mid R?).rightInOrder := rfl

@[simp] theorem SplitRes.toForest_hit (L : NEFinger α) (k : α) (R : NEFinger α) :
    (SplitRes.hit L k R).toForest = [L.toBinaryTree, .node k .nil .nil, R.toBinaryTree] := rfl

@[simp] theorem SplitRes.toForest_inTree (L? : Option (NEFinger α × α)) (mid : Tree23 α)
    (R? : Option (α × NEFinger α)) :
    (SplitRes.inTree L? mid R?).toForest =
      (match L? with | none => [] | some (L, a) => [L.toBinaryTree, .node a .nil .nil]) ++
      [mid.toBinaryTree] ++
      (match R? with | none => [] | some (b, R) => [.node b .nil .nil, R.toBinaryTree]) := rfl

@[simp] theorem assembleLeft_none (l : List (Tree23 α × α)) (pre : List (Tree23 α × α))
    (u : Tree23 α) :
    assembleLeft l none pre u =
      let sp := shallowPrependLeft (l ++ pre) u []
      NEFinger.mkShallow sp.1 sp.2 := rfl

@[simp] theorem assembleLeft_some_nil (l : List (Tree23 α × α)) (L : NEFinger α) (a : α)
    (u : Tree23 α) :
    assembleLeft l (some (L, a)) [] u = demoteRight l L [(a, u)] := rfl

@[simp] theorem assembleLeft_some_singleton (l : List (Tree23 α × α)) (L : NEFinger α) (a : α)
    (v : Tree23 α) (d : α) (u : Tree23 α) :
    assembleLeft l (some (L, a)) [(v, d)] u = demoteRight l L [(a, v), (d, u)] := rfl

@[simp] theorem assembleRight_none (u : Tree23 α) (suf : List (α × Tree23 α))
    (rgt : List (α × Tree23 α)) :
    assembleRight u suf none rgt = NEFinger.mkShallow u (suf ++ rgt.reverse) := rfl

@[simp] theorem assembleRight_some_nil (u : Tree23 α) (b : α) (R : NEFinger α)
    (rgt : List (α × Tree23 α)) :
    assembleRight u [] (some (b, R)) rgt = demoteLeft [(u, b)] R rgt := rfl

@[simp] theorem assembleRight_some_singleton (u : Tree23 α) (d : α) (v : Tree23 α) (b : α)
    (R : NEFinger α) (rgt : List (α × Tree23 α)) :
    assembleRight u [(d, v)] (some (b, R)) rgt = demoteLeft [(u, d), (v, b)] R rgt := rfl

@[simp] theorem assembleLeftSep_some (l : List (Tree23 α × α)) (L : NEFinger α) (a fallback : α) :
    assembleLeftSep l (some (L, a)) fallback = (demoteRight l L [], a) := rfl

theorem assembleLeftSep_none_of_getLast {l init : List (Tree23 α × α)} {t_last : Tree23 α}
    {a_last fallback : α} (hdl : l.dropLast = init) (hgl : l.getLast? = some (t_last, a_last)) :
    assembleLeftSep l none fallback =
      let sp := shallowPrependLeft init t_last []
      (NEFinger.mkShallow sp.1 sp.2, a_last) := by
  simp [assembleLeftSep, hdl, hgl]

@[simp] theorem assembleRightSep_some (b : α) (R : NEFinger α) (rgt : List (α × Tree23 α))
    (fallback : α) :
    assembleRightSep (some (b, R)) rgt fallback = (b, demoteLeft [] R rgt) := rfl

theorem assembleRightSep_none_of_reverse {rgt rest : List (α × Tree23 α)} {b_first fallback : α}
    {s_first : Tree23 α} (hr : rgt.reverse = (b_first, s_first) :: rest) :
    assembleRightSep none rgt fallback = (b_first, NEFinger.mkShallow s_first rest) := by
  simp [assembleRightSep, hr]

end DemoteAssemblers

end Papers.arxiv_2110_11836

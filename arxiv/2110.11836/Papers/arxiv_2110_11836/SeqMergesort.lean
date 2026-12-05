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

public import Papers.arxiv_2110_11836.TreeBasedSorting
public import Papers.arxiv_2110_11836.LogInterleave
public import Papers.arxiv_2110_11836.FingerTreeJoin
public import Papers.arxiv_2110_11836.FingerTreeSplit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Adaptive Mergesort (`algo: seqmerge`, `lem: seqmerge`, `lem: seqmergesort`)

This module formalizes Algorithm 2 (`algo: seqmerge`, `main.tex:613-641`), Lemma `lem: seqmerge`
(`main.tex:643-658`), and Lemma `lem: seqmergesort` (`main.tex:662-676`) from Section 5 of
Blelloch and Dobson, *The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`), together with
shared helpers (`NEFinger.singleton`, `NEFinger.topTreeTransform_touch_min_max`, `mergeLabels`,
and run-decomposition identities) reused by the parallel adaptive mergesort in `AdaptiveMergesort`.

## Main definitions

* `NEFinger.singleton`: 1-key rank-0 finger search tree embedding directly as `.node x .nil .nil`.
* `mergeLabels`: sorted-union boolean label sequence matching `vertexLabels`.
* `seqMergeLoop`, `seqMerge`: Algorithm 2 (`algo: seqmerge`), peeling maximal contiguous runs via
  finger-tree `minKey?`, `split`, and `join`.
* `seqMergesortTree`, `seqMergesort`: bottom-up mergesort driven by Algorithm 2 along the canonical
  balanced static tree `staticTreeOfPerm`.

## Main results

* `NEFinger.topTreeTransform_touch_min_max`: touching both extreme keys of a non-empty rank-0
  finger tree in at most `10` touched keys.
* `mergeLabels_peel_right`, `mergeLabels_peel_left`: exact equality between peeled run sizes and
  `runLengths (mergeLabels S₁ S₂)`.
* `lem_seqmerge` (`lem: seqmerge`): Algorithm 2 is correct, decomposes into the exact minimal runs
  `runLengths (mergeLabels (elements T₁) (elements T₂))`, and runs in amortized work
  `≤ 76 * ∑ lg(|t_i| + 1)`.
* `lem_seqmergesort` (`lem: seqmergesort`): mergesort using Algorithm 2 sorts any permutation `π`
  of `n ≥ 1` keys in `≤ 76 * lib π` steps.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

/-! ### Finger-tree constructors, endpoint touch, and sorted-list helpers -/

section SharedHelpers

variable {α : Type*}

theorem NEFinger.singleton_validAt [LinearOrder α] (x : α) : (NEFinger.singleton x).ValidAt 0 :=
  ⟨trivial, fun _ hp => by rcases List.mem_singleton.mp hp with rfl; trivial,
    by simp, rfl, by
      simpa using ordered_single_key x⟩

theorem NEFinger.empty_validAt [LinearOrder α] : (NEFinger.empty : NEFinger α).ValidAt 0 :=
  ⟨trivial, by simp, by simp, rfl, by simp [Ordered]⟩

theorem NEFinger.ValidAt.size_eq_zero_iff [LinearOrder α] {f : NEFinger α} (hf : f.ValidAt 0) :
    f.size = 0 ↔ elements f.toBinaryTree = ∅ := by
  rw [← hf.card_elements, Finset.card_eq_zero]

theorem NEFinger.ValidAt.size_pos_iff [LinearOrder α] {f : NEFinger α} (hf : f.ValidAt 0) :
    0 < f.size ↔ (elements f.toBinaryTree).Nonempty := by
  rw [← hf.card_elements, Finset.card_pos]

/-- Two strictly increasing lists with identical membership are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact ((hmem b).mpr List.mem_cons_self |> List.not_mem_nil).elim
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact ((hmem a).mp List.mem_cons_self |> List.not_mem_nil).elim
    | cons b t₂ =>
      obtain ⟨ha, ht1⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb, ht2⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have ha2 : a ∈ b :: t₂ := (hmem a).mp List.mem_cons_self
          rcases List.mem_cons.mp ha2 with rfl | hat2
          · exact (lt_irrefl a hlt).elim
          · exact (lt_asymm hlt (hb a hat2)).elim
        · exact heq
        · have hb1 : b ∈ a :: t₁ := (hmem b).mpr List.mem_cons_self
          rcases List.mem_cons.mp hb1 with rfl | hbt1
          · exact (lt_irrefl b hgt).elim
          · exact (lt_asymm hgt (ha b hbt1)).elim
      subst hab
      congr 1
      apply ih ht1 ht2
      intro x
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hx1
        have hne : x ≠ a := ne_of_gt (ha x hx1)
        exact (hx.mp (Or.inr hx1)).resolve_left hne
      · intro hx2
        have hne : x ≠ a := ne_of_gt (hb x hx2)
        exact (hx.mpr (Or.inr hx2)).resolve_left hne

/-- Every `Finset.sort (· ≤ ·)` is strictly increasing. -/
theorem pairwise_lt_sort [LinearOrder α] (S : Finset α) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

/-- For any ordered BST, `inOrder t = (elements t).sort (· ≤ ·)`. -/
theorem inOrder_eq_sort_elements [LinearOrder α] {t : BinaryTree α} (ho : Ordered t) :
    inOrder t = (elements t).sort (· ≤ ·) :=
  eq_of_pairwise_lt_of_mem_iff (pairwise_lt_inOrder ho) (pairwise_lt_sort (elements t))
    fun _ => by rw [Finset.mem_sort, mem_inOrder]

/-- If every element of `A` is strictly less than every element of `B`, then sorting `A ∪ B`
concatenates the sorted lists of `A` and `B`. -/
theorem sort_union_of_lt [LinearOrder α] {A B : Finset α}
    (hlt : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    (A ∪ B).sort (· ≤ ·) = A.sort (· ≤ ·) ++ B.sort (· ≤ ·) := by
  refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_sort (A ∪ B)) ?_ (fun x => ?_)
  · rw [List.pairwise_append]
    exact ⟨pairwise_lt_sort A, pairwise_lt_sort B,
      fun x hx y hy => hlt x (Finset.mem_sort (· ≤ ·) |>.mp hx) y
        (Finset.mem_sort (· ≤ ·) |>.mp hy)⟩
  · simp [Finset.mem_sort]

/-- Touching both the minimum and maximum keys of a non-empty rank-0 finger search tree via a
top-tree self-transform with at most `10` touched keys. -/
theorem NEFinger.topTreeTransform_touch_min_max [LinearOrder α] {f : NEFinger α}
    (hf : f.ValidAt 0) (hpos : 0 < f.size) :
    ∃ K : Finset α,
      K ⊆ elements f.toBinaryTree ∧
      K.card ≤ 10 ∧
      (∀ k, f.minKey? = some k → k ∈ K) ∧
      (∀ k, f.maxKey? = some k → k ∈ K) ∧
      TopTreeTransform [f.toBinaryTree] [f.toBinaryTree] K := by
  obtain ⟨kMin, hkMin_eq, restMin, hinMin, _, _⟩ := f.minKey?_spec hf hpos
  obtain ⟨kMax, hkMax_eq, initMax, hinMax, _, _⟩ := f.maxKey?_spec hf hpos
  cases f with
  | shallow sz h tail =>
    obtain ⟨hh, htl, hlen, _, hord⟩ := hf
    cases h with
    | node2 _ _ _ _ => exact hh.elim
    | node3 _ _ _ _ _ _ => exact hh.elim
    | leaf =>
      obtain ⟨hU, hUsub⟩ := topTreeTransform_unwrap_embedShallow .leaf tail hord
      have hself : TopTreeTransform [(NEFinger.shallow sz .leaf tail).toBinaryTree]
          [(NEFinger.shallow sz .leaf tail).toBinaryTree] (rdigitKeys tail) := by
        simpa [Finset.union_idempotent] using
          topTreeTransform_trans hU (topTreeTransform_symm hU)
      refine ⟨rdigitKeys tail, hUsub, (card_rdigitKeys_le tail).trans hlen, ?_, ?_, hself⟩
      · intro k hk
        have hkeq : k = kMin := Option.some.inj (hk.symm.trans hkMin_eq)
        subst hkeq
        cases tail with
        | nil => simp at hinMin
        | cons p rest =>
          rcases p with ⟨a, t⟩
          simp only [NEFinger.toBinaryTree_shallow, embedShallow_cons, Tree23.toBinaryTree_leaf,
            inOrder_node, inOrder_nil, List.nil_append, List.cons.injEq] at hinMin
          rw [hinMin.1]; simp
      · intro k hk
        have hkeq : k = kMax := Option.some.inj (hk.symm.trans hkMax_eq)
        subst hkeq
        by_cases hnil : tail = []
        · subst hnil; simp at hinMax
        · obtain ⟨init, ⟨a, t⟩, htail_eq⟩ := (List.eq_nil_or_concat tail).resolve_left hnil
          rw [List.concat_eq_append] at htail_eq
          have ht0 : t.ValidAt 0 := htl (a, t) (by rw [htail_eq]; simp)
          cases t with
          | node2 _ _ _ _ => exact ht0.elim
          | node3 _ _ _ _ _ _ => exact ht0.elim
          | leaf =>
            have hin_a : inOrder (NEFinger.shallow sz .leaf tail).toBinaryTree =
                shallowTailInOrder init ++ [a] := by
              rw [htail_eq]
              simp [inOrder_embedShallow, shallowTailInOrder_append]
            rw [hin_a] at hinMax
            have ha := List.append_inj_right' hinMax rfl
            simp only [List.cons.injEq, and_true] at ha
            rw [htail_eq, rdigitKeys_append, rdigitKeys_cons, ← ha]; simp
  | deep sz l mid rgt =>
    obtain ⟨hl, hr, hl1, hl5, hr1, hr5, _, _, hord⟩ := hf
    obtain ⟨hD, hDsub⟩ := topTreeTransform_unwrap_deep l rgt mid.toBinaryTree hord
    have hself : TopTreeTransform [(NEFinger.deep sz l mid rgt).toBinaryTree]
        [(NEFinger.deep sz l mid rgt).toBinaryTree] (ldigitKeys l ∪ rdigitKeys rgt) := by
      simpa [Finset.union_idempotent] using
        topTreeTransform_trans hD (topTreeTransform_symm hD)
    have hcard : (ldigitKeys l ∪ rdigitKeys rgt).card ≤ 10 :=
      (Finset.card_union_le _ _).trans
        ((Nat.add_le_add (card_ldigitKeys_le l) (card_rdigitKeys_le rgt)).trans (by omega))
    refine ⟨ldigitKeys l ∪ rdigitKeys rgt, hDsub, hcard, ?_, ?_, hself⟩
    · intro k hk
      have hkeq : k = kMin := Option.some.inj (hk.symm.trans hkMin_eq)
      subst hkeq
      cases l with
      | nil => simp at hl1
      | cons p ds =>
        rcases p with ⟨t, a⟩
        have ht0 : t.ValidAt 0 := hl (t, a) List.mem_cons_self
        cases t with
        | node2 _ _ _ _ => exact ht0.elim
        | node3 _ _ _ _ _ _ => exact ht0.elim
        | leaf =>
          simp only [NEFinger.toBinaryTree_deep, embedLeft_cons, Tree23.toBinaryTree_leaf,
            inOrder_node, inOrder_nil, List.nil_append, List.cons.injEq] at hinMin
          rw [hinMin.1]; exact Finset.mem_union_left _ (by simp)
    · intro k hk
      have hkeq : k = kMax := Option.some.inj (hk.symm.trans hkMax_eq)
      subst hkeq
      cases rgt with
      | nil => simp at hr1
      | cons p ds =>
        rcases p with ⟨a, s⟩
        have hs0 : s.ValidAt 0 := hr (a, s) List.mem_cons_self
        cases s with
        | node2 _ _ _ _ => exact hs0.elim
        | node3 _ _ _ _ _ _ => exact hs0.elim
        | leaf =>
          have hin_a : inOrder (NEFinger.deep sz l mid ((a, .leaf) :: ds)).toBinaryTree =
              (ldigitInOrder l ++ inOrder (embedRight ds mid.toBinaryTree)) ++ [a] := by
            simp [inOrder_embedLeft, List.append_assoc]
          rw [hin_a] at hinMax
          have ha := List.append_inj_right' hinMax rfl
          simp only [List.cons.injEq, and_true] at ha
          rw [← ha]; exact Finset.mem_union_right _ (by simp)

end SharedHelpers

/-! ### `mergeLabels` and exact run-length decomposition -/

section MergeLabels

variable {α : Type*}

/-- Label sequence of the sorted union `S₁ ∪ S₂`, tagging keys of `S₁` with `true` and keys
of `S₂` with `false` (definitionally identical to `vertexLabels` on static-tree leaf sets). -/
@[expose] def mergeLabels [LinearOrder α] (S₁ S₂ : Finset α) : List Bool :=
  ((S₁ ∪ S₂).sort (· ≤ ·)).map fun k => decide (k ∈ S₁)

theorem mergeLabels_eq_vertexLabels [LinearOrder α] (l r : StaticTree α) :
    mergeLabels l.leafSet r.leafSet = vertexLabels l r := rfl

theorem mergeLabels_empty_left [LinearOrder α] (S₂ : Finset α) :
    mergeLabels (∅ : Finset α) S₂ = List.replicate S₂.card false := by
  simp only [mergeLabels, Finset.empty_union, Finset.notMem_empty, decide_false]
  rw [List.map_const', Finset.length_sort]

theorem mergeLabels_empty_right [LinearOrder α] (S₁ : Finset α) :
    mergeLabels S₁ (∅ : Finset α) = List.replicate S₁.card true := by
  simp only [mergeLabels, Finset.union_empty]
  have hmap : ∀ xs : List α, (∀ x ∈ xs, x ∈ S₁) →
      xs.map (fun k => decide (k ∈ S₁)) = List.replicate xs.length true := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      rw [decide_eq_true (hxs a List.mem_cons_self),
        ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)]
  rw [hmap _ (fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx), Finset.length_sort]

private theorem runLengthsAux_replicate_append (b : Bool) (cnt m : ℕ) (rest : List Bool)
    (hhead : ∀ c cs, rest = c :: cs → c ≠ b) :
    runLengthsAux b cnt (List.replicate m b ++ rest) = (cnt + m) :: runLengths rest := by
  induction m generalizing cnt with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
    cases rest with
    | nil => rw [runLengthsAux_nil, runLengths_nil]
    | cons c cs =>
      have hcb : c ≠ b := hhead c cs rfl
      simp only [runLengthsAux_cons, hcb, ↓reduceIte, runLengths_cons]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [runLengthsAux_cons]
    simp only [↓reduceIte, ih (cnt + 1)]
    congr 1; omega

theorem runLengths_replicate_append {b : Bool} {m : ℕ} (hm : 1 ≤ m) {rest : List Bool}
    (hhead : ∀ c cs, rest = c :: cs → c ≠ b) :
    runLengths (List.replicate m b ++ rest) = m :: runLengths rest := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, List.cons_append]
    rw [runLengths_cons, runLengthsAux_replicate_append b 1 m rest hhead]
    congr 1; omega

theorem runLengths_replicate (b : Bool) {m : ℕ} (hm : 1 ≤ m) :
    runLengths (List.replicate m b) = [m] := by
  simpa using runLengths_replicate_append (b := b) hm (rest := []) (by simp)

/-- Peeling a maximal prefix `t ⊆ S₂` strictly below `k₁ = min S₁` strips a leading run of length
`t.card` from `runLengths (mergeLabels S₁ S₂)`. -/
theorem mergeLabels_peel_right [LinearOrder α] {S₁ S₂ t S₂' : Finset α} {k₁ : α}
    (hdisj : Disjoint S₁ S₂)
    (hk1_mem : k₁ ∈ S₁) (hk1_min : ∀ x ∈ S₁, k₁ ≤ x)
    (hS2_eq : S₂ = t ∪ S₂') (ht_ne : t.Nonempty)
    (ht_lt : ∀ x ∈ t, x < k₁) (hS2'_gt : ∀ y ∈ S₂', k₁ < y) :
    runLengths (mergeLabels S₁ S₂) = t.card :: runLengths (mergeLabels S₁ S₂') := by
  have hlt_all : ∀ x ∈ t, ∀ y ∈ S₁ ∪ S₂', x < y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact lt_of_lt_of_le (ht_lt x hx) (hk1_min y hy1)
    · exact lt_trans (ht_lt x hx) (hS2'_gt y hy2)
  have hunion : S₁ ∪ S₂ = t ∪ (S₁ ∪ S₂') := by
    rw [hS2_eq]; ext x; simp only [Finset.mem_union]; tauto
  have hsort : (S₁ ∪ S₂).sort (· ≤ ·) = t.sort (· ≤ ·) ++ (S₁ ∪ S₂').sort (· ≤ ·) := by
    rw [hunion]; exact sort_union_of_lt hlt_all
  have ht_map : (t.sort (· ≤ ·)).map (fun k => decide (k ∈ S₁)) =
      List.replicate t.card false := by
    have hfalse : ∀ x ∈ t.sort (· ≤ ·), decide (x ∈ S₁) = false := by
      intro x hx
      have hxt : x ∈ t := (Finset.mem_sort (· ≤ ·)).mp hx
      have hx2 : x ∈ S₂ := hS2_eq ▸ Finset.mem_union_left _ hxt
      exact decide_eq_false (Finset.disjoint_right.mp hdisj hx2)
    have hmap : ∀ xs : List α, (∀ x ∈ xs, decide (x ∈ S₁) = false) →
        xs.map (fun k => decide (k ∈ S₁)) = List.replicate xs.length false := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, List.length_cons, List.replicate_succ]
        rw [hxs a List.mem_cons_self, ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)]
    rw [hmap _ hfalse, Finset.length_sort]
  have hhead : ∀ c cs, mergeLabels S₁ S₂' = c :: cs → c ≠ false := by
    intro c cs hml
    cases hs : (S₁ ∪ S₂').sort (· ≤ ·) with
    | nil => simp [mergeLabels, hs] at hml
    | cons a rest =>
      have ha_mem : a ∈ S₁ ∪ S₂' :=
        (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have ha_le : a ≤ k₁ := by
        have hk_sort : k₁ ∈ a :: rest := by
          rw [← hs, Finset.mem_sort]; exact Finset.mem_union_left _ hk1_mem
        rcases List.mem_cons.mp hk_sort with rfl | hk_rest
        · exact le_rfl
        · have hpw := pairwise_lt_sort (S₁ ∪ S₂')
          rw [hs, List.pairwise_cons] at hpw
          exact (hpw.1 k₁ hk_rest).le
      have ha_in_S1 : a ∈ S₁ := by
        rcases Finset.mem_union.mp ha_mem with h1 | h2
        · exact h1
        · exact (lt_irrefl k₁ (lt_of_lt_of_le (hS2'_gt a h2) ha_le)).elim
      simp only [mergeLabels, hs, List.map_cons, decide_eq_true ha_in_S1, List.cons.injEq] at hml
      rw [← hml.1]; decide
  have hml_eq : mergeLabels S₁ S₂ = List.replicate t.card false ++ mergeLabels S₁ S₂' := by
    simp only [mergeLabels, hsort, List.map_append, ht_map]
  rw [hml_eq]
  exact runLengths_replicate_append (Finset.card_pos.mpr ht_ne) hhead

/-- Peeling a maximal prefix `t ⊆ S₁` strictly below `k₂ = min S₂` strips a leading run of length
`t.card` from `runLengths (mergeLabels S₁ S₂)`. -/
theorem mergeLabels_peel_left [LinearOrder α] {S₁ S₂ t S₁' : Finset α} {k₂ : α}
    (hdisj : Disjoint S₁ S₂)
    (hk2_mem : k₂ ∈ S₂) (hk2_min : ∀ y ∈ S₂, k₂ ≤ y)
    (hS1_eq : S₁ = t ∪ S₁') (ht_ne : t.Nonempty)
    (ht_lt : ∀ x ∈ t, x < k₂) (hS1'_gt : ∀ x ∈ S₁', k₂ < x) :
    runLengths (mergeLabels S₁ S₂) = t.card :: runLengths (mergeLabels S₁' S₂) := by
  have hlt_all : ∀ x ∈ t, ∀ y ∈ S₁' ∪ S₂, x < y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact lt_trans (ht_lt x hx) (hS1'_gt y hy1)
    · exact lt_of_lt_of_le (ht_lt x hx) (hk2_min y hy2)
  have hunion : S₁ ∪ S₂ = t ∪ (S₁' ∪ S₂) := by
    rw [hS1_eq]; ext x; simp only [Finset.mem_union]; tauto
  have hsort : (S₁ ∪ S₂).sort (· ≤ ·) = t.sort (· ≤ ·) ++ (S₁' ∪ S₂).sort (· ≤ ·) := by
    rw [hunion]; exact sort_union_of_lt hlt_all
  have ht_map : (t.sort (· ≤ ·)).map (fun k => decide (k ∈ S₁)) =
      List.replicate t.card true := by
    have htrue : ∀ x ∈ t.sort (· ≤ ·), decide (x ∈ S₁) = true := fun x hx =>
      decide_eq_true (hS1_eq ▸ Finset.mem_union_left _ ((Finset.mem_sort (· ≤ ·)).mp hx))
    have hmap : ∀ xs : List α, (∀ x ∈ xs, decide (x ∈ S₁) = true) →
        xs.map (fun k => decide (k ∈ S₁)) = List.replicate xs.length true := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, List.length_cons, List.replicate_succ]
        rw [hxs a List.mem_cons_self, ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)]
    rw [hmap _ htrue, Finset.length_sort]
  have hrest_map : ((S₁' ∪ S₂).sort (· ≤ ·)).map (fun k => decide (k ∈ S₁)) =
      mergeLabels S₁' S₂ := by
    refine List.map_congr_left fun x hx => ?_
    have hxU : x ∈ S₁' ∪ S₂ := (Finset.mem_sort (· ≤ ·)).mp hx
    have hnot_t : x ∉ t := by
      intro hxt
      exact lt_irrefl x (hlt_all x hxt x hxU)
    have hiff : x ∈ S₁ ↔ x ∈ S₁' := by rw [hS1_eq, Finset.mem_union]; tauto
    simp [hiff]
  have hhead : ∀ c cs, mergeLabels S₁' S₂ = c :: cs → c ≠ true := by
    intro c cs hml
    cases hs : (S₁' ∪ S₂).sort (· ≤ ·) with
    | nil => simp [mergeLabels, hs] at hml
    | cons a rest =>
      have ha_mem : a ∈ S₁' ∪ S₂ :=
        (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have ha_le : a ≤ k₂ := by
        have hk_sort : k₂ ∈ a :: rest := by
          rw [← hs, Finset.mem_sort]; exact Finset.mem_union_right _ hk2_mem
        rcases List.mem_cons.mp hk_sort with rfl | hk_rest
        · exact le_rfl
        · have hpw := pairwise_lt_sort (S₁' ∪ S₂)
          rw [hs, List.pairwise_cons] at hpw
          exact (hpw.1 k₂ hk_rest).le
      have ha_in_S2 : a ∈ S₂ := by
        rcases Finset.mem_union.mp ha_mem with h1 | h2
        · exact (lt_irrefl k₂ (lt_of_lt_of_le (hS1'_gt a h1) ha_le)).elim
        · exact h2
      have ha_not_S1' : a ∉ S₁' := fun h1 =>
        Finset.disjoint_left.mp hdisj (hS1_eq ▸ Finset.mem_union_right _ h1) ha_in_S2
      simp only [mergeLabels, hs, List.map_cons, decide_eq_false ha_not_S1', List.cons.injEq] at hml
      rw [← hml.1]; decide
  have hml_eq : mergeLabels S₁ S₂ = List.replicate t.card true ++ mergeLabels S₁' S₂ := by
    simp only [mergeLabels, hsort, List.map_append, ht_map, hrest_map]
  rw [hml_eq]
  exact runLengths_replicate_append (Finset.card_pos.mpr ht_ne) hhead

private theorem runLengthsAux_append_of_boundary (b : Bool) (cnt : ℕ) (xs ys : List Bool)
    (h : ∀ a c, (b :: xs).getLast? = some a → ys.head? = some c → a ≠ c) :
    runLengthsAux b cnt (xs ++ ys) = runLengthsAux b cnt xs ++ runLengths ys := by
  induction xs generalizing b cnt with
  | nil =>
    simp only [List.nil_append]
    cases ys with
    | nil => simp [runLengthsAux_nil, runLengths_nil]
    | cons c cs =>
      have hcb : c ≠ b := (h b c rfl rfl).symm
      simp [runLengthsAux_nil, runLengthsAux_cons, runLengths_cons, hcb]
  | cons x xs ih =>
    simp only [List.cons_append, runLengthsAux_cons]
    split_ifs with hxb
    · subst hxb
      exact ih x (cnt + 1) fun a c ha hc =>
        h a c (by simpa [List.getLast?_cons] using ha) hc
    · rw [List.cons_append]
      congr 1
      exact ih x 1 fun a c ha hc =>
        h a c (by simpa [List.getLast?_cons] using ha) hc

/-- Concatenating two boolean lists whose boundary elements differ concatenates their run lengths.
-/
theorem runLengths_append_of_boundary {xs ys : List Bool}
    (h : ∀ a b, xs.getLast? = some a → ys.head? = some b → a ≠ b) :
    runLengths (xs ++ ys) = runLengths xs ++ runLengths ys := by
  cases xs with
  | nil => simp [runLengths_nil]
  | cons x xs =>
    simp only [List.cons_append, runLengths_cons]
    exact runLengthsAux_append_of_boundary x 1 xs ys h

private theorem sort_getLast?_of_max [LinearOrder α] {S : Finset α} {k : α}
    (hk : k ∈ S) (hmax : ∀ x ∈ S, x ≤ k) :
    (S.sort (· ≤ ·)).getLast? = some k := by
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro h
    have hm : k ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hk
    rw [h] at hm; simp at hm
  obtain ⟨init, last, hEq⟩ := (List.eq_nil_or_concat (S.sort (· ≤ ·))).resolve_left hne
  rw [List.concat_eq_append] at hEq
  have hpw := pairwise_lt_sort S
  rw [hEq, List.pairwise_append] at hpw
  have hlast_mem : last ∈ S :=
    (Finset.mem_sort (· ≤ ·)).mp (by rw [hEq]; simp)
  have hle : last ≤ k := hmax last hlast_mem
  have hk_mem : k ∈ init ++ [last] := by
    rw [← hEq]; exact (Finset.mem_sort (· ≤ ·)).mpr hk
  rcases List.mem_append.mp hk_mem with hk_init | hk_last
  · have hlt : k < last := hpw.2.2 k hk_init last List.mem_cons_self
    exact (not_lt_of_ge hle hlt).elim
  · simp only [List.mem_singleton] at hk_last
    rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hk_last]

private theorem sort_head?_of_min [LinearOrder α] {S : Finset α} {k : α}
    (hk : k ∈ S) (hmin : ∀ x ∈ S, k ≤ x) :
    (S.sort (· ≤ ·)).head? = some k := by
  cases hEq : S.sort (· ≤ ·) with
  | nil =>
    have hm : k ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hk
    rw [hEq] at hm; simp at hm
  | cons hd tl =>
    have hpw := pairwise_lt_sort S
    rw [hEq, List.pairwise_cons] at hpw
    have hhd_mem : hd ∈ S :=
      (Finset.mem_sort (· ≤ ·)).mp (by rw [hEq]; simp)
    have hle : k ≤ hd := hmin hd hhd_mem
    have hk_mem : k ∈ hd :: tl := by
      rw [← hEq]; exact (Finset.mem_sort (· ≤ ·)).mpr hk
    rcases List.mem_cons.mp hk_mem with rfl | hk_tl
    · rfl
    · have hlt : hd < k := hpw.1 k hk_tl
      exact (not_lt_of_ge hle hlt).elim

/-- Exact run-length decomposition across the middle block `M` of Algorithm 3 (`mergeHT`). -/
theorem mergeLabels_split_middle [LinearOrder α] {S₁ S₂ L₁ M R₁ L₂ R₂ : Finset α}
    (hdisj : Disjoint S₁ S₂)
    (hS1 : S₁ = L₁ ∪ M ∪ R₁) (hS2 : S₂ = L₂ ∪ R₂)
    (hM_ne : M.Nonempty)
    (hL_lt_M : ∀ x ∈ L₁ ∪ L₂, ∀ y ∈ M, x < y)
    (hM_lt_R : ∀ x ∈ M, ∀ y ∈ R₁ ∪ R₂, x < y)
    (hL_max : (L₁ ∪ L₂).Nonempty → ∃ k₁ ∈ L₂, ∀ x ∈ L₁ ∪ L₂, x ≤ k₁)
    (hR_min : (R₁ ∪ R₂).Nonempty → ∃ k₂ ∈ R₂, ∀ y ∈ R₁ ∪ R₂, k₂ ≤ y) :
    runLengths (mergeLabels S₁ S₂) =
      runLengths (mergeLabels L₁ L₂) ++ [M.card] ++ runLengths (mergeLabels R₁ R₂) := by
  obtain ⟨m₀, hm₀⟩ := hM_ne
  have hLM_lt_R : ∀ x ∈ (L₁ ∪ L₂) ∪ M, ∀ y ∈ R₁ ∪ R₂, x < y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hxL | hxM
    · exact lt_trans (hL_lt_M x hxL m₀ hm₀) (hM_lt_R m₀ hm₀ y hy)
    · exact hM_lt_R x hxM y hy
  have hU : S₁ ∪ S₂ = ((L₁ ∪ L₂) ∪ M) ∪ (R₁ ∪ R₂) := by
    rw [hS1, hS2]; ext x; simp only [Finset.mem_union]; tauto
  have hsort : (S₁ ∪ S₂).sort (· ≤ ·) =
      (L₁ ∪ L₂).sort (· ≤ ·) ++ M.sort (· ≤ ·) ++ (R₁ ∪ R₂).sort (· ≤ ·) := by
    rw [hU, sort_union_of_lt hLM_lt_R, sort_union_of_lt hL_lt_M]
  have hmapL : ((L₁ ∪ L₂).sort (· ≤ ·)).map (fun x => decide (x ∈ S₁)) = mergeLabels L₁ L₂ := by
    rw [mergeLabels]
    refine List.map_congr_left fun x hx => ?_
    have hxU : x ∈ L₁ ∪ L₂ := (Finset.mem_sort (· ≤ ·)).mp hx
    have hx_notM : x ∉ M := fun h => lt_irrefl x (hL_lt_M x hxU x h)
    have hx_notR1 : x ∉ R₁ := fun h =>
      lt_irrefl x (hLM_lt_R x (Finset.mem_union_left _ hxU) x (Finset.mem_union_left _ h))
    simp [hS1, hx_notM, hx_notR1]
  have hmapM : (M.sort (· ≤ ·)).map (fun x => decide (x ∈ S₁)) = List.replicate M.card true := by
    have hconst : ∀ x ∈ M.sort (· ≤ ·), decide (x ∈ S₁) = true := by
      intro x hx
      have hxM : x ∈ M := (Finset.mem_sort (· ≤ ·)).mp hx
      simp [hS1, hxM]
    rw [List.map_congr_left hconst, List.map_const', Finset.length_sort]
  have hmapR : ((R₁ ∪ R₂).sort (· ≤ ·)).map (fun x => decide (x ∈ S₁)) = mergeLabels R₁ R₂ := by
    rw [mergeLabels]
    refine List.map_congr_left fun x hx => ?_
    have hxU : x ∈ R₁ ∪ R₂ := (Finset.mem_sort (· ≤ ·)).mp hx
    have hx_notM : x ∉ M := fun h => lt_irrefl x (hM_lt_R x h x hxU)
    have hx_notL1 : x ∉ L₁ := fun h =>
      lt_irrefl x (hLM_lt_R x (Finset.mem_union_left _ (Finset.mem_union_left _ h)) x hxU)
    simp [hS1, hx_notL1, hx_notM]
  have hml : mergeLabels S₁ S₂ =
      mergeLabels L₁ L₂ ++ List.replicate M.card true ++ mergeLabels R₁ R₂ := by
    rw [mergeLabels, hsort, List.map_append, List.map_append, hmapL, hmapM, hmapR]
  have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨m₀, hm₀⟩
  have hbL : ∀ a b, (mergeLabels L₁ L₂).getLast? = some a →
      (List.replicate M.card true).head? = some b → a ≠ b := by
    intro a b ha hb
    have hL_ne : (L₁ ∪ L₂).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [mergeLabels, hne] at ha
    obtain ⟨k₁, hk₁_L2, hk₁_max⟩ := hL_max hL_ne
    have hlast_sort : ((L₁ ∪ L₂).sort (· ≤ ·)).getLast? = some k₁ :=
      sort_getLast?_of_max (Finset.mem_union_right _ hk₁_L2) hk₁_max
    rw [mergeLabels, List.getLast?_map, hlast_sort] at ha
    have hk₁_notL1 : k₁ ∉ L₁ := fun h =>
      Finset.disjoint_left.mp hdisj (hS1 ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))
        (hS2 ▸ Finset.mem_union_left _ hk₁_L2)
    have ha_f : a = false := by simpa [hk₁_notL1] using ha.symm
    have hb_t : b = true := by
      cases hc : M.card with
      | zero => omega
      | succ k => rw [hc, List.replicate_succ] at hb; simpa using hb.symm
    rw [ha_f, hb_t]; decide
  have hbR : ∀ a b, (mergeLabels L₁ L₂ ++ List.replicate M.card true).getLast? = some a →
      (mergeLabels R₁ R₂).head? = some b → a ≠ b := by
    intro a b ha hb
    have hrep_ne : List.replicate M.card true ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_replicate, List.length_nil] at hlen
      omega
    rw [List.getLast?_append_of_ne_nil _ hrep_ne] at ha
    have ha_t : a = true := by
      have hmem : a ∈ List.replicate M.card true := List.mem_of_getLast? ha
      exact List.eq_of_mem_replicate hmem
    have hR_ne : (R₁ ∪ R₂).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [mergeLabels, hne] at hb
    obtain ⟨k₂, hk₂_R2, hk₂_min⟩ := hR_min hR_ne
    have hhead_sort : ((R₁ ∪ R₂).sort (· ≤ ·)).head? = some k₂ :=
      sort_head?_of_min (Finset.mem_union_right _ hk₂_R2) hk₂_min
    rw [mergeLabels, List.head?_map, hhead_sort] at hb
    have hk₂_notR1 : k₂ ∉ R₁ := fun h =>
      Finset.disjoint_left.mp hdisj (hS1 ▸ Finset.mem_union_right _ h)
        (hS2 ▸ Finset.mem_union_right _ hk₂_R2)
    have hb_f : b = false := by simpa [hk₂_notR1] using hb.symm
    rw [ha_t, hb_f]; decide
  rw [hml, runLengths_append_of_boundary hbR, runLengths_append_of_boundary hbL,
    runLengths_replicate true hM_pos]

/-- Mapping both key sets by a strictly monotone function preserves `mergeLabels`. -/
theorem mergeLabels_image_strictMono {β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (A B : Finset α) :
    mergeLabels (A.image f) (B.image f) = mergeLabels A B := by
  have hsort : (A.image f ∪ B.image f).sort (· ≤ ·) = ((A ∪ B).sort (· ≤ ·)).map f := by
    refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_sort _) ?_ fun y => ?_
    · exact (pairwise_lt_sort (A ∪ B)).map f fun _ _ h => hf h
    · simp only [Finset.mem_sort, Finset.mem_union, Finset.mem_image, List.mem_map]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨a, Or.inl ha, rfl⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, ha | ha, rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
  rw [mergeLabels, mergeLabels, hsort, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp [Finset.mem_image, hf.injective.eq_iff]

theorem natLog_le_logb_succ (m : ℕ) :
    (Nat.log 2 (m + 1) : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 (m + 1) ≤ (m : ℝ) + 1 := by
    have h := Nat.pow_log_le_self 2 (show m + 1 ≠ 0 by omega)
    exact_mod_cast h
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1

theorem one_le_logb_succ {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) := by
  have h2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((m : ℝ) + 1) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

end MergeLabels

/-! ### Algorithm 2 (`algo: seqmerge`), `lem: seqmerge`, and `lem: seqmergesort` -/

section SeqMergesort

variable {α : Type*}

/-- Inner loop of Algorithm 2 (`algo: seqmerge`, `main.tex:613-641`): peels maximal contiguous runs
from `T₁` and `T₂` into accumulator `acc`, returning `(mergedTree, runSizes, totalSteps)`. -/
def seqMergeLoop [LinearOrder α] (acc T₁ T₂ : NEFinger α) : NEFinger α × List ℕ × ℕ :=
  if T₁.size = 0 then
    if T₂.size = 0 then (acc, [], 0)
    else
      let res := acc.join T₂
      (res.1, [T₂.size], res.2)
  else if T₂.size = 0 then
    let res := acc.join T₁
    (res.1, [T₁.size], res.2)
  else
    match T₁.minKey?, T₂.minKey? with
    | some k₁, some k₂ =>
        if k₂ < k₁ then
          let sp := T₂.split k₁
          let t := sp.1; let T₂' := sp.2.2.1; let w_sp := sp.2.2.2
          if T₂'.size < T₂.size then
            let j := acc.join t
            let recRes := seqMergeLoop j.1 T₁ T₂'
            (recRes.1, t.size :: recRes.2.1, w_sp + j.2 + recRes.2.2)
          else (acc, [], 0)
        else
          let sp := T₁.split k₂
          let t := sp.1; let T₁' := sp.2.2.1; let w_sp := sp.2.2.2
          if T₁'.size < T₁.size then
            let j := acc.join t
            let recRes := seqMergeLoop j.1 T₁' T₂
            (recRes.1, t.size :: recRes.2.1, w_sp + j.2 + recRes.2.2)
          else (acc, [], 0)
    | _, _ => (acc, [], 0)
termination_by T₁.size + T₂.size

/-- Algorithm 2 (`algo: seqmerge`, `main.tex:613-641`): sequential finger-tree merge of two
disjoint rank-0 heterogeneous finger search trees `T₁` and `T₂`. -/
def seqMerge [LinearOrder α] (T₁ T₂ : NEFinger α) : NEFinger α × List ℕ × ℕ :=
  seqMergeLoop NEFinger.empty T₁ T₂

private theorem lem_seqmerge_aux [LinearOrder α] (N : ℕ) :
    ∀ (acc T₁ T₂ : NEFinger α),
      T₁.size + T₂.size ≤ N →
      acc.ValidAt 0 → T₁.ValidAt 0 → T₂.ValidAt 0 →
      Disjoint (elements T₁.toBinaryTree) (elements T₂.toBinaryTree) →
      (∀ x ∈ elements acc.toBinaryTree, ∀ y ∈ elements T₁.toBinaryTree, x < y) →
      (∀ x ∈ elements acc.toBinaryTree, ∀ y ∈ elements T₂.toBinaryTree, x < y) →
      let res := seqMergeLoop acc T₁ T₂
      res.1.ValidAt 0 ∧
      elements res.1.toBinaryTree =
        elements acc.toBinaryTree ∪ elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree ∧
      res.2.1 = runLengths (mergeLabels (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) ∧
      (res.2.2 : ℝ) + 2 * (res.1.phi : ℝ) ≤
        2 * (acc.phi : ℝ) + 2 * (T₁.phi : ℝ) + 2 * (T₂.phi : ℝ) +
          76 * (res.2.1.map fun r : ℕ => Real.logb 2 ((r : ℝ) + 1)).sum := by
  induction N with
  | zero =>
    intro acc T₁ T₂ hN hacc h1 h2 _ _ _
    have h10 : T₁.size = 0 := by omega
    have h20 : T₂.size = 0 := by omega
    have he1 : elements T₁.toBinaryTree = ∅ := (h1.size_eq_zero_iff).mp h10
    have he2 : elements T₂.toBinaryTree = ∅ := (h2.size_eq_zero_iff).mp h20
    have hloop : seqMergeLoop acc T₁ T₂ = (acc, [], 0) := by
      rw [seqMergeLoop]; simp [h10, h20]
    dsimp only; rw [hloop]; dsimp only
    refine ⟨hacc, by simp [he1, he2], by simp [he1, he2, mergeLabels], ?_⟩
    simp only [Nat.cast_zero, zero_add, List.map_nil, List.sum_nil, mul_zero, add_zero]
    have : (0 : ℝ) ≤ (T₁.phi : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (T₂.phi : ℝ) := Nat.cast_nonneg _
    linarith
  | succ N ih =>
    intro acc T₁ T₂ hN hacc h1 h2 hdisj hacc1 hacc2
    by_cases h10 : T₁.size = 0
    · have he1 : elements T₁.toBinaryTree = ∅ := (h1.size_eq_zero_iff).mp h10
      by_cases h20 : T₂.size = 0
      · have he2 : elements T₂.toBinaryTree = ∅ := (h2.size_eq_zero_iff).mp h20
        have hloop : seqMergeLoop acc T₁ T₂ = (acc, [], 0) := by
          rw [seqMergeLoop]; simp [h10, h20]
        dsimp only; rw [hloop]; dsimp only
        refine ⟨hacc, by simp [he1, he2], by simp [he1, he2, mergeLabels], ?_⟩
        simp only [Nat.cast_zero, zero_add, List.map_nil, List.sum_nil, mul_zero, add_zero]
        have : (0 : ℝ) ≤ (T₁.phi : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ (T₂.phi : ℝ) := Nat.cast_nonneg _
        linarith
      · have h2pos : 1 ≤ T₂.size := by omega
        obtain ⟨hjv, hjin, _, hjphi, _, _, _, _, _⟩ := NEFinger.join_spec hacc h2 hacc2
        have hel : elements (acc.join T₂).1.toBinaryTree =
            elements acc.toBinaryTree ∪ elements T₂.toBinaryTree := by
          ext x; simp only [← mem_inOrder, hjin, List.mem_append, Finset.mem_union]
        have hlog1 : (Nat.log 2 (min acc.size T₂.size + 1) : ℝ) ≤
            Real.logb 2 ((T₂.size : ℝ) + 1) := by
          have hle : Nat.log 2 (min acc.size T₂.size + 1) ≤ Nat.log 2 (T₂.size + 1) :=
            Nat.log_mono_right (Nat.add_le_add_right (min_le_right _ _) 1)
          exact (Nat.cast_le.mpr hle).trans (natLog_le_logb_succ T₂.size)
        have h1log : (1 : ℝ) ≤ Real.logb 2 ((T₂.size : ℝ) + 1) := one_le_logb_succ h2pos
        have hloop : seqMergeLoop acc T₁ T₂ = ((acc.join T₂).1, [T₂.size], (acc.join T₂).2) := by
          rw [seqMergeLoop]; simp [h10, h20]
        dsimp only; rw [hloop]; dsimp only
        refine ⟨hjv, by simp [hel, he1], ?_, ?_⟩
        · rw [he1, mergeLabels_empty_left, h2.card_elements, runLengths_replicate false h2pos]
        · have hjr : ((acc.join T₂).2 : ℝ) + 2 * ((acc.join T₂).1.phi : ℝ) ≤
              2 * (acc.phi : ℝ) + 2 * (T₂.phi : ℝ) + 52 +
                (Nat.log 2 (min acc.size T₂.size + 1) : ℝ) := by exact_mod_cast hjphi
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hT1phi : (0 : ℝ) ≤ (T₁.phi : ℝ) := Nat.cast_nonneg _
          linarith
    · by_cases h20 : T₂.size = 0
      · have he2 : elements T₂.toBinaryTree = ∅ := (h2.size_eq_zero_iff).mp h20
        have h1pos : 1 ≤ T₁.size := by omega
        obtain ⟨hjv, hjin, _, hjphi, _, _, _, _, _⟩ := NEFinger.join_spec hacc h1 hacc1
        have hel : elements (acc.join T₁).1.toBinaryTree =
            elements acc.toBinaryTree ∪ elements T₁.toBinaryTree := by
          ext x; simp only [← mem_inOrder, hjin, List.mem_append, Finset.mem_union]
        have hlog1 : (Nat.log 2 (min acc.size T₁.size + 1) : ℝ) ≤
            Real.logb 2 ((T₁.size : ℝ) + 1) := by
          have hle : Nat.log 2 (min acc.size T₁.size + 1) ≤ Nat.log 2 (T₁.size + 1) :=
            Nat.log_mono_right (Nat.add_le_add_right (min_le_right _ _) 1)
          exact (Nat.cast_le.mpr hle).trans (natLog_le_logb_succ T₁.size)
        have h1log : (1 : ℝ) ≤ Real.logb 2 ((T₁.size : ℝ) + 1) := one_le_logb_succ h1pos
        have hloop : seqMergeLoop acc T₁ T₂ = ((acc.join T₁).1, [T₁.size], (acc.join T₁).2) := by
          rw [seqMergeLoop]; simp [h10, h20]
        dsimp only; rw [hloop]; dsimp only
        refine ⟨hjv, by simp [hel, he2], ?_, ?_⟩
        · rw [he2, mergeLabels_empty_right, h1.card_elements, runLengths_replicate true h1pos]
        · have hjr : ((acc.join T₁).2 : ℝ) + 2 * ((acc.join T₁).1.phi : ℝ) ≤
              2 * (acc.phi : ℝ) + 2 * (T₁.phi : ℝ) + 52 +
                (Nat.log 2 (min acc.size T₁.size + 1) : ℝ) := by exact_mod_cast hjphi
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hT2phi : (0 : ℝ) ≤ (T₂.phi : ℝ) := Nat.cast_nonneg _
          linarith
      · obtain ⟨k₁, hk1_eq, _, _, hk1_mem, hk1_min⟩ := T₁.minKey?_spec h1 (by omega)
        obtain ⟨k₂, hk2_eq, _, _, hk2_mem, hk2_min⟩ := T₂.minKey?_spec h2 (by omega)
        have hk1_ne_k2 : k₁ ≠ k₂ := fun heq =>
          Finset.disjoint_left.mp hdisj hk1_mem (heq ▸ hk2_mem)
        by_cases hlt : k₂ < k₁
        · have hk1_not2 : k₁ ∉ elements T₂.toBinaryTree := Finset.disjoint_left.mp hdisj hk1_mem
          obtain ⟨_, htv, hT2'v, hsp_in, ht_lt, hT2'_gt, _, hsp_phi, _, _, _, _, _⟩ :=
            T₂.split_disjoint_spec h2 hk1_not2
          set t := (T₂.split k₁).1
          set T₂' := (T₂.split k₁).2.2.1
          set w_sp := (T₂.split k₁).2.2.2
          have hel2 : elements T₂.toBinaryTree =
              elements t.toBinaryTree ∪ elements T₂'.toBinaryTree := by
            ext x; simp only [← mem_inOrder, hsp_in, List.mem_append, Finset.mem_union]
          have hdisj_t : Disjoint (elements t.toBinaryTree) (elements T₂'.toBinaryTree) :=
            Finset.disjoint_left.mpr fun x hxt hx2 =>
              lt_asymm (ht_lt x hxt) (hT2'_gt x hx2)
          have hsz2 : t.size + T₂'.size = T₂.size := by
            rw [← htv.card_elements, ← hT2'v.card_elements, ← h2.card_elements, hel2,
              Finset.card_union_of_disjoint hdisj_t]
          have hk2_in_t : k₂ ∈ elements t.toBinaryTree := by
            rcases Finset.mem_union.mp (hel2 ▸ hk2_mem) with h | h
            · exact h
            · exact (lt_asymm hlt (hT2'_gt k₂ h)).elim
          have ht_pos : 1 ≤ t.size := by
            rw [← htv.card_elements]; exact Finset.card_pos.mpr ⟨k₂, hk2_in_t⟩
          have hdec : T₂'.size < T₂.size := by omega
          have hacc_t : ∀ x ∈ elements acc.toBinaryTree, ∀ y ∈ elements t.toBinaryTree, x < y :=
            fun x hx y hy => hacc2 x hx y (hel2 ▸ Finset.mem_union_left _ hy)
          obtain ⟨hjv, hjin, _, hjphi, _, _, _, _, _⟩ := NEFinger.join_spec hacc htv hacc_t
          set j := acc.join t
          have hel_j : elements j.1.toBinaryTree =
              elements acc.toBinaryTree ∪ elements t.toBinaryTree := by
            ext x; simp only [← mem_inOrder, hjin, List.mem_append, Finset.mem_union]
          have hdisj' : Disjoint (elements T₁.toBinaryTree) (elements T₂'.toBinaryTree) :=
            Finset.disjoint_right.mpr fun y hy =>
              Finset.disjoint_right.mp hdisj (hel2 ▸ Finset.mem_union_right _ hy)
          have hj1 : ∀ x ∈ elements j.1.toBinaryTree, ∀ y ∈ elements T₁.toBinaryTree, x < y := by
            intro x hx y hy
            rcases Finset.mem_union.mp (hel_j ▸ hx) with hxa | hxt
            · exact hacc1 x hxa y hy
            · exact lt_of_lt_of_le (ht_lt x hxt) (hk1_min y hy)
          have hj2 : ∀ x ∈ elements j.1.toBinaryTree, ∀ y ∈ elements T₂'.toBinaryTree, x < y := by
            intro x hx y hy
            rcases Finset.mem_union.mp (hel_j ▸ hx) with hxa | hxt
            · exact hacc2 x hxa y (hel2 ▸ Finset.mem_union_right _ hy)
            · exact lt_trans (ht_lt x hxt) (hT2'_gt y hy)
          obtain ⟨hrec_v, hrec_el, hrec_runs, hrec_phi⟩ :=
            ih j.1 T₁ T₂' (by omega) hjv h1 hT2'v hdisj' hj1 hj2
          have hloop : seqMergeLoop acc T₁ T₂ =
              ((seqMergeLoop j.1 T₁ T₂').1, t.size :: (seqMergeLoop j.1 T₁ T₂').2.1,
                w_sp + j.2 + (seqMergeLoop j.1 T₁ T₂').2.2) := by
            rw [seqMergeLoop]
            simp [h10, h20, hk1_eq, hk2_eq, hlt, t, T₂', w_sp, hdec, j]
          have hpeel := mergeLabels_peel_right hdisj hk1_mem hk1_min hel2 ⟨k₂, hk2_in_t⟩
            ht_lt hT2'_gt
          have hlog_sp : (Nat.log 2 (min t.size T₂'.size + 1) : ℝ) ≤
              Real.logb 2 ((t.size : ℝ) + 1) :=
            (Nat.cast_le.mpr (Nat.log_mono_right (Nat.add_le_add_right (min_le_left _ _) 1))).trans
              (natLog_le_logb_succ t.size)
          have hlog_j : (Nat.log 2 (min acc.size t.size + 1) : ℝ) ≤
              Real.logb 2 ((t.size : ℝ) + 1) :=
            (Nat.cast_le.mpr (Nat.log_mono_right (Nat.add_le_add_right (min_le_right _ _) 1))).trans
              (natLog_le_logb_succ t.size)
          have h1log : (1 : ℝ) ≤ Real.logb 2 ((t.size : ℝ) + 1) := one_le_logb_succ ht_pos
          dsimp only; rw [hloop]; dsimp only
          refine ⟨hrec_v, ?_, by rw [hpeel, htv.card_elements, hrec_runs], ?_⟩
          · rw [hrec_el, hel_j, hel2]; ext x; simp only [Finset.mem_union]; tauto
          · have hsp_r : (w_sp : ℝ) + 2 * (t.phi : ℝ) + 2 * (T₂'.phi : ℝ) ≤
                2 * (T₂.phi : ℝ) + 6 * (Nat.log 2 (min t.size T₂'.size + 1) : ℝ) + 17 := by
              exact_mod_cast hsp_phi
            have hj_r : (j.2 : ℝ) + 2 * (j.1.phi : ℝ) ≤
                2 * (acc.phi : ℝ) + 2 * (t.phi : ℝ) + 52 +
                  (Nat.log 2 (min acc.size t.size + 1) : ℝ) := by exact_mod_cast hjphi
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            linarith
        · have hgt : k₁ < k₂ := lt_of_le_of_ne (le_of_not_gt hlt) hk1_ne_k2
          have hk2_not1 : k₂ ∉ elements T₁.toBinaryTree := Finset.disjoint_right.mp hdisj hk2_mem
          obtain ⟨_, htv, hT1'v, hsp_in, ht_lt, hT1'_gt, _, hsp_phi, _, _, _, _, _⟩ :=
            T₁.split_disjoint_spec h1 hk2_not1
          set t := (T₁.split k₂).1
          set T₁' := (T₁.split k₂).2.2.1
          set w_sp := (T₁.split k₂).2.2.2
          have hel1 : elements T₁.toBinaryTree =
              elements t.toBinaryTree ∪ elements T₁'.toBinaryTree := by
            ext x; simp only [← mem_inOrder, hsp_in, List.mem_append, Finset.mem_union]
          have hdisj_t : Disjoint (elements t.toBinaryTree) (elements T₁'.toBinaryTree) :=
            Finset.disjoint_left.mpr fun x hxt hx1 =>
              lt_asymm (ht_lt x hxt) (hT1'_gt x hx1)
          have hsz1 : t.size + T₁'.size = T₁.size := by
            rw [← htv.card_elements, ← hT1'v.card_elements, ← h1.card_elements, hel1,
              Finset.card_union_of_disjoint hdisj_t]
          have hk1_in_t : k₁ ∈ elements t.toBinaryTree := by
            rcases Finset.mem_union.mp (hel1 ▸ hk1_mem) with h | h
            · exact h
            · exact (lt_asymm hgt (hT1'_gt k₁ h)).elim
          have ht_pos : 1 ≤ t.size := by
            rw [← htv.card_elements]; exact Finset.card_pos.mpr ⟨k₁, hk1_in_t⟩
          have hdec : T₁'.size < T₁.size := by omega
          have hacc_t : ∀ x ∈ elements acc.toBinaryTree, ∀ y ∈ elements t.toBinaryTree, x < y :=
            fun x hx y hy => hacc1 x hx y (hel1 ▸ Finset.mem_union_left _ hy)
          obtain ⟨hjv, hjin, _, hjphi, _, _, _, _, _⟩ := NEFinger.join_spec hacc htv hacc_t
          set j := acc.join t
          have hel_j : elements j.1.toBinaryTree =
              elements acc.toBinaryTree ∪ elements t.toBinaryTree := by
            ext x; simp only [← mem_inOrder, hjin, List.mem_append, Finset.mem_union]
          have hdisj' : Disjoint (elements T₁'.toBinaryTree) (elements T₂.toBinaryTree) :=
            Finset.disjoint_left.mpr fun x hx =>
              Finset.disjoint_left.mp hdisj (hel1 ▸ Finset.mem_union_right _ hx)
          have hj1 : ∀ x ∈ elements j.1.toBinaryTree, ∀ y ∈ elements T₁'.toBinaryTree, x < y := by
            intro x hx y hy
            rcases Finset.mem_union.mp (hel_j ▸ hx) with hxa | hxt
            · exact hacc1 x hxa y (hel1 ▸ Finset.mem_union_right _ hy)
            · exact lt_trans (ht_lt x hxt) (hT1'_gt y hy)
          have hj2 : ∀ x ∈ elements j.1.toBinaryTree, ∀ y ∈ elements T₂.toBinaryTree, x < y := by
            intro x hx y hy
            rcases Finset.mem_union.mp (hel_j ▸ hx) with hxa | hxt
            · exact hacc2 x hxa y hy
            · exact lt_of_lt_of_le (ht_lt x hxt) (hk2_min y hy)
          obtain ⟨hrec_v, hrec_el, hrec_runs, hrec_phi⟩ :=
            ih j.1 T₁' T₂ (by omega) hjv hT1'v h2 hdisj' hj1 hj2
          have hloop : seqMergeLoop acc T₁ T₂ =
              ((seqMergeLoop j.1 T₁' T₂).1, t.size :: (seqMergeLoop j.1 T₁' T₂).2.1,
                w_sp + j.2 + (seqMergeLoop j.1 T₁' T₂).2.2) := by
            rw [seqMergeLoop]
            simp [h10, h20, hk1_eq, hk2_eq, hlt, t, T₁', w_sp, hdec, j]
          have hpeel := mergeLabels_peel_left hdisj hk2_mem hk2_min hel1 ⟨k₁, hk1_in_t⟩
            ht_lt hT1'_gt
          have hlog_sp : (Nat.log 2 (min t.size T₁'.size + 1) : ℝ) ≤
              Real.logb 2 ((t.size : ℝ) + 1) :=
            (Nat.cast_le.mpr (Nat.log_mono_right (Nat.add_le_add_right (min_le_left _ _) 1))).trans
              (natLog_le_logb_succ t.size)
          have hlog_j : (Nat.log 2 (min acc.size t.size + 1) : ℝ) ≤
              Real.logb 2 ((t.size : ℝ) + 1) :=
            (Nat.cast_le.mpr (Nat.log_mono_right (Nat.add_le_add_right (min_le_right _ _) 1))).trans
              (natLog_le_logb_succ t.size)
          have h1log : (1 : ℝ) ≤ Real.logb 2 ((t.size : ℝ) + 1) := one_le_logb_succ ht_pos
          dsimp only; rw [hloop]; dsimp only
          refine ⟨hrec_v, ?_, by rw [hpeel, htv.card_elements, hrec_runs], ?_⟩
          · rw [hrec_el, hel_j, hel1]; ext x; simp only [Finset.mem_union]; tauto
          · have hsp_r : (w_sp : ℝ) + 2 * (t.phi : ℝ) + 2 * (T₁'.phi : ℝ) ≤
                2 * (T₁.phi : ℝ) + 6 * (Nat.log 2 (min t.size T₁'.size + 1) : ℝ) + 17 := by
              exact_mod_cast hsp_phi
            have hj_r : (j.2 : ℝ) + 2 * (j.1.phi : ℝ) ≤
                2 * (acc.phi : ℝ) + 2 * (t.phi : ℝ) + 52 +
                  (Nat.log 2 (min acc.size t.size + 1) : ℝ) := by exact_mod_cast hjphi
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            linarith

/-- Lemma `lem: seqmerge` (`main.tex:643-658`): Algorithm 2 (`seqMerge`) is correct, produces a
valid heterogeneous finger search tree containing `elements T₁ ∪ elements T₂`, breaks `T₁` and `T₂`
into the exact minimal runs `runLengths (mergeLabels (elements T₁) (elements T₂))`, and runs in
amortized time `w + 2 Φ_out ≤ 2 Φ₁ + 2 Φ₂ + 76 * ∑ lg(|t_i| + 1)`. -/
theorem lem_seqmerge [LinearOrder α] {T₁ T₂ : NEFinger α}
    (h1 : T₁.ValidAt 0) (h2 : T₂.ValidAt 0)
    (hdisj : Disjoint (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) :
    let res := seqMerge T₁ T₂
    res.1.ValidAt 0 ∧
    elements res.1.toBinaryTree = elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree ∧
    inOrder res.1.toBinaryTree = (elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree).sort
      (· ≤ ·) ∧
    res.2.1 = runLengths (mergeLabels (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) ∧
    (res.2.2 : ℝ) + 2 * (res.1.phi : ℝ) ≤
      2 * (T₁.phi : ℝ) + 2 * (T₂.phi : ℝ) +
        76 * libCost (mergeLabels (elements T₁.toBinaryTree) (elements T₂.toBinaryTree)) := by
  have haux := lem_seqmerge_aux (T₁.size + T₂.size) NEFinger.empty T₁ T₂ le_rfl
    NEFinger.empty_validAt h1 h2 hdisj
    (by simp [NEFinger.empty_toBinaryTree, elements])
    (by simp [NEFinger.empty_toBinaryTree, elements])
  dsimp only [seqMerge] at haux ⊢
  obtain ⟨hv, hel, hruns, hphi⟩ := haux
  have hel' : elements (seqMergeLoop NEFinger.empty T₁ T₂).1.toBinaryTree =
      elements T₁.toBinaryTree ∪ elements T₂.toBinaryTree := by
    simpa [NEFinger.empty_toBinaryTree, elements] using hel
  refine ⟨hv, hel', by rw [inOrder_eq_sort_elements hv.ordered, hel'], hruns, ?_⟩
  rw [libCost_of_runLengths hruns.symm]
  simpa using hphi

/-- Bottom-up sequential adaptive mergesort driven by Algorithm 2 along a static binary tree. -/
def seqMergesortTree [LinearOrder α] : StaticTree α → NEFinger α × ℕ
  | .leaf a => (NEFinger.singleton a, 0)
  | .node l r =>
      let (tl, wl) := seqMergesortTree l
      let (tr, wr) := seqMergesortTree r
      let m := seqMerge tl tr
      (m.1, wl + wr + m.2.2)

theorem seqMergesortTree_spec [LinearOrder α] (t : StaticTree α) (hnd : t.leaves.Nodup) :
    let res := seqMergesortTree t
    res.1.ValidAt 0 ∧
    elements res.1.toBinaryTree = t.leafSet ∧
    (res.2 : ℝ) + 2 * (res.1.phi : ℝ) ≤ 76 * libTree t := by
  induction t with
  | leaf a =>
    refine ⟨NEFinger.singleton_validAt a, ?_, ?_⟩
    · simp [seqMergesortTree, elements]
    · simp [seqMergesortTree]
  | node l r ihl ihr =>
    simp only [StaticTree.leaves_node, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj_list⟩ := hnd
    obtain ⟨hlv, hlel, hlphi⟩ := ihl hndl
    obtain ⟨hrv, hrel, hrphi⟩ := ihr hndr
    have hdisj : Disjoint (elements (seqMergesortTree l).1.toBinaryTree)
        (elements (seqMergesortTree r).1.toBinaryTree) := by
      rw [hlel, hrel]
      exact Finset.disjoint_left.mpr fun x hxl hxr =>
        hdisj_list x (List.mem_toFinset.mp hxl) x (List.mem_toFinset.mp hxr) rfl
    obtain ⟨hmv, hmel, _, _, hmphi⟩ := lem_seqmerge hlv hrv hdisj
    simp only [seqMergesortTree]
    refine ⟨hmv, by rw [hmel, hlel, hrel, StaticTree.leafSet_node], ?_⟩
    rw [hlel, hrel, mergeLabels_eq_vertexLabels] at hmphi
    simp only [libTree_node, libVertex_eq_libCost, Nat.cast_add]
    linarith

/-- Sequential adaptive mergesort (`lem: seqmergesort`) applied to a permutation `π` of `n ≥ 1`
keys via `staticTreeOfPerm hn π`. -/
def seqMergesort {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) : NEFinger (Fin n) × ℕ :=
  seqMergesortTree (staticTreeOfPerm hn π)

/-- Lemma `lem: seqmergesort` (`main.tex:662-676`): when Algorithm 2 is used as the merge step of
mergesort, it sorts any permutation `π` of `n ≥ 1` keys in `≤ 76 * lib π` steps. -/
theorem lem_seqmergesort {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    let res := seqMergesort hn π
    res.1.ValidAt 0 ∧
    inOrder res.1.toBinaryTree = List.finRange n ∧
    (res.2 : ℝ) ≤ 76 * lib π := by
  obtain ⟨hv, hel, hphi⟩ :=
    seqMergesortTree_spec (staticTreeOfPerm hn π) (nodup_leaves_staticTreeOfPerm hn π)
  have huniv : (staticTreeOfPerm hn π).leafSet = Finset.univ := by
    ext x
    simp only [StaticTree.mem_leafSet, leaves_staticTreeOfPerm, List.mem_ofFn,
      Finset.mem_univ, iff_true]
    exact ⟨π.symm x, π.apply_symm_apply x⟩
  have hsorted : inOrder (seqMergesort hn π).1.toBinaryTree = List.finRange n := by
    refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_inOrder hv.ordered)
      (List.pairwise_lt_finRange n) fun x => ?_
    rw [mem_inOrder, show (seqMergesort hn π).1 = (seqMergesortTree (staticTreeOfPerm hn π)).1
      from rfl, hel, huniv]
    simp [List.mem_finRange]
  refine ⟨hv, hsorted, ?_⟩
  have hlib : lib π = libTree (staticTreeOfPerm hn π) := lib_eq_libTree hn π
  have hphi_nn : (0 : ℝ) ≤ ((seqMergesort hn π).1.phi : ℝ) := Nat.cast_nonneg _
  dsimp only [seqMergesort] at hphi_nn ⊢
  linarith

end SeqMergesort

end Papers.arxiv_2110_11836

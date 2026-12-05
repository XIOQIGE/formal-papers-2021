module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fufa Beyene, Roberto Mantaci, "Merging-Free
   Partitions and Run-Sorted Permutations", arXiv:2101.07081, https://arxiv.org/abs/2101.07081.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07081.Basic

/-!
# The Flattening Bijection and Concrete Examples

This module establishes the bijection between merging-free set partitions of `Fin n` and
run-sorted permutations of `Fin n` induced by `flattenPartition` and `unflattenPartition`, shows
that flattening preserves the number of blocks and runs, and verifies the concrete examples of
canonical forms, left-to-right maxima, right-to-left minima, and run-sorted permutations from
Fufa Beyene and Roberto Mantaci, *Merging-Free Partitions and Run-Sorted Permutations*
(`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.flattenPartition_isRunSorted`,
  `Papers.arxiv_2101_07081.unflattenPartition_isMergingFree`,
  `Papers.arxiv_2101_07081.unflattenPartition_flattenPartition`, and
  `Papers.arxiv_2101_07081.flattenPartition_unflattenPartition`: mutual inverse properties of
  flattening and unflattening between merging-free partitions and run-sorted permutations.
* `Papers.arxiv_2101_07081.mergingFreeEquivRunSorted` and
  `Papers.arxiv_2101_07081.card_mergingFree_eq_card_runSorted`: the flattening bijection and
  equality of cardinalities.
* `Papers.arxiv_2101_07081.runCount_flattenPartition_of_isMergingFree` and
  `Papers.arxiv_2101_07081.card_parts_unflattenPartition_of_isRunSorted`: preservation of
  block count and run count.
* `Papers.arxiv_2101_07081.examplePartition138`, `Papers.arxiv_2101_07081.exampleRGF9`,
  `Papers.arxiv_2101_07081.examplePartition14`, and
  `Papers.arxiv_2101_07081.examplePerm152693847`: concrete verified examples.

## Source correspondence

* Section 1.1 (`MFPRSP.tex`, lines 128–164, `arXiv:2101.07081v2`): Remark 10 and Examples 4, 6,
  and 12.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

private lemma pairwise_lt_sort {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  refine lt_of_le_of_ne ((List.pairwise_iff_getElem.1 (S.pairwise_sort (· ≤ ·))) i j hi hj hij)
    fun heq => Nat.ne_of_lt hij <| congrArg Fin.val <|
      (List.nodup_iff_injective_getElem.1 (S.sort_nodup (· ≤ ·)))
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq

private lemma eq_of_pairwise_lt_iff {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact (List.not_mem_nil ((hmem b).2 List.mem_cons_self)).elim
  | cons a as ih =>
    cases l₂ with
    | nil => exact (List.not_mem_nil ((hmem a).1 List.mem_cons_self)).elim
    | cons b bs =>
      rcases List.pairwise_cons.1 h₁ with ⟨ha_lt, has⟩
      rcases List.pairwise_cons.1 h₂ with ⟨hb_lt, hbs⟩
      have hab : a = b := by
        rcases List.mem_cons.1 ((hmem a).1 List.mem_cons_self) with rfl | habs
        · rfl
        · rcases List.mem_cons.1 ((hmem b).2 List.mem_cons_self) with rfl | hbas
          · rfl
          · exact (lt_asymm (hb_lt a habs) (ha_lt b hbas)).elim
      subst hab; congr 1
      refine ih has hbs fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · exact (List.mem_cons.1 ((hmem x).1 (List.mem_cons_of_mem a hx))).resolve_left
          fun h => lt_irrefl x (h ▸ ha_lt x hx)
      · exact (List.mem_cons.1 ((hmem x).2 (List.mem_cons_of_mem a hx))).resolve_left
          fun h => lt_irrefl x (h ▸ hb_lt x hx)

private lemma sort_eq_of_pairwise_lt {n : ℕ} (S : Finset (Fin n)) (L : List (Fin n))
    (hL : L.Pairwise (· < ·)) (hmem : ∀ x, x ∈ S ↔ x ∈ L) : S.sort (· ≤ ·) = L :=
  eq_of_pairwise_lt_iff (pairwise_lt_sort S) hL fun x => (mem_sort (· ≤ ·)).trans (hmem x)

private lemma getElem_zero_sort_eq_min' {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    (S.sort (· ≤ ·))[0]'(by rw [length_sort]; exact hS.card_pos) = S.min' hS := by
  have hlen : 0 < (S.sort (· ≤ ·)).length := by rw [length_sort]; exact hS.card_pos
  refine le_antisymm (le_min' S _ _ fun y hy => ?_)
    (min'_le S _ ((mem_sort (· ≤ ·)).1 (List.getElem_mem hlen)))
  rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hy) with ⟨q, hq, rfl⟩
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · exact le_rfl
  · exact le_of_lt ((List.pairwise_iff_getElem.1 (pairwise_lt_sort S)) 0 q hlen hq hqpos)

private lemma getElem_last_sort_eq_max' {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    (S.sort (· ≤ ·))[#S - 1]'(by rw [length_sort]; exact Nat.sub_lt hS.card_pos Nat.one_pos) =
      S.max' hS := by
  have hlast : #S - 1 < (S.sort (· ≤ ·)).length := by
    rw [length_sort]; exact Nat.sub_lt hS.card_pos Nat.one_pos
  refine le_antisymm (le_max' S _ ((mem_sort (· ≤ ·)).1 (List.getElem_mem hlast)))
    (max'_le S _ _ fun y hy => ?_)
  rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hy) with ⟨q, hq, rfl⟩
  have hq_card : q < #S := by simpa [length_sort] using hq
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hq_card) with hqe | hqlt
  · simp [hqe]
  · exact le_of_lt ((List.pairwise_iff_getElem.1 (pairwise_lt_sort S)) q (#S - 1) hq hlast hqlt)

private lemma partMin_eq_of_mem_blockMins {n : ℕ} {P : SetPartition n} {m : Fin n}
    (hm : m ∈ blockMins P) : (P.part m).min' (P.part_nonempty.2 (mem_univ m)) = m := by
  rw [mem_blockMins_iff] at hm
  exact le_antisymm (min'_le _ _ (P.mem_part_self.2 (mem_univ m)))
    (le_min' _ _ _ fun y hy => hm y hy)

private def blockStart {α : Type*} (L : List (List α)) (r : ℕ) : ℕ :=
  ((L.take r).map List.length).sum

private lemma blockStart_zero {α : Type*} (L : List (List α)) : blockStart L 0 = 0 := by
  simp [blockStart]

private lemma blockStart_succ {α : Type*} (L : List (List α)) {r : ℕ} (hr : r < L.length) :
    blockStart L (r + 1) = blockStart L r + L[r].length := by
  induction L generalizing r with
  | nil => simp at hr
  | cons l ls ih =>
    cases r with
    | zero => simp [blockStart]
    | succ r =>
      have := ih (Nat.lt_of_succ_lt_succ hr)
      simp only [blockStart, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ] at this ⊢; omega

private lemma blockStart_length {α : Type*} (L : List (List α)) :
    blockStart L L.length = L.flatten.length := by simp [blockStart, List.length_flatten]

private lemma blockStart_mono {α : Type*} (L : List (List α)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    blockStart L r₁ ≤ blockStart L r₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < L.length
    · rw [blockStart_succ L hm]; exact le_trans ih (Nat.le_add_right _ _)
    · have hge : L.length ≤ m := Nat.le_of_not_lt hm
      simpa [blockStart, List.take_of_length_le (Nat.le_succ_of_le hge),
        List.take_of_length_le hge] using ih

private lemma blockStart_strictMono {α : Type*} {L : List (List α)}
    (hne : ∀ l ∈ L, 0 < l.length) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (h2 : r₂ ≤ L.length) :
    blockStart L r₁ < blockStart L r₂ := by
  have hr₁ : r₁ < L.length := lt_of_lt_of_le h12 h2
  refine lt_of_lt_of_le ?_ (blockStart_mono L (Nat.succ_le_of_lt h12))
  rw [blockStart_succ L hr₁]; exact Nat.lt_add_of_pos_right (hne L[r₁] (List.getElem_mem hr₁))

private lemma getElem_append_mid {α : Type*} (u v w : List α) {q : ℕ} (hq : q < v.length) :
    (u ++ (v ++ w))[u.length + q]'(by simp; omega) = v[q] := by
  rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp [List.getElem_append_left hq]

private lemma getElem_flatten_blockStart {α : Type*} (L : List (List α)) {r q : ℕ}
    (hr : r < L.length) (hq : q < L[r].length) :
    (L.flatten)[blockStart L r + q]'(by
      have h1 : blockStart L (r + 1) ≤ L.flatten.length := by
        rw [← blockStart_length L]; exact blockStart_mono L (Nat.succ_le_of_lt hr)
      rw [blockStart_succ L hr] at h1; omega) = L[r][q] := by
  have hflat : L.flatten = (L.take r).flatten ++ (L[r] ++ (L.drop (r + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop r L, List.drop_eq_getElem_cons hr]
    rw [List.flatten_append, List.flatten_cons]
  have hlen_u : (L.take r).flatten.length = blockStart L r := by simp [blockStart]
  simpa [hflat, hlen_u] using getElem_append_mid (L.take r).flatten L[r] (L.drop (r + 1)).flatten hq

private lemma exists_blockStart_of_lt_length_flatten {α : Type*} (L : List (List α)) {i : ℕ}
    (hi : i < L.flatten.length) :
    ∃ r : ℕ, ∃ hr : r < L.length, ∃ q : ℕ, q < L[r].length ∧ i = blockStart L r + q := by
  induction L generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    by_cases hil : i < l.length
    · exact ⟨0, Nat.zero_lt_succ _, i, hil, by simp [blockStart]⟩
    · have hi' : i - l.length < ls.flatten.length := by
        rw [List.flatten_cons, List.length_append] at hi; omega
      rcases ih hi' with ⟨r', hr', q, hq, hi_eq⟩
      refine ⟨r' + 1, Nat.succ_lt_succ hr', q, hq, ?_⟩
      simp only [blockStart, List.take_succ_cons, List.map_cons, List.sum_cons] at hi_eq ⊢; omega

private def sortedWordBlocks {n : ℕ} (P : SetPartition n) : List (List (Fin n)) :=
  ((blockMins P).sort (· ≤ ·)).map fun m => (P.part m).sort (· ≤ ·)

private lemma flattenWord_eq_sortedWordBlocks {n : ℕ} (P : SetPartition n) :
    flattenWord P = (sortedWordBlocks P).flatten := by
  rw [flattenWord_def, sortedBlocks_def, sortedWordBlocks]; simp [Function.comp_def]

private lemma length_sortedWordBlocks {n : ℕ} (P : SetPartition n) :
    (sortedWordBlocks P).length = #P.parts := by simp [sortedWordBlocks, card_blockMins]

private lemma sortedWordBlocks_pos {n : ℕ} (P : SetPartition n) :
    ∀ l ∈ sortedWordBlocks P, 0 < l.length := by
  rintro l hl; rcases List.mem_map.1 hl with ⟨m, _, rfl⟩
  rw [length_sort]; exact (P.part_nonempty.2 (mem_univ m)).card_pos

private lemma length_flatten_sortedWordBlocks {n : ℕ} (P : SetPartition n) :
    (sortedWordBlocks P).flatten.length = n := by
  rw [← flattenWord_eq_sortedWordBlocks, length_flattenWord]

private lemma blockStart_lt_n {n : ℕ} (P : SetPartition n) {r : ℕ}
    (hr : r < (sortedWordBlocks P).length) : blockStart (sortedWordBlocks P) r < n :=
  calc blockStart (sortedWordBlocks P) r
      < blockStart (sortedWordBlocks P) (sortedWordBlocks P).length :=
        blockStart_strictMono (sortedWordBlocks_pos P) hr le_rfl
    _ = (sortedWordBlocks P).flatten.length := blockStart_length _
    _ = n := length_flatten_sortedWordBlocks P

private lemma flattenPartition_getElem_blockStart {n : ℕ} (P : SetPartition n)
    {r q : ℕ} (hr : r < (sortedWordBlocks P).length) (hq : q < (sortedWordBlocks P)[r].length)
    {hbound : blockStart (sortedWordBlocks P) r + q < n} :
    flattenPartition P ⟨blockStart (sortedWordBlocks P) r + q, hbound⟩ =
      ((P.part (((blockMins P).sort (· ≤ ·))[r]'(by simpa [sortedWordBlocks] using hr))).sort
        (· ≤ ·))[q]'(by simpa [sortedWordBlocks] using hq) := by
  rw [flattenPartition_apply]
  have h1 : (flattenWord P)[blockStart (sortedWordBlocks P) r + q]'(by
      rw [length_flattenWord]; exact hbound) = (sortedWordBlocks P)[r][q] := by
    simpa [flattenWord_eq_sortedWordBlocks] using
      getElem_flatten_blockStart (sortedWordBlocks P) hr hq
  exact h1.trans (by simp [sortedWordBlocks])

private lemma adjacent_blockMins_lt_max {n : ℕ} {P : SetPartition n} (hP : IsMergingFree P)
    {r : ℕ} (hr1 : r + 1 < ((blockMins P).sort (· ≤ ·)).length) :
    ((blockMins P).sort (· ≤ ·))[r + 1] <
      (P.part ((blockMins P).sort (· ≤ ·))[r]).max' (P.part_nonempty.2 (mem_univ _)) := by
  set M := (blockMins P).sort (· ≤ ·)
  have hr : r < M.length := Nat.lt_of_succ_lt hr1
  have hlt := (List.pairwise_iff_getElem.1 (pairwise_lt_sort (blockMins P)))
    r (r + 1) hr hr1 (Nat.lt_succ_self r)
  refine isMergingFree_iff.1 hP M[r] ((mem_sort (· ≤ ·)).1 (List.getElem_mem hr))
    M[r + 1] ((mem_sort (· ≤ ·)).1 (List.getElem_mem hr1)) hlt fun m hm => ?_
  rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hm) with ⟨q, hq, rfl⟩
  by_cases hqr : q ≤ r
  · left; rcases eq_or_lt_of_le hqr with rfl | hqlt
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.1 (pairwise_lt_sort _)) q r hq hr hqlt)
  · right; rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_le hqr)) with hqe | hrqlt
    · subst hqe; exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.1 (pairwise_lt_sort _)) (r + 1) q hr1 hq hrqlt)

private lemma flattenPartition_blockStart_eq {n : ℕ} (P : SetPartition n) {r : ℕ}
    (hr : r < (sortedWordBlocks P).length) :
    flattenPartition P ⟨blockStart (sortedWordBlocks P) r, blockStart_lt_n P hr⟩ =
      ((blockMins P).sort (· ≤ ·))[r]'(by simpa [sortedWordBlocks] using hr) := by
  have hr_M : r < ((blockMins P).sort (· ≤ ·)).length := by simpa [sortedWordBlocks] using hr
  have hlen : 0 < (sortedWordBlocks P)[r].length := sortedWordBlocks_pos P _ (List.getElem_mem hr)
  have hidx : (⟨blockStart (sortedWordBlocks P) r, blockStart_lt_n P hr⟩ : Fin n) =
      ⟨blockStart (sortedWordBlocks P) r + 0, by simpa using blockStart_lt_n P hr⟩ :=
    Fin.ext (by simp)
  rw [hidx, flattenPartition_getElem_blockStart P hr hlen, getElem_zero_sort_eq_min']
  exact partMin_eq_of_mem_blockMins ((mem_sort (· ≤ ·)).1 (List.getElem_mem hr_M))

private lemma mem_runStarts_flattenPartition_iff {n : ℕ} {P : SetPartition n}
    (hP : IsMergingFree P) (i : Fin n) :
    i ∈ runStarts (flattenPartition P) ↔
      ∃ r : ℕ, r < (sortedWordBlocks P).length ∧ i.1 = blockStart (sortedWordBlocks P) r := by
  have hi_len : i.1 < (sortedWordBlocks P).flatten.length := by
    rw [length_flatten_sortedWordBlocks]; exact i.2
  rcases exists_blockStart_of_lt_length_flatten (sortedWordBlocks P) hi_len with
    ⟨r, hr, q, hq, hi_eq⟩
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · simp only [Nat.add_zero] at hi_eq
    refine ⟨fun _ => ⟨r, hr, hi_eq⟩, fun _ => ?_⟩
    rw [mem_runStarts_iff]; intro hpos
    rcases r with _ | r'
    · exfalso; rw [hi_eq, blockStart_zero] at hpos; exact Nat.not_lt_zero 0 hpos
    · have hr' : r' < (sortedWordBlocks P).length := Nat.lt_of_succ_lt hr
      have hr_M : r' + 1 < ((blockMins P).sort (· ≤ ·)).length := by
        simpa [sortedWordBlocks] using hr
      set m' := ((blockMins P).sort (· ≤ ·))[r']'(by simpa [sortedWordBlocks] using hr')
      have hlen_r' : 0 < (sortedWordBlocks P)[r'].length :=
        sortedWordBlocks_pos P _ (List.getElem_mem hr')
      have hprev_eq : i.1 - 1 =
          blockStart (sortedWordBlocks P) r' + ((sortedWordBlocks P)[r'].length - 1) := by
        rw [hi_eq, blockStart_succ (sortedWordBlocks P) hr']; omega
      have hq_last : (sortedWordBlocks P)[r'].length - 1 < (sortedWordBlocks P)[r'].length :=
        Nat.sub_lt hlen_r' Nat.one_pos
      have hprev_val : flattenPartition P ⟨i.1 - 1, by omega⟩ =
          (P.part m').max' (P.part_nonempty.2 (mem_univ _)) := by
        have hidx : (⟨i.1 - 1, by omega⟩ : Fin n) =
            ⟨blockStart (sortedWordBlocks P) r' + ((sortedWordBlocks P)[r'].length - 1),
              by omega⟩ := Fin.ext hprev_eq
        have hlen_card : (sortedWordBlocks P)[r'].length = #(P.part m') := by
          simp [sortedWordBlocks, m']
        rw [hidx, flattenPartition_getElem_blockStart P hr' hq_last]
        simpa [hlen_card, m'] using
          getElem_last_sort_eq_max' (P.part m') (P.part_nonempty.2 (mem_univ _))
      have hi_fin : i = ⟨blockStart (sortedWordBlocks P) (r' + 1), blockStart_lt_n P hr⟩ :=
        Fin.ext hi_eq
      rw [hprev_val, hi_fin, flattenPartition_blockStart_eq P hr]
      exact adjacent_blockMins_lt_max hP hr_M
  · have hnot_rhs : ¬ ∃ r' : ℕ, r' < (sortedWordBlocks P).length ∧
        i.1 = blockStart (sortedWordBlocks P) r' := by
      rintro ⟨r', _, hi_r'⟩
      by_cases hle : r' ≤ r
      · have hmono := blockStart_mono (sortedWordBlocks P) hle; omega
      · have hmono := blockStart_mono (sortedWordBlocks P)
          (Nat.succ_le_of_lt (Nat.lt_of_not_le hle))
        rw [blockStart_succ (sortedWordBlocks P) hr] at hmono; omega
    have hnot_lhs : i ∉ runStarts (flattenPartition P) := by
      rw [mem_runStarts_iff]; intro hall
      have hgt := hall (by omega)
      have hq1 : q - 1 < (sortedWordBlocks P)[r].length := by omega
      have hidx1 : (⟨i.1 - 1, by omega⟩ : Fin n) =
          ⟨blockStart (sortedWordBlocks P) r + (q - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : i = ⟨blockStart (sortedWordBlocks P) r + q, by omega⟩ := Fin.ext hi_eq
      rw [hidx1, flattenPartition_getElem_blockStart P hr hq1,
        hidx2, flattenPartition_getElem_blockStart P hr hq] at hgt
      have hq_sort : q < ((P.part (((blockMins P).sort (· ≤ ·))[r]'(by
          simpa [sortedWordBlocks] using hr))).sort (· ≤ ·)).length := by
        simpa [sortedWordBlocks] using hq
      exact lt_asymm ((List.pairwise_iff_getElem.1 (pairwise_lt_sort _))
        (q - 1) q (by omega) hq_sort (Nat.sub_lt hqpos Nat.one_pos)) hgt
    exact ⟨fun h => (hnot_lhs h).elim, fun h => (hnot_rhs h).elim⟩

/-- Flattening a merging-free set partition produces a run-sorted permutation. -/
theorem flattenPartition_isRunSorted {n : ℕ} {P : SetPartition n} (hP : IsMergingFree P) :
    IsRunSorted (flattenPartition P) := by
  rw [isRunSorted_iff]; intro i hi j hj hij
  rcases (mem_runStarts_flattenPartition_iff hP i).1 hi with ⟨r₁, hr₁, hi_eq⟩
  rcases (mem_runStarts_flattenPartition_iff hP j).1 hj with ⟨r₂, hr₂, hj_eq⟩
  have hr_lt : r₁ < r₂ := by
    by_contra hge
    have hle := blockStart_mono (sortedWordBlocks P) (Nat.le_of_not_lt hge)
    have hij_val : i.1 < j.1 := hij; omega
  have hi_fin : i = ⟨blockStart (sortedWordBlocks P) r₁, blockStart_lt_n P hr₁⟩ := Fin.ext hi_eq
  have hj_fin : j = ⟨blockStart (sortedWordBlocks P) r₂, blockStart_lt_n P hr₂⟩ := Fin.ext hj_eq
  rw [hi_fin, hj_fin, flattenPartition_blockStart_eq P hr₁, flattenPartition_blockStart_eq P hr₂]
  exact (List.pairwise_iff_getElem.1 (pairwise_lt_sort (blockMins P))) r₁ r₂
    (by simpa [sortedWordBlocks] using hr₁) (by simpa [sortedWordBlocks] using hr₂) hr_lt

/-- The run count of `flattenPartition P` equals `#P.parts` when `P` is merging-free. -/
theorem runCount_flattenPartition_of_isMergingFree {n : ℕ} {P : SetPartition n}
    (hP : IsMergingFree P) : runCount (flattenPartition P) = #P.parts := by
  rw [runCount_def]
  let f : Fin (sortedWordBlocks P).length → Fin n :=
    fun r => ⟨blockStart (sortedWordBlocks P) r.1, blockStart_lt_n P r.2⟩
  have himg : runStarts (flattenPartition P) = univ.image f := by
    ext i; simp only [mem_image, mem_univ, true_and, mem_runStarts_flattenPartition_iff hP]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, Fin.ext h.symm⟩,
      fun ⟨r, hr⟩ => ⟨r.1, r.2, by simp [← hr, f]⟩⟩
  have hinj : Function.Injective f := fun r₁ r₂ heq => by
    have hval := congrArg Fin.val heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Nat.ne_of_lt (blockStart_strictMono (sortedWordBlocks_pos P) hlt (le_of_lt r₂.2)) hval
    · exact Nat.ne_of_gt (blockStart_strictMono (sortedWordBlocks_pos P) hgt (le_of_lt r₁.2)) hval
  rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin, length_sortedWordBlocks]

private def runBlock {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) : Finset (Fin n) :=
  univ.filter fun x => ∃ i : Fin n, π i = x ∧ s ≤ i ∧ ∀ t ∈ runStarts π, s < t → i < t

private lemma parts_unflattenPartition {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (unflattenPartition π).parts = (runStarts π).image (runBlock π) := by
  rw [unflattenPartition_def, Finpartition.ofExistsUnique_parts, unflattenBlocks_def]; rfl

/-- Unflattening the flattened permutation of a merging-free partition recovers the partition. -/
theorem unflattenPartition_flattenPartition {n : ℕ} {P : SetPartition n}
    (hP : IsMergingFree P) : unflattenPartition (flattenPartition P) = P := by
  have hLM : (sortedWordBlocks P).length = ((blockMins P).sort (· ≤ ·)).length := by
    simp [sortedWordBlocks]
  apply Finpartition.ext; rw [parts_unflattenPartition]
  have hblock : ∀ (r : ℕ) (hr : r < (sortedWordBlocks P).length),
      runBlock (flattenPartition P) ⟨blockStart (sortedWordBlocks P) r, blockStart_lt_n P hr⟩ =
        P.part (((blockMins P).sort (· ≤ ·))[r]'(hLM ▸ hr)) := by
    intro r hr; ext x; simp only [runBlock, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl, hsi, hit⟩
      have hi_upper : i.1 < blockStart (sortedWordBlocks P) (r + 1) := by
        by_cases hr1 : r + 1 < (sortedWordBlocks P).length
        · let s_next : Fin n := ⟨blockStart (sortedWordBlocks P) (r + 1), blockStart_lt_n P hr1⟩
          exact hit s_next ((mem_runStarts_flattenPartition_iff hP s_next).2 ⟨r + 1, hr1, rfl⟩)
            (blockStart_strictMono (sortedWordBlocks_pos P) (Nat.lt_succ_self r) (le_of_lt hr1))
        · have hge : (sortedWordBlocks P).length = r + 1 := by omega
          rw [← hge, blockStart_length, length_flatten_sortedWordBlocks]; exact i.2
      rw [blockStart_succ (sortedWordBlocks P) hr] at hi_upper
      have hsi_val : blockStart (sortedWordBlocks P) r ≤ i.1 := hsi
      have hq : i.1 - blockStart (sortedWordBlocks P) r < (sortedWordBlocks P)[r].length := by
        omega
      have hi_eq : i =
          ⟨blockStart (sortedWordBlocks P) r + (i.1 - blockStart (sortedWordBlocks P) r),
            by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, flattenPartition_getElem_blockStart P hr hq]
      exact (mem_sort (· ≤ ·)).1 (List.getElem_mem (by simpa [sortedWordBlocks] using hq))
    · intro hx
      rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hx) with ⟨q, hq_sort, rfl⟩
      have hq : q < (sortedWordBlocks P)[r].length := by simpa [sortedWordBlocks] using hq_sort
      have hi_lt : blockStart (sortedWordBlocks P) r + q < n := by
        have h1 : blockStart (sortedWordBlocks P) (r + 1) ≤ n := calc
          blockStart (sortedWordBlocks P) (r + 1)
            ≤ blockStart (sortedWordBlocks P) (sortedWordBlocks P).length :=
              blockStart_mono _ (Nat.succ_le_of_lt hr)
          _ = (sortedWordBlocks P).flatten.length := blockStart_length _
          _ = n := length_flatten_sortedWordBlocks P
        rw [blockStart_succ (sortedWordBlocks P) hr] at h1; omega
      refine ⟨⟨blockStart (sortedWordBlocks P) r + q, hi_lt⟩,
        flattenPartition_getElem_blockStart P hr hq, Nat.le_add_right _ _, fun t ht hst => ?_⟩
      rcases (mem_runStarts_flattenPartition_iff hP t).1 ht with ⟨r', _, ht_eq⟩
      have hst_val : blockStart (sortedWordBlocks P) r < t.1 := hst
      have hrr' : r + 1 ≤ r' := by
        by_contra hnot
        have hmono := blockStart_mono (sortedWordBlocks P) (by omega : r' ≤ r); omega
      have hmono := blockStart_mono (sortedWordBlocks P) hrr'
      rw [blockStart_succ (sortedWordBlocks P) hr] at hmono
      change blockStart (sortedWordBlocks P) r + q < t.1; omega
  ext B
  simp only [mem_image, ← mem_sortedBlocks_iff, sortedBlocks_def, List.mem_map, mem_sort]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (mem_runStarts_flattenPartition_iff hP s).1 hs with ⟨r, hr, hs_eq⟩
    have hs_fin : s = ⟨blockStart (sortedWordBlocks P) r, blockStart_lt_n P hr⟩ := Fin.ext hs_eq
    rw [hs_fin, hblock r hr]
    exact ⟨_, (mem_sort (· ≤ ·)).1 (List.getElem_mem (hLM ▸ hr)), rfl⟩
  · rintro ⟨m, hm, rfl⟩
    rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hm) with ⟨r, hr_M, rfl⟩
    have hr : r < (sortedWordBlocks P).length := hLM.symm ▸ hr_M
    exact ⟨⟨blockStart (sortedWordBlocks P) r, blockStart_lt_n P hr⟩,
      (mem_runStarts_flattenPartition_iff hP _).2 ⟨r, hr, rfl⟩, hblock r hr⟩

private lemma pred_lt_of_notMem_runStarts {n : ℕ} (π : Equiv.Perm (Fin n)) {j : Fin n}
    (hj_not : j ∉ runStarts π) : ∃ hpos : 0 < j.1, π ⟨j.1 - 1, by omega⟩ < π j := by
  rw [mem_runStarts_iff] at hj_not; push Not at hj_not
  rcases hj_not with ⟨hpos, hle⟩
  refine ⟨hpos, lt_of_le_of_ne hle fun heq => ?_⟩
  have hval := congrArg Fin.val (π.injective heq); dsimp at hval; omega

private lemma apply_lt_apply_of_no_runStart {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hno : ∀ k : Fin n, i < k → k ≤ j → k ∉ runStarts π) : π i < π j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + (d + 1) :=
    ⟨j.1 - i.1 - 1, by have : i.1 < j.1 := hij; omega⟩
  induction d generalizing j with
  | zero =>
    rcases pred_lt_of_notMem_runStarts π (hno j hij le_rfl) with ⟨_, hlt⟩
    simpa [Fin.ext (by dsimp; omega : i.1 = (⟨j.1 - 1, by omega⟩ : Fin n).1)] using hlt
  | succ d ih =>
    let j' : Fin n := ⟨i.1 + (d + 1), by omega⟩
    have hij' : i < j' := by change i.1 < i.1 + (d + 1); omega
    have hj'j : j' < j := by change i.1 + (d + 1) < j.1; omega
    have hlt1 := ih hij' (fun k hik hkj' => hno k hik (le_trans hkj' (le_of_lt hj'j))) rfl
    rcases pred_lt_of_notMem_runStarts π (hno j hij le_rfl) with ⟨_, hlt2⟩
    have hj'_eq : j' = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    exact lt_trans hlt1 (hj'_eq ▸ hlt2)

private lemma apply_mem_runBlock_self {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) :
    π s ∈ runBlock π s := by
  simp only [runBlock, mem_filter, mem_univ, true_and]; exact ⟨s, rfl, le_rfl, fun _ _ hst => hst⟩

private lemma le_of_mem_runBlock {n : ℕ} (π : Equiv.Perm (Fin n)) {s x : Fin n}
    (hx : x ∈ runBlock π s) : π s ≤ x := by
  simp only [runBlock, mem_filter, mem_univ, true_and] at hx
  rcases hx with ⟨i, rfl, hsi, hit⟩
  rcases eq_or_lt_of_le hsi with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (apply_lt_apply_of_no_runStart π hlt fun k hsk hki hk_mem =>
      not_lt_of_ge hki (hit k hk_mem hsk))

private lemma part_unflattenPartition_apply {n : ℕ} (π : Equiv.Perm (Fin n)) {s : Fin n}
    (hs : s ∈ runStarts π) : (unflattenPartition π).part (π s) = runBlock π s := by
  refine (unflattenPartition π).part_eq_of_mem ?_ (apply_mem_runBlock_self π s)
  rw [parts_unflattenPartition]; exact mem_image_of_mem _ hs

private lemma blockMins_unflattenPartition {n : ℕ} (π : Equiv.Perm (Fin n)) :
    blockMins (unflattenPartition π) = (runStarts π).image π := by
  set Q := unflattenPartition π
  ext m; simp only [mem_blockMins_iff, mem_image]
  refine ⟨fun hm => ?_, ?_⟩
  · have hpart_mem : Q.part m ∈ Q.parts := Q.part_mem.2 (mem_univ m)
    rw [parts_unflattenPartition, mem_image] at hpart_mem
    rcases hpart_mem with ⟨s, hs, hpart_eq⟩
    exact ⟨s, hs, le_antisymm (le_of_mem_runBlock π (hpart_eq ▸ Q.mem_part_self.2 (mem_univ m)))
      (hm (π s) (hpart_eq.symm ▸ apply_mem_runBlock_self π s))⟩
  · rintro ⟨s, hs, rfl⟩
    rw [part_unflattenPartition_apply π hs]; exact fun _ => le_of_mem_runBlock π

private lemma sort_blockMins_unflattenPartition {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) :
    (blockMins (unflattenPartition π)).sort (· ≤ ·) = ((runStarts π).sort (· ≤ ·)).map π := by
  refine eq_of_pairwise_lt_iff (pairwise_lt_sort _) ?_ fun x => by
    simp [blockMins_unflattenPartition]
  rw [List.pairwise_map]
  exact (pairwise_lt_sort (runStarts π)).imp_of_mem fun {a b} ha hb hab =>
    isRunSorted_iff.1 hπ a ((mem_sort (· ≤ ·)).1 ha) b ((mem_sort (· ≤ ·)).1 hb) hab

/-- Unflattening a run-sorted permutation produces a merging-free set partition. -/
theorem unflattenPartition_isMergingFree {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) : IsMergingFree (unflattenPartition π) := by
  set Q := unflattenPartition π
  rw [isMergingFree_iff]; intro m₁ hm₁ m₂ hm₂ hm12 hmed
  rw [blockMins_unflattenPartition, mem_image] at hm₁ hm₂
  rcases hm₁ with ⟨s₁, hs₁, rfl⟩; rcases hm₂ with ⟨s₂, hs₂, rfl⟩
  have hs12 : s₁ < s₂ := by
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
    · exact lt_irrefl _ hm12
    · exact lt_asymm hm12 (isRunSorted_iff.1 hπ s₂ hs₂ s₁ hs₁ hgt)
  have hno_between : ∀ t ∈ runStarts π, s₁ < t → s₂ ≤ t := fun t ht hs₁t => by
    by_contra hlt
    have h1 := isRunSorted_iff.1 hπ s₁ hs₁ t ht hs₁t
    have h2 := isRunSorted_iff.1 hπ t ht s₂ hs₂ (lt_of_not_ge hlt)
    have hpt : π t ∈ blockMins Q := by
      rw [blockMins_unflattenPartition]; exact mem_image_of_mem π ht
    exact (hmed (π t) hpt).elim (fun hle => not_lt_of_ge hle h1) (fun hle => not_lt_of_ge hle h2)
  have hs₂_pos : 0 < s₂.1 := lt_of_le_of_lt (Nat.zero_le s₁.1) hs12
  let i₀ : Fin n := ⟨s₂.1 - 1, by omega⟩
  have hi₀_in : π i₀ ∈ Q.part (π s₁) := by
    rw [part_unflattenPartition_apply π hs₁]; simp only [runBlock, mem_filter, mem_univ, true_and]
    refine ⟨i₀, rfl, ?_, fun t ht hs₁t => ?_⟩
    · have : s₁.1 < s₂.1 := hs12; change s₁.1 ≤ s₂.1 - 1; omega
    · have : s₂.1 ≤ t.1 := hno_between t ht hs₁t; change s₂.1 - 1 < t.1; omega
  exact lt_of_lt_of_le ((mem_runStarts_iff.1 hs₂) hs₂_pos) (le_max' _ _ hi₀_in)

/-- For a run-sorted permutation `π`, `#(unflattenPartition π).parts` equals `runCount π`. -/
theorem card_parts_unflattenPartition_of_isRunSorted {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) : #(unflattenPartition π).parts = runCount π := by
  rw [← card_blockMins, ← length_sort (r := (· ≤ ·)),
    sort_blockMins_unflattenPartition hπ, List.length_map, length_sort, ← runCount_def]

private def runChunk {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => s ≤ i ∧ ∀ t ∈ runStarts π, s < t → i < t

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij

private lemma sort_runBlock_eq_map_runChunk {n : ℕ} (π : Equiv.Perm (Fin n)) {s : Fin n} :
    (runBlock π s).sort (· ≤ ·) = (runChunk π s).map π := by
  refine eq_of_pairwise_lt_iff (pairwise_lt_sort _) ?_ fun x => ?_
  · rw [List.pairwise_map]
    refine ((pairwise_lt_finRange n).filter _).imp_of_mem fun {i j} hi hj hij => ?_
    simp only [runChunk, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi hj
    exact apply_lt_apply_of_no_runStart π hij fun k hik hkj hk_mem =>
      not_lt_of_ge hkj (hj.2 k hk_mem (lt_of_le_of_lt hi.1 hik))
  · simp only [mem_sort, runBlock, mem_filter, mem_univ, true_and, List.mem_map,
      runChunk, List.mem_filter, List.mem_finRange, decide_eq_true_eq]
    exact ⟨fun ⟨i, hpi, hsi, hit⟩ => ⟨i, ⟨hsi, hit⟩, hpi⟩,
      fun ⟨i, ⟨hsi, hit⟩, hpi⟩ => ⟨i, hpi, hsi, hit⟩⟩

private lemma flatten_map_runChunk {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (((runStarts π).sort (· ≤ ·)).map (runChunk π)).flatten = List.finRange n := by
  refine eq_of_pairwise_lt_iff ?_ (pairwise_lt_finRange n) fun i => ?_
  · rw [List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_map.1 hl with ⟨s, _, rfl⟩; exact (pairwise_lt_finRange n).filter _
    · rw [List.pairwise_map]
      refine (pairwise_lt_sort (runStarts π)).imp_of_mem fun {s₁ s₂} _ hs₂ hs12 a ha b hb => ?_
      simp only [runChunk, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at ha hb
      exact lt_of_lt_of_le (ha.2 s₂ ((mem_sort (· ≤ ·)).1 hs₂) hs12) hb.1
  · simp only [List.mem_flatten, List.mem_map, List.mem_finRange, iff_true]
    set S := {s ∈ runStarts π | s ≤ i}
    have hSne : S.Nonempty := ⟨⟨0, i.pos⟩, by
      simp only [S, mem_filter, mem_runStarts_iff]
      exact ⟨fun h => (Nat.not_lt_zero _ h).elim, Nat.zero_le _⟩⟩
    have hs₀_mem : S.max' hSne ∈ S := max'_mem S hSne
    simp only [S, mem_filter] at hs₀_mem
    refine ⟨runChunk π (S.max' hSne), ⟨S.max' hSne, (mem_sort (· ≤ ·)).2 hs₀_mem.1, rfl⟩, ?_⟩
    simp only [runChunk, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    refine ⟨hs₀_mem.2, fun t ht hst => ?_⟩
    by_contra hge
    exact not_lt_of_ge (le_max' S t (by simp [S, ht, le_of_not_gt hge])) hst

/-- Flattening the unflattened partition of a run-sorted permutation recovers the permutation. -/
theorem flattenPartition_unflattenPartition {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) : flattenPartition (unflattenPartition π) = π := by
  set Q := unflattenPartition π
  have hword : flattenWord Q = (List.finRange n).map π := by
    rw [flattenWord_def, sortedBlocks_def, sort_blockMins_unflattenPartition hπ]
    simp only [List.map_map, Function.comp_def]
    have hcongr : ((runStarts π).sort (· ≤ ·)).map (fun s => (Q.part (π s)).sort (· ≤ ·)) =
        ((runStarts π).sort (· ≤ ·)).map ((List.map π) ∘ runChunk π) := by
      refine List.map_congr_left fun s hs => ?_
      simp only [Function.comp_apply]
      rw [part_unflattenPartition_apply π ((mem_sort (· ≤ ·)).1 hs), sort_runBlock_eq_map_runChunk]
    rw [hcongr, ← List.map_map, ← List.map_flatten, flatten_map_runChunk]
  ext i
  have hget : flattenPartition Q i = ((List.finRange n).map π)[i.1]'(by simp [i.2]) := by
    rw [flattenPartition_apply]; simp [hword]
  rw [hget]; simp

/-- Equivalence between merging-free set partitions of `Fin n` and run-sorted permutations
of `Fin n`. -/
noncomputable def mergingFreeEquivRunSorted (n : ℕ) :
    {P : SetPartition n // IsMergingFree P} ≃ {π : Equiv.Perm (Fin n) // IsRunSorted π} where
  toFun P := ⟨flattenPartition P.1, flattenPartition_isRunSorted P.2⟩
  invFun π := ⟨unflattenPartition π.1, unflattenPartition_isMergingFree π.2⟩
  left_inv P := Subtype.ext (unflattenPartition_flattenPartition P.2)
  right_inv π := Subtype.ext (flattenPartition_unflattenPartition π.2)

@[simp] lemma mergingFreeEquivRunSorted_apply {n : ℕ}
    (P : {P : SetPartition n // IsMergingFree P}) :
    (mergingFreeEquivRunSorted n P).1 = flattenPartition P.1 := by simp [mergingFreeEquivRunSorted]

@[simp] lemma mergingFreeEquivRunSorted_symm_apply {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // IsRunSorted π}) :
    ((mergingFreeEquivRunSorted n).symm π).1 = unflattenPartition π.1 := by
  simp [mergingFreeEquivRunSorted]

/-- Merging-free set partitions of `Fin n` and run-sorted permutations of `Fin n` have equal
cardinality. -/
theorem card_mergingFree_eq_card_runSorted (n : ℕ) :
    Fintype.card {P : SetPartition n // IsMergingFree P} =
      Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π} :=
  Fintype.card_congr (mergingFreeEquivRunSorted n)

private lemma supIndep_of_four {a b c d : Finset (Fin 8)}
    (h12 : Disjoint a b) (h13 : Disjoint a c) (h14 : Disjoint a d)
    (h23 : Disjoint b c) (h24 : Disjoint b d) (h34 : Disjoint c d) :
    ({a, b, c, d} : Finset (Finset (Fin 8))).SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]; intro x hx y hy hxy
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | assumption | exact Disjoint.symm ‹_›

/-- The set partition `138/2/47/56` of `Fin 8` (0-indexed `{0, 2, 7} / {1} / {3, 6} / {4, 5}`). -/
def examplePartition138 : SetPartition 8 where
  parts := {{0, 2, 7}, {1}, {3, 6}, {4, 5}}
  supIndep := supIndep_of_four (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  sup_parts := by decide
  bot_notMem := by decide

private def part138 (i : Fin 8) : Finset (Fin 8) :=
  if i ∈ ({0, 2, 7} : Finset (Fin 8)) then {0, 2, 7} else if i = 1 then {1}
  else if i ∈ ({3, 6} : Finset (Fin 8)) then {3, 6} else {4, 5}

private lemma examplePartition138_part (i : Fin 8) : examplePartition138.part i = part138 i := by
  fin_cases i <;> apply examplePartition138.part_eq_of_mem <;> decide

private lemma blockMins_examplePartition138 : blockMins examplePartition138 = {0, 1, 3, 4} := by
  ext m; rw [mem_blockMins_iff, examplePartition138_part]; revert m; decide

/-- Ordered block representation of `examplePartition138`. -/
theorem sortedBlocks_examplePartition138 :
    sortedBlocks examplePartition138 = [{0, 2, 7}, {1}, {3, 6}, {4, 5}] := by
  have hsort : (blockMins examplePartition138).sort (· ≤ ·) = [0, 1, 3, 4] := by
    rw [blockMins_examplePartition138]; exact sort_eq_of_pairwise_lt _ _ (by decide) (by decide)
  rw [sortedBlocks_def, hsort]; simp only [List.map_cons, List.map_nil, examplePartition138_part]
  decide

/-- Canonical form of `examplePartition138` (`[0, 1, 0, 2, 3, 3, 2, 0]` in 0-indexed labels). -/
theorem canonicalForm_examplePartition138 :
    List.ofFn (canonicalForm examplePartition138) = [0, 1, 0, 2, 3, 3, 2, 0] := by
  have hmin : ∀ i : Fin 8,
      (examplePartition138.part i).min' (examplePartition138.part_nonempty.2 (mem_univ i)) =
        ([0, 1, 0, 3, 4, 4, 3, 0] : List (Fin 8))[i.1]'(by simp [i.2]) := fun i =>
    le_antisymm (min'_le _ _ (by rw [examplePartition138_part]; revert i; decide))
      (le_min' _ _ _ fun y hy => by rw [examplePartition138_part] at hy; revert i y hy; decide)
  have hcf : ∀ i : Fin 8, canonicalForm examplePartition138 i =
      ([0, 1, 0, 2, 3, 3, 2, 0] : List ℕ)[i.1]'(by simp [i.2]) := fun i => by
    rw [canonicalForm_def, blockMins_examplePartition138, hmin i]; revert i; decide
  ext k v; simp only [List.getElem?_ofFn]; by_cases hk : k < 8 <;> simp [hk, hcf]

/-- The restricted growth function `121132342` over `Fin 9` (`[0, 1, 0, 0, 2, 1, 2, 3, 1]`). -/
def exampleRGF9 (i : Fin 9) : ℕ := ([0, 1, 0, 0, 2, 1, 2, 3, 1] : List ℕ)[i.1]'(by simp [i.2])

/-- Verification that `exampleRGF9` satisfies the restricted growth condition. -/
theorem exampleRGF9_isRestrictedGrowth : IsRestrictedGrowth exampleRGF9 := by
  rw [isRestrictedGrowth_iff]; decide

/-- Strict left-to-right maxima of `exampleRGF9` (`{0, 1, 4, 7}` in `Fin 9`). -/
theorem lrMax_exampleRGF9 : lrMax exampleRGF9 = {0, 1, 4, 7} := by rw [lrMax_def]; decide

/-- Weak left-to-right maxima of `exampleRGF9` (`{0, 1, 4, 6, 7}` in `Fin 9`). -/
theorem weakLrMax_exampleRGF9 : weakLrMax exampleRGF9 = {0, 1, 4, 6, 7} := by
  rw [weakLrMax_def]; decide

/-- The set partition `14/258/37/6` of `Fin 8` (0-indexed `{0, 3} / {1, 4, 7} / {2, 6} / {5}`). -/
def examplePartition14 : SetPartition 8 where
  parts := {{0, 3}, {1, 4, 7}, {2, 6}, {5}}
  supIndep := supIndep_of_four (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  sup_parts := by decide
  bot_notMem := by decide

private def part14 (i : Fin 8) : Finset (Fin 8) :=
  if i ∈ ({0, 3} : Finset (Fin 8)) then {0, 3}
  else if i ∈ ({1, 4, 7} : Finset (Fin 8)) then {1, 4, 7}
  else if i ∈ ({2, 6} : Finset (Fin 8)) then {2, 6} else {5}

private lemma examplePartition14_part (i : Fin 8) : examplePartition14.part i = part14 i := by
  fin_cases i <;> apply examplePartition14.part_eq_of_mem <;> decide

/-- Ordered block representation of `examplePartition14`. -/
theorem sortedBlocks_examplePartition14 :
    sortedBlocks examplePartition14 = [{0, 3}, {1, 4, 7}, {2, 6}, {5}] := by
  have hbm : blockMins examplePartition14 = {0, 1, 2, 5} := by
    ext m; rw [mem_blockMins_iff, examplePartition14_part]; revert m; decide
  have hsort : (blockMins examplePartition14).sort (· ≤ ·) = [0, 1, 2, 5] := by
    rw [hbm]; exact sort_eq_of_pairwise_lt _ _ (by decide) (by decide)
  rw [sortedBlocks_def, hsort]; simp only [List.map_cons, List.map_nil, examplePartition14_part]
  decide

/-- The run-sorted permutation `152693847` of `Fin 9` (`[0, 4, 1, 5, 8, 2, 7, 3, 6]`). -/
def examplePerm152693847 : Equiv.Perm (Fin 9) where
  toFun i := ([0, 4, 1, 5, 8, 2, 7, 3, 6] : List (Fin 9))[i.1]'(by simp [i.2])
  invFun i := ([0, 2, 5, 7, 1, 3, 8, 6, 4] : List (Fin 9))[i.1]'(by simp [i.2])
  left_inv := by decide
  right_inv := by decide

/-- One-line word of `examplePerm152693847`. -/
theorem examplePerm152693847_oneLine :
    List.ofFn examplePerm152693847 = [0, 4, 1, 5, 8, 2, 7, 3, 6] := by decide

/-- Verification that `examplePerm152693847` is run-sorted. -/
theorem examplePerm152693847_isRunSorted : IsRunSorted examplePerm152693847 := by
  rw [isRunSorted_iff, runStarts_def]; decide

/-- Right-to-left minima of `examplePerm152693847` (`{0, 1, 2, 3, 6}` in `Fin 9`). -/
theorem rlMin_examplePerm152693847 : rlMin examplePerm152693847 = {0, 1, 2, 3, 6} := by
  rw [rlMin_def]; decide

/-- Rotating each sorted block of `examplePartition14` to place its minimum at the end,
flattening, shifting by `+1`, and prepending `0` produces `examplePerm152693847`. -/
theorem examplePartition14_to_examplePerm152693847 :
    (0 : Fin 9) :: (((sortedBlocks examplePartition14).map fun B =>
        (B.sort (· ≤ ·)).tail ++ (B.sort (· ≤ ·)).take 1).flatten.map Fin.succ) =
      List.ofFn examplePerm152693847 := by
  have hs0 : ({0, 3} : Finset (Fin 8)).sort (· ≤ ·) = [0, 3] :=
    sort_eq_of_pairwise_lt _ _ (by decide) (by decide)
  have hs1 : ({1, 4, 7} : Finset (Fin 8)).sort (· ≤ ·) = [1, 4, 7] :=
    sort_eq_of_pairwise_lt _ _ (by decide) (by decide)
  have hs2 : ({2, 6} : Finset (Fin 8)).sort (· ≤ ·) = [2, 6] :=
    sort_eq_of_pairwise_lt _ _ (by decide) (by decide)
  have hs3 : ({5} : Finset (Fin 8)).sort (· ≤ ·) = [5] :=
    sort_eq_of_pairwise_lt _ _ (by decide) (by decide)
  rw [sortedBlocks_examplePartition14, examplePerm152693847_oneLine]
  simp only [List.map_cons, List.map_nil, hs0, hs1, hs2, hs3]; decide

/-- Splitting `examplePerm152693847` after each right-to-left minimum, discarding `0`,
and shifting every remaining entry down by `1` recovers the blocks of `examplePartition14`. -/
theorem examplePerm152693847_rlMin_recovery :
    ((rlMin examplePerm152693847).erase 0).image (fun m => univ.filter fun x : Fin 8 =>
      ∃ j : Fin 9, examplePerm152693847 j = x.succ ∧ j ≤ examplePerm152693847.symm m ∧
        ∀ m' ∈ rlMin examplePerm152693847,
          examplePerm152693847.symm m' < examplePerm152693847.symm m →
          examplePerm152693847.symm m' < j) = examplePartition14.parts := by
  rw [rlMin_examplePerm152693847]; decide

end

end Papers.arxiv_2101_07081

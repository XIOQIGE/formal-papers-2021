module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.Words

/-!
# Canonical Second-Occurrence Renaming and Subword Splitting

This module formalizes the two word-level operations from Section 2 (lines 157–183) of
Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child
Networks"* (`arXiv:2110.03842v1`):

1. **First and second occurrence indices (`firstOccIdx`, `secondOccIdx`) and canonical renaming
   (`canonicalSecondOccRename`)**:
   - Given a word $\tilde{\omega} : \mathrm{List}\ \mathbb{N}$ of length $2m$ in which $m$ distinct
     letters each occur twice (`IsDoubleWord m w`), ranking the letters by the position of their
     second occurrence produces a canonical word $\omega \in \mathcal{C}_{m, 0}$, maps any
     $k$-element subset $\tilde{A}$ of letters to a $k$-element subset
     $A \subseteq \mathrm{Fin}\ m$, and orders $\tilde{A}$ by increasing second occurrence into an
     injective $k$-tuple.
   - Conversely, applying `canonicalSecondOccRename` to `l.map f` for any `l : CWord m 0` and
     injective `f : Fin m → ℕ` recovers `l` identically.
2. **Subword decomposition at second occurrences (`splitAtSecondOcc`)**:
   - Given $\omega \in \mathcal{C}_{m, 0}$ and $A \subseteq \mathrm{Fin}\ m$ with $|A| = k \le m$,
     splitting $\omega$ immediately before the second occurrence of each letter in
     $B = \mathrm{Finset.univ} \setminus A$ decomposes $\omega$ into $m + 1 - k$ subwords whose
     concatenation is $\omega$, where each subword $r \ge 1$ begins with the $r$-th element of $B$
     at its second occurrence in $\omega$.

## Main declarations

- `firstOccIdx`, `secondOccIdx`: indices of the first and second occurrences of a letter in a list.
- `IsDoubleWord`, `secondOccRank`, `canonicalSecondOccRename`,
  `isCWord_zero_canonicalSecondOccRename`, `canonicalSecondOccRename_map_of_isCWord`:
  canonical second-occurrence renaming into $\mathcal{C}_{m, 0}$ and its left-inverse property.
- `splitCutPos`, `splitSubword`, `flatMap_splitSubword`, `splitSubword_head_of_pos`:
  decomposition of $\omega \in \mathcal{C}_{m, 0}$ into $m + 1 - k$ subwords at the second
  occurrences of $B = \mathrm{Finset.univ} \setminus A$.

## Source correspondence

- `bij-OTCs.tex`: Section 2, forward renaming and $k$-tuple
  extraction (lines 157–168), inverse subword decomposition (lines 181–183).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function
open scoped Nat

/-! ### Section 1: First and Second Occurrence Indices in Lists -/

section OccIdx

variable {α : Type*} [DecidableEq α]

/-- Index of the first occurrence of `x` in `w` (`w.length` if `x ∉ w`). -/
def firstOccIdx (w : List α) (x : α) : ℕ :=
  (w.takeWhile (· ≠ x)).length

/-- Index of the second occurrence of `x` in `w`. -/
def secondOccIdx (w : List α) (x : α) : ℕ :=
  firstOccIdx w x + 1 + firstOccIdx (w.drop (firstOccIdx w x + 1)) x

/-- The prefix `w.take (firstOccIdx w x)` contains zero occurrences of `x`. -/
theorem count_take_firstOccIdx (w : List α) (x : α) :
    (w.take (firstOccIdx w x)).count x = 0 := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp [firstOccIdx]
    · have hidx : firstOccIdx (a :: t) x = firstOccIdx t x + 1 := by simp [firstOccIdx, hax]
      simp only [hidx, List.take_succ_cons, List.count_cons, beq_iff_eq, hax, ↓reduceIte, add_zero]
      exact ih

/-- If `1 ≤ w.count x`, then `firstOccIdx w x < w.length`. -/
theorem firstOccIdx_lt_length {w : List α} {x : α} (hx : 1 ≤ w.count x) :
    firstOccIdx w x < w.length := by
  by_contra hnot
  have htake : w.take (firstOccIdx w x) = w := List.take_of_length_le (not_lt.mp hnot)
  have h0 := count_take_firstOccIdx w x
  rw [htake] at h0; omega

/-- If `1 ≤ w.count x`, then `w[firstOccIdx w x] = x`. -/
theorem getElem_firstOccIdx {w : List α} {x : α} (hx : 1 ≤ w.count x) :
    w[firstOccIdx w x]'(firstOccIdx_lt_length hx) = x := by
  induction w with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp [firstOccIdx]
    · have ht : 1 ≤ t.count x := by
        simp only [List.count_cons, beq_iff_eq, hax, ↓reduceIte, add_zero] at hx
        exact hx
      have hidx : firstOccIdx (a :: t) x = firstOccIdx t x + 1 := by
        simp [firstOccIdx, hax]
      simp only [hidx, List.getElem_cons_succ]
      exact ih ht

/-- If `1 ≤ w.count x`, then `(w.take (firstOccIdx w x + 1)).count x = 1`. -/
theorem count_take_firstOccIdx_add_one {w : List α} {x : α} (hx : 1 ≤ w.count x) :
    (w.take (firstOccIdx w x + 1)).count x = 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem (firstOccIdx_lt_length hx),
    Option.toList_some, getElem_firstOccIdx hx, count_append_singleton_self,
    count_take_firstOccIdx]

/-- If `2 ≤ w.count x`, then `firstOccIdx w x < secondOccIdx w x`. -/
theorem firstOccIdx_lt_secondOccIdx {w : List α} {x : α} :
    firstOccIdx w x < secondOccIdx w x := by
  unfold secondOccIdx; omega

private lemma one_le_count_drop_firstOccIdx {w : List α} {x : α} (hx : 2 ≤ w.count x) :
    1 ≤ (w.drop (firstOccIdx w x + 1)).count x := by
  have hsplit : w = w.take (firstOccIdx w x + 1) ++ w.drop (firstOccIdx w x + 1) :=
    (List.take_append_drop _ _).symm
  have hcnt := congrArg (List.count x) hsplit
  rw [List.count_append, count_take_firstOccIdx_add_one (by omega)] at hcnt
  omega

/-- If `2 ≤ w.count x`, then `secondOccIdx w x < w.length`. -/
theorem secondOccIdx_lt_length {w : List α} {x : α} (hx : 2 ≤ w.count x) :
    secondOccIdx w x < w.length := by
  have hlt := firstOccIdx_lt_length (one_le_count_drop_firstOccIdx hx)
  rw [List.length_drop] at hlt
  unfold secondOccIdx; omega

/-- If `2 ≤ w.count x`, then `w[secondOccIdx w x] = x`. -/
theorem getElem_secondOccIdx {w : List α} {x : α} (hx : 2 ≤ w.count x) :
    w[secondOccIdx w x]'(secondOccIdx_lt_length hx) = x := by
  have hdrop_cnt := one_le_count_drop_firstOccIdx hx
  have hget : w[secondOccIdx w x]'(secondOccIdx_lt_length hx) =
      (w.drop (firstOccIdx w x + 1))[firstOccIdx (w.drop (firstOccIdx w x + 1)) x]'(
        firstOccIdx_lt_length hdrop_cnt) := by
    simp only [secondOccIdx, List.getElem_drop]
  rw [hget]
  exact getElem_firstOccIdx hdrop_cnt

/-- If `2 ≤ w.count x`, then `(w.take (secondOccIdx w x)).count x = 1`. -/
theorem count_take_secondOccIdx {w : List α} {x : α} (hx : 2 ≤ w.count x) :
    (w.take (secondOccIdx w x)).count x = 1 := by
  have htake_eq : w.take (secondOccIdx w x) =
      w.take (firstOccIdx w x + 1) ++
        (w.drop (firstOccIdx w x + 1)).take (firstOccIdx (w.drop (firstOccIdx w x + 1)) x) := by
    unfold secondOccIdx
    rw [List.take_add, List.take_drop]
  rw [htake_eq, List.count_append, count_take_firstOccIdx_add_one (by omega),
    count_take_firstOccIdx]

/-- If `2 ≤ w.count x`, then `(w.take (secondOccIdx w x + 1)).count x = 2`. -/
theorem count_take_secondOccIdx_add_one {w : List α} {x : α} (hx : 2 ≤ w.count x) :
    (w.take (secondOccIdx w x + 1)).count x = 2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem (secondOccIdx_lt_length hx),
    Option.toList_some, getElem_secondOccIdx hx, count_append_singleton_self,
    count_take_secondOccIdx hx]

/-- If `w.count x = 2`, every occurrence index `i` of `x` in `w` is either `firstOccIdx w x` or
`secondOccIdx w x`. -/
theorem eq_firstOccIdx_or_secondOccIdx_of_count_eq_two {w : List α} {x : α}
    (hx : w.count x = 2) {i : ℕ} (hi : i < w.length) (hwi : w[i] = x) :
    i = firstOccIdx w x ∨ i = secondOccIdx w x := by
  by_contra hnot
  push Not at hnot
  rcases lt_or_gt_of_ne hnot.1 with hlt1 | hgt1
  · have hmem : x ∈ w.take (firstOccIdx w x) :=
      List.mem_take_iff_getElem.mpr ⟨i, by omega, hwi⟩
    have hpos := List.count_pos_iff.mpr hmem
    rw [count_take_firstOccIdx] at hpos; omega
  · rcases lt_or_gt_of_ne hnot.2 with hlt2 | hgt2
    · have htake_le : (w.take (i + 1)).count x ≤ (w.take (secondOccIdx w x)).count x :=
        (List.take_prefix_take_left (l := w) (by omega)).count_le x
      have h1 : 1 ≤ (w.take (firstOccIdx w x + 1)).count x := by
        rw [count_take_firstOccIdx_add_one (by omega)]
      have hle1 : (w.take (firstOccIdx w x + 1)).count x ≤ (w.take i).count x :=
        (List.take_prefix_take_left (l := w) (by omega)).count_le x
      have htake_i1 : (w.take (i + 1)).count x = (w.take i).count x + 1 := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hwi,
          count_append_singleton_self]
      rw [count_take_secondOccIdx (by omega)] at htake_le; omega
    · have htake_le : (w.take (i + 1)).count x ≤ w.count x := (List.take_prefix _ _).count_le x
      have hle2 : (w.take (secondOccIdx w x + 1)).count x ≤ (w.take i).count x :=
        (List.take_prefix_take_left (l := w) (by omega)).count_le x
      have htake_i1 : (w.take (i + 1)).count x = (w.take i).count x + 1 := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hwi,
          count_append_singleton_self]
      rw [count_take_secondOccIdx_add_one (by omega)] at hle2; omega

/-- If `w.count x = 2`, then `2 ≤ (w.take k).count x ↔ secondOccIdx w x < k`. -/
theorem two_le_count_take_iff_secondOccIdx_lt {w : List α} {x : α} (hx : w.count x = 2)
    (k : ℕ) : 2 ≤ (w.take k).count x ↔ secondOccIdx w x < k := by
  constructor
  · intro h2
    by_contra hnot
    have hle := (List.take_prefix_take_left (l := w) (not_lt.mp hnot)).count_le x
    rw [count_take_secondOccIdx (by omega)] at hle; omega
  · intro hlt
    have hle := (List.take_prefix_take_left (l := w) hlt).count_le x
    rw [count_take_secondOccIdx_add_one (by omega)] at hle; exact hle

/-- Injective map preserves `firstOccIdx`. -/
theorem firstOccIdx_map {β : Type*} [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (w : List α) (x : α) : firstOccIdx (w.map f) (f x) = firstOccIdx w x := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp [firstOccIdx]
    · have hfax : f a ≠ f x := hf.ne hax
      unfold firstOccIdx at ih ⊢
      simp only [List.map_cons, List.takeWhile_cons, decide_eq_true_eq, hfax, hax, ne_eq,
        not_false_eq_true]
      exact congrArg (· + 1) ih

/-- Injective map preserves `secondOccIdx`. -/
theorem secondOccIdx_map {β : Type*} [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (w : List α) (x : α) : secondOccIdx (w.map f) (f x) = secondOccIdx w x := by
  unfold secondOccIdx
  rw [firstOccIdx_map f hf, ← List.map_drop, firstOccIdx_map f hf]

end OccIdx

/-! ### Section 2: Double Words and Canonical Order-of-Second-Occurrence Renaming -/

/-- A word `w : List ℕ` is a double word on `m` letters (`IsDoubleWord m w`) if `w.toFinset` has
cardinality `m` and every letter occurring in `w` occurs with multiplicity `2`. -/
def IsDoubleWord (m : ℕ) (w : List ℕ) : Prop :=
  w.toFinset.card = m ∧ ∀ x ∈ w, w.count x = 2

namespace IsDoubleWord

variable {m : ℕ} {w : List ℕ}

/-- Every letter in `w` has count `2`. -/
theorem count_eq_two (hw : IsDoubleWord m w) {x : ℕ} (hx : x ∈ w) : w.count x = 2 :=
  hw.2 x hx

/-- `w` has length `2 * m`. -/
theorem length_eq (hw : IsDoubleWord m w) : w.length = 2 * m := by
  have hsum : w.length = ∑ x ∈ w.toFinset, w.count x := by
    clear hw
    induction w with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, ih, List.toFinset_cons]
      by_cases hat : a ∈ t.toFinset
      · rw [Finset.insert_eq_of_mem hat, ← Finset.add_sum_erase _ _ hat,
          ← Finset.add_sum_erase _ _ hat]
        have hcongr : ∑ x ∈ t.toFinset.erase a, (a :: t).count x =
            ∑ x ∈ t.toFinset.erase a, t.count x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxa : a ≠ x := (Finset.ne_of_mem_erase hx).symm
          simp [hxa]
        rw [hcongr]
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte]
        omega
      · rw [Finset.sum_insert hat]
        have hcongr : ∑ x ∈ t.toFinset, (a :: t).count x = ∑ x ∈ t.toFinset, t.count x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxa : a ≠ x := fun h ↦ hat (h ▸ hx)
          simp [hxa]
        have hca : t.count a = 0 :=
          List.count_eq_zero.mpr fun h ↦ hat (List.mem_toFinset.mpr h)
        rw [hcongr]
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte]
        omega
  rw [hsum, Finset.sum_congr rfl fun x hx ↦ hw.count_eq_two (List.mem_toFinset.mp hx),
    Finset.sum_const, smul_eq_mul, hw.1, mul_comm]

/-- Distinct letters in `w` have distinct `secondOccIdx`. -/
theorem secondOccIdx_injOn (hw : IsDoubleWord m w) :
    Set.InjOn (secondOccIdx w) (w.toFinset : Set ℕ) := by
  intro x hx y hy heq
  have hx2 : 2 ≤ w.count x := by rw [hw.count_eq_two (List.mem_toFinset.mp hx)]
  have hy2 : 2 ≤ w.count y := by rw [hw.count_eq_two (List.mem_toFinset.mp hy)]
  have h1 := getElem_secondOccIdx hx2
  have h2 := getElem_secondOccIdx hy2
  simp only [heq] at h1
  exact h1.symm.trans h2

end IsDoubleWord

/-- Rank of `x` among the letters of `w` ordered by the index of their second occurrence. -/
def secondOccRank (w : List ℕ) (x : ℕ) : ℕ :=
  (w.toFinset.filter fun y ↦ secondOccIdx w y < secondOccIdx w x).card

/-- For `IsDoubleWord m w` and `x ∈ w`, `secondOccRank w x < m`. -/
theorem IsDoubleWord.secondOccRank_lt {m : ℕ} {w : List ℕ} (hw : IsDoubleWord m w)
    {x : ℕ} (hx : x ∈ w) : secondOccRank w x < m := by
  rw [secondOccRank, ← hw.1]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem := hsub (List.mem_toFinset.mpr hx)
  simp at hmem

/-- `secondOccRank w` is strictly monotone with respect to `secondOccIdx w` on `w.toFinset`. -/
theorem secondOccRank_lt_iff_secondOccIdx_lt {w : List ℕ} {x y : ℕ}
    (hx : x ∈ w) :
    secondOccRank w x < secondOccRank w y ↔ secondOccIdx w x < secondOccIdx w y := by
  constructor
  · intro hlt
    by_contra hnot
    have hsub : w.toFinset.filter (fun z ↦ secondOccIdx w z < secondOccIdx w y) ⊆
        w.toFinset.filter (fun z ↦ secondOccIdx w z < secondOccIdx w x) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 (not_lt.mp hnot)⟩
    have hle := Finset.card_le_card hsub
    change secondOccRank w y ≤ secondOccRank w x at hle
    omega
  · intro hlt
    refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hlt⟩
    · have := hsub (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hlt⟩); simp at this

/-- Canonical order-of-second-occurrence renaming of `w : List ℕ` (`IsDoubleWord m w`) into
`List (Fin m)`. -/
def canonicalSecondOccRename (m : ℕ) (w : List ℕ) : List (Fin m) :=
  if hm : 0 < m then
    w.map fun x ↦ if h : secondOccRank w x < m then ⟨secondOccRank w x, h⟩ else ⟨0, hm⟩
  else []

/-- Simplification of `canonicalSecondOccRename` when `IsDoubleWord m w` holds. -/
theorem IsDoubleWord.getElem_canonicalSecondOccRename {m : ℕ} {w : List ℕ}
    (hw : IsDoubleWord m w) {i : ℕ} (hi : i < w.length) :
    (canonicalSecondOccRename m w)[i]'(by
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hw.secondOccRank_lt (List.getElem_mem hi))
      simp [canonicalSecondOccRename, hm, hi]) =
      ⟨secondOccRank w w[i], hw.secondOccRank_lt (List.getElem_mem hi)⟩ := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hw.secondOccRank_lt (List.getElem_mem hi))
  simp [canonicalSecondOccRename, hm, dite_eq_left (hw.secondOccRank_lt (List.getElem_mem hi))]

/-- Length of `canonicalSecondOccRename m w` equals `w.length` when `IsDoubleWord m w`. -/
theorem IsDoubleWord.length_canonicalSecondOccRename {m : ℕ} {w : List ℕ}
    (hw : IsDoubleWord m w) : (canonicalSecondOccRename m w).length = w.length := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · have hlen : w.length = 0 := by rw [hw.length_eq]
    simp [canonicalSecondOccRename, List.eq_nil_of_length_eq_zero hlen]
  · simp [canonicalSecondOccRename, hm]

/-- Every `x ∈ w` has `secondOccRank w` injective on `w.toFinset` when `IsDoubleWord m w`. -/
theorem IsDoubleWord.secondOccRank_injOn {m : ℕ} {w : List ℕ} (hw : IsDoubleWord m w) :
    Set.InjOn (secondOccRank w) (w.toFinset : Set ℕ) := by
  intro x hx y hy heq
  rcases lt_trichotomy (secondOccIdx w x) (secondOccIdx w y) with hlt | heq' | hgt
  · have := (secondOccRank_lt_iff_secondOccIdx_lt (List.mem_toFinset.mp hx)).mpr hlt; omega
  · exact hw.secondOccIdx_injOn hx hy heq'
  · have := (secondOccRank_lt_iff_secondOccIdx_lt (List.mem_toFinset.mp hy)).mpr hgt; omega

/-- Every `j : Fin m` is `⟨secondOccRank w x, _⟩` for a unique `x ∈ w.toFinset`. -/
theorem IsDoubleWord.existsUnique_secondOccRank_eq {m : ℕ} {w : List ℕ}
    (hw : IsDoubleWord m w) (j : Fin m) :
    ∃! x : ℕ, ∃ hx : x ∈ w, ⟨secondOccRank w x, hw.secondOccRank_lt hx⟩ = j := by
  let f : w.toFinset → Fin m :=
    fun x ↦ ⟨secondOccRank w x.1, hw.secondOccRank_lt (List.mem_toFinset.mp x.2)⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hw.secondOccRank_injOn x.2 y.2 (congrArg Fin.val hxy))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_coe, hw.1, Fintype.card_fin]⟩
  obtain ⟨⟨x, hx⟩, hfx⟩ := hf_bij.2 j
  refine ⟨x, ⟨List.mem_toFinset.mp hx, hfx⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
  exact hw.secondOccRank_injOn (List.mem_toFinset.mpr hy) hx (congrArg Fin.val (hfy.trans hfx.symm))

/-- Counting `j : Fin m` in `(canonicalSecondOccRename m w).take k` equals counting the matching
`x ∈ w` in `w.take k`. -/
theorem IsDoubleWord.count_take_canonicalSecondOccRename {m : ℕ} {w : List ℕ}
    (hw : IsDoubleWord m w) {x : ℕ} (hx : x ∈ w) (k : ℕ) :
    ((canonicalSecondOccRename m w).take k).count
        ⟨secondOccRank w x, hw.secondOccRank_lt hx⟩ =
      (w.take k).count x := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hw.secondOccRank_lt hx)
  unfold canonicalSecondOccRename
  rw [dite_eq_left hm, ← List.map_take]
  have haux : ∀ l : List ℕ, (∀ z ∈ l, z ∈ w) →
      (l.map fun z ↦
          (if h : secondOccRank w z < m then ⟨secondOccRank w z, h⟩ else ⟨0, hm⟩ : Fin m)).count
        ⟨secondOccRank w x, hw.secondOccRank_lt hx⟩ = l.count x := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hsub
      have ha_w : a ∈ w := hsub a List.mem_cons_self
      simp only [List.map_cons, dite_eq_left (hw.secondOccRank_lt ha_w), List.count_cons,
        beq_iff_eq, Fin.ext_iff]
      rw [ih fun z hz ↦ hsub z (List.mem_cons_of_mem a hz)]
      by_cases hax : a = x
      · subst hax; simp
      · have hne : secondOccRank w a ≠ secondOccRank w x := fun heq ↦
          hax (hw.secondOccRank_injOn (List.mem_toFinset.mpr ha_w) (List.mem_toFinset.mpr hx) heq)
        simp [hne, hax]
  exact haux (w.take k) fun z hz ↦ List.mem_of_mem_take hz

/-- **Theorem (Section 2, line 161)**: `canonicalSecondOccRename m w` belongs to
$\mathcal{C}_{m, 0}$ whenever `IsDoubleWord m w` holds. -/
theorem IsDoubleWord.isCWord_zero_canonicalSecondOccRename {m : ℕ} {w : List ℕ}
    (hw : IsDoubleWord m w) : IsCWord m 0 (canonicalSecondOccRename m w) := by
  rw [isCWord_zero_iff]
  refine ⟨fun j ↦ ?_, fun p hp i j hij hj2 ↦ ?_⟩
  · obtain ⟨x, ⟨hx, rfl⟩, -⟩ := hw.existsUnique_secondOccRank_eq j
    have htake : (canonicalSecondOccRename m w).take (canonicalSecondOccRename m w).length =
        canonicalSecondOccRename m w := List.take_length
    have htakew : w.take w.length = w := List.take_length
    have hlen := hw.length_canonicalSecondOccRename
    have hcnt := hw.count_take_canonicalSecondOccRename hx w.length
    rw [← hlen, htake] at hcnt
    rw [hlen, htakew, hw.count_eq_two hx] at hcnt
    exact hcnt
  · obtain ⟨xi, ⟨hxi, rfl⟩, -⟩ := hw.existsUnique_secondOccRank_eq i
    obtain ⟨xj, ⟨hxj, rfl⟩, -⟩ := hw.existsUnique_secondOccRank_eq j
    obtain ⟨s, hs⟩ := hp
    have hp_eq : (canonicalSecondOccRename m w).take p.length = p := by
      rw [← hs]; exact List.take_left
    have hp_le : p.length ≤ w.length := by
      have hlen : (p ++ s).length = w.length := by rw [hs]; exact hw.length_canonicalSecondOccRename
      rw [← hlen]; simp
    have hj_cnt : (w.take p.length).count xj = 2 := by
      rw [← hw.count_take_canonicalSecondOccRename hxj p.length, hp_eq]; exact hj2
    rw [← hp_eq, hw.count_take_canonicalSecondOccRename hxi p.length]
    have hidx_lt : secondOccIdx w xi < secondOccIdx w xj :=
      (secondOccRank_lt_iff_secondOccIdx_lt hxi).mp hij
    have hj_lt_p : secondOccIdx w xj < p.length :=
      (two_le_count_take_iff_secondOccIdx_lt (hw.count_eq_two hxj) p.length).mp (by omega)
    have hi_lt_p : secondOccIdx w xi < p.length := lt_trans hidx_lt hj_lt_p
    have hi2 := (two_le_count_take_iff_secondOccIdx_lt (hw.count_eq_two hxi) p.length).mpr hi_lt_p
    have hle2 : (w.take p.length).count xi ≤ 2 :=
      ((List.take_prefix _ _).count_le xi).trans (hw.count_eq_two hxi).le
    omega

/-- In any word `l : List (Fin m)` with `IsCWord m 0 l`, `secondOccIdx l` is strictly monotone:
`i < j → secondOccIdx l i < secondOccIdx l j`. -/
theorem IsCWord.secondOccIdx_strictMono {m : ℕ} {l : List (Fin m)} (hl : IsCWord m 0 l) :
    StrictMono (secondOccIdx l) := by
  intro i j hij
  have hi2 : l.count i = 2 := (isCWord_zero_iff.mp hl).1 i
  have hj2 : l.count j = 2 := (isCWord_zero_iff.mp hl).1 j
  have htake_j : (l.take (secondOccIdx l j + 1)).count j = 2 :=
    count_take_secondOccIdx_add_one (by omega)
  have htake_i : (l.take (secondOccIdx l j + 1)).count i = 2 :=
    (isCWord_zero_iff.mp hl).2 _ (List.take_prefix _ _) i j hij htake_j
  have hle : secondOccIdx l i < secondOccIdx l j + 1 :=
    (two_le_count_take_iff_secondOccIdx_lt hi2 (secondOccIdx l j + 1)).mp (by omega)
  by_contra hnot
  have heq : secondOccIdx l i = secondOccIdx l j := by omega
  have h1 := getElem_secondOccIdx (w := l) (x := i) (by omega)
  have h2 := getElem_secondOccIdx (w := l) (x := j) (by omega)
  simp only [heq] at h1
  exact (ne_of_lt hij) (h1.symm.trans h2)

/-- Applying `canonicalSecondOccRename m` to `l.map f` for `IsCWord m 0 l` and injective `f`
recovers `l` identically. -/
theorem IsCWord.canonicalSecondOccRename_map {m : ℕ} {l : List (Fin m)} (hl : IsCWord m 0 l)
    {f : Fin m → ℕ} (hf : Function.Injective f) :
    canonicalSecondOccRename m (l.map f) = l := by
  have htoFinset : (l.map f).toFinset = Finset.univ.image f := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, _, hfa⟩ ↦ ⟨a, hfa⟩, fun ⟨a, hfa⟩ ↦ ⟨a, ?_, hfa⟩⟩
    exact List.count_pos_iff.mp (by rw [(isCWord_zero_iff.mp hl).1 a]; decide)
  have hdouble : IsDoubleWord m (l.map f) := by
    refine ⟨?_, ?_⟩
    · rw [htoFinset, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [List.count_map_of_injective _ _ hf]
      exact (isCWord_zero_iff.mp hl).1 i
  refine List.ext_getElem (by rw [hdouble.length_canonicalSecondOccRename, List.length_map])
    fun k hk₁ hk₂ ↦ ?_
  have hk_map : k < (l.map f).length := by simpa using hk₂
  rw [hdouble.getElem_canonicalSecondOccRename hk_map]
  ext
  simp only [List.getElem_map]
  have hrank : secondOccRank (l.map f) (f l[k]) = l[k].1 := by
    unfold secondOccRank
    rw [htoFinset, Finset.filter_image, Finset.card_image_of_injective _ hf]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦
        secondOccIdx (l.map f) (f j) < secondOccIdx (l.map f) (f l[k])) = Finset.Iio l[k] := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
        secondOccIdx_map f hf, hl.secondOccIdx_strictMono.lt_iff_lt]
    rw [hfilt, Fin.card_Iio]
  exact hrank

/-! ### Section 3: Subword Splitting at Second Occurrences of $B = \mathrm{univ} \setminus A$ -/

section SubwordSplit

/-- Sorted enumeration of the complement `Finset.univ \ A` when `A : Finset (Fin m)` has
`A.card = k ≤ m`. -/
def compOrderEmb {m k : ℕ} (A : Finset (Fin m)) (hA : A.card = k) :
    Fin (m - k) ↪o Fin m :=
  (Finset.univ \ A).orderEmbOfFin (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA])

/-- Cut positions `0 = cut 0 ≤ cut 1 ≤ ... ≤ cut (m + 1 - k) = w₀.length` splitting `w₀` at the
second occurrences of `Finset.univ \ A`. -/
def splitCutPos {m k : ℕ} (w₀ : List (Fin m)) (A : Finset (Fin m)) (hA : A.card = k)
    (r : ℕ) : ℕ :=
  if r = 0 then 0
  else if hr : r - 1 < m - k then secondOccIdx w₀ (compOrderEmb A hA ⟨r - 1, hr⟩)
  else w₀.length

/-- Cut position `0` is `0`. -/
@[simp] theorem splitCutPos_zero {m k : ℕ} (w₀ : List (Fin m)) (A : Finset (Fin m))
    (hA : A.card = k) : splitCutPos w₀ A hA 0 = 0 := rfl

/-- Cut position `m + 1 - k` is `w₀.length`. -/
@[simp] theorem splitCutPos_end {m k : ℕ} (w₀ : List (Fin m))
    (A : Finset (Fin m)) (hA : A.card = k) :
    splitCutPos w₀ A hA (m + 1 - k) = w₀.length := by
  have hk : k ≤ m := by rw [← hA]; simpa using A.card_le_univ
  have hne : m + 1 - k ≠ 0 := by omega
  have hnot : ¬ (m + 1 - k - 1 < m - k) := by omega
  simp [splitCutPos, hne, hnot]

/-- Cut positions are monotone for `IsCWord m 0 w₀` and `k ≤ m`. -/
theorem IsCWord.splitCutPos_mono {m k : ℕ} {w₀ : List (Fin m)}
    (hw₀ : IsCWord m 0 w₀) (A : Finset (Fin m)) (hA : A.card = k) :
    Monotone (splitCutPos w₀ A hA) := by
  intro r₁ r₂ hr
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · by_cases hr₁0 : r₁ = 0
    · subst hr₁0; simp [splitCutPos]
    · by_cases hr₂_lt : r₂ - 1 < m - k
      · have hr₁_lt : r₁ - 1 < m - k := by omega
        simp only [splitCutPos, hr₁0, ↓reduceIte, dite_eq_left hr₁_lt,
          show r₂ ≠ 0 by omega, dite_eq_left hr₂_lt]
        exact (hw₀.secondOccIdx_strictMono
          ((compOrderEmb A hA).strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
      · by_cases hr₁_lt : r₁ - 1 < m - k
        · simp only [splitCutPos, hr₁0, ↓reduceIte, dite_eq_left hr₁_lt,
            show r₂ ≠ 0 by omega, dite_eq_right hr₂_lt]
          have hcnt : 2 ≤ w₀.count (compOrderEmb A hA ⟨r₁ - 1, hr₁_lt⟩) := by
            rw [(isCWord_zero_iff.mp hw₀).1]
          exact (secondOccIdx_lt_length hcnt).le
        · simp [splitCutPos, hr₁0, dite_eq_right hr₁_lt,
            show r₂ ≠ 0 by omega, dite_eq_right hr₂_lt]

/-- For `1 ≤ r` and `r ≤ m - k`, `splitCutPos w₀ A hA r < splitCutPos w₀ A hA (r + 1)`. -/
theorem IsCWord.splitCutPos_lt_succ {m k : ℕ} {w₀ : List (Fin m)}
    (hw₀ : IsCWord m 0 w₀) (A : Finset (Fin m)) (hA : A.card = k)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ m - k) :
    splitCutPos w₀ A hA r < splitCutPos w₀ A hA (r + 1) := by
  have hr_ne : r ≠ 0 := by omega
  have hr_lt : r - 1 < m - k := by omega
  have hr1_ne : r + 1 ≠ 0 := by omega
  by_cases hr1_lt : r + 1 - 1 < m - k
  · simp only [splitCutPos, hr_ne, ↓reduceIte, dite_eq_left hr_lt,
      hr1_ne, dite_eq_left hr1_lt]
    exact hw₀.secondOccIdx_strictMono
      ((compOrderEmb A hA).strictMono (Fin.mk_lt_mk.mpr (by omega)))
  · simp only [splitCutPos, hr_ne, ↓reduceIte, dite_eq_left hr_lt,
      hr1_ne, dite_eq_right hr1_lt]
    have hcnt : 2 ≤ w₀.count (compOrderEmb A hA ⟨r - 1, hr_lt⟩) := by
      rw [(isCWord_zero_iff.mp hw₀).1]
    exact secondOccIdx_lt_length hcnt

/-- The `r`-th subword (`r : Fin (m + 1 - k)`) obtained by splitting `w₀` at the second
occurrences of `Finset.univ \ A`. -/
def splitSubword {m k : ℕ} (w₀ : List (Fin m)) (A : Finset (Fin m)) (hA : A.card = k)
    (r : Fin (m + 1 - k)) : List (Fin m) :=
  (w₀.drop (splitCutPos w₀ A hA r.1)).take
    (splitCutPos w₀ A hA (r.1 + 1) - splitCutPos w₀ A hA r.1)

/-- Helper: flattening slices `(w.drop (c i)).take (c (i + 1) - c i)` for monotone `c` with
`c 0 = 0` and `c p = w.length` recovers `w`. -/
private theorem flatMap_slice_of_mono {α : Type*} (w : List α) (p : ℕ) (c : ℕ → ℕ)
    (hc0 : c 0 = 0) (hcp : c p = w.length) (hmono : Monotone c) :
    ((List.finRange p).flatMap fun r ↦ (w.drop (c r.1)).take (c (r.1 + 1) - c r.1)) = w := by
  suffices h : ∀ q ≤ p,
      ((List.finRange q).flatMap fun r : Fin q ↦
        (w.drop (c r.1)).take (c (r.1 + 1) - c r.1)) = w.take (c q) by
    have h0 := h p le_rfl
    rwa [hcp, List.take_length] at h0
  intro q hqp
  induction q with
  | zero => simp [hc0]
  | succ q ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    change ((List.finRange q).flatMap fun r : Fin q ↦
      (w.drop (c r.1)).take (c (r.1 + 1) - c r.1)) ++
      (w.drop (c q)).take (c (q + 1) - c q) = w.take (c (q + 1))
    rw [ih (by omega)]
    have hle1 : c q ≤ c (q + 1) := hmono (Nat.le_succ q)
    have hle2 : c (q + 1) ≤ w.length := hcp ▸ hmono hqp
    have htake_eq : w.take (c q) = (w.take (c (q + 1))).take (c q) := by
      rw [List.take_take, Nat.min_eq_left hle1]
    have hslice_eq : (w.drop (c q)).take (c (q + 1) - c q) =
        (w.take (c (q + 1))).drop (c q) := by
      rw [List.drop_take]
    rw [htake_eq, hslice_eq, List.take_append_drop]

/-- Concatenating all `m + 1 - k` subwords in `splitSubword w₀ A hA` recovers `w₀`. -/
theorem IsCWord.flatMap_splitSubword {m k : ℕ} {w₀ : List (Fin m)}
    (hw₀ : IsCWord m 0 w₀) (A : Finset (Fin m)) (hA : A.card = k) :
    (List.finRange (m + 1 - k)).flatMap (splitSubword w₀ A hA) = w₀ :=
  flatMap_slice_of_mono w₀ (m + 1 - k) (splitCutPos w₀ A hA)
    (splitCutPos_zero w₀ A hA) (splitCutPos_end w₀ A hA) (hw₀.splitCutPos_mono A hA)

/-- Length of `splitSubword w₀ A hA r` equals `splitCutPos (r + 1) - splitCutPos r`. -/
theorem IsCWord.length_splitSubword {m k : ℕ} {w₀ : List (Fin m)}
    (hw₀ : IsCWord m 0 w₀) (A : Finset (Fin m)) (hA : A.card = k)
    (r : Fin (m + 1 - k)) :
    (splitSubword w₀ A hA r).length =
      splitCutPos w₀ A hA (r.1 + 1) - splitCutPos w₀ A hA r.1 := by
  unfold splitSubword
  rw [List.length_take, List.length_drop]
  have hle : splitCutPos w₀ A hA (r.1 + 1) ≤ w₀.length := by
    rw [← splitCutPos_end w₀ A hA]
    exact hw₀.splitCutPos_mono A hA (by omega)
  omega

/-- For `0 < r.1`, `splitSubword w₀ A hA r` has positive length and starts with the `r`-th letter
of `Finset.univ \ A`. -/
theorem IsCWord.splitSubword_head_of_pos {m k : ℕ} {w₀ : List (Fin m)}
    (hw₀ : IsCWord m 0 w₀) (A : Finset (Fin m)) (hA : A.card = k)
    {r : Fin (m + 1 - k)} (hr : 0 < r.1) :
    ∃ hlen : 0 < (splitSubword w₀ A hA r).length,
      (splitSubword w₀ A hA r)[0]'hlen = compOrderEmb A hA ⟨r.1 - 1, by omega⟩ := by
  have hlt := hw₀.splitCutPos_lt_succ A hA hr (by omega)
  have hlen : 0 < (splitSubword w₀ A hA r).length := by
    rw [hw₀.length_splitSubword A hA r]; omega
  refine ⟨hlen, ?_⟩
  simp only [splitSubword, List.getElem_take, List.getElem_drop, Nat.add_zero]
  have hcut : splitCutPos w₀ A hA r.1 =
      secondOccIdx w₀ (compOrderEmb A hA ⟨r.1 - 1, by omega⟩) := by
    simp [splitCutPos, show r.1 ≠ 0 by omega, show r.1 - 1 < m - k by omega]
  simp only [hcut]
  exact getElem_secondOccIdx (by rw [(isCWord_zero_iff.mp hw₀).1])

end SubwordSplit

end Papers.arxiv_2110_03842

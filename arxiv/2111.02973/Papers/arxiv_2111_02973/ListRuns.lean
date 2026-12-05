module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Maximal Monotone List Runs and Run Sorting

This module formalizes list-level decomposition into maximal contiguous strictly decreasing
(`splitDescRuns`) and strictly increasing (`splitAscRuns`) runs, reversal duality, and run sorting
(`sortedAscRuns`, `runSortList`) by minimal element under standard Lean axioms.

## Main declarations

- `splitDescRuns`, `splitDescRuns_eq_nil_iff`, `ne_nil_of_mem_splitDescRuns`,
  `flatten_splitDescRuns`, `isChain_gt_of_mem_splitDescRuns`, `isChain_splitDescRuns`,
  `isChain_splitDescRuns_of_nodup`, `eq_splitDescRuns_of_flatten_eq`.
- `splitAscRuns`, `splitAscRuns_eq_nil_iff`, `ne_nil_of_mem_splitAscRuns`,
  `flatten_splitAscRuns`, `isChain_lt_of_mem_splitAscRuns`, `isChain_splitAscRuns`,
  `isChain_splitAscRuns_of_nodup`, `eq_splitAscRuns_of_flatten_eq`,
  `splitAscRuns_reverse`, `splitDescRuns_reverse`.
- `runHeadLE`, `insertRunByHead`, `sortedAscRuns`, `runSortList`, `perm_sortedAscRuns`,
  `perm_runSortList`, `ne_nil_of_mem_sortedAscRuns`, `isChain_lt_of_mem_sortedAscRuns`,
  `pairwise_sortedAscRuns`, `pairwise_lt_sortedAscRuns_of_nodup`,
  `pairwise_filterMap_head?_sortedAscRuns`.

## Source correspondence

- Sections 1–2 of `invisible-inversions.tex` (`arXiv:2111.02973v1`):
  ascending runs, `runsort`, and descending runs in one-line notation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open List

section SplitRuns

variable {α : Type*} [LinearOrder α]

/-- Split a list into its maximal contiguous strictly decreasing sublists. -/
def splitDescRuns : List α → List (List α)
  | [] => []
  | x :: xs =>
    match splitDescRuns xs with
    | (y :: ys) :: rs =>
      if y < x then (x :: y :: ys) :: rs else [x] :: (y :: ys) :: rs
    | _ => [[x]]

/-- Base case: `splitDescRuns [] = []`. -/
@[simp, grind =] theorem splitDescRuns_nil : splitDescRuns ([] : List α) = [] := rfl
/-- Singleton case: `splitDescRuns [x] = [[x]]`. -/
@[simp, grind =] theorem splitDescRuns_singleton (x : α) : splitDescRuns [x] = [[x]] := rfl

private lemma splitDescRuns_cons_of_split {x : α} {xs r : List α} {rs : List (List α)}
    (hr : r ≠ []) (hsplit : splitDescRuns xs = r :: rs) :
    splitDescRuns (x :: xs) = if r.head hr < x then (x :: r) :: rs else [x] :: r :: rs := by
  cases r with
  | nil => exact absurd rfl hr
  | cons y ys =>
    change (match splitDescRuns xs with
      | (y :: ys) :: rs => if y < x then (x :: y :: ys) :: rs else [x] :: (y :: ys) :: rs
      | _ => [[x]]) = _
    rw [hsplit]; rfl

private lemma splitDescRuns_core (w : List α) :
    (splitDescRuns w = [] ↔ w = []) ∧ (∀ r ∈ splitDescRuns w, r ≠ []) ∧
      (splitDescRuns w).flatten = w ∧ (∀ r ∈ splitDescRuns w, r.IsChain (· > ·)) ∧
      (splitDescRuns w).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ ≤ r₂.head h₂) := by
  induction w with
  | nil => simp [splitDescRuns]
  | cons x xs ih =>
    rcases ih with ⟨ih_nil, ih_ne, ih_flat, ih_ch, ih_adj⟩
    cases hsplit : splitDescRuns xs with
    | nil => have hxs := ih_nil.mp hsplit; subst hxs; simp [splitDescRuns]
    | cons r rs =>
      have hrne := ih_ne r (hsplit ▸ mem_cons_self)
      have hr_ne : ∀ s ∈ r :: rs, s ≠ [] := fun s hs ↦ ih_ne s (hsplit ▸ hs)
      have hr_ch : ∀ s ∈ r :: rs, s.IsChain (· > ·) := fun s hs ↦ ih_ch s (hsplit ▸ hs)
      have hr_adj : (r :: rs).IsChain
          (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ ≤ r₂.head h₂) := hsplit ▸ ih_adj
      have hflat : (r :: rs).flatten = xs := hsplit ▸ ih_flat
      rw [splitDescRuns_cons_of_split hrne hsplit]
      by_cases hyx : r.head hrne < x
      · rw [ite_eq_left hyx]
        refine ⟨by simp, fun s hs ↦ ?_, by simpa [flatten_cons] using hflat, fun s hs ↦ ?_, ?_⟩
        · rcases mem_cons.mp hs with rfl | hs'
          · simp
          · exact hr_ne s (mem_cons_of_mem _ hs')
        · rcases mem_cons.mp hs with rfl | hs'
          · exact (hr_ch r mem_cons_self).cons_of_ne_nil hrne hyx
          · exact hr_ch s (mem_cons_of_mem _ hs')
        · cases rs with
          | nil => exact List.IsChain.singleton _
          | cons r₂ rs' =>
            rw [isChain_cons_cons] at hr_adj ⊢
            exact ⟨fun _ h₂ ↦ by simpa [getLast_cons hrne] using hr_adj.1 hrne h₂, hr_adj.2⟩
      · rw [ite_eq_right hyx]
        refine ⟨by simp, fun s hs ↦ ?_, by simpa [flatten_cons] using hflat, fun s hs ↦ ?_,
          hr_adj.cons_cons fun _ h₂ ↦ le_of_not_gt (by simpa using hyx)⟩
        · rcases mem_cons.mp hs with rfl | hs'
          · simp
          · exact hr_ne s hs'
        · rcases mem_cons.mp hs with rfl | hs'
          · exact List.IsChain.singleton x
          · exact hr_ch s hs'

/-- `(splitDescRuns w)` is empty iff `w` is empty. -/
@[simp, grind =] theorem splitDescRuns_eq_nil_iff (w : List α) : splitDescRuns w = [] ↔ w = [] :=
  (splitDescRuns_core w).1
/-- Every descending run in `(splitDescRuns w)` is nonempty. -/
theorem ne_nil_of_mem_splitDescRuns {w r : List α} (hr : r ∈ splitDescRuns w) : r ≠ [] :=
  (splitDescRuns_core w).2.1 r hr
/-- Flattening `(splitDescRuns w)` recovers `w`. -/
@[simp, grind =] theorem flatten_splitDescRuns (w : List α) : (splitDescRuns w).flatten = w :=
  (splitDescRuns_core w).2.2.1
/-- Every descending run in `(splitDescRuns w)` is strictly decreasing. -/
theorem isChain_gt_of_mem_splitDescRuns {w r : List α} (hr : r ∈ splitDescRuns w) :
    r.IsChain (· > ·) := (splitDescRuns_core w).2.2.2.1 r hr
/-- Adjacent descending runs `r₁, r₂` in `(splitDescRuns w)` satisfy `r₁.getLast ≤ r₂.head`. -/
theorem isChain_splitDescRuns (w : List α) :
    (splitDescRuns w).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ ≤ r₂.head h₂) :=
  (splitDescRuns_core w).2.2.2.2

private lemma isChain_lt_of_nodup_flatten_le {L : List (List α)}
    (hnodup : L.flatten.Nodup) (hne : ∀ r ∈ L, r ≠ [])
    (hle : L.IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ ≤ r₂.head h₂)) :
    L.IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ < r₂.head h₂) := by
  induction L with
  | nil => exact .nil
  | cons r₁ rs ih => cases rs with
    | nil => exact .singleton _
    | cons r₂ rs' =>
      rw [isChain_cons_cons] at hle ⊢
      have h₁ := hne r₁ mem_cons_self
      have h₂ := hne r₂ (mem_cons_of_mem _ mem_cons_self)
      have hflat : (r₁ ++ (r₂ ++ rs'.flatten)).Nodup := by simpa [flatten_cons] using hnodup
      have hdisj₁ := (nodup_append.mp hflat).2.2
      have hnd_tail : (r₂ :: rs').flatten.Nodup := (nodup_append.mp hflat).2.1
      refine ⟨fun _ _ ↦ lt_of_le_of_ne (hle.1 h₁ h₂) fun heq ↦
        hdisj₁ _ (getLast_mem h₁) _ (mem_append_left _ (heq ▸ head_mem h₂)) rfl, ?_⟩
      exact ih hnd_tail (fun s hs ↦ hne s (mem_cons_of_mem _ hs)) hle.2

/-- When `w` is duplicate-free, adjacent descending runs satisfy `r₁.getLast < r₂.head`. -/
theorem isChain_splitDescRuns_of_nodup {w : List α} (hw : w.Nodup) :
    (splitDescRuns w).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ < r₂.head h₂) :=
  isChain_lt_of_nodup_flatten_le ((flatten_splitDescRuns w).symm ▸ hw)
    (fun _ h ↦ ne_nil_of_mem_splitDescRuns h) (isChain_splitDescRuns w)

private lemma flatten_splitDescRuns_eq_self {L : List (List α)} (hne : ∀ r ∈ L, r ≠ [])
    (hchain : ∀ r ∈ L, r.IsChain (· > ·))
    (hadj : L.IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ ≤ r₂.head h₂)) :
    splitDescRuns L.flatten = L := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    have hrs := ih (fun s hs ↦ hne s (mem_cons_of_mem _ hs))
      (fun s hs ↦ hchain s (mem_cons_of_mem _ hs)) hadj.tail
    have hrne := hne r mem_cons_self
    have hrch := hchain r mem_cons_self
    have hadj_h : ∀ r₂ ∈ rs.head?, ∀ h₁ h₂, r.getLast h₁ ≤ r₂.head h₂ := (isChain_cons.mp hadj).1
    clear ih hadj hne hchain
    induction r with
    | nil => exact absurd rfl hrne
    | cons a l ih_r => cases l with
      | nil => cases rs with
        | nil => simp
        | cons r₂ rs' =>
          have hr₂ : r₂ ≠ [] := fun hnil ↦
            absurd (hnil ▸ hrs ▸ mem_cons_self) (fun hm ↦ ne_nil_of_mem_splitDescRuns hm rfl)
          have hnot : ¬ r₂.head hr₂ < a := not_lt_of_ge (hadj_h r₂ rfl (cons_ne_nil _ _) hr₂)
          change splitDescRuns (a :: (r₂ :: rs').flatten) = [a] :: r₂ :: rs'
          rw [splitDescRuns_cons_of_split hr₂ hrs, ite_eq_right hnot]
      | cons b xs =>
        have hba : b < a := (isChain_cons_cons.mp hrch).1
        have hlast : ∀ r₂ ∈ rs.head?, ∀ h₁ h₂, (b :: xs).getLast h₁ ≤ r₂.head h₂ :=
          fun r₂ hr₂ _ h₂ ↦ by simpa [getLast_cons_cons] using hadj_h r₂ hr₂ (cons_ne_nil _ _) h₂
        have hstep : splitDescRuns ((b :: xs) ++ rs.flatten) = (b :: xs) :: rs := by
          simpa [flatten_cons] using ih_r (cons_ne_nil b xs) (isChain_cons_cons.mp hrch).2 hlast
        change splitDescRuns (a :: ((b :: xs) ++ rs.flatten)) = (a :: b :: xs) :: rs
        rw [splitDescRuns_cons_of_split (cons_ne_nil b xs) hstep, head_cons, ite_eq_left hba]

/-- Uniqueness of the maximal descending-run decomposition of a list. -/
theorem eq_splitDescRuns_of_flatten_eq {w : List α} {L : List (List α)}
    (hflat : L.flatten = w) (hne : ∀ r ∈ L, r ≠ [])
    (hchain : ∀ r ∈ L, r.IsChain (· > ·))
    (hadj : L.IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.getLast h₁ ≤ r₂.head h₂)) :
    L = splitDescRuns w := hflat ▸ (flatten_splitDescRuns_eq_self hne hchain hadj).symm

/-- Split a list into its maximal contiguous strictly increasing sublists. -/
def splitAscRuns : List α → List (List α)
  | [] => []
  | x :: xs =>
    match splitAscRuns xs with
    | (y :: ys) :: rs =>
      if x < y then (x :: y :: ys) :: rs else [x] :: (y :: ys) :: rs
    | _ => [[x]]

/-- Base case: `splitAscRuns [] = []`. -/
@[simp, grind =] theorem splitAscRuns_nil : splitAscRuns ([] : List α) = [] := rfl
/-- Singleton case: `splitAscRuns [x] = [[x]]`. -/
@[simp, grind =] theorem splitAscRuns_singleton (x : α) : splitAscRuns [x] = [[x]] := rfl

private lemma flatten_map_map {β γ : Type*} (f : β → γ) (L : List (List β)) :
    (L.map (List.map f)).flatten = L.flatten.map f := by
  induction L with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons, List.map_append]

private lemma splitDescRuns_map_toDual (w : List α) :
    splitDescRuns (w.map OrderDual.toDual) = (splitAscRuns w).map (List.map OrderDual.toDual) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [map_cons]
    change (match splitDescRuns (xs.map OrderDual.toDual) with
      | (y :: ys) :: rs =>
        if y < OrderDual.toDual x then (OrderDual.toDual x :: y :: ys) :: rs
        else [OrderDual.toDual x] :: (y :: ys) :: rs
      | _ => [[OrderDual.toDual x]]) =
      (match splitAscRuns xs with
      | (y :: ys) :: rs =>
        if x < y then (x :: y :: ys) :: rs else [x] :: (y :: ys) :: rs
      | _ => [[x]]).map (List.map OrderDual.toDual)
    rw [ih]
    cases hsplit : splitAscRuns xs with
    | nil => rfl
    | cons r rs => cases r with
      | nil => rfl
      | cons y ys =>
        simp only [map_cons]
        by_cases hxy : x < y
        · have hdual : OrderDual.toDual y < OrderDual.toDual x := hxy
          rw [ite_eq_left hdual, ite_eq_left hxy]; rfl
        · have hdual : ¬ OrderDual.toDual y < OrderDual.toDual x := hxy
          rw [ite_eq_right hdual, ite_eq_right hxy]; rfl

private lemma splitAscRuns_eq_map_ofDual (w : List α) :
    splitAscRuns w = (splitDescRuns (w.map OrderDual.toDual)).map (List.map OrderDual.ofDual) := by
  rw [splitDescRuns_map_toDual, map_map]; simp [Function.comp_def]

/-- `(splitAscRuns w)` is empty iff `w` is empty. -/
@[simp, grind =] theorem splitAscRuns_eq_nil_iff (w : List α) : splitAscRuns w = [] ↔ w = [] := by
  rw [splitAscRuns_eq_map_ofDual, map_eq_nil_iff, splitDescRuns_eq_nil_iff, map_eq_nil_iff]

/-- Every ascending run in `(splitAscRuns w)` is nonempty. -/
theorem ne_nil_of_mem_splitAscRuns {w r : List α} (hr : r ∈ splitAscRuns w) : r ≠ [] := by
  rw [splitAscRuns_eq_map_ofDual, mem_map] at hr
  rcases hr with ⟨r', hr', rfl⟩; simpa using ne_nil_of_mem_splitDescRuns hr'

/-- Flattening `(splitAscRuns w)` recovers `w`. -/
@[simp, grind =] theorem flatten_splitAscRuns (w : List α) : (splitAscRuns w).flatten = w := by
  rw [splitAscRuns_eq_map_ofDual, flatten_map_map, flatten_splitDescRuns, map_map]
  simp [Function.comp_def]

/-- Every ascending run in `(splitAscRuns w)` is strictly increasing. -/
theorem isChain_lt_of_mem_splitAscRuns {w r : List α} (hr : r ∈ splitAscRuns w) :
    r.IsChain (· < ·) := by
  rw [splitAscRuns_eq_map_ofDual, mem_map] at hr
  rcases hr with ⟨r', hr', rfl⟩; rw [isChain_map]; exact isChain_gt_of_mem_splitDescRuns hr'

/-- Adjacent ascending runs `r₁, r₂` in `(splitAscRuns w)` satisfy `r₂.head ≤ r₁.getLast`. -/
theorem isChain_splitAscRuns (w : List α) :
    (splitAscRuns w).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₂.head h₂ ≤ r₁.getLast h₁) := by
  rw [splitAscRuns_eq_map_ofDual, isChain_map]
  refine (isChain_splitDescRuns (w.map OrderDual.toDual)).imp fun r₁ r₂ h h₁ h₂ ↦ ?_
  simpa [head_map, getLast_map] using h (by simpa using h₁) (by simpa using h₂)

/-- When `w` is duplicate-free, adjacent ascending runs satisfy `r₂.head < r₁.getLast`. -/
theorem isChain_splitAscRuns_of_nodup {w : List α} (hw : w.Nodup) :
    (splitAscRuns w).IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₂.head h₂ < r₁.getLast h₁) := by
  rw [splitAscRuns_eq_map_ofDual, isChain_map]
  refine (isChain_splitDescRuns_of_nodup (hw.map OrderDual.toDual.injective)).imp
    fun r₁ r₂ h h₁ h₂ ↦ ?_
  simpa [head_map, getLast_map] using h (by simpa using h₁) (by simpa using h₂)

/-- Uniqueness of the maximal ascending-run decomposition of a list. -/
theorem eq_splitAscRuns_of_flatten_eq {w : List α} {L : List (List α)}
    (hflat : L.flatten = w) (hne : ∀ r ∈ L, r ≠ [])
    (hchain : ∀ r ∈ L, r.IsChain (· < ·))
    (hadj : L.IsChain (fun r₁ r₂ ↦ ∀ h₁ h₂, r₂.head h₂ ≤ r₁.getLast h₁)) :
    L = splitAscRuns w := by
  have heq := eq_splitDescRuns_of_flatten_eq (w := w.map OrderDual.toDual)
    (L := L.map (List.map OrderDual.toDual)) (by rw [flatten_map_map, hflat])
    (fun r hr ↦ by rcases mem_map.mp hr with ⟨r', hr', rfl⟩; simpa using hne r' hr')
    (fun r hr ↦ by rcases mem_map.mp hr with ⟨r', hr', rfl⟩; rw [isChain_map]; exact hchain r' hr')
    (by
      rw [isChain_map]
      exact hadj.imp fun r₁ r₂ h h₁ h₂ ↦ by
        simpa [head_map, getLast_map] using h (by simpa using h₁) (by simpa using h₂))
  rw [splitAscRuns_eq_map_ofDual, ← heq, map_map]; simp [Function.comp_def]

/-- Reversal duality: ascending runs of `w.reverse` are reversed descending runs in reverse
order. -/
theorem splitAscRuns_reverse (w : List α) :
    splitAscRuns w.reverse = (splitDescRuns w).reverse.map List.reverse := by
  symm
  have hrev_flat : ∀ L : List (List α), (L.reverse.map List.reverse).flatten = L.flatten.reverse :=
    fun L ↦ by
      induction L with
      | nil => rfl
      | cons r rs ih => rw [List.reverse_cons, List.map_append, List.flatten_append, ih]; simp
  refine eq_splitAscRuns_of_flatten_eq (by rw [hrev_flat, flatten_splitDescRuns])
    (fun r hr ↦ by
      rcases mem_map.mp hr with ⟨r', hr', rfl⟩
      simpa using ne_nil_of_mem_splitDescRuns (mem_reverse.mp hr'))
    (fun r hr ↦ by
      rcases mem_map.mp hr with ⟨r', hr', rfl⟩
      rw [isChain_reverse]; exact isChain_gt_of_mem_splitDescRuns (mem_reverse.mp hr'))
    (by
      rw [map_reverse, isChain_reverse, isChain_map]
      refine (isChain_splitDescRuns w).imp fun r₁ r₂ h h₁ h₂ ↦ ?_
      simpa [head_reverse, getLast_reverse] using h (by simpa using h₂) (by simpa using h₁))

/-- Reversal duality: descending runs of `w.reverse` are reversed ascending runs in reverse
order. -/
theorem splitDescRuns_reverse (w : List α) :
    splitDescRuns w.reverse = (splitAscRuns w).reverse.map List.reverse := by
  have h := congrArg (fun L : List (List α) ↦ L.reverse.map List.reverse)
    (splitAscRuns_reverse w.reverse)
  simpa [reverse_reverse, map_reverse, map_map, Function.comp_def] using h.symm

/-- Order relation comparing the head elements of two lists (treating `[]` as smallest). -/
def runHeadLE (r₁ r₂ : List α) : Prop :=
  match r₁, r₂ with | a :: _, b :: _ => a ≤ b | [], _ => True | _ :: _, [] => False

/-- Computable decidability of `runHeadLE`. -/
instance instDecidableRelRunHeadLE : DecidableRel (runHeadLE (α := α)) := fun r₁ r₂ ↦
  match r₁, r₂ with
  | a :: _, b :: _ => inferInstanceAs (Decidable (a ≤ b))
  | [], _ => isTrue trivial
  | _ :: _, [] => isFalse id

/-- Computable insertion of a run into a sorted run list by head element. -/
def insertRunByHead (r : List α) : List (List α) → List (List α)
  | [] => [r]
  | s :: ss =>
    match r, s with
    | a :: _, b :: _ => if a ≤ b then r :: s :: ss else s :: insertRunByHead r ss
    | [], _ => r :: s :: ss
    | _ :: _, [] => s :: insertRunByHead r ss

private lemma insertRunByHead_eq_orderedInsert (r : List α) (L : List (List α)) :
    insertRunByHead r L = L.orderedInsert (runHeadLE (α := α)) r := by
  induction L with
  | nil => simp [insertRunByHead, orderedInsert_nil]
  | cons s ss ih =>
    cases r with
    | nil => simp [insertRunByHead, orderedInsert_cons, runHeadLE]
    | cons a as => cases s with
      | nil => simp [insertRunByHead, orderedInsert_cons, runHeadLE, ih]
      | cons b bs =>
        by_cases h : a ≤ b <;> simp [insertRunByHead, orderedInsert_cons, runHeadLE, h, ih]

/-- Sort the maximal ascending runs of `w` in nondecreasing order of their minimal elements. -/
def sortedAscRuns (w : List α) : List (List α) := (splitAscRuns w).foldr insertRunByHead []

private lemma sortedAscRuns_eq_insertionSort (w : List α) :
    sortedAscRuns w = (splitAscRuns w).insertionSort (runHeadLE (α := α)) := by
  rw [sortedAscRuns]
  induction splitAscRuns w with
  | nil => simp
  | cons r rs ih => simp [insertRunByHead_eq_orderedInsert, ih]

/-- Definitional equality for `sortedAscRuns`. -/
theorem sortedAscRuns_def (w : List α) :
    sortedAscRuns w = (splitAscRuns w).foldr insertRunByHead [] := rfl

/-- Sort the ascending runs of `w` by minimal element and flatten the result. -/
def runSortList (w : List α) : List α := (sortedAscRuns w).flatten

/-- Definitional equality for `runSortList`. -/
theorem runSortList_def (w : List α) : runSortList w = (sortedAscRuns w).flatten := rfl
/-- Flattening `(sortedAscRuns w)` yields `(runSortList w)`. -/
theorem flatten_sortedAscRuns (w : List α) : (sortedAscRuns w).flatten = runSortList w := rfl

/-- `(sortedAscRuns w)` is a list permutation of `(splitAscRuns w)`. -/
theorem perm_sortedAscRuns (w : List α) : (sortedAscRuns w).Perm (splitAscRuns w) := by
  rw [sortedAscRuns_eq_insertionSort]; exact perm_insertionSort _ _

/-- `(runSortList w)` is a list permutation of `w`. -/
theorem perm_runSortList (w : List α) : (runSortList w).Perm w :=
  (perm_sortedAscRuns w).flatten.trans (by simp)

/-- Every block in `(sortedAscRuns w)` is nonempty. -/
theorem ne_nil_of_mem_sortedAscRuns {w r : List α} (hr : r ∈ sortedAscRuns w) : r ≠ [] :=
  ne_nil_of_mem_splitAscRuns ((perm_sortedAscRuns w).mem_iff.mp hr)

/-- Every block in `(sortedAscRuns w)` is strictly increasing. -/
theorem isChain_lt_of_mem_sortedAscRuns {w r : List α} (hr : r ∈ sortedAscRuns w) :
    r.IsChain (· < ·) := isChain_lt_of_mem_splitAscRuns ((perm_sortedAscRuns w).mem_iff.mp hr)

/-- Blocks in `(sortedAscRuns w)` appear in nondecreasing order of their minimal elements. -/
theorem pairwise_sortedAscRuns (w : List α) :
    (sortedAscRuns w).Pairwise (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.head h₁ ≤ r₂.head h₂) := by
  have htot : Std.Total (runHeadLE (α := α)) := ⟨fun r₁ r₂ ↦ by
    cases r₁ with
    | nil => exact Or.inl trivial
    | cons a _ => cases r₂ with | nil => exact Or.inr trivial | cons b _ => exact le_total a b⟩
  have htr : IsTrans (List α) (runHeadLE (α := α)) := ⟨fun r₁ r₂ r₃ h12 h23 ↦ by
    cases r₁ with
    | nil => exact trivial
    | cons a _ => cases r₂ with
      | nil => cases h12
      | cons b _ => cases r₃ with | nil => cases h23 | cons c _ => exact le_trans h12 h23⟩
  rw [sortedAscRuns_eq_insertionSort]
  refine (pairwise_insertionSort (runHeadLE (α := α)) (splitAscRuns w)).imp fun {r₁ r₂} h h₁ h₂ ↦ ?_
  cases r₁ with
  | nil => exact absurd rfl h₁
  | cons a _ => cases r₂ with | nil => exact absurd rfl h₂ | cons b _ => exact h

/-- When `w` is duplicate-free, blocks in `(sortedAscRuns w)` have strictly increasing heads. -/
theorem pairwise_lt_sortedAscRuns_of_nodup {w : List α} (hw : w.Nodup) :
    (sortedAscRuns w).Pairwise (fun r₁ r₂ ↦ ∀ h₁ h₂, r₁.head h₁ < r₂.head h₂) := by
  have hnd : (sortedAscRuns w).flatten.Nodup := (perm_runSortList w).nodup_iff.mpr hw
  have hpw_disj := (nodup_flatten.mp hnd).2
  have hpw_le := pairwise_sortedAscRuns w
  rw [pairwise_iff_forall_sublist] at hpw_disj hpw_le ⊢
  intro r₁ r₂ hsub h₁ h₂
  exact lt_of_le_of_ne (hpw_le hsub h₁ h₂)
    fun heq ↦ hpw_disj hsub (head_mem h₁) (heq ▸ head_mem h₂)

/-- The list of head elements of `(sortedAscRuns w)` is nondecreasing. -/
theorem pairwise_filterMap_head?_sortedAscRuns (w : List α) :
    ((sortedAscRuns w).filterMap head?).Pairwise (· ≤ ·) :=
  (pairwise_sortedAscRuns w).filterMap head? fun r₁ r₂ h a ha b hb ↦ by
    cases r₁ with
    | nil => simp at ha
    | cons x _ => cases r₂ with
      | nil => simp at hb
      | cons y _ =>
        simp only [head?_cons, Option.some.injEq] at ha hb
        simpa [← ha, ← hb] using h (cons_ne_nil _ _) (cons_ne_nil _ _)

end SplitRuns

end Papers.arxiv_2111_02973


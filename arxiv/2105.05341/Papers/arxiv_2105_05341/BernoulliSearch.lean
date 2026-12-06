module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.BernoulliLikelihood

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bernoulli Sequence Multiple Change-Point Searching Algorithm (Algorithm 1)

This module formalizes the single-linkage recurrence-time clustering search (Algorithm 1) from
Section 2.2 of Wang and Hsieh (2021), *An Encoding Approach for Stable Change Point Detection*
(`arXiv:2105.05341v1`), in Lean with standard Lean axioms.

## Main declarations

- `RecurrenceWindow`, `algorithm1Step`, `algorithm1Windows`, `extractWindowBoundaries`,
  `searchBernoulliChangePoints`: the single-linkage recurrence-time clustering search
  (Algorithm 1) over order statistics `R_{(1)}, \dots, R_{(M+1)}` and threshold sweep
  `C^* \in \{0, \dots, M\}`, together with invariant proofs (window nonemptiness, separation,
  disjointness, strict monotonicity of extracted boundaries, quadratic `O(M^2)` candidate count
  `candidatePartitions_length`), and concrete non-vacuity witnesses.

## Source correspondence

- Single-linkage clustering search (Algorithm 1) and `O(M^2)` loop count: Section 2.2, lines
  115--141 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05341

/-! ### Single-Linkage Recurrence-Time Windows and Algorithm 1 -/

/-- A contiguous window of absorbed recurrence-time indices `[leftIdx, rightIdx]`. -/
@[ext]
structure RecurrenceWindow where
  /-- Leftmost recurrence-time index absorbed into this window. -/
  leftIdx : ℕ
  /-- Rightmost recurrence-time index absorbed into this window. -/
  rightIdx : ℕ
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore]
  RecurrenceWindow.leftIdx RecurrenceWindow.rightIdx
  instDecidableEqRecurrenceWindow instDecidableEqRecurrenceWindow.decEq
  instReprRecurrenceWindow instReprRecurrenceWindow.repr

/-- Number of recurrence times absorbed into `w` (`rightIdx - leftIdx + 1`). -/
@[nolint defsWithUnderscore, expose]
def RecurrenceWindow.absorbedCount (w : RecurrenceWindow) : ℕ :=
  w.rightIdx - w.leftIdx + 1

/-- Unfolding lemma for `RecurrenceWindow.absorbedCount`. -/
theorem RecurrenceWindow.absorbedCount_def (w : RecurrenceWindow) :
    w.absorbedCount = w.rightIdx - w.leftIdx + 1 := rfl

/-- A recurrence window is valid/non-empty when `leftIdx ≤ rightIdx`. -/
@[nolint defsWithUnderscore, expose] def RecurrenceWindow.Nonempty (w : RecurrenceWindow) : Prop :=
  w.leftIdx ≤ w.rightIdx

/-- Unfolding lemma for `RecurrenceWindow.Nonempty`. -/
theorem RecurrenceWindow.nonempty_def (w : RecurrenceWindow) :
    w.Nonempty ↔ w.leftIdx ≤ w.rightIdx := by rfl

/-- Two recurrence windows are disjoint when their index intervals do not overlap. -/
@[nolint defsWithUnderscore, expose]
def RecurrenceWindow.Disjoint (w₁ w₂ : RecurrenceWindow) : Prop :=
  w₁.rightIdx < w₂.leftIdx ∨ w₂.rightIdx < w₁.leftIdx

/-- Two recurrence windows are separated when at least one unmarked index lies between them. -/
@[nolint defsWithUnderscore, expose]
def RecurrenceWindow.Separated (w₁ w₂ : RecurrenceWindow) : Prop :=
  w₁.rightIdx + 1 < w₂.leftIdx ∨ w₂.rightIdx + 1 < w₁.leftIdx

/-- Separation is symmetric. -/
theorem RecurrenceWindow.separated_symm {w₁ w₂ : RecurrenceWindow}
    (h : w₁.Separated w₂) : w₂.Separated w₁ := h.symm

/-- Separated windows are disjoint. -/
theorem RecurrenceWindow.separated_imp_disjoint {w₁ w₂ : RecurrenceWindow}
    (h : w₁.Separated w₂) : w₁.Disjoint w₂ := by
  rcases h with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

/-- Boolean membership test for recurrence-time index `t` in `[w.leftIdx, w.rightIdx]`. -/
@[nolint defsWithUnderscore, expose]
def RecurrenceWindow.contains (w : RecurrenceWindow) (t : ℕ) : Bool :=
  w.leftIdx ≤ t && t ≤ w.rightIdx

/-- Equivalence between `w.contains t = true` and `w.leftIdx ≤ t ∧ t ≤ w.rightIdx`. -/
@[simp]
theorem RecurrenceWindow.contains_iff (w : RecurrenceWindow) (t : ℕ) :
    w.contains t = true ↔ w.leftIdx ≤ t ∧ t ≤ w.rightIdx := by
  simp [RecurrenceWindow.contains]

/-- Insert a recurrence window into a list sorted by `leftIdx`. -/
@[nolint defsWithUnderscore, expose] def insertWindow (w : RecurrenceWindow) :
    List RecurrenceWindow → List RecurrenceWindow
  | [] => [w]
  | u :: us =>
    if w.leftIdx ≤ u.leftIdx then w :: u :: us
    else u :: insertWindow w us

private theorem mem_insertWindow (w u : RecurrenceWindow) (us : List RecurrenceWindow) :
    u ∈ insertWindow w us ↔ u = w ∨ u ∈ us := by
  induction us with
  | nil => simp [insertWindow]
  | cons x xs ih =>
    simp only [insertWindow]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_insertWindow {R : RecurrenceWindow → RecurrenceWindow → Prop}
    (hSymm : ∀ a b, R a b → R b a) (w : RecurrenceWindow) (us : List RecurrenceWindow)
    (hw : ∀ u ∈ us, R w u) (hus : us.Pairwise R) :
    (insertWindow w us).Pairwise R := by
  induction us with
  | nil => simp [insertWindow]
  | cons x xs ih =>
    simp only [insertWindow]
    split_ifs
    · exact List.pairwise_cons.mpr ⟨hw, hus⟩
    · have hp := List.pairwise_cons.mp hus
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_, ih (fun u hu => hw u (by simp [hu])) hp.2⟩
      rw [mem_insertWindow] at hu
      rcases hu with hu | hu
      · rw [hu]; exact hSymm w x (hw x (by simp))
      · exact hp.1 u hu

private theorem find?_eq_some_spec {α : Type*} (xs : List α) (p : α → Bool) (a : α)
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.find?] at h
    split at h
    · rename_i hx; cases h; exact ⟨by simp, hx⟩
    · rcases ih h with ⟨hm, hp⟩; exact ⟨by simp [hm], hp⟩

private theorem pairwise_rel_of_ne {α : Type*} {R : α → α → Prop}
    (hSymm : ∀ a b, R a b → R b a) {xs : List α} (h : xs.Pairwise R)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : R a b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp h
    simp only [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (hne (ha.trans hb.symm))
    · rw [ha]; exact hp.1 b hb
    · rw [hb]; exact hSymm x a (hp.1 a ha)
    · exact ih hp.2 ha hb

/-- Single merge step of Algorithm 1 when marking recurrence-time index `t`:
implements the 4-case merge with adjacent marked windows `W(R_{t-1})` and `W(R_{t+1})`. -/
@[nolint defsWithUnderscore, expose]
def algorithm1Step (W : List RecurrenceWindow) (t : ℕ) : List RecurrenceWindow :=
  if W.any (fun w => w.contains t) then W
  else
    let leftWin? := W.find? (fun w => w.rightIdx + 1 == t)
    let rightWin? := W.find? (fun w => t + 1 == w.leftIdx)
    let merged : RecurrenceWindow :=
      match leftWin?, rightWin? with
      | none, none => ⟨t, t⟩
      | some wL, none => ⟨wL.leftIdx, t⟩
      | none, some wR => ⟨t, wR.rightIdx⟩
      | some wL, some wR => ⟨wL.leftIdx, wR.rightIdx⟩
    let rest := W.filter (fun w => !(w.rightIdx + 1 == t) && !(t + 1 == w.leftIdx))
    insertWindow merged rest

/-- `algorithm1Step` preserves nonemptiness (`leftIdx ≤ rightIdx`) of all active windows. -/
theorem algorithm1Step_nonempty (W : List RecurrenceWindow) (t : ℕ)
    (hne : ∀ w ∈ W, w.Nonempty) :
    ∀ w ∈ algorithm1Step W t, w.Nonempty := by
  rw [algorithm1Step]
  split_ifs with hcov
  · exact hne
  · intro w hw
    rw [mem_insertWindow] at hw
    rcases hw with rfl | hrest
    · cases hL : W.find? (fun w => w.rightIdx + 1 == t) <;>
        cases hR : W.find? (fun w => t + 1 == w.leftIdx) <;>
        simp only [RecurrenceWindow.nonempty_def]
      · exact le_rfl
      · rename_i wR; rcases find?_eq_some_spec W _ wR hR with ⟨hm, he⟩
        have : wR.leftIdx ≤ wR.rightIdx := hne wR hm; simp only [beq_iff_eq] at he; omega
      · rename_i wL; rcases find?_eq_some_spec W _ wL hL with ⟨hm, he⟩
        have : wL.leftIdx ≤ wL.rightIdx := hne wL hm; simp only [beq_iff_eq] at he; omega
      · rename_i wL wR
        rcases find?_eq_some_spec W _ wL hL with ⟨hmL, heL⟩
        rcases find?_eq_some_spec W _ wR hR with ⟨hmR, heR⟩
        have : wL.leftIdx ≤ wL.rightIdx := hne wL hmL
        have : wR.leftIdx ≤ wR.rightIdx := hne wR hmR
        simp only [beq_iff_eq] at heL heR; omega
    · exact hne w (List.mem_filter.mp hrest).1

/-- `algorithm1Step` preserves pairwise separation of active windows. -/
theorem algorithm1Step_separated (W : List RecurrenceWindow) (t : ℕ)
    (hne : ∀ w ∈ W, w.Nonempty) (hsep : W.Pairwise RecurrenceWindow.Separated) :
    (algorithm1Step W t).Pairwise RecurrenceWindow.Separated := by
  rw [algorithm1Step]
  split_ifs with hcov
  · exact hsep
  · set rest := W.filter (fun w => !(w.rightIdx + 1 == t) && !(t + 1 == w.leftIdx))
    have hnot_cov : ∀ w ∈ W, t < w.leftIdx ∨ w.rightIdx < t := fun w hw => by
      by_contra h
      exact hcov (List.any_eq_true.mpr ⟨w, hw, (RecurrenceWindow.contains_iff w t).mpr (by omega)⟩)
    refine pairwise_insertWindow (fun _ _ h => RecurrenceWindow.separated_symm h)
      _ rest (fun w hw => ?_) (hsep.filter _)
    rcases List.mem_filter.mp hw with ⟨hw_mem, hw_filt⟩
    have hw_ne : w.leftIdx ≤ w.rightIdx := hne w hw_mem
    have hneqL : w.rightIdx + 1 ≠ t := fun e => by simp [e] at hw_filt
    have hneqR : t + 1 ≠ w.leftIdx := fun e => by simp [e] at hw_filt
    have hgap : t + 1 < w.leftIdx ∨ w.rightIdx + 1 < t := by
      rcases hnot_cov w hw_mem with hlt | hgt <;> omega
    have hR_gap : ∀ wR, W.find? (fun u => t + 1 == u.leftIdx) = some wR →
        t + 1 < w.leftIdx → wR.rightIdx + 1 < w.leftIdx := fun wR hR h1 => by
      rcases find?_eq_some_spec W _ wR hR with ⟨hm, he⟩
      have hl : t + 1 = wR.leftIdx := by simpa using he
      rcases pairwise_rel_of_ne (fun _ _ h => RecurrenceWindow.separated_symm h)
        hsep hm hw_mem (fun e => hneqR (e ▸ hl)) with hs | hs <;> [exact hs; (exfalso; omega)]
    have hL_gap : ∀ wL, W.find? (fun u => u.rightIdx + 1 == t) = some wL →
        w.rightIdx + 1 < t → w.rightIdx + 1 < wL.leftIdx := fun wL hL h2 => by
      rcases find?_eq_some_spec W _ wL hL with ⟨hm, he⟩
      have hr : wL.rightIdx + 1 = t := by simpa using he
      rcases pairwise_rel_of_ne (fun _ _ h => RecurrenceWindow.separated_symm h)
        hsep hm hw_mem (fun e => hneqL (e ▸ hr)) with hs | hs <;> [(exfalso; omega); exact hs]
    cases hL : W.find? (fun u => u.rightIdx + 1 == t) <;>
      cases hR : W.find? (fun u => t + 1 == u.leftIdx)
    · exact hgap
    · rename_i wR; exact hgap.imp (hR_gap wR hR) id
    · rename_i wL; exact hgap.imp id (hL_gap wL hL)
    · rename_i wL wR; exact hgap.imp (hR_gap wR hR) (hL_gap wL hL)

/-- `algorithm1Step` preserves pairwise disjointness of active windows. -/
theorem algorithm1Step_disjoint (W : List RecurrenceWindow) (t : ℕ)
    (hne : ∀ w ∈ W, w.Nonempty) (hsep : W.Pairwise RecurrenceWindow.Separated) :
    (algorithm1Step W t).Pairwise RecurrenceWindow.Disjoint :=
  (algorithm1Step_separated W t hne hsep).imp (fun h => RecurrenceWindow.separated_imp_disjoint h)

/-- Pair list elements with consecutive indices starting at `start`. -/
@[nolint defsWithUnderscore, expose] def indexFrom (start : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (start, x) :: indexFrom (start + 1) xs

/-- Insert an `(index, value)` pair stably by non-decreasing value. -/
@[nolint defsWithUnderscore, expose] def insertIndexedVal (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs => if p.2 ≤ q.2 then p :: q :: qs else q :: insertIndexedVal p qs

/-- Sort `(index, value)` pairs stably by non-decreasing value. -/
@[nolint defsWithUnderscore, expose] def sortIndexedVals : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => insertIndexedVal p (sortIndexedVals ps)

/-- Indices of `R` ordered by non-decreasing recurrence-time value `R_{(1)} ≤ \dots ≤ R_{(M+1)}`. -/
@[nolint defsWithUnderscore, expose] def orderStatIndices (R : List ℕ) : List ℕ :=
  (sortIndexedVals (indexFrom 0 R)).map Prod.fst

/-- Auxiliary scan of `algorithm1Step` across a list of recurrence-time indices. -/
@[nolint defsWithUnderscore, expose] def algorithm1WindowsAux (W : List RecurrenceWindow) :
    List ℕ → List (List RecurrenceWindow)
  | [] => []
  | t :: ts => let W' := algorithm1Step W t; W' :: algorithm1WindowsAux W' ts

/-- Sequence of active window sets produced by Algorithm 1 across order statistics of `R`. -/
@[nolint defsWithUnderscore, expose]
def algorithm1Windows (R : List ℕ) : List (List RecurrenceWindow) :=
  algorithm1WindowsAux [] (orderStatIndices R)

private theorem algorithm1WindowsAux_invariant (W : List RecurrenceWindow) (ts : List ℕ)
    (hne : ∀ w ∈ W, w.Nonempty) (hsep : W.Pairwise RecurrenceWindow.Separated) :
    ∀ U ∈ algorithm1WindowsAux W ts,
      (∀ w ∈ U, w.Nonempty) ∧ U.Pairwise RecurrenceWindow.Separated := by
  induction ts generalizing W with
  | nil => simp [algorithm1WindowsAux]
  | cons t ts ih =>
    intro U hU; simp only [algorithm1WindowsAux, List.mem_cons] at hU
    rcases hU with rfl | hmem
    · exact ⟨algorithm1Step_nonempty W t hne, algorithm1Step_separated W t hne hsep⟩
    · exact ih _ (algorithm1Step_nonempty W t hne) (algorithm1Step_separated W t hne hsep) U hmem

/-- Every active window set produced by `algorithm1Windows` consists of non-empty,
pairwise separated (and hence pairwise disjoint) windows. -/
theorem algorithm1Windows_invariant (R : List ℕ) :
    ∀ W ∈ algorithm1Windows R,
      (∀ w ∈ W, w.Nonempty) ∧
        W.Pairwise RecurrenceWindow.Separated ∧
        W.Pairwise RecurrenceWindow.Disjoint := by
  intro W hW
  have hinv := algorithm1WindowsAux_invariant [] (orderStatIndices R) (by simp) .nil W hW
  exact ⟨hinv.1, hinv.2, hinv.2.imp fun h => RecurrenceWindow.separated_imp_disjoint h⟩

/-- Filter active windows to high-intensity segments whose absorbed count exceeds `cStar`. -/
@[nolint defsWithUnderscore, expose]
def filterWindowsByCount (cStar : ℕ) (W : List RecurrenceWindow) :
    List RecurrenceWindow :=
  W.filter (fun w => cStar < w.absorbedCount)

/-- Auxiliary accumulator for `cumulativePositions`. -/
@[nolint defsWithUnderscore, expose] def cumulativePositionsAux (cur : ℕ) : List ℕ → List ℕ
  | [] => [cur]
  | [rLast] => [cur, cur + rLast]
  | r :: rNext :: rest => cur :: cumulativePositionsAux (cur + r + 1) (rNext :: rest)

/-- Cumulative time-axis positions `[0, j_1, \dots, j_M, N]` corresponding to `R`. -/
@[nolint defsWithUnderscore, expose]
def cumulativePositions (R : List ℕ) : List ℕ := cumulativePositionsAux 0 R

private theorem cumulativePositionsAux_ne_nil (cur : ℕ) (R : List ℕ) :
    cumulativePositionsAux cur R ≠ [] := by
  rcases R with _ | ⟨r, _ | ⟨r2, rest⟩⟩ <;> simp [cumulativePositionsAux]

private theorem getLastD_cons_of_ne_nil {α : Type*} (x : α) (xs : List α) (d : α)
    (h : xs ≠ []) : (x :: xs).getLastD d = xs.getLastD d := by
  cases xs with | nil => contradiction | cons y ys => simp [List.getLastD]

private theorem cumulativePositionsAux_getLastD (cur : ℕ) (R : List ℕ) (hne : R ≠ []) :
    (cumulativePositionsAux cur R).getLastD 0 = cur + R.sum + (R.length - 1) := by
  induction R generalizing cur with
  | nil => contradiction
  | cons r rs ih =>
    cases rs with
    | nil => simp [cumulativePositionsAux]
    | cons r2 rest =>
      simp only [cumulativePositionsAux]
      rw [getLastD_cons_of_ne_nil _ _ 0 (cumulativePositionsAux_ne_nil _ _),
        ih (cur + r + 1) (by simp)]
      simp only [List.sum_cons, List.length_cons]; omega

/-- The final cumulative position of `recurrenceTimes E` equals `E.length`. -/
theorem cumulativePositions_recurrenceTimes_last (E : List Bool) :
    (cumulativePositions (recurrenceTimes E)).getLastD 0 = E.length := by
  rw [cumulativePositions, cumulativePositionsAux_getLastD 0 _ (recurrenceTimes_ne_nil E)]
  simpa [recurrenceTimes_length] using recurrenceTimes_sum_add_count_true E

/-- Insert `x : \mathbb{N}` into a strictly increasing list, deduplicating equal entries. -/
@[nolint defsWithUnderscore, expose] def insertSortedUnique (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedUnique x ys

/-- Sort and deduplicate a list of natural numbers in strictly increasing order. -/
@[nolint defsWithUnderscore, expose] def sortUniqueNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedUnique x (sortUniqueNat xs)

private theorem mem_insertSortedUnique (x y : ℕ) (ys : List ℕ) :
    y ∈ insertSortedUnique x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simp [insertSortedUnique]
  | cons z zs ih =>
    simp only [insertSortedUnique]
    split_ifs with h1 h2 <;> [simp; (subst h2; simp only [List.mem_cons]; tauto);
      (simp only [List.mem_cons, ih]; tauto)]

private theorem mem_sortUniqueNat (y : ℕ) (xs : List ℕ) :
    y ∈ sortUniqueNat xs ↔ y ∈ xs := by
  induction xs with | nil => simp [sortUniqueNat] | cons x xs ih =>
    simp [sortUniqueNat, mem_insertSortedUnique, ih]

private theorem pairwise_insertSortedUnique (x : ℕ) (ys : List ℕ)
    (hys : ys.Pairwise (· < ·)) : (insertSortedUnique x ys).Pairwise (· < ·) := by
  induction ys with
  | nil => simp [insertSortedUnique]
  | cons z zs ih =>
    simp only [insertSortedUnique]
    split_ifs with h1 h2
    · exact List.pairwise_cons.mpr ⟨fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu <;>
          [exact h1; exact lt_trans h1 ((List.pairwise_cons.mp hys).1 u hu)], hys⟩
    · exact hys
    · have hp := List.pairwise_cons.mp hys
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_, ih hp.2⟩
      rw [mem_insertSortedUnique] at hu
      rcases hu with rfl | hu <;> [omega; exact hp.1 u hu]

private theorem pairwise_sortUniqueNat (xs : List ℕ) :
    (sortUniqueNat xs).Pairwise (· < ·) := by
  induction xs with | nil => simp [sortUniqueNat] | cons x xs ih =>
    exact pairwise_insertSortedUnique x _ ih

/-- Extract strictly increasing interior change-point locations in `(0, N)` from windows `W`. -/
@[nolint defsWithUnderscore, expose]
def extractWindowBoundaries (R : List ℕ) (W : List RecurrenceWindow) : List ℕ :=
  let pos := cumulativePositions R
  let n := pos.getLastD 0
  let raw := W.flatMap (fun w => [pos.getD w.leftIdx 0, pos.getD (w.rightIdx + 1) n])
  sortUniqueNat (raw.filter (fun b => 0 < b && b < n))

/-- Extracted window boundaries are strictly increasing. -/
theorem extractWindowBoundaries_pairwise_lt (R : List ℕ) (W : List RecurrenceWindow) :
    (extractWindowBoundaries R W).Pairwise (· < ·) := pairwise_sortUniqueNat _

/-- Every extracted window boundary lies strictly inside `(0, N)`. -/
theorem extractWindowBoundaries_mem_Ioo (R : List ℕ) (W : List RecurrenceWindow) :
    ∀ b ∈ extractWindowBoundaries R W, 0 < b ∧ b < (cumulativePositions R).getLastD 0 := by
  intro b hb; rw [extractWindowBoundaries, mem_sortUniqueNat, List.mem_filter] at hb
  simpa using hb.2

/-- Segment lengths induced by `extractWindowBoundaries (recurrenceTimes E) W` sum to `E.length`. -/
theorem segmentBounds_extractWindowBoundaries_sum_length
    (E : List Bool) (W : List RecurrenceWindow) :
    ((segmentBounds E.length (extractWindowBoundaries (recurrenceTimes E) W)).map
      (fun seg => seg.2 - seg.1)).sum = E.length := by
  refine segmentBounds_sum_length E.length _ (extractWindowBoundaries_pairwise_lt _ _) ?_
  intro b hb; have h := extractWindowBoundaries_mem_Ioo (recurrenceTimes E) W b hb
  rwa [cumulativePositions_recurrenceTimes_last] at h

/-- Candidate change-point partitions generated for threshold `cStar`. -/
@[nolint defsWithUnderscore, expose]
def candidatePartitionsForThreshold (R : List ℕ) (cStar : ℕ) : List (List ℕ) :=
  [] :: (algorithm1Windows R).map (fun W =>
    extractWindowBoundaries R (filterWindowsByCount cStar W))

/-- All candidate change-point partitions across thresholds `C^* \in \{0, \dots, M\}`. -/
@[nolint defsWithUnderscore, expose] def candidatePartitions (E : List Bool) : List (List ℕ) :=
  (List.range (E.count true + 1)).flatMap (candidatePartitionsForThreshold (recurrenceTimes E))

private theorem indexFrom_length (start : ℕ) (R : List ℕ) :
    (indexFrom start R).length = R.length := by
  induction R generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [indexFrom, ih]

private theorem insertIndexedVal_length (p : ℕ × ℕ) (qs : List (ℕ × ℕ)) :
    (insertIndexedVal p qs).length = qs.length + 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [insertIndexedVal]; split_ifs <;> simp [ih]

private theorem sortIndexedVals_length (ps : List (ℕ × ℕ)) :
    (sortIndexedVals ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sortIndexedVals, insertIndexedVal_length, ih]

private theorem orderStatIndices_length (R : List ℕ) :
    (orderStatIndices R).length = R.length := by
  simp [orderStatIndices, sortIndexedVals_length, indexFrom_length]

private theorem algorithm1WindowsAux_length (W : List RecurrenceWindow) (ts : List ℕ) :
    (algorithm1WindowsAux W ts).length = ts.length := by
  induction ts generalizing W with
  | nil => rfl
  | cons _ _ ih => simp [algorithm1WindowsAux, ih]

/-- Algorithm 1 produces exactly `R.length` (= `M + 1`) window-set snapshots across the order
statistics of `R`. -/
theorem algorithm1Windows_length (R : List ℕ) :
    (algorithm1Windows R).length = R.length := by
  rw [algorithm1Windows, algorithm1WindowsAux_length, orderStatIndices_length]

/-- For each threshold `cStar`, `candidatePartitionsForThreshold` produces `R.length + 1`
partitions. -/
theorem candidatePartitionsForThreshold_length (R : List ℕ) (cStar : ℕ) :
    (candidatePartitionsForThreshold R cStar).length = R.length + 1 := by
  simp [candidatePartitionsForThreshold, algorithm1Windows_length]

/-- Quadratic candidate count `O(M^2)`: across all `C^* \in \{0, \dots, M\}` (where
`M = E.count true`), Algorithm 1 inspects `(M + 1) * (M + 2)` candidate partitions. -/
theorem candidatePartitions_length (E : List Bool) :
    (candidatePartitions E).length = (E.count true + 1) * (E.count true + 2) := by
  rw [candidatePartitions, List.length_flatMap]
  simp [candidatePartitionsForThreshold_length, recurrenceTimes_length]

/-- 1-based indicator sequence `E_t \in \{0, 1\}` backed by `E : List Bool`. -/
@[nolint defsWithUnderscore, expose] def boolSeqIndicator (E : List Bool) (t : ℕ) : ℕ :=
  if E.getD (t - 1) false then 1 else 0

/-- Choose between two candidate partitions by strictly comparing their penalized losses. -/
@[nolint defsWithUnderscore, expose] noncomputable def chooseBetterPartition
    (loss : List ℕ → ℝ) (best cand : List ℕ) : List ℕ := by
  classical
  exact if loss cand < loss best then cand else best

/-- Algorithm 1 search for optimal Bernoulli change points minimizing `penalizedLoss`
across all thresholds `C^* \in \{0, \dots, M\}`. -/
@[nolint defsWithUnderscore, expose] noncomputable def searchBernoulliChangePoints
    (E : List Bool) (φ : ℕ → ℝ) (Q : ℕ → ℝ) : List ℕ :=
  (candidatePartitions E).foldl
    (chooseBetterPartition (penalizedLoss (boolSeqIndicator E) E.length φ Q)) []

/-! ### Non-Vacuity on Concrete Binary Sequences -/

private theorem foldl_chooseBetter_eq (loss : List ℕ → ℝ) (bestStar : List ℕ)
    (init : List ℕ) (cands : List (List ℕ)) (hmem : bestStar ∈ init :: cands)
    (hstrict : ∀ c ∈ init :: cands, c ≠ bestStar → loss bestStar < loss c) :
    cands.foldl (chooseBetterPartition loss) init = bestStar := by
  induction cands generalizing init with
  | nil => simp only [List.mem_singleton] at hmem; simp [hmem]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hchoose : chooseBetterPartition loss init c =
        if loss c < loss init then c else init := by
      classical
      rfl
    rw [hchoose]
    have htail : ∀ z : List ℕ, (z = c ∨ z = init) →
        ∀ y ∈ z :: cs, y ≠ bestStar → loss bestStar < loss y := fun z hz y hy hne => by
      rw [List.mem_cons] at hy
      rcases hy with hy | hy
      · rw [hy] at hne ⊢
        rcases hz with hz | hz <;> [(rw [hz] at hne ⊢; exact hstrict c (by simp) hne);
          (rw [hz] at hne ⊢; exact hstrict init (by simp) hne)]
      · exact hstrict y (by simp [hy]) hne
    split_ifs with hlt
    · refine ih c ?_ (htail c (Or.inl rfl))
      rcases List.mem_cons.mp hmem with hinit | hmem'
      · rw [← hinit] at hlt
        exact False.elim (not_lt.mpr hlt.le (hstrict c (by simp)
          (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt)))
      · exact hmem'
    · refine ih init ?_ (htail init (Or.inr rfl))
      rcases List.mem_cons.mp hmem with hinit | hmem'
      · simp [hinit]
      · rcases List.mem_cons.mp hmem' with hc | hmem''
        · by_cases hne : init = bestStar
          · simp [hne]
          · exact False.elim (hlt (by rw [← hc]; exact hstrict init (by simp) hne))
        · simp [hmem'']

/-- Concrete 12-point binary sequence with a central high-intensity cluster at indices `5..8`. -/
@[nolint defsWithUnderscore, expose] def exampleSeq : List Bool :=
  [false, false, false, false, true, true, true, true, false, false, false, false]

/-- Concrete verification of `recurrenceTimes` on a two-cluster binary sequence of length 10. -/
theorem example_twoCluster_recurrenceTimes :
    recurrenceTimes [true, true, true, false, false, false, false, true, true, true] =
      [0, 0, 0, 4, 0, 0, 0] := rfl

/-- Concrete verification of Algorithm 1 boundary extraction on `exampleSeq` of length 12. -/
theorem example_middleCluster_boundaries :
    extractWindowBoundaries (recurrenceTimes exampleSeq) [⟨1, 3⟩] = [5, 8] := rfl

private theorem ex_ll_eq (a b c₁ : ℕ) (v : ℝ)
    (hv : (c₁ : ℝ) * Real.log c₁ + (((b - a) - c₁ : ℕ) : ℝ) * Real.log ((b - a) - c₁ : ℕ) -
      ((b - a : ℕ) : ℝ) * Real.log (b - a : ℕ) = v)
    (ha : a < b := by decide) (hc₁ : 0 < c₁ := by decide) (hc₀ : c₁ < b - a := by decide)
    (hcnt : bernoulliSegmentCount (boolSeqIndicator exampleSeq) a b = c₁ := by decide) :
    bernoulliSegmentLogLik (boolSeqIndicator exampleSeq) a b = v := by
  rw [bernoulliSegmentLogLik_eq_counts, hcnt]
  set n := b - a; set c₀ := n - c₁
  have hn_pos : 0 < n := Nat.sub_pos_of_lt ha
  have hc₀_pos : 0 < c₀ := Nat.sub_pos_of_lt hc₀
  rw [Real.log_div (Nat.cast_ne_zero.mpr hc₁.ne') (Nat.cast_ne_zero.mpr hn_pos.ne'),
    Real.log_div (Nat.cast_ne_zero.mpr hc₀_pos.ne') (Nat.cast_ne_zero.mpr hn_pos.ne')]
  have hsum : (c₁ : ℝ) + (c₀ : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hc₀.le
  linear_combination -(Real.log (n : ℝ)) * hsum + hv

private theorem ex_ll_pure (a b : ℕ) (ha : a < b := by decide)
    (hcnt : bernoulliSegmentCount (boolSeqIndicator exampleSeq) a b = b - a ∨
      bernoulliSegmentCount (boolSeqIndicator exampleSeq) a b = 0 := by decide) :
    bernoulliSegmentLogLik (boolSeqIndicator exampleSeq) a b = 0 := by
  have hne : ((b - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt ha)
  rcases hcnt with h | h <;> simp [bernoulliSegmentLogLik_eq_counts, h, div_self hne]

private theorem mul_log_lt_mul_log {a b p q : ℕ}
    (hp : (a : ℝ) ^ p < (b : ℝ) ^ q) (ha : 0 < a := by decide) :
    (p : ℝ) * Real.log a < (q : ℝ) * Real.log b := by
  have h := Real.log_lt_log (by positivity) hp
  rwa [Real.log_pow, Real.log_pow] at h

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [(by norm_num : (4 : ℝ) = 2 ^ (2 : ℕ)), Real.log_pow]; norm_num

private theorem log_six : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [(by norm_num : (6 : ℝ) = 2 * 3), Real.log_mul (by norm_num) (by norm_num)]

private theorem log_eight : Real.log 8 = 3 * Real.log 2 := by
  rw [(by norm_num : (8 : ℝ) = 2 ^ (3 : ℕ)), Real.log_pow]; norm_num

private theorem log_twelve : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
  rw [(by norm_num : (12 : ℝ) = 4 * 3), Real.log_mul (by norm_num) (by norm_num), log_four]

private theorem two_lt_three_log_two : (2 : ℝ) < 3 * Real.log 2 := by
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 8 := by
    rw [(by norm_num : (2 : ℝ) = 1 + 1), Real.exp_add]
    exact lt_trans (mul_lt_mul' hexp1.le hexp1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
  have hlog := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  rwa [log_eight] at hlog

private theorem ex_aic_loss (τ : List ℕ) :
    penalizedLoss (boolSeqIndicator exampleSeq) 12 aicPenalty (fun k => (k : ℝ)) τ =
      -2 * ((segmentBoundsFrom 0 12 τ).map (fun seg =>
        bernoulliSegmentLogLik (boolSeqIndicator exampleSeq) seg.1 seg.2)).sum +
        2 * (τ.length : ℝ) := by
  rw [penalizedLoss_def, segmentBounds_def, aicPenalty_def]

/-- End-to-end non-vacuity check: on `exampleSeq` (`[0,0,0,0,1,1,1,1,0,0,0,0]`) under AIC
(`Q(k) = k`), Algorithm 1 recovers the exact cluster boundaries `[5, 8]`. -/
theorem example_searchBernoulliChangePoints :
    searchBernoulliChangePoints exampleSeq aicPenalty (fun k => (k : ℝ)) = [5, 8] := by
  rw [searchBernoulliChangePoints]
  refine foldl_chooseBetter_eq _ [5, 8] [] (candidatePartitions exampleSeq) (by decide) ?_
  intro c hc hne
  have hcases : c = [] ∨ c = [8] ∨ c = [5, 6] ∨ c = [5, 7] := by revert c hc hne; decide
  have hll_0_5 := ex_ll_eq 0 5 1 (8 * Real.log 2 - 5 * Real.log 5) (by norm_num [log_four]; ring)
  have hll_8_12 := ex_ll_pure 8 12
  have hloss58 :
      penalizedLoss (boolSeqIndicator exampleSeq) 12 aicPenalty (fun k => (k : ℝ)) [5, 8] =
        10 * Real.log 5 - 16 * Real.log 2 + 4 := by
    rw [ex_aic_loss]; simp [hll_0_5, ex_ll_pure 5 8, hll_8_12]; ring
  change penalizedLoss (boolSeqIndicator exampleSeq) 12 aicPenalty (fun k => (k : ℝ)) [5, 8] <
    penalizedLoss (boolSeqIndicator exampleSeq) 12 aicPenalty (fun k => (k : ℝ)) c
  rw [hloss58]
  rcases hcases with rfl | rfl | rfl | rfl
  · have h1 : (1 : ℝ) < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h2 := mul_log_lt_mul_log (by norm_num : (5 : ℝ) ^ 10 < 3 ^ 20)
    norm_num at h2; rw [ex_aic_loss]
    simp [ex_ll_eq 0 12 4 (8 * Real.log 2 - 12 * Real.log 3)
      (by norm_num [log_four, log_eight, log_twelve]; ring)]; linarith
  · have h5 := mul_log_lt_mul_log (by norm_num : (5 : ℝ) ^ 10 < 2 ^ 29)
    norm_num at h5; rw [ex_aic_loss]
    simp [ex_ll_eq 0 8 4 (-8 * Real.log 2)
      (by norm_num [log_four, log_eight]; ring), hll_8_12]
    linarith [two_lt_three_log_two]
  · have h8 := mul_log_lt_mul_log (by norm_num : (2 : ℝ) ^ 8 < 3 ^ 12)
    norm_num at h8; rw [ex_aic_loss]
    simp [hll_0_5, ex_ll_pure 5 6, ex_ll_eq 6 12 2
      (4 * Real.log 2 - 6 * Real.log 3) (by norm_num [log_four, log_six]; ring)]; linarith
  · have h16 := mul_log_lt_mul_log (by norm_num : (2 : ℝ) ^ 16 < 5 ^ 10)
    norm_num at h16; rw [ex_aic_loss]
    simp [hll_0_5, ex_ll_pure 5 7, ex_ll_eq 7 12 1
      (8 * Real.log 2 - 5 * Real.log 5) (by norm_num [log_four]; ring)]; linarith

end Papers.arxiv_2105_05341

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

public import Papers.arxiv_2101_07081.RunDistribution
import Mathlib.Data.List.InsertIdx

/-!
# Exhaustive Generation of Run-Sorted Permutations

Iterative dynamic-programming algorithms for generating all run-sorted permutations of
`{1, ..., n}` partitioned by number of runs, correctness proofs via the bijections `phiEquiv`
and `psiEquiv`, verification of the generated list for `n = 5`, and verification of Table 1
(`1 ≤ n, k ≤ 7`) including the boundary entry `r_{1,1} = 1 ≠ 0`, from Fufa Beyene and Roberto
Mantaci, *Merging-Free Partitions and Run-Sorted Permutations* (`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.oneLineWord1`: 1-indexed one-line list encoding `[π₁, ..., πₙ]`.
* `Papers.arxiv_2101_07081.functionOne` and
  `Papers.arxiv_2101_07081.functionOne_spec`: generation of `RSP^(1)(n, k)` from `RSP(n - 1, k)`.
* `Papers.arxiv_2101_07081.runSortedPermSizeIncByTwo`,
  `Papers.arxiv_2101_07081.runSortedPermSizeIncByTwo_eq`,
  `Papers.arxiv_2101_07081.functionTwo`, and
  `Papers.arxiv_2101_07081.functionTwo_spec`: generation of `RSP^(2)(n, k)` from
  `RSP(n - 2, k - 1)`.
* `Papers.arxiv_2101_07081.runSortedPermutationsGen`,
  `Papers.arxiv_2101_07081.runSortedPermutationsGen_spec`, and
  `Papers.arxiv_2101_07081.length_runSortedPermutationsGen_getElem`: dynamic-programming generator
  of `RSP(n, 1), ..., RSP(n, ⌈n / 2⌉)` and correctness.
* `Papers.arxiv_2101_07081.runSortedPermutationsGen_five`,
  `Papers.arxiv_2101_07081.runSortedCount_table_le_seven`, and
  `Papers.arxiv_2101_07081.runSortedCount_one_one_ne_zero`: Example 43 and Table 1 checks.

## Source correspondence

* Section 3 (`MFPRSP.tex`, lines 244–258, `arXiv:2101.07081v2`): Table 1 for `1 ≤ n, k ≤ 7`.
* Section 6 (`MFPRSP.tex`, lines 556–663, `arXiv:2101.07081v2`): Algorithms 1–4 and Example 43.

## Formalization notes

* `MFPRSP.tex`, line 248 (Table 1, row `n = 1, k = 1`, `arXiv:2101.07081v2`): prints `0` for
  `r_{1,1}`, whereas Theorem 23 (`MFPRSP.tex`, line 272) specifies `r_{1,1} = 1` (proved in
  `runSortedCount_one_one_ne_zero` and `runSortedCount_table_le_seven`).
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### 1-Indexed One-Line Word Encoding -/

/-- 1-indexed one-line list representation `[π(0) + 1, ..., π(n - 1) + 1]` of `π`. -/
def oneLineWord1 {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map fun i => (π i).1 + 1

lemma oneLineWord1_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oneLineWord1 π = (List.finRange n).map fun i => (π i).1 + 1 := by
  rw [oneLineWord1]

@[simp] lemma length_oneLineWord1 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (oneLineWord1 π).length = n := by
  simp [oneLineWord1_def]

lemma getElem_oneLineWord1 {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ}
    (hi : i < (oneLineWord1 π).length) :
    (oneLineWord1 π)[i] = (π ⟨i, by simpa using hi⟩).1 + 1 := by
  simp [oneLineWord1_def]

lemma oneLineWord1_injective {n : ℕ} : Function.Injective (@oneLineWord1 n) := by
  intro π₁ π₂ h
  ext i
  have hi₁ : i.1 < (oneLineWord1 π₁).length := by simp
  have hi₂ : i.1 < (oneLineWord1 π₂).length := by simp
  have hget : (oneLineWord1 π₁)[i.1]'hi₁ = (oneLineWord1 π₂)[i.1]'hi₂ := by simp [h]
  rw [getElem_oneLineWord1 π₁ hi₁, getElem_oneLineWord1 π₂ hi₂] at hget
  exact Nat.succ.inj hget

/-! ### Exhaustive Generation Procedures -/

/-- For each word `w` in `rsp`, insert `n` immediately after every descent `w[t] > w[t + 1]`
and at the end of `w`, generating the 1-indexed words of `RSP^(1)(n, k)`. -/
def functionOne (rsp : List (List ℕ)) (n : ℕ) : List (List ℕ) :=
  rsp.flatMap fun w =>
    ((List.range (w.length - 1)).filterMap fun t =>
      if h : t + 1 < w.length then
        if w[t] > w[t + 1] then some (w.insertIdx (t + 1) n) else none
      else none) ++ [w ++ [n]]

lemma functionOne_def (rsp : List (List ℕ)) (n : ℕ) :
    functionOne rsp n = rsp.flatMap fun w =>
      ((List.range (w.length - 1)).filterMap fun t =>
        if h : t + 1 < w.length then
          if w[t] > w[t + 1] then some (w.insertIdx (t + 1) n) else none
        else none) ++ [w ++ [n]] := by
  rw [functionOne]

/-- Increment entries `> p` in `w` by `1`, find the rightmost index `pos` with entry `≤ p`,
and insert `w.length + 2` and `p + 1` immediately after `pos`. -/
def runSortedPermSizeIncByTwo (w : List ℕ) (p : ℕ) : List ℕ :=
  let wInc := w.map fun x => if x > p then x + 1 else x
  let pos := (List.range wInc.length).foldl
    (fun acc idx => if wInc.getD idx (p + 1) ≤ p then idx else acc) 0
  (wInc.insertIdx (pos + 1) (w.length + 2)).insertIdx (pos + 2) (p + 1)

lemma runSortedPermSizeIncByTwo_def (w : List ℕ) (p : ℕ) :
    runSortedPermSizeIncByTwo w p =
      let wInc := w.map fun x => if x > p then x + 1 else x
      let pos := (List.range wInc.length).foldl
        (fun acc idx => if wInc.getD idx (p + 1) ≤ p then idx else acc) 0
      (wInc.insertIdx (pos + 1) (w.length + 2)).insertIdx (pos + 2) (p + 1) := by
  rw [runSortedPermSizeIncByTwo]

/-- Apply `runSortedPermSizeIncByTwo w p` for every `w ∈ rsp` and `p ∈ {1, ..., w.length}`,
generating the 1-indexed words of `RSP^(2)(n, k)`. -/
def functionTwo (rsp : List (List ℕ)) : List (List ℕ) :=
  rsp.flatMap fun w =>
    ((List.range w.length).map (· + 1)).map fun p => runSortedPermSizeIncByTwo w p

lemma functionTwo_def (rsp : List (List ℕ)) :
    functionTwo rsp = rsp.flatMap fun w =>
      ((List.range w.length).map (· + 1)).map fun p => runSortedPermSizeIncByTwo w p := by
  rw [functionTwo]

private def runSortedStep (rowBeforeLast lastRow : List (List (List ℕ))) (i : ℕ) :
    List (List (List ℕ)) :=
  [functionOne (lastRow.getD 0 []) i] ++
    ((List.range ((i + 1) / 2 - 1)).map fun idx =>
      functionOne (lastRow.getD (idx + 1) []) i ++
        functionTwo (rowBeforeLast.getD idx [])) ++
    [[]]

private def runSortedRows : ℕ → List (List (List ℕ)) × List (List (List ℕ))
  | 0 => ([], [])
  | 1 => ([], [[[1]]])
  | 2 => ([[[1]]], [[[1, 2]], []])
  | m + 3 =>
    let prev := runSortedRows (m + 2)
    (prev.2, runSortedStep prev.1 prev.2 (m + 3))

/-- Iterative dynamic-programming generator returning `[RSP(n, 1), ..., RSP(n, ⌈n / 2⌉)]`
(followed by a trailing empty bucket for `n ≥ 2`) as 1-indexed lists. -/
def runSortedPermutationsGen : ℕ → List (List (List ℕ))
  | 0 => []
  | 1 => [[[1]]]
  | n + 2 => (runSortedRows (n + 2)).2

/-- Verification of `runSortedPermutationsGen 5` and its bucket lengths `[1, 11, 3, 0]`. -/
theorem runSortedPermutationsGen_five :
    runSortedPermutationsGen 5 =
      [[[1, 2, 3, 4, 5]],
       [[1, 3, 4, 5, 2], [1, 3, 4, 2, 5], [1, 3, 5, 2, 4], [1, 3, 2, 4, 5],
        [1, 4, 5, 2, 3], [1, 4, 2, 3, 5], [1, 2, 4, 5, 3], [1, 2, 4, 3, 5],
        [1, 5, 2, 3, 4], [1, 2, 5, 3, 4], [1, 2, 3, 5, 4]],
       [[1, 5, 2, 4, 3], [1, 4, 2, 5, 3], [1, 3, 2, 5, 4]],
       []] ∧
    ((runSortedPermutationsGen 5).map List.length = [1, 11, 3, 0]) ∧
    (((runSortedPermutationsGen 5).map List.length).sum = 15) := by
  decide

/-! ### Correctness of Algorithms 1–4 -/

private lemma insertIdx_length_self {α : Type*} (l : List α) (a : α) :
    l.insertIdx l.length a = l ++ [a] := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons, List.insertIdx_succ_cons, ih, List.cons_append]

private lemma pairwise_lt_sort_fin' {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  exact lt_of_le_of_ne ((List.pairwise_iff_getElem.1 (S.pairwise_sort (· ≤ ·))) i j hi hj hij)
    fun h => Nat.ne_of_lt hij <| congrArg Fin.val <| (List.nodup_iff_injective_getElem.1
      (S.sort_nodup (· ≤ ·))) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h

private lemma zero_mem_runStarts' {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    (⟨0, hn⟩ : Fin n) ∈ runStarts π :=
  (mem_runStarts_iff).2 fun h => (Nat.not_lt_zero 0 h).elim

private lemma sort_zero_runStarts' {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ((runStarts π).sort (· ≤ ·))[0]'(by
      rw [length_sort]; exact card_pos.2 ⟨_, zero_mem_runStarts' hn π⟩) = ⟨0, hn⟩ := by
  have hl : 0 < ((runStarts π).sort (· ≤ ·)).length := by
    rw [length_sort]; exact card_pos.2 ⟨_, zero_mem_runStarts' hn π⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 (zero_mem_runStarts' hn π))
  rcases Nat.eq_zero_or_pos q with rfl | hqp
  · exact hqe
  · have := (List.pairwise_iff_getElem.1 (pairwise_lt_sort_fin' _)) 0 q hl hq hqp
    rw [hqe] at this; exact (Nat.not_lt_zero _ this).elim

private lemma pred_lt_of_notMem_runStarts' {n : ℕ} (π : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j ∉ runStarts π) : ∃ _ : 0 < j.1, π ⟨j.1 - 1, by omega⟩ < π j := by
  rw [mem_runStarts_iff] at hj; push Not at hj; rcases hj with ⟨hpos, hle⟩
  exact ⟨hpos, lt_of_le_of_ne hle fun h => by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega⟩

private lemma apply_lt_of_no_runStart' {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hno : ∀ k : Fin n, i < k → k ≤ j → k ∉ runStarts π) : π i < π j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d + 1 :=
    ⟨j.1 - i.1 - 1, by have : i.1 < j.1 := hij; omega⟩
  induction d generalizing j with
  | zero => exact (Fin.ext (by dsimp; omega) : i = ⟨j.1 - 1, by omega⟩) ▸
      (pred_lt_of_notMem_runStarts' π (hno j hij le_rfl)).2
  | succ d ih =>
    let j' : Fin n := ⟨i.1 + d + 1, by omega⟩
    have hj'j : j' < j := by change i.1 + d + 1 < j.1; omega
    exact lt_trans (ih (by change i.1 < i.1 + d + 1; omega)
        (fun k hik hk => hno k hik (le_trans hk (le_of_lt hj'j))) rfl)
      ((Fin.ext (by dsimp [j']; omega) : j' = ⟨j.1 - 1, by omega⟩) ▸
        (pred_lt_of_notMem_runStarts' π (hno j hij le_rfl)).2)

private lemma apply_lt_of_mem_runStarts_lt' {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    {s j : Fin n} (hs : s ∈ runStarts π) (hsj : s < j) : π s < π j := by
  set S := {t ∈ runStarts π | t ≤ j}
  have hSne : S.Nonempty := ⟨s, mem_filter.2 ⟨hs, le_of_lt hsj⟩⟩
  set t₀ := S.max' hSne; have ht₀ := max'_mem S hSne
  have ht₀_le : π t₀ ≤ π j := (eq_or_lt_of_le (mem_filter.1 ht₀).2).elim
    (fun h => le_of_eq (congrArg π h)) fun hlt => le_of_lt (apply_lt_of_no_runStart' π hlt
      fun k htk hkj hk => not_lt_of_ge (le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) htk)
  rcases eq_or_lt_of_le (le_max' S s (mem_filter.2 ⟨hs, le_of_lt hsj⟩)) with hst₀ | hslt
  · exact apply_lt_of_no_runStart' π hsj fun k hsk hkj hk =>
      not_lt_of_ge (hst₀ ▸ le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) hsk
  · exact lt_of_lt_of_le (isRunSorted_iff.1 hπ s hs t₀ (mem_filter.1 ht₀).1 hslt) ht₀_le

private lemma apply_zero_of_isRunSorted' {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    (hn : 0 < n) : π ⟨0, hn⟩ = ⟨0, hn⟩ := by
  have h0 : π ⟨0, hn⟩ ∈ rlMin π := by
    rw [mem_rlMin_iff, π.symm_apply_apply]
    exact fun _ => apply_lt_of_mem_runStarts_lt' hπ (zero_mem_runStarts' hn π)
  rw [mem_rlMin_iff, π.symm_apply_apply] at h0; refine le_antisymm ?_ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos (π.symm ⟨0, hn⟩).1 with heq | hlt
  · exact le_of_eq ((congrArg π (Fin.ext heq)).symm.trans (π.apply_symm_apply _))
  · exact le_of_lt (by simpa using h0 (π.symm ⟨0, hn⟩) hlt)

private lemma oneLineWord1_insertMaxAtPos {m : ℕ} (p : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) :
    oneLineWord1 (insertMaxAtPos p σ) = (oneLineWord1 σ).insertIdx p.1 (m + 2) := by
  have hp_le : p.1 ≤ (oneLineWord1 σ).length := by simp [Nat.le_of_lt_succ p.2]
  apply List.ext_getElem
  · simp [List.length_insertIdx_of_le_length hp_le]
  · intro i hi₁ hi₂
    have him : i < m + 2 := by rw [length_oneLineWord1] at hi₁; exact hi₁
    rw [getElem_oneLineWord1]
    rcases lt_trichotomy i p.1 with hlt | rfl | hgt
    · rw [List.getElem_insertIdx_of_lt hlt, getElem_oneLineWord1]
      have hsuc : (⟨i, him⟩ : Fin (m + 2)) = p.succAbove ⟨i, by omega⟩ :=
        (p.succAbove_of_castSucc_lt ⟨i, by omega⟩ (Fin.lt_def.2 hlt)).symm
      rw [hsuc, insertMaxAtPos_apply_succAbove]; rfl
    · rw [List.getElem_insertIdx_self (by rw [List.length_insertIdx_of_le_length hp_le]; omega)]
      have hsame : (⟨p.1, him⟩ : Fin (m + 2)) = p := Fin.ext rfl
      rw [hsame, insertMaxAtPos_apply_same]; rfl
    · have hk' : p.1 + (i - p.1 - 1) < (oneLineWord1 σ).length := by simp; omega
      have hk : p.1 + (i - p.1 - 1) + 1 < ((oneLineWord1 σ).insertIdx p.1 (m + 2)).length := by
        simpa [show p.1 + (i - p.1 - 1) + 1 = i by omega] using hi₂
      have hget := List.getElem_insertIdx_add_succ (oneLineWord1 σ) (m + 2) p.1 (i - p.1 - 1) hk' hk
      have hidx : (oneLineWord1 σ)[p.1 + (i - p.1 - 1)]'hk' =
          (oneLineWord1 σ)[i - 1]'(by simp; omega) := by
        congr 1; omega
      rw [show ((oneLineWord1 σ).insertIdx p.1 (m + 2))[i]'hi₂ =
          ((oneLineWord1 σ).insertIdx p.1 (m + 2))[p.1 + (i - p.1 - 1) + 1]'hk by congr 1; omega,
        hget, hidx, getElem_oneLineWord1]
      have hsuc : (⟨i, him⟩ : Fin (m + 2)) = p.succAbove ⟨i - 1, by omega⟩ := by
        rw [p.succAbove_of_le_castSucc ⟨i - 1, by omega⟩ (Fin.le_def.2 (by dsimp; omega))]
        exact Fin.ext (by dsimp; omega)
      rw [hsuc, insertMaxAtPos_apply_succAbove]; rfl

private def functionOneStep (n : ℕ) (w : List ℕ) : List (List ℕ) :=
  ((List.range (w.length - 1)).filterMap fun t =>
    if h : t + 1 < w.length then
      if w[t] > w[t + 1] then some (w.insertIdx (t + 1) n) else none
    else none) ++ [w ++ [n]]

private lemma functionOneStep_spec {m k : ℕ} (hk : 1 ≤ k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    (functionOneStep (m + 2) (oneLineWord1 σ.1)).Nodup ∧
      ∀ w' : List ℕ, w' ∈ functionOneStep (m + 2) (oneLineWord1 σ.1) ↔
        ∃ i : Fin k, oneLineWord1 (phiMap i σ) = w' := by
  let w := oneLineWord1 σ.1
  have hlen : w.length - 1 = m := by simp [w]
  let stepFn : ℕ → Option (List ℕ) := fun t =>
    if h : t + 1 < w.length then
      if w[t] > w[t + 1] then some (w.insertIdx (t + 1) (m + 2)) else none
    else none
  let pref := (List.range m).filterMap stepFn
  have hstep_eq : functionOneStep (m + 2) w = pref ++ [w ++ [m + 2]] := by
    simp [functionOneStep, pref, stepFn, hlen]
  have hstep_some : ∀ {t : ℕ} {b : List ℕ}, t ∈ List.range m → stepFn t = some b →
      ∃ (ht : t + 1 < m + 1),
        (⟨t + 1, ht⟩ : Fin (m + 1)) ∈ runStarts σ.1 ∧
          b = oneLineWord1 (insertMaxAtPos ⟨t + 1, by omega⟩ σ.1) := by
    intro t b ht hfb
    have htm : t < m := List.mem_range.1 ht
    have htw : t + 1 < w.length := by simp [w]; omega
    simp only [stepFn, htw, ↓reduceDIte] at hfb
    split_ifs at hfb with hdesc
    · simp only [Option.some.injEq] at hfb
      have hrs : (⟨t + 1, by omega⟩ : Fin (m + 1)) ∈ runStarts σ.1 := by
        rw [mem_runStarts_iff]; intro _
        rw [getElem_oneLineWord1, getElem_oneLineWord1] at hdesc
        exact Nat.succ_lt_succ_iff.1 hdesc
      refine ⟨by omega, hrs, hfb.symm.trans ?_⟩
      exact (oneLineWord1_insertMaxAtPos ⟨t + 1, by omega⟩ σ.1).symm
  have happ_eq : w ++ [m + 2] = oneLineWord1 (insertMaxAtPos (Fin.last (m + 1)) σ.1) := by
    have hlen' : (oneLineWord1 σ.1).length = m + 1 := length_oneLineWord1 σ.1
    have h1 := insertIdx_length_self (oneLineWord1 σ.1) (m + 2)
    rw [hlen'] at h1
    rw [oneLineWord1_insertMaxAtPos, Fin.val_last, h1]
  have hpref_nodup : pref.Nodup := by
    refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) List.nodup_range
    rw [Option.mem_def] at ha ha'
    by_cases ham : a ∈ List.range m
    · by_cases ha'm : a' ∈ List.range m
      · obtain ⟨_, _, hba⟩ := hstep_some ham ha
        obtain ⟨_, _, hba'⟩ := hstep_some ha'm ha'
        have hperm := oneLineWord1_injective (hba.symm.trans hba')
        have hsymm := congrArg (fun τ : Equiv.Perm (Fin (m + 2)) => τ.symm (Fin.last (m + 1)))
          hperm
        rw [insertMaxAtPos_symm_last, insertMaxAtPos_symm_last] at hsymm
        have hv := congrArg Fin.val hsymm; dsimp at hv; omega
      · exfalso
        have : ¬ a' + 1 < w.length := by simp [w]; rw [List.mem_range] at ha'm; omega
        simp [stepFn, this] at ha'
    · exfalso
      have : ¬ a + 1 < w.length := by simp [w]; rw [List.mem_range] at ham; omega
      simp [stepFn, this] at ha
  have hnot_mem : w ++ [m + 2] ∉ pref := by
    intro hmem; rcases List.mem_filterMap.1 hmem with ⟨t, ht, hft⟩
    obtain ⟨htm, _, hbeq⟩ := hstep_some ht hft
    have hperm := oneLineWord1_injective (happ_eq.symm.trans hbeq)
    have hsymm := congrArg (fun τ : Equiv.Perm (Fin (m + 2)) => τ.symm (Fin.last (m + 1))) hperm
    rw [insertMaxAtPos_symm_last, insertMaxAtPos_symm_last] at hsymm
    have hv := congrArg Fin.val hsymm; dsimp at hv; omega
  have hnodup : (functionOneStep (m + 2) w).Nodup := by
    rw [hstep_eq, List.nodup_append]
    exact ⟨hpref_nodup, List.nodup_singleton _, fun x hx y hy heq => by
      rw [List.mem_singleton] at hy; subst hy heq; exact hnot_mem hx⟩
  refine ⟨hnodup, fun w' => ?_⟩
  rw [hstep_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro (hmem | rfl)
    · rcases List.mem_filterMap.1 hmem with ⟨t, ht, hft⟩
      obtain ⟨htm, hrs, hbeq⟩ := hstep_some ht hft
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hrs)
      have hLlen : ((runStarts σ.1).sort (· ≤ ·)).length = k := by
        rw [length_sort, ← runCount_def, σ.2.2]
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by
        subst h; rw [sort_zero_runStarts' (Nat.succ_pos m) σ.1] at hj_eq
        have := congrArg Fin.val hj_eq; dsimp at this; omega
      let i : Fin k := ⟨j - 1, by omega⟩
      refine ⟨i, ?_⟩
      have hi_lt : i.1 + 1 < k := by dsimp [i]; omega
      have hp_eq : phiPos i σ = (⟨t + 1, by omega⟩ : Fin (m + 2)) := by
        rw [phiPos_def, dite_eq_left hi_lt]
        have hsub : (⟨t + 1, by omega⟩ : Fin (m + 2)) =
            (⟨t + 1, htm⟩ : Fin (m + 1)).castSucc := rfl
        rw [hsub]; congr 1
        have heq_idx : i.1 + 1 = j := by dsimp [i]; omega
        rw [← hj_eq]; congr 1
      rw [phiMap_def, hp_eq]; exact hbeq.symm
    · let i : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      refine ⟨i, ?_⟩
      have hp_eq : phiPos i σ = Fin.last (m + 1) :=
        (phiPos_eq_last_iff i σ).2 (Nat.sub_add_cancel hk)
      rw [phiMap_def, hp_eq]; exact happ_eq.symm
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 + 1 = k
    · right
      have hp_eq : phiPos i σ = Fin.last (m + 1) := (phiPos_eq_last_iff i σ).2 hi
      rw [phiMap_def, hp_eq]; exact happ_eq.symm
    · left; rw [List.mem_filterMap]
      have hi_lt : i.1 + 1 < k := by have := i.2; omega
      have hlen_sort : ((runStarts σ.1).sort (· ≤ ·)).length = k := by
        rw [length_sort, ← runCount_def, σ.2.2]
      have hlt_sort : i.1 + 1 < ((runStarts σ.1).sort (· ≤ ·)).length := by omega
      let s := ((runStarts σ.1).sort (· ≤ ·))[i.1 + 1]'hlt_sort
      have hs_mem : s ∈ runStarts σ.1 :=
        (mem_sort (· ≤ ·)).1 (List.getElem_mem hlt_sort)
      have hs_pos : 0 < s.1 := by
        have hlt := (List.pairwise_iff_getElem.1 (pairwise_lt_sort_fin' (runStarts σ.1)))
          0 (i.1 + 1) (Nat.zero_lt_of_lt hlt_sort) hlt_sort (Nat.succ_pos i.1)
        rw [sort_zero_runStarts' (Nat.succ_pos m) σ.1] at hlt
        exact hlt
      let t := s.1 - 1
      have htm : t < m := by have := s.2; omega
      have htw : t + 1 < w.length := by simp [w]; omega
      have hdesc : w[t]'(by omega) > w[t + 1]'htw := by
        rw [getElem_oneLineWord1, getElem_oneLineWord1]
        have hs_eq : (⟨t + 1, by omega⟩ : Fin (m + 1)) = s := Fin.ext (by dsimp [t]; omega)
        have hdrop := (mem_runStarts_iff.1 (hs_eq ▸ hs_mem)) (Nat.succ_pos t)
        exact Nat.succ_lt_succ hdrop
      refine ⟨t, List.mem_range.2 htm, ?_⟩
      simp only [stepFn, htw, ↓reduceDIte, hdesc, ↓reduceIte, Option.some.injEq]
      rw [phiMap_def, phiPos_def, dite_eq_left hi_lt, oneLineWord1_insertMaxAtPos]
      congr 2; dsimp [t]; omega

/-- `functionOne` generates without duplicates the exact list of 1-indexed words of
`RSP^(1)(m + 2, k)` from a duplicate-free list of the 1-indexed words of `RSP(m + 1, k)`. -/
theorem functionOne_spec {m k : ℕ} (hk : 1 ≤ k) {rsp : List (List ℕ)}
    (hnodup : rsp.Nodup)
    (hmem : ∀ w : List ℕ, w ∈ rsp ↔ ∃ σ : Equiv.Perm (Fin (m + 1)),
      IsRunSorted σ ∧ runCount σ = k ∧ oneLineWord1 σ = w) :
    (functionOne rsp (m + 2)).Nodup ∧
      ∀ w' : List ℕ, w' ∈ functionOne rsp (m + 2) ↔
        ∃ π' : Equiv.Perm (Fin (m + 2)),
          IsCaseOneRSP π' ∧ runCount π' = k ∧ oneLineWord1 π' = w' := by
  have hfn : functionOne rsp (m + 2) = rsp.flatMap (functionOneStep (m + 2)) := rfl
  rw [hfn]
  have hstep_nodup : ∀ w ∈ rsp, (functionOneStep (m + 2) w).Nodup := fun w hw => by
    obtain ⟨σ, hσ, hcnt, rfl⟩ := (hmem w).1 hw
    exact (functionOneStep_spec hk ⟨σ, hσ, hcnt⟩).1
  have hpair : rsp.Pairwise (Function.onFun List.Disjoint (functionOneStep (m + 2))) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    rw [Function.onFun, List.disjoint_left]
    intro w' hwa hwb
    obtain ⟨σ₁, hσ₁, hcnt₁, h1⟩ := (hmem rsp[a]).1 (List.getElem_mem ha)
    obtain ⟨σ₂, hσ₂, hcnt₂, h2⟩ := (hmem rsp[b]).1 (List.getElem_mem hb)
    rw [← h1] at hwa; rw [← h2] at hwb
    obtain ⟨i₁, hi₁⟩ := (functionOneStep_spec hk ⟨σ₁, hσ₁, hcnt₁⟩).2 w' |>.1 hwa
    obtain ⟨i₂, hi₂⟩ := (functionOneStep_spec hk ⟨σ₂, hσ₂, hcnt₂⟩).2 w' |>.1 hwb
    have hperm := oneLineWord1_injective (hi₁.trans hi₂.symm)
    have herase := congrArg eraseMaxPerm hperm
    rw [eraseMaxPerm_phiMap, eraseMaxPerm_phiMap] at herase
    have hw_eq : rsp[a] = rsp[b] := h1.symm.trans ((congrArg oneLineWord1 herase).trans h2)
    exact Nat.ne_of_lt hab ((List.nodup_iff_injective_getElem.1 hnodup)
      (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hw_eq |> congrArg Fin.val)
  refine ⟨List.nodup_flatMap.2 ⟨hstep_nodup, hpair⟩, fun w' => ?_⟩
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, hw'⟩
    obtain ⟨σ, hσ, hcnt, rfl⟩ := (hmem w).1 hw
    obtain ⟨i, hi⟩ := (functionOneStep_spec hk ⟨σ, hσ, hcnt⟩).2 w' |>.1 hw'
    have hcase := phiMap_isCaseOneRSP i ⟨σ, hσ, hcnt⟩
    exact ⟨phiMap i ⟨σ, hσ, hcnt⟩, hcase.1, hcase.2, hi⟩
  · rintro ⟨π', h1, hcnt, rfl⟩
    let res := (phiEquiv m k hk).symm ⟨π', h1, hcnt⟩
    have hw_mem : oneLineWord1 res.2.1 ∈ rsp := (hmem _).2 ⟨res.2.1, res.2.2.1, res.2.2.2, rfl⟩
    have hphi : phiMap res.1 res.2 = π' := by
      have h := congrArg Subtype.val ((phiEquiv m k hk).apply_symm_apply ⟨π', h1, hcnt⟩)
      rw [phiEquiv_apply_coe] at h
      exact h
    refine ⟨oneLineWord1 res.2.1, hw_mem, ?_⟩
    exact (functionOneStep_spec hk res.2).2 _ |>.2 ⟨res.1, congrArg oneLineWord1 hphi⟩

private lemma foldl_max_idx (P : ℕ → Bool) (h0 : P 0 = true) :
    ∀ (n : ℕ) (hn : 0 < n),
      (List.range n).foldl (fun acc idx => if P idx then idx else acc) 0 =
        ((Finset.range n).filter fun idx => P idx = true).max'
          ⟨0, mem_filter.2 ⟨mem_range.2 hn, h0⟩⟩ := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
        ite_eq_left (by simpa using h0)]
      exact (le_antisymm
        (Finset.max'_le _ _ _ fun x hx => by have := mem_range.1 (mem_filter.1 hx).1; omega)
        (Finset.le_max' _ 0 (mem_filter.2 ⟨mem_range.2 hn, h0⟩))).symm
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hPn : P n = true
      · simp only [hPn, ↓reduceIte]
        exact (le_antisymm
          (Finset.max'_le _ _ _ fun x hx => Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hx).1))
          (Finset.le_max' _ n (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_self n), hPn⟩))).symm
      · simp only [hPn, Bool.false_eq_true, ↓reduceIte, ih hnpos]
        congr 1; ext x; simp only [mem_filter, mem_range]
        refine ⟨fun ⟨hx, hPx⟩ => ⟨Nat.lt_succ_of_lt hx, hPx⟩, fun ⟨hx, hPx⟩ => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hlt | rfl
        · exact ⟨hlt, hPx⟩
        · exact (hPn hPx).elim

/-- For any run-sorted permutation `π : Equiv.Perm (Fin m)` and `i : Fin m`,
`runSortedPermSizeIncByTwo (oneLineWord1 π) (i.1 + 1)` produces the 1-indexed word of
`psiMap i π`. -/
theorem runSortedPermSizeIncByTwo_eq {m : ℕ} {π : Equiv.Perm (Fin m)} (hπ : IsRunSorted π)
    (i : Fin m) :
    runSortedPermSizeIncByTwo (oneLineWord1 π) (i.1 + 1) = oneLineWord1 (psiMap i π) := by
  have hm : 0 < m := i.pos
  let p := i.1 + 1
  let w := oneLineWord1 π
  let wInc := w.map fun x => if x > p then x + 1 else x
  have hwInc_len : wInc.length = m := by simp [wInc, w]
  have hwInc_get : ∀ j : Fin m,
      wInc[j.1]'(by omega) = (psiValEmb i (π j)).1 + 1 := fun j => by
    dsimp [wInc]
    rw [List.getElem_map, getElem_oneLineWord1]
    have hfj : (⟨j.1, by simp⟩ : Fin m) = j := rfl
    rw [hfj]; by_cases hle : π j ≤ i
    · have hngt : ¬ (π j).1 + 1 > p := by dsimp [p]; have : (π j).1 ≤ i.1 := hle; omega
      rw [ite_eq_right hngt, psiValEmb_le hle]; rfl
    · have hgt_fin : i < π j := not_le.1 hle
      have hgt : (π j).1 + 1 > p := by dsimp [p]; have : i.1 < (π j).1 := hgt_fin; omega
      rw [ite_eq_left hgt, psiValEmb_gt hgt_fin]; rfl
  let P : ℕ → Bool := fun idx => decide (wInc.getD idx (p + 1) ≤ p)
  have hP_iff : ∀ j : Fin m, P j.1 = true ↔ π j ≤ i := fun j => by
    dsimp [P]; rw [decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some, hwInc_get j]
    by_cases hle : π j ≤ i
    · rw [psiValEmb_le hle]; rw [Fin.le_def]; dsimp [p]; constructor <;> intro <;> omega
    · have hgt : i < π j := not_le.1 hle
      rw [psiValEmb_gt hgt]; rw [Fin.le_def]; dsimp [p]; have : i.1 < (π j).1 := hgt
      constructor <;> intro <;> omega
  have hπ0 : π ⟨0, hm⟩ = ⟨0, hm⟩ := apply_zero_of_isRunSorted' hπ hm
  have hP0 : P 0 = true := (hP_iff ⟨0, hm⟩).2 (by rw [hπ0]; exact Nat.zero_le _)
  let pos := (List.range wInc.length).foldl
    (fun acc idx => if wInc.getD idx (p + 1) ≤ p then idx else acc) 0
  have hpos_fold : pos = (List.range m).foldl (fun acc idx => if P idx then idx else acc) 0 := by
    simp [pos, hwInc_len, P]
  have hpos_eq : pos = (psiPos i π).1 := by
    rw [hpos_fold, foldl_max_idx P hP0 m hm]
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun idx hidx => ?_
      rcases mem_filter.1 hidx with ⟨hm_idx, hPidx⟩
      have hj : (⟨idx, mem_range.1 hm_idx⟩ : Fin m) ≤ psiPos i π :=
        le_psiPos_of_apply_le ((hP_iff ⟨idx, mem_range.1 hm_idx⟩).1 hPidx)
      exact hj
    · refine Finset.le_max' _ (psiPos i π).1 (mem_filter.2 ⟨mem_range.2 (psiPos i π).2, ?_⟩)
      exact (hP_iff (psiPos i π)).2 (apply_psiPos_le i π)
  rw [runSortedPermSizeIncByTwo_def]
  change (wInc.insertIdx (pos + 1) (w.length + 2)).insertIdx (pos + 2) (p + 1) =
    oneLineWord1 (psiMap i π)
  have hwlen : w.length = m := length_oneLineWord1 π
  have hpos_lt : pos < m := hpos_eq ▸ (psiPos i π).2
  have hlen1 : (wInc.insertIdx (pos + 1) (w.length + 2)).length = m + 1 := by
    rw [List.length_insertIdx_of_le_length (by omega), hwInc_len]
  have hlen2 : ((wInc.insertIdx (pos + 1) (w.length + 2)).insertIdx (pos + 2) (p + 1)).length =
      m + 2 := by
    rw [List.length_insertIdx_of_le_length (by omega), hlen1]
  apply List.ext_getElem
  · rw [hlen2, length_oneLineWord1]
  · intro k hk₁ hk₂
    have hk_m : k < m + 2 := by simpa using hk₂
    rw [getElem_oneLineWord1, psiMap_def]
    rcases le_or_gt k (psiPos i π).1 with hle | hgt
    · have hk_lt1 : k < pos + 1 := by omega
      have hk_lt2 : k < pos + 2 := by omega
      rw [List.getElem_insertIdx_of_lt hk_lt2, List.getElem_insertIdx_of_lt hk_lt1,
        hwInc_get ⟨k, by omega⟩, dite_eq_left (by dsimp; exact hle)]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
      · have hnot1 : ¬ k ≤ (psiPos i π).1 := by omega
        have hk_eq1 : k = pos + 1 := by omega
        have hk_lt2 : k < pos + 2 := by omega
        rw [List.getElem_insertIdx_of_lt hk_lt2]
        conv_lhs => simp only [hk_eq1]
        rw [List.getElem_insertIdx_self (by omega), hwlen,
          dite_eq_right hnot1, dite_eq_left (by dsimp; omega), Fin.val_last]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with heq2 | hgt2
        · have hnot1 : ¬ k ≤ (psiPos i π).1 := by omega
          have hnot2 : ¬ k = (psiPos i π).1 + 1 := by omega
          have hk_eq2 : k = pos + 2 := by omega
          conv_lhs => simp only [hk_eq2]
          rw [List.getElem_insertIdx_self (by omega),
            dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left (by dsimp; omega),
            Fin.val_castSucc, Fin.val_succ]
        · have hnot1 : ¬ k ≤ (psiPos i π).1 := by omega
          have hnot2 : ¬ k = (psiPos i π).1 + 1 := by omega
          have hnot3 : ¬ k = (psiPos i π).1 + 2 := by omega
          have hd1 : (pos + 2) + (k - (pos + 3)) <
              (wInc.insertIdx (pos + 1) (w.length + 2)).length := by omega
          have hd1' : (pos + 2) + (k - (pos + 3)) + 1 <
              ((wInc.insertIdx (pos + 1) (w.length + 2)).insertIdx (pos + 2) (p + 1)).length := by
            simpa [show (pos + 2) + (k - (pos + 3)) + 1 = k by omega] using hk₁
          have hg1 := List.getElem_insertIdx_add_succ (wInc.insertIdx (pos + 1) (w.length + 2))
            (p + 1) (pos + 2) (k - (pos + 3)) hd1 hd1'
          have hd2 : (pos + 1) + (k - (pos + 3)) < wInc.length := by omega
          have hd2' : (pos + 1) + (k - (pos + 3)) + 1 <
              (wInc.insertIdx (pos + 1) (w.length + 2)).length := by
            simpa [show (pos + 1) + (k - (pos + 3)) + 1 = (pos + 2) + (k - (pos + 3)) by omega]
              using hd1
          have hg2 := List.getElem_insertIdx_add_succ wInc (w.length + 2) (pos + 1)
            (k - (pos + 3)) hd2 hd2'
          have hk1_eq : (pos + 2) + (k - (pos + 3)) + 1 = k := by omega
          have hk2_eq : (pos + 1) + (k - (pos + 3)) + 1 = (pos + 2) + (k - (pos + 3)) := by omega
          rw [show ((wInc.insertIdx (pos + 1) (w.length + 2)).insertIdx (pos + 2) (p + 1))[k]'hk₁ =
              ((wInc.insertIdx (pos + 1) (w.length + 2)).insertIdx (pos + 2)
                (p + 1))[(pos + 2) + (k - (pos + 3)) + 1]'hd1' by congr 1; exact hk1_eq.symm,
            hg1,
            show (wInc.insertIdx (pos + 1) (w.length + 2))[(pos + 2) + (k - (pos + 3))]'hd1 =
              (wInc.insertIdx (pos + 1) (w.length + 2))[(pos + 1) + (k - (pos + 3)) + 1]'hd2' by
              congr 1; exact hk2_eq.symm,
            hg2,
            show wInc[(pos + 1) + (k - (pos + 3))]'hd2 = wInc[k - 2]'(by omega) by
              congr 1; omega,
            hwInc_get ⟨k - 2, by omega⟩, dite_eq_right hnot1, dite_eq_right hnot2,
            dite_eq_right hnot3]

private def functionTwoStep (w : List ℕ) : List (List ℕ) :=
  ((List.range w.length).map (· + 1)).map fun p => runSortedPermSizeIncByTwo w p

/-- `functionTwo` generates without duplicates the exact list of 1-indexed words of
`RSP^(2)(m + 2, k)` from a duplicate-free list of the 1-indexed words of `RSP(m, k - 1)`. -/
theorem functionTwo_spec {m k : ℕ} (hk : 1 ≤ k) {rsp : List (List ℕ)}
    (hnodup : rsp.Nodup)
    (hmem : ∀ w : List ℕ, w ∈ rsp ↔ ∃ π : Equiv.Perm (Fin m),
      IsRunSorted π ∧ runCount π = k - 1 ∧ oneLineWord1 π = w) :
    (functionTwo rsp).Nodup ∧
      ∀ w' : List ℕ, w' ∈ functionTwo rsp ↔
        ∃ π' : Equiv.Perm (Fin (m + 2)),
          IsCaseTwoRSP π' ∧ runCount π' = k ∧ oneLineWord1 π' = w' := by
  have hfn : functionTwo rsp = rsp.flatMap functionTwoStep := rfl
  rw [hfn]
  have hstep_spec : ∀ (π : Equiv.Perm (Fin m)), IsRunSorted π → runCount π = k - 1 →
      (functionTwoStep (oneLineWord1 π)).Nodup ∧
        ∀ w', w' ∈ functionTwoStep (oneLineWord1 π) ↔
          ∃ i : Fin m, oneLineWord1 (psiMap i π) = w' := by
    intro π hπ _
    have hmap : functionTwoStep (oneLineWord1 π) =
        (List.finRange m).map fun i : Fin m => oneLineWord1 (psiMap i π) := by
      dsimp [functionTwoStep]
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        have hjm : j < m := by simpa using hj₂
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk]
        exact runSortedPermSizeIncByTwo_eq hπ ⟨j, hjm⟩
    rw [hmap]
    refine ⟨List.Nodup.map (fun i₁ i₂ heq => ?_) (List.nodup_finRange m), fun w' => ?_⟩
    · have hperm := oneLineWord1_injective heq
      have h1 := congrArg (fun τ : Equiv.Perm (Fin (m + 2)) =>
        (τ.symm (Fin.last (m + 1))).1) hperm
      rw [psiMap_symm_last, psiMap_symm_last] at h1
      have hpos_eq : psiPos i₁ π = psiPos i₂ π := Fin.ext (by dsimp at h1; omega)
      have hval := congrArg (fun τ : Equiv.Perm (Fin (m + 2)) =>
        τ (psiPos i₁ π).succ.succ) hperm
      rw [psiMap_apply_insertSucc] at hval
      conv_rhs at hval => rw [hpos_eq, psiMap_apply_insertSucc]
      exact Fin.succ_injective _ (Fin.castSucc_injective _ hval)
    · simp only [List.mem_map, List.mem_finRange, true_and]
  have hpair : rsp.Pairwise (Function.onFun List.Disjoint functionTwoStep) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    rw [Function.onFun, List.disjoint_left]
    intro w' hwa hwb
    obtain ⟨π₁, hπ₁, hcnt₁, h1⟩ := (hmem rsp[a]).1 (List.getElem_mem ha)
    obtain ⟨π₂, hπ₂, hcnt₂, h2⟩ := (hmem rsp[b]).1 (List.getElem_mem hb)
    rw [← h1] at hwa; rw [← h2] at hwb
    obtain ⟨i₁, hi₁⟩ := (hstep_spec π₁ hπ₁ hcnt₁).2 w' |>.1 hwa
    obtain ⟨i₂, hi₂⟩ := (hstep_spec π₂ hπ₂ hcnt₂).2 w' |>.1 hwb
    have hword : oneLineWord1 ((psiEquiv m k hk (i₁, ⟨π₁, hπ₁, hcnt₁⟩) :
        Equiv.Perm (Fin (m + 2)))) =
        oneLineWord1 ((psiEquiv m k hk (i₂, ⟨π₂, hπ₂, hcnt₂⟩) :
        Equiv.Perm (Fin (m + 2)))) := by
      rw [psiEquiv_apply_coe, psiEquiv_apply_coe]; exact hi₁.trans hi₂.symm
    have hperm : psiEquiv m k hk (i₁, ⟨π₁, hπ₁, hcnt₁⟩) =
        psiEquiv m k hk (i₂, ⟨π₂, hπ₂, hcnt₂⟩) := Subtype.ext (oneLineWord1_injective hword)
    have hinj := (psiEquiv m k hk).injective hperm
    have hpeq : π₁ = π₂ := congrArg (fun x => x.2.1) hinj
    have hw_eq : rsp[a] = rsp[b] := h1.symm.trans ((congrArg oneLineWord1 hpeq).trans h2)
    exact Nat.ne_of_lt hab ((List.nodup_iff_injective_getElem.1 hnodup)
      (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hw_eq |> congrArg Fin.val)
  refine ⟨List.nodup_flatMap.2 ⟨fun w hw => ?_, hpair⟩, fun w' => ?_⟩
  · obtain ⟨π, hπ, hcnt, rfl⟩ := (hmem w).1 hw
    exact (hstep_spec π hπ hcnt).1
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨w, hw, hw'⟩
      obtain ⟨π, hπ, hcnt, rfl⟩ := (hmem w).1 hw
      obtain ⟨i, hi⟩ := (hstep_spec π hπ hcnt).2 w' |>.1 hw'
      have hcase := psiMap_isCaseTwoRSP hk i hπ hcnt
      exact ⟨psiMap i π, hcase.1, hcase.2, hi⟩
    · rintro ⟨π', h2, hcnt, rfl⟩
      let res := (psiEquiv m k hk).symm ⟨π', h2, hcnt⟩
      have hw_mem : oneLineWord1 res.2.1 ∈ rsp := (hmem _).2 ⟨res.2.1, res.2.2.1, res.2.2.2, rfl⟩
      have hpsi : psiMap res.1 res.2.1 = π' := by
        have h := congrArg Subtype.val ((psiEquiv m k hk).apply_symm_apply ⟨π', h2, hcnt⟩)
        rw [psiEquiv_apply_coe] at h
        exact h
      refine ⟨oneLineWord1 res.2.1, hw_mem, ?_⟩
      exact (hstep_spec res.2.1 res.2.2.1 res.2.2.2).2 _ |>.2
        ⟨res.1, congrArg oneLineWord1 hpsi⟩

private lemma genBucketInv_one :
    ([[[1]]] : List (List (List ℕ))).length = (1 + 1) / 2 ∧
      ∀ (idx : ℕ) (hidx : idx < ([[[1]]] : List (List (List ℕ))).length),
        ((([[[1]]] : List (List (List ℕ)))[idx]'hidx).Nodup ∧
          ∀ w, w ∈ ([[[1]]] : List (List (List ℕ)))[idx]'hidx ↔
            ∃ π : Equiv.Perm (Fin 1),
              IsRunSorted π ∧ runCount π = idx + 1 ∧ oneLineWord1 π = w) := by
  refine ⟨rfl, fun idx hidx => ?_⟩
  have h0 : idx = 0 := by simp at hidx; omega
  subst h0
  refine ⟨by change ([[1]] : List (List ℕ)).Nodup; decide, fun w => ?_⟩
  simp only [List.getElem_cons_zero, List.mem_singleton]
  constructor
  · rintro rfl
    refine ⟨1, isRunSorted_iff.2 fun a _ b _ h => (ne_of_lt h (Subsingleton.elim a b)).elim,
      ?_, rfl⟩
    have hs : runStarts (1 : Equiv.Perm (Fin 1)) = {0} := by
      ext i; fin_cases i; simp [mem_runStarts_iff]
    rw [runCount_def, hs, card_singleton]
  · rintro ⟨π, _, _, rfl⟩
    have hpi : π = 1 := Subsingleton.elim π 1
    subst hpi; rfl

private lemma genBucketInv_two :
    ([[[1, 2]], []] : List (List (List ℕ))).length = (2 + 1) / 2 + 1 ∧
      ∀ (idx : ℕ) (hidx : idx < ([[[1, 2]], []] : List (List (List ℕ))).length),
        ((([[[1, 2]], []] : List (List (List ℕ)))[idx]'hidx).Nodup ∧
          ∀ w, w ∈ ([[[1, 2]], []] : List (List (List ℕ)))[idx]'hidx ↔
            ∃ π : Equiv.Perm (Fin 2),
              IsRunSorted π ∧ runCount π = idx + 1 ∧ oneLineWord1 π = w) := by
  refine ⟨rfl, fun idx hidx => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 (show idx < 2 from hidx) with h01 | rfl
  · have h0 : idx = 0 := by omega
    subst h0
    refine ⟨by change ([[1, 2]] : List (List ℕ)).Nodup; decide, fun w => ?_⟩
    simp only [List.getElem_cons_zero, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨1, isRunSorted_iff.2 fun a _ b _ hab => ?_, ?_, rfl⟩
      · fin_cases a <;> fin_cases b <;> simp_all
      · have hs : runStarts (1 : Equiv.Perm (Fin 2)) = {0} := by
          ext i; fin_cases i <;> simp [mem_runStarts_iff]
        rw [runCount_def, hs, card_singleton]
    · rintro ⟨π, hπ, _, rfl⟩
      have h0p : π 0 = 0 := apply_zero_of_isRunSorted' hπ Nat.two_pos
      have hne : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0p.symm)) (by decide)
      have h1p : π 1 = 1 := Fin.ext (by have := Fin.val_ne_of_ne hne; have := (π 1).2; dsimp; omega)
      have hpi : π = 1 := Equiv.ext fun x => by fin_cases x <;> [exact h0p; exact h1p]
      subst hpi; rfl
  · refine ⟨List.nodup_nil, fun w => ?_⟩
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.not_mem_nil, false_iff,
      not_exists, not_and]
    intro π hπ hcnt
    have hbd := (runCount_bounds_of_isRunSorted Nat.two_pos hπ).2
    omega

private lemma getD_eq_getElem' {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private lemma runSortedStep_zero (r1 r2 : List (List (List ℕ))) (i : ℕ)
    (h : 0 < (runSortedStep r1 r2 i).length) :
    (runSortedStep r1 r2 i)[0]'h = functionOne (r2.getD 0 []) i := rfl

private lemma runSortedStep_last (r1 r2 : List (List (List ℕ))) {i idx : ℕ} (hi : 2 ≤ i)
    (hlast : idx = (i + 1) / 2) (h : idx < (runSortedStep r1 r2 i).length) :
    (runSortedStep r1 r2 i)[idx]'h = [] := by
  dsimp [runSortedStep]
  obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
  have hk_eq : k = ((List.range ((i + 1) / 2 - 1)).map fun j =>
      functionOne (r2.getD (j + 1) []) i ++ functionTwo (r1.getD j [])).length := by
    simp; omega
  simp_rw [hk]
  rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
  simp_rw [hk_eq, Nat.sub_self]; rfl

private lemma runSortedStep_mid (r1 r2 : List (List (List ℕ))) (i idx : ℕ)
    (h0 : 0 < idx) (hmid : idx < (i + 1) / 2)
    (h : idx < (runSortedStep r1 r2 i).length) :
    (runSortedStep r1 r2 i)[idx]'h =
      functionOne (r2.getD idx []) i ++ functionTwo (r1.getD (idx - 1) []) := by
  dsimp [runSortedStep]
  obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
  have hlt : k < ((List.range ((i + 1) / 2 - 1)).map fun j =>
      functionOne (r2.getD (j + 1) []) i ++ functionTwo (r1.getD j [])).length := by
    simp; omega
  simp_rw [hk]
  rw [List.getElem_cons_succ, List.getElem_append_left hlt,
    List.getElem_map, List.getElem_range]
  simp only [Nat.add_sub_cancel]

private lemma runSortedRows_spec :
    ∀ n : ℕ, 2 ≤ n →
      let p := runSortedRows n
      (p.1.length = (n - 1 + 1) / 2 + (if 2 ≤ n - 1 then 1 else 0) ∧
        ∀ (idx : ℕ) (hidx : idx < p.1.length),
          (p.1[idx]'hidx).Nodup ∧ ∀ w, w ∈ p.1[idx]'hidx ↔
            ∃ π : Equiv.Perm (Fin (n - 1)),
              IsRunSorted π ∧ runCount π = idx + 1 ∧ oneLineWord1 π = w) ∧
      (p.2.length = (n + 1) / 2 + 1 ∧
        ∀ (idx : ℕ) (hidx : idx < p.2.length),
          (p.2[idx]'hidx).Nodup ∧ ∀ w, w ∈ p.2[idx]'hidx ↔
            ∃ π : Equiv.Perm (Fin n),
              IsRunSorted π ∧ runCount π = idx + 1 ∧ oneLineWord1 π = w) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero => exact ⟨genBucketInv_one, genBucketInv_two⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨hprev1, hprev2⟩
    let r1 := (runSortedRows (m + 2)).1
    let r2 := (runSortedRows (m + 2)).2
    have hstep_len : (runSortedStep r1 r2 (m + 3)).length = (m + 3 + 1) / 2 + 1 := by
      simp [runSortedStep]; omega
    refine ⟨hprev2, hstep_len, fun idx hidx => ?_⟩
    rcases eq_or_ne idx 0 with rfl | hidx0
    · have h0_lt : 0 < r2.length := by rw [hprev2.1]; omega
      have hget : r2.getD 0 [] = r2[0]'h0_lt := getD_eq_getElem' r2 0 [] h0_lt
      have hspec1 := functionOne_spec (m := m + 1) (k := 1) le_rfl (hprev2.2 0 h0_lt).1
        (hprev2.2 0 h0_lt).2
      have helem : (runSortedRows (m + 1 + 2)).2[0]'hidx = functionOne (r2.getD 0 []) (m + 3) :=
        runSortedStep_zero r1 r2 (m + 3) hidx
      rw [helem, hget]
      refine ⟨hspec1.1, fun w' => (hspec1.2 w').trans ⟨fun ⟨π', h1, hcnt, hw⟩ =>
        ⟨π', (isCaseOneRSP_iff.1 h1).1, hcnt, hw⟩, fun ⟨π', hπ', hcnt, hw⟩ => ?_⟩⟩
      rcases isCaseOneRSP_or_isCaseTwoRSP hπ' with h1 | h2
      · exact ⟨π', h1, hcnt, hw⟩
      · exfalso
        have hpos := (runCount_bounds_of_isRunSorted (by omega : 1 ≤ m + 2)
          (eraseMaxPerm_isRunSorted hπ')).1
        have hdrop := (isCaseTwoRSP_iff.1 h2).2
        omega
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 (hstep_len ▸ hidx)) with hlast | hmid
      · have helem : (runSortedRows (m + 1 + 2)).2[idx]'hidx = [] :=
          runSortedStep_last r1 r2 (by omega : 2 ≤ m + 3) hlast hidx
        rw [helem]
        refine ⟨List.nodup_nil, fun w' => ?_⟩
        simp only [List.not_mem_nil, false_iff, not_exists, not_and]
        intro π' hπ' hcnt
        have hbd := (runCount_bounds_of_isRunSorted (by omega : 1 ≤ m + 3) hπ').2
        omega
      · have helem : (runSortedRows (m + 1 + 2)).2[idx]'hidx =
            functionOne (r2.getD idx []) (m + 3) ++ functionTwo (r1.getD (idx - 1) []) :=
          runSortedStep_mid r1 r2 (m + 3) idx (Nat.pos_of_ne_zero hidx0) hmid hidx
        have hlt_r2 : idx < r2.length := by rw [hprev2.1]; omega
        have hlt_r1 : idx - 1 < r1.length := by
          rw [hprev1.1]; split_ifs <;> omega
        have hget2 : r2.getD idx [] = r2[idx]'hlt_r2 := getD_eq_getElem' r2 idx [] hlt_r2
        have hget1 : r1.getD (idx - 1) [] = r1[idx - 1]'hlt_r1 :=
          getD_eq_getElem' r1 (idx - 1) [] hlt_r1
        have hspec1 := functionOne_spec (m := m + 1) (k := idx + 1) (by omega)
          (hprev2.2 idx hlt_r2).1 (hprev2.2 idx hlt_r2).2
        have hspec2 := functionTwo_spec (m := m + 1) (k := idx + 1) (by omega)
          (hprev1.2 (idx - 1) hlt_r1).1 (by
            intro w; rw [(hprev1.2 (idx - 1) hlt_r1).2 w]
            simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hidx0)])
        rw [helem, hget2, hget1]
        have hdisj : List.Disjoint (functionOne (r2[idx]'hlt_r2) (m + 3))
            (functionTwo (r1[idx - 1]'hlt_r1)) := by
          rw [List.disjoint_left]; intro w' h1 h2
          obtain ⟨π₁, h1p, h1c, hw1⟩ := (hspec1.2 w').1 h1
          obtain ⟨π₂, h2p, _, hw2⟩ := (hspec2.2 w').1 h2
          have hpeq := oneLineWord1_injective (hw1.trans hw2.symm)
          exact not_isCaseOneRSP_and_isCaseTwoRSP π₁ ⟨h1p, hpeq ▸ h2p⟩
        refine ⟨List.nodup_append.2 ⟨hspec1.1, hspec2.1,
          fun a ha b hb h => hdisj ha (h ▸ hb)⟩, fun w' => ?_⟩
        rw [List.mem_append, hspec1.2, hspec2.2]
        constructor
        · rintro (⟨π', h1, hcnt, hw⟩ | ⟨π', h2, hcnt, hw⟩)
          · exact ⟨π', (isCaseOneRSP_iff.1 h1).1, hcnt, hw⟩
          · exact ⟨π', (isCaseTwoRSP_iff.1 h2).1, hcnt, hw⟩
        · rintro ⟨π', hπ', hcnt, hw⟩
          rcases isCaseOneRSP_or_isCaseTwoRSP hπ' with h1 | h2
          · exact Or.inl ⟨π', h1, hcnt, hw⟩
          · exact Or.inr ⟨π', h2, hcnt, hw⟩

/-- Length of `runSortedPermutationsGen n` for `1 ≤ n`: `(n + 1) / 2` for `n = 1` and
`(n + 1) / 2 + 1` for `2 ≤ n`. -/
theorem runSortedPermutationsGen_length {n : ℕ} (hn : 1 ≤ n) :
    (runSortedPermutationsGen n).length = (n + 1) / 2 + (if 2 ≤ n then 1 else 0) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [runSortedPermutationsGen]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [runSortedPermutationsGen, (runSortedRows_spec (m + 2) (by omega)).2.1]
    simp

/-- Correctness of `runSortedPermutationsGen`: for every `n ≥ 1` and bucket index `idx`,
the bucket `(runSortedPermutationsGen n)[idx]` is duplicate-free and contains the exact
1-indexed words of all run-sorted permutations of `Fin n` with `idx + 1` runs. -/
theorem runSortedPermutationsGen_spec {n : ℕ} (hn : 1 ≤ n) {idx : ℕ}
    (hidx : idx < (runSortedPermutationsGen n).length) :
    ((runSortedPermutationsGen n)[idx]'hidx).Nodup ∧
      ∀ w : List ℕ, w ∈ (runSortedPermutationsGen n)[idx]'hidx ↔
        ∃ π : Equiv.Perm (Fin n),
          IsRunSorted π ∧ runCount π = idx + 1 ∧ oneLineWord1 π = w := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact genBucketInv_one.2 idx hidx
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (runSortedRows_spec (m + 2) (by omega)).2.2 idx hidx

/-- Each bucket length produced by `runSortedPermutationsGen` equals `runSortedCount n k`. -/
theorem length_runSortedPermutationsGen_getElem {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk : k - 1 < (runSortedPermutationsGen n).length) :
    ((runSortedPermutationsGen n)[k - 1]'hk).length = runSortedCount n k := by
  obtain ⟨hnodup, hmem⟩ := runSortedPermutationsGen_spec hn hk
  let L := (runSortedPermutationsGen n)[k - 1]'hk
  rw [runSortedCount_def, ← List.toFinset_card_of_nodup hnodup, ← Fintype.card_coe L.toFinset]
  exact Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ =>
        have hmem_w := (List.mem_toFinset.1 hw)
        let hex := (hmem w).1 hmem_w
        ⟨Classical.choose hex, (Classical.choose_spec hex).1,
          (Classical.choose_spec hex).2.1.trans (Nat.sub_add_cancel hk1)⟩
      invFun := fun ⟨π, hπ, hcnt⟩ =>
        ⟨oneLineWord1 π, List.mem_toFinset.2 ((hmem _).2 ⟨π, hπ, by omega, rfl⟩)⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext <| by
        let hex := (hmem w).1 (List.mem_toFinset.1 hw)
        exact (Classical.choose_spec hex).2.2
      right_inv := fun ⟨π, hπ, hcnt⟩ => Subtype.ext <| by
        let hex := (hmem (oneLineWord1 π)).1 ((hmem _).2 ⟨π, hπ, by omega, rfl⟩)
        exact oneLineWord1_injective (Classical.choose_spec hex).2.2 }

/-! ### Table 1 Verification (`1 ≤ n, k ≤ 7`) -/

/-- Exact table of `runSortedCount n k` (`r_{n,k}`) for `1 ≤ n, k ≤ 7`, showing
`runSortedCount 1 1 = 1` in particular. -/
theorem runSortedCount_table_le_seven :
    (List.range 7).map (fun i => (List.range 7).map (fun j => runSortedCount (i + 1) (j + 1))) =
      [[1, 0, 0, 0, 0, 0, 0],
       [1, 0, 0, 0, 0, 0, 0],
       [1, 1, 0, 0, 0, 0, 0],
       [1, 4, 0, 0, 0, 0, 0],
       [1, 11, 3, 0, 0, 0, 0],
       [1, 26, 25, 0, 0, 0, 0],
       [1, 57, 130, 15, 0, 0, 0]] := by
  have hr := @runSortedCount_recurrence
  have zh (n k : ℕ) (hn : 1 ≤ n) (hk : (n + 1) / 2 < k) :=
    runSortedCount_eq_zero_of_gt_half hn hk
  have z0 (n : ℕ) (hn : 1 ≤ n) := runSortedCount_eq_zero_of_runCount_zero hn
  have h11 : runSortedCount 1 1 = 1 := runSortedCount_one_one
  have h21 : runSortedCount 2 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h11, runSortedCount_zero_zero]
  have h31 : runSortedCount 3 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h21, z0 1 (by omega)]
  have h32 : runSortedCount 3 2 = 1 := by
    rw [hr (by omega) (by omega)]; simp [zh 2 2 (by omega) (by omega), h11]
  have h41 : runSortedCount 4 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h31, z0 2 (by omega)]
  have h42 : runSortedCount 4 2 = 4 := by rw [hr (by omega) (by omega)]; simp [h32, h21]
  have h51 : runSortedCount 5 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h41, z0 3 (by omega)]
  have h52 : runSortedCount 5 2 = 11 := by rw [hr (by omega) (by omega)]; simp [h42, h31]
  have h53 : runSortedCount 5 3 = 3 := by
    rw [hr (by omega) (by omega)]; simp [zh 4 3 (by omega) (by omega), h32]
  have h61 : runSortedCount 6 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h51, z0 4 (by omega)]
  have h62 : runSortedCount 6 2 = 26 := by rw [hr (by omega) (by omega)]; simp [h52, h41]
  have h63 : runSortedCount 6 3 = 25 := by rw [hr (by omega) (by omega)]; simp [h53, h42]
  have h71 : runSortedCount 7 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h61, z0 5 (by omega)]
  have h72 : runSortedCount 7 2 = 57 := by rw [hr (by omega) (by omega)]; simp [h62, h51]
  have h73 : runSortedCount 7 3 = 130 := by rw [hr (by omega) (by omega)]; simp [h63, h52]
  have h74 : runSortedCount 7 4 = 15 := by
    rw [hr (by omega) (by omega)]; simp [zh 6 4 (by omega) (by omega), h53]
  simp [List.range_succ, h11, h21, h31, h32, h41, h42, h51, h52, h53, h61, h62, h63,
    h71, h72, h73, h74, zh]

/-- Witness that `runSortedCount 1 1` is nonzero (`runSortedCount 1 1 = 1 ≠ 0`). -/
theorem runSortedCount_one_one_ne_zero : runSortedCount 1 1 ≠ 0 := by
  rw [runSortedCount_one_one]; decide

end

end Papers.arxiv_2101_07081

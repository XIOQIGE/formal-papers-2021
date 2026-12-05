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

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2101_07081.BlockRotation
public import Papers.arxiv_2101_07081.CanonicalForms
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.Fin.Tuple.Basic
import Papers.arxiv_2101_07081.Flattening

/-!
# Right-to-Left Minima Distribution and Shifted Stirling Enumeration

Bijective recurrences for right-to-left minima in run-sorted permutations and weak left-to-right
maxima in merging-free canonical forms, concrete verification on `149/238/57/6`, and evaluation
as shifted Stirling numbers of the second kind, from Fufa Beyene and Roberto Mantaci,
*Merging-Free Partitions and Run-Sorted Permutations* (`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.examplePartition149`,
  `Papers.arxiv_2101_07081.examplePartition149_isMergingFree`, and
  `Papers.arxiv_2101_07081.flattenPartition_examplePartition149`: worked partition example.
* `Papers.arxiv_2101_07081.rlMinDistCount`,
  `Papers.arxiv_2101_07081.runSortedRlMinRecEquiv`,
  `Papers.arxiv_2101_07081.mergingFreeRGFWeakLrMaxRecEquiv`,
  `Papers.arxiv_2101_07081.rlMinDistCount_recurrence`, and
  `Papers.arxiv_2101_07081.card_mergingFreeRGF_weakLrMax_recurrence`: distribution counts and
  recurrences.
* `Papers.arxiv_2101_07081.runSortedSuccRlMinEquivSetPartitionParts`,
  `Papers.arxiv_2101_07081.rlMinDistCount_eq_stirlingSecond`, and
  `Papers.arxiv_2101_07081.card_mergingFreeRGF_weakLrMax_eq_rlMinDistCount`: Stirling evaluation.

## Source correspondence

* Section 4.1 (`MFPRSP.tex`, lines 325–349, `arXiv:2101.07081v2`): Example 29, Proposition 30
  (``), canonical-form recursion, and shifted Stirling formula.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### Structural Helpers on Run-Sorted Permutations and Sorted Lists -/

private lemma pairwise_lt_sort_fin {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := (S.sortedLT_sort).pairwise
private lemma pred_lt_of_notMem_runStarts {n : ℕ} (π : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j ∉ runStarts π) : ∃ _ : 0 < j.1, π ⟨j.1 - 1, by omega⟩ < π j := by
  rw [mem_runStarts_iff] at hj; push Not at hj; rcases hj with ⟨hpos, hle⟩
  exact ⟨hpos, lt_of_le_of_ne hle fun h => by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega⟩
private lemma apply_lt_of_no_runStart {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hno : ∀ k : Fin n, i < k → k ≤ j → k ∉ runStarts π) : π i < π j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d + 1 :=
    ⟨j.1 - i.1 - 1, by have : i.1 < j.1 := hij; omega⟩
  induction d generalizing j with
  | zero => exact (Fin.ext (by dsimp; omega) : i = ⟨j.1 - 1, by omega⟩) ▸
      (pred_lt_of_notMem_runStarts π (hno j hij le_rfl)).2
  | succ d ih =>
    let j' : Fin n := ⟨i.1 + d + 1, by omega⟩
    have hj'j : j' < j := by change i.1 + d + 1 < j.1; omega
    exact lt_trans (ih (by change i.1 < i.1 + d + 1; omega)
        (fun k hik hk => hno k hik (le_trans hk (le_of_lt hj'j))) rfl)
      ((Fin.ext (by dsimp [j']; omega) : j' = ⟨j.1 - 1, by omega⟩) ▸
        (pred_lt_of_notMem_runStarts π (hno j hij le_rfl)).2)
private lemma apply_lt_of_mem_runStarts_lt {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    {s j : Fin n} (hs : s ∈ runStarts π) (hsj : s < j) : π s < π j := by
  set S := {t ∈ runStarts π | t ≤ j}
  have hSne : S.Nonempty := ⟨s, mem_filter.2 ⟨hs, le_of_lt hsj⟩⟩
  set t₀ := S.max' hSne; have ht₀ := max'_mem S hSne
  have ht₀_le : π t₀ ≤ π j := (eq_or_lt_of_le (mem_filter.1 ht₀).2).elim
    (fun h => le_of_eq (congrArg π h)) fun hlt => le_of_lt (apply_lt_of_no_runStart π hlt
      fun k htk hkj hk => not_lt_of_ge (le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) htk)
  rcases eq_or_lt_of_le (le_max' S s (mem_filter.2 ⟨hs, le_of_lt hsj⟩)) with hst₀ | hslt
  · exact apply_lt_of_no_runStart π hsj fun k hsk hkj hk =>
      not_lt_of_ge (hst₀ ▸ le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) hsk
  · exact lt_of_lt_of_le (isRunSorted_iff.1 hπ s hs t₀ (mem_filter.1 ht₀).1 hslt) ht₀_le
private lemma apply_mem_rlMin_of_mem_runStarts {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) {s : Fin n} (hs : s ∈ runStarts π) : π s ∈ rlMin π := by
  rw [mem_rlMin_iff, π.symm_apply_apply]; exact fun _ => apply_lt_of_mem_runStarts_lt hπ hs
private lemma apply_zero_of_isRunSorted {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    (hn : 0 < n) : π ⟨0, hn⟩ = ⟨0, hn⟩ := by
  have h0 := apply_mem_rlMin_of_mem_runStarts hπ (show (⟨0, hn⟩ : Fin n) ∈ runStarts π from
    mem_runStarts_iff.2 fun h => (Nat.not_lt_zero 0 h).elim)
  rw [mem_rlMin_iff, π.symm_apply_apply] at h0; refine le_antisymm ?_ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos (π.symm ⟨0, hn⟩).1 with heq | hlt
  · exact le_of_eq ((congrArg π (Fin.ext heq)).symm.trans (π.apply_symm_apply _))
  · exact le_of_lt (by simpa using h0 (π.symm ⟨0, hn⟩) hlt)
private lemma apply_last_mem_rlMin {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    π (Fin.last m) ∈ rlMin π := by
  rw [mem_rlMin_iff, π.symm_apply_apply]; exact fun j hj => (not_lt_of_ge (Fin.le_last j) hj).elim

/-! ### Concrete Verification on `149/238/57/6` -/

/-- The merging-free set partition `149/238/57/6` of `Fin 9`
(0-indexed `{{0, 3, 8}, {1, 2, 7}, {4, 6}, {5}}`). -/
def examplePartition149 : SetPartition 9 where
  parts := {{0, 3, 8}, {1, 2, 7}, {4, 6}, {5}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  sup_parts := by decide
  bot_notMem := by decide
private lemma examplePartition149_part (i : Fin 9) : examplePartition149.part i =
    if i ∈ ({0, 3, 8} : Finset (Fin 9)) then {0, 3, 8}
    else if i ∈ ({1, 2, 7} : Finset (Fin 9)) then {1, 2, 7}
    else if i ∈ ({4, 6} : Finset (Fin 9)) then {4, 6} else {5} := by
  fin_cases i <;> apply examplePartition149.part_eq_of_mem <;> decide
private lemma blockMins_examplePartition149 : blockMins examplePartition149 = {0, 1, 4, 5} := by
  ext m; rw [mem_blockMins_iff, examplePartition149_part]; revert m; decide

/-- Verification that `examplePartition149` is merging-free. -/
theorem examplePartition149_isMergingFree : IsMergingFree examplePartition149 := by
  rw [isMergingFree_iff, blockMins_examplePartition149]; intro m₁ hm₁ m₂ hm₂ hm12 hmid
  have hmax : ∀ m ∈ ({0, 1, 4, 5} : Finset (Fin 9)),
      (examplePartition149.part m).max' (examplePartition149.part_nonempty.2 (mem_univ m)) =
        if m = 0 then 8 else if m = 1 then 7 else if m = 4 then 6 else 5 := fun m _ =>
    le_antisymm
      (max'_le _ _ _ fun y hy => by rw [examplePartition149_part] at hy; revert m y hy; decide)
      (le_max' _ _ (by rw [examplePartition149_part]; revert m; decide))
  rw [hmax m₁ hm₁]; revert m₁ m₂ hm₁ hm₂ hm12 hmid; decide

/-- Canonical form of `examplePartition149` (`[0, 1, 1, 0, 2, 3, 2, 1, 0]` in 0-indexed
labels). -/
theorem canonicalForm_examplePartition149 :
    List.ofFn (canonicalForm examplePartition149) = [0, 1, 1, 0, 2, 3, 2, 1, 0] := by
  have hcf : ∀ i : Fin 9, canonicalForm examplePartition149 i =
      ([0, 1, 1, 0, 2, 3, 2, 1, 0] : List ℕ)[i.1]'(by simp [i.2]) := fun i => by
    have hmin :
        (examplePartition149.part i).min' (examplePartition149.part_nonempty.2 (mem_univ i)) =
        ([0, 1, 1, 0, 4, 5, 4, 1, 0] : List (Fin 9))[i.1]'(by simp [i.2]) :=
      le_antisymm (min'_le _ _ (by rw [examplePartition149_part]; revert i; decide))
        (le_min' _ _ _ fun y hy => by rw [examplePartition149_part] at hy; revert i y hy; decide)
    rw [canonicalForm_def, blockMins_examplePartition149, hmin]; revert i; decide
  ext k v; simp only [List.getElem?_ofFn]; by_cases hk : k < 9 <;> simp [hk, hcf]

/-- Flattened one-line permutation of `examplePartition149` (`[0, 3, 8, 1, 2, 7, 4, 6, 5]`). -/
theorem flattenPartition_examplePartition149 :
    List.ofFn (flattenPartition examplePartition149) = [0, 3, 8, 1, 2, 7, 4, 6, 5] := by
  have hsort : ∀ (S : Finset (Fin 9)) (L : List (Fin 9)),
      L.Pairwise (· < ·) → (∀ x, x ∈ S ↔ x ∈ L) → S.sort (· ≤ ·) = L := fun S L hL hm =>
    have : Std.Antisymm (α := Fin 9) (· < ·) := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
    (pairwise_lt_sort_fin S).eq_of_mem_iff hL fun x => (mem_sort (· ≤ ·)).trans (hm x)
  have hfw : flattenWord examplePartition149 = [0, 3, 8, 1, 2, 7, 4, 6, 5] := by
    rw [flattenWord_def, sortedBlocks_def,
      show (blockMins examplePartition149).sort (· ≤ ·) = [0, 1, 4, 5] from by
        rw [blockMins_examplePartition149]; exact hsort _ _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, examplePartition149_part]
    rw [hsort _ [0, 3, 8] (by decide) (by decide), hsort _ [1, 2, 7] (by decide) (by decide),
      hsort _ [4, 6] (by decide) (by decide), hsort _ [5] (by decide) (by decide)]; decide
  ext k v; simp only [List.getElem?_ofFn]
  by_cases hk : k < 9 <;> simp [hk, flattenPartition_apply, hfw]

/-- Right-to-left minima and weak left-to-right maxima of `examplePartition149` coincide with
`{0, 1, 2, 4, 5}` (1-indexed `{1, 2, 3, 5, 6}`). -/
theorem rlMin_and_weakLrMax_examplePartition149 :
    rlMin (flattenPartition examplePartition149) = {0, 1, 2, 4, 5} ∧
      weakLrMax (canonicalForm examplePartition149) = {0, 1, 2, 4, 5} := by
  have hwl : weakLrMax (canonicalForm examplePartition149) = {0, 1, 2, 4, 5} := by
    have hcf : ∀ i : Fin 9, canonicalForm examplePartition149 i =
        ([0, 1, 1, 0, 2, 3, 2, 1, 0] : List ℕ)[i.1]'(by simp [i.2]) := fun i => by
      have h := congrArg (fun L => L[i.1]?) canonicalForm_examplePartition149
      rw [List.getElem?_ofFn] at h; simpa [i.2] using h
    ext i; rw [mem_weakLrMax_iff]; simp only [hcf]; revert i; decide
  exact ⟨(rlMin_flattenPartition_eq_weakLrMax_canonicalForm _).trans hwl, hwl⟩

/-! ### Distribution of Right-to-Left Minima and Shifted Stirling Enumeration -/

/-- The number `h_{n,r}` of run-sorted permutations of `Fin n` with `r` right-to-left minima. -/
def rlMinDistCount (n r : ℕ) : ℕ :=
  Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = r}

lemma rlMinDistCount_def (n r : ℕ) :
    rlMinDistCount n r =
      Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = r} := by
  rw [rlMinDistCount]

/-- Boundary value `h_{0,0} = 1`. -/
theorem rlMinDistCount_zero_zero : rlMinDistCount 0 0 = 1 := by
  rw [rlMinDistCount_def, Fintype.card_eq_one_iff]
  exact ⟨⟨Equiv.refl _, isRunSorted_iff.2 fun i => i.elim0, by simp [rlMinCount_def, rlMin_def]⟩,
    fun _ => Subtype.ext (Equiv.ext fun i => i.elim0)⟩

/-- Boundary value `h_{1,1} = 1`. -/
theorem rlMinDistCount_one_one : rlMinDistCount 1 1 = 1 := by
  rw [rlMinDistCount_def, Fintype.card_eq_one_iff]
  exact ⟨⟨Equiv.refl _, isRunSorted_iff.2 fun i _ j _ hij =>
    (Fin.ne_of_lt hij (Subsingleton.elim i j)).elim, by rw [rlMinCount_def, rlMin_def]; decide⟩,
    fun _ => Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _)⟩

/-- For `1 ≤ n`, no run-sorted permutation of `Fin n` has zero right-to-left minima. -/
theorem rlMinDistCount_zero_of_ne_zero {n : ℕ} (hn : 1 ≤ n) : rlMinDistCount n 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rlMinDistCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨π, _, h⟩ => by
    have : 0 < rlMinCount π := rlMinCount_def π ▸ card_pos.2 ⟨_, apply_last_mem_rlMin π⟩; omega⟩

/-- For `2 ≤ n`, no run-sorted permutation of `Fin n` has only one right-to-left minimum. -/
theorem rlMinDistCount_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : rlMinDistCount n 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rlMinDistCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨π, hrs, hcnt⟩ => ?_⟩
  have h0_val : π 0 = 0 := apply_zero_of_isRunSorted hrs (Nat.succ_pos m)
  have h0_mem : (0 : Fin (m + 1)) ∈ rlMin π := mem_rlMin_iff.2 fun j hj =>
    Fin.pos_of_ne_zero fun h => Fin.ne_of_gt
      ((π.injective (by rw [π.apply_symm_apply, h0_val]) : π.symm 0 = 0) ▸ hj)
      (π.injective (h.trans h0_val.symm))
  have hne : π (Fin.last m) ≠ 0 := fun h => by
    have := congrArg Fin.val (π.injective (h.trans h0_val.symm)); dsimp at this; omega
  have hle : 2 ≤ rlMinCount π := by
    rw [rlMinCount_def]; simpa [card_pair hne.symm] using card_le_card
      (fun x hx => (mem_insert.1 hx).elim (· ▸ h0_mem)
        (mem_singleton.1 · ▸ apply_last_mem_rlMin π) : ({0, π (Fin.last m)} : Finset _) ⊆ rlMin π)
  omega

private noncomputable def insertMaxPerm {m : ℕ} (p : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (p.insertNth (Fin.last m) fun q => (σ q).castSucc)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => by
      rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨i, rfl⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove p j with hj | ⟨j, rfl⟩
      · exact hi.trans hj.symm
      · rw [hi, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        exact absurd h.symm (Fin.ne_of_lt (σ j).castSucc_lt_last)
      · rw [hj, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        exact absurd h (Fin.ne_of_lt (σ i).castSucc_lt_last)
      · simp only [Fin.insertNth_apply_succAbove] at h
        exact congrArg p.succAbove (σ.injective (Fin.castSucc_injective _ h)), rfl⟩)
private noncomputable def deleteMaxPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin m) :=
  let p := π.symm (Fin.last m)
  Equiv.ofBijective (fun q : Fin m => (π (p.succAbove q)).castLT
    (lt_of_le_of_ne (Nat.le_of_lt_succ (π (p.succAbove q)).2) fun heq =>
      Fin.succAbove_ne p q (π.injective (by rw [π.apply_symm_apply]; exact Fin.ext heq))))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => (Fin.succAbove_inj (p := p)).1
        (π.injective (Fin.ext (by simpa using congrArg Fin.val h))), rfl⟩)
private lemma deleteMaxPerm_apply_castSucc {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (q : Fin m) :
    (deleteMaxPerm π q).castSucc = π ((π.symm (Fin.last m)).succAbove q) :=
  Fin.ext (by simp [deleteMaxPerm])
private lemma insertMaxPerm_symm_last {m : ℕ} (p : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    (insertMaxPerm p σ).symm (Fin.last m) = p := (insertMaxPerm p σ).injective (by
  rw [Equiv.apply_symm_apply, insertMaxPerm, Equiv.ofBijective_apply, Fin.insertNth_apply_same])
private lemma deleteMaxPerm_insertMaxPerm {m : ℕ} (p : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    deleteMaxPerm (insertMaxPerm p σ) = σ := Equiv.ext fun q => by
  rw [← Fin.castSucc_inj, deleteMaxPerm_apply_castSucc, insertMaxPerm_symm_last]
  simp [insertMaxPerm]
private lemma insertMaxPerm_deleteMaxPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    insertMaxPerm (π.symm (Fin.last m)) (deleteMaxPerm π) = π := Equiv.ext fun i => by
  rcases Fin.eq_self_or_eq_succAbove (π.symm (Fin.last m)) i with rfl | ⟨q, rfl⟩
  · simp [insertMaxPerm]
  · simp [insertMaxPerm, deleteMaxPerm_apply_castSucc]
private lemma castSucc_mem_rlMin_insertMaxPerm_iff {m : ℕ} (p : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    x.castSucc ∈ rlMin (insertMaxPerm p σ) ↔ x ∈ rlMin σ := by
  rw [mem_rlMin_iff, mem_rlMin_iff,
    show (insertMaxPerm p σ).symm x.castSucc = p.succAbove (σ.symm x) from
      (insertMaxPerm p σ).injective (by rw [Equiv.apply_symm_apply, insertMaxPerm,
        Equiv.ofBijective_apply, Fin.insertNth_apply_succAbove, Equiv.apply_symm_apply])]
  refine ⟨fun h j hj => ?_, fun h k hk => ?_⟩
  · simpa [insertMaxPerm, Fin.castSucc_lt_castSucc_iff] using
      h (p.succAbove j) (Fin.succAbove_lt_succAbove_iff.2 hj)
  · rcases Fin.eq_self_or_eq_succAbove p k with rfl | ⟨j, rfl⟩
    · simp [insertMaxPerm]
    · simpa [insertMaxPerm, Fin.castSucc_lt_castSucc_iff] using
        h j (Fin.succAbove_lt_succAbove_iff.1 hk)
private lemma rlMin_insertMaxPerm_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    rlMin (insertMaxPerm (Fin.last m) σ) =
      insert (Fin.last m) ((rlMin σ).image Fin.castSucc) := by
  ext y; cases y using Fin.lastCases with
  | last => simpa [insertMaxPerm] using apply_last_mem_rlMin (insertMaxPerm (Fin.last m) σ)
  | cast x => simp [Fin.ne_of_lt x.castSucc_lt_last, castSucc_mem_rlMin_insertMaxPerm_iff]
private lemma rlMin_insertMaxPerm_of_lt {m : ℕ} {p : Fin (m + 1)} (hp : p < Fin.last m)
    (σ : Equiv.Perm (Fin m)) : rlMin (insertMaxPerm p σ) = (rlMin σ).image Fin.castSucc := by
  ext y; cases y using Fin.lastCases with
  | last =>
    refine iff_of_false (fun h => ?_) fun h => by
      rcases mem_image.1 h with ⟨a, _, ha⟩; exact Fin.ne_of_lt a.castSucc_lt_last ha
    rw [mem_rlMin_iff, insertMaxPerm_symm_last] at h
    rcases Fin.eq_self_or_eq_succAbove p (Fin.last m) with heq | ⟨q, hq⟩
    · exact Fin.ne_of_lt hp heq.symm
    · have hlt := h (p.succAbove q) (hq ▸ hp)
      simp only [insertMaxPerm, Equiv.ofBijective_apply, Fin.insertNth_apply_succAbove] at hlt
      exact not_lt_of_ge (le_of_lt (σ q).castSucc_lt_last) (hq ▸ hlt)
  | cast x => simp [castSucc_mem_rlMin_insertMaxPerm_iff]
private lemma isRunSorted_insertMaxPerm_last {m : ℕ} (hm : 1 ≤ m) {σ : Equiv.Perm (Fin m)}
    (hσ : IsRunSorted σ) : IsRunSorted (insertMaxPerm (Fin.last m) σ) := by
  set π := insertMaxPerm (Fin.last m) σ
  have hcast : ∀ i : Fin m, π i.castSucc = (σ i).castSucc := fun i => by simp [π, insertMaxPerm]
  have hnot : Fin.last m ∉ runStarts π := fun h => by
    have hlt := (mem_runStarts_iff.1 h) hm; let q : Fin m := ⟨m - 1, by omega⟩
    rw [(Fin.ext rfl : (⟨(Fin.last m).1 - 1, by omega⟩ : Fin (m + 1)) = q.castSucc),
      hcast q] at hlt
    exact not_lt_of_ge (le_of_lt (σ q).castSucc_lt_last) (by simpa [π, insertMaxPerm] using hlt)
  rw [isRunSorted_iff]; intro a ha b hb hab
  cases a using Fin.lastCases with | last => exact (hnot ha).elim | cast i =>
  cases b using Fin.lastCases with | last => exact (hnot hb).elim | cast j =>
  have hrs : ∀ k : Fin m, k.castSucc ∈ runStarts π → k ∈ runStarts σ := fun k hk => by
    rw [mem_runStarts_iff] at hk ⊢; intro hk0; have hlt := hk hk0
    rwa [(Fin.ext rfl : (⟨k.castSucc.1 - 1, by omega⟩ : Fin (m + 1)) =
      (⟨k.1 - 1, by omega⟩ : Fin m).castSucc), hcast k, hcast _, gt_iff_lt,
      Fin.castSucc_lt_castSucc_iff] at hlt
  rw [hcast i, hcast j, Fin.castSucc_lt_castSucc_iff]
  exact (isRunSorted_iff.1 hσ) i (hrs i ha) j (hrs j hb) (Fin.castSucc_lt_castSucc_iff.1 hab)
private lemma pred_succAbove_eq {m : ℕ} {p : Fin (m + 1)} (hp0 : p ≠ 0) {q : Fin m}
    (hq0 : 0 < q.1) : (⟨(p.succAbove q).1 - 1, by omega⟩ : Fin (m + 1)) =
      if p = q.castSucc then p else p.succAbove ⟨q.1 - 1, by omega⟩ := by
  have hppos : 0 < p.1 := Fin.pos_of_ne_zero hp0
  apply Fin.ext; simp only [Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
private lemma isRunSorted_insertMaxPerm_of_rlMin {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsRunSorted σ) {pos : Fin m} (hpos0 : pos ≠ ⟨0, pos.pos⟩)
    (hpos_rl : σ pos ∈ rlMin σ) : IsRunSorted (insertMaxPerm pos.castSucc σ) := by
  set p := pos.castSucc; set π := insertMaxPerm p σ
  have hpos_pos : 0 < pos.1 := Nat.pos_of_ne_zero fun h => hpos0 (Fin.ext h)
  have hp0 : p ≠ 0 := fun h => hpos0 (Fin.ext (by simpa [p] using congrArg Fin.val h))
  have hnot_p : p ∉ runStarts π := fun hp => by
    have hlt := (mem_runStarts_iff.1 hp) (Fin.pos_of_ne_zero hp0)
    have hidx : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)) = p.succAbove ⟨pos.1 - 1, by omega⟩ := by
      apply Fin.ext; simp only [Fin.succAbove, apply_ite Fin.val, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ, p]; split_ifs <;> omega
    rw [hidx] at hlt; simp only [π, insertMaxPerm, Equiv.ofBijective_apply,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hlt
    exact not_lt_of_ge (le_of_lt (σ ⟨pos.1 - 1, by omega⟩).castSucc_lt_last) hlt
  have h_mem_rs : ∀ k ∈ runStarts π,
      ∃ q : Fin m, k = p.succAbove q ∧ (q = pos ∨ q ∈ runStarts σ) := fun k hk => by
    rcases Fin.eq_self_or_eq_succAbove p k with rfl | ⟨q, rfl⟩; · exact (hnot_p hk).elim
    refine ⟨q, rfl, (em (q = pos)).imp_right fun hqp => mem_runStarts_iff.2 fun hq0 => ?_⟩
    have hk0 : 0 < (p.succAbove q).1 := by simp only [Fin.succAbove, apply_ite Fin.val,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
    have hlt := (mem_runStarts_iff.1 hk) hk0
    have hne : p ≠ q.castSucc := fun heq => hqp (Fin.ext (Fin.ext_iff.1 heq).symm)
    rw [pred_succAbove_eq hp0 hq0, ite_eq_right_iff.2 fun h => (hne h).elim] at hlt
    simpa [π, insertMaxPerm, Fin.castSucc_lt_castSucc_iff] using hlt
  rw [isRunSorted_iff]; intro a ha b hb hab
  rcases h_mem_rs a ha with ⟨q₁, rfl, h₁⟩; rcases h_mem_rs b hb with ⟨q₂, rfl, h₂⟩
  simp only [π, insertMaxPerm, Equiv.ofBijective_apply, Fin.insertNth_apply_succAbove,
    Fin.castSucc_lt_castSucc_iff]
  have h12 := Fin.succAbove_lt_succAbove_iff.1 hab
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  exacts [(lt_irrefl _ h12).elim, (mem_rlMin_iff.1 hpos_rl) q₂ (by rwa [σ.symm_apply_apply]),
    apply_lt_of_mem_runStarts_lt hσ h₁ h12, (isRunSorted_iff.1 hσ) q₁ h₁ q₂ h₂ h12]
private lemma isRunSorted_deleteMaxPerm {m : ℕ} (hm : 1 ≤ m) {π : Equiv.Perm (Fin (m + 1))}
    (hπ : IsRunSorted π) : IsRunSorted (deleteMaxPerm π) := by
  set p := π.symm (Fin.last m); set σ := deleteMaxPerm π
  have hπ0 : π 0 = 0 := apply_zero_of_isRunSorted hπ (Nat.succ_pos m)
  have hlast0 : Fin.last m ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hp0 : p ≠ 0 := fun h =>
    Fin.ne_of_lt (Fin.pos_of_ne_zero hlast0) (by rw [← hπ0, ← h, π.apply_symm_apply])
  have hrs_map : ∀ q ∈ runStarts σ, p.succAbove q ∈ runStarts π := fun q hq => by
    rw [mem_runStarts_iff]; intro hk0
    have hq0 : 0 < q.1 := by_contra fun hle => by
      have hpz : p.succAbove q = 0 := by
        simp [Fin.succAbove, (Fin.ext (by dsimp; omega) : q = ⟨0, hm⟩), Fin.pos_of_ne_zero hp0]
      rw [hpz] at hk0; exact Nat.not_lt_zero 0 hk0
    have hq_lt := (mem_runStarts_iff.1 hq) hq0; rw [pred_succAbove_eq hp0 hq0]; split_ifs
    · rw [π.apply_symm_apply, ← deleteMaxPerm_apply_castSucc]; exact (σ q).castSucc_lt_last
    · rw [← deleteMaxPerm_apply_castSucc, ← deleteMaxPerm_apply_castSucc,
        gt_iff_lt, Fin.castSucc_lt_castSucc_iff]; exact hq_lt
  rw [isRunSorted_iff]; intro q₁ hq₁ q₂ hq₂ h12
  have hlt := (isRunSorted_iff.1 hπ) (p.succAbove q₁) (hrs_map q₁ hq₁)
    (p.succAbove q₂) (hrs_map q₂ hq₂) (Fin.succAbove_lt_succAbove_iff.2 h12)
  rwa [← deleteMaxPerm_apply_castSucc, ← deleteMaxPerm_apply_castSucc,
    Fin.castSucc_lt_castSucc_iff] at hlt
private lemma zero_mem_rlMin_of_isRunSorted {m : ℕ} (hm : 1 ≤ m) {σ : Equiv.Perm (Fin m)}
    (hσ : IsRunSorted σ) : (⟨0, hm⟩ : Fin m) ∈ rlMin σ := by
  have h0 := apply_zero_of_isRunSorted hσ hm
  rw [mem_rlMin_iff,
    show σ.symm ⟨0, hm⟩ = ⟨0, hm⟩ from σ.injective (by rw [σ.apply_symm_apply, h0])]
  exact fun j hj => lt_of_le_of_ne (Nat.zero_le _) fun heq =>
    Fin.ne_of_gt hj (σ.injective (heq.symm.trans h0.symm))
private lemma recSucc_card_erase {m r : ℕ} (hm : 1 ≤ m) {σ : Equiv.Perm (Fin m)}
    (hσ : IsRunSorted σ) (hcnt : rlMinCount σ = r) : #((rlMin σ).erase ⟨0, hm⟩) = r - 1 := by
  rw [card_erase_of_mem (zero_mem_rlMin_of_isRunSorted hm hσ), ← rlMinCount_def, hcnt]
private noncomputable def runSortedRecPos {m r : ℕ} (hm : 1 ≤ m) {σ : Equiv.Perm (Fin m)}
    (hσ : IsRunSorted σ) (hcnt : rlMinCount σ = r) (j : Fin (r - 1)) : Fin m :=
  σ.symm (((rlMin σ).erase ⟨0, hm⟩).orderIsoOfFin (recSucc_card_erase hm hσ hcnt) j).1
private noncomputable def runSortedRlMinRecEquivSucc {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    {π : Equiv.Perm (Fin (m + 1)) // IsRunSorted π ∧ rlMinCount π = r} ≃
      {σ : Equiv.Perm (Fin m) // IsRunSorted σ ∧ rlMinCount σ = r - 1} ⊕
        (Fin (r - 1) × {σ : Equiv.Perm (Fin m) // IsRunSorted σ ∧ rlMinCount σ = r}) where
  toFun π :=
    if hp : π.1.symm (Fin.last m) = Fin.last m then
      have hcnt : rlMinCount (deleteMaxPerm π.1) = r - 1 := by
        have h := π.2.2; have hpi := insertMaxPerm_deleteMaxPerm π.1; rw [hp] at hpi
        rw [← hpi, rlMinCount_def, rlMin_insertMaxPerm_last, card_insert_of_notMem (by simp),
          card_image_of_injective _ (Fin.castSucc_injective m), ← rlMinCount_def] at h; omega
      Sum.inl ⟨deleteMaxPerm π.1, isRunSorted_deleteMaxPerm hm π.2.1, hcnt⟩
    else
      have hp_lt : π.1.symm (Fin.last m) < Fin.last m := Fin.lt_last_iff_ne_last.2 hp
      let σ := deleteMaxPerm π.1; have hσ_rs := isRunSorted_deleteMaxPerm hm π.2.1
      have hrl_σ : rlMinCount σ = r := by
        have h := π.2.2
        rwa [← insertMaxPerm_deleteMaxPerm π.1, rlMinCount_def, rlMin_insertMaxPerm_of_lt hp_lt,
          card_image_of_injective _ (Fin.castSucc_injective m), ← rlMinCount_def] at h
      have hmem : σ ⟨(π.1.symm (Fin.last m)).1, hp_lt⟩ ∈ (rlMin σ).erase ⟨0, hm⟩ := by
        set p := π.1.symm (Fin.last m); let pos : Fin m := ⟨p.1, hp_lt⟩
        have hpos0 : pos ≠ ⟨0, hm⟩ := fun h => by
          have hlast : Fin.last m = 0 := by
            rw [← π.1.apply_symm_apply (Fin.last m), show π.1.symm (Fin.last m) = 0 from
                Fin.ext (by simpa [pos] using congrArg Fin.val h),
              show (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ from rfl,
              apply_zero_of_isRunSorted π.2.1 (Nat.succ_pos m)]
          have := congrArg Fin.val hlast; dsimp at this; omega
        have hpa : p.succAbove pos = pos.succ := by apply Fin.ext; simp [Fin.succAbove, p, pos]
        have hval : π.1 pos.succ = (σ pos).castSucc := by
          rw [← hpa, ← deleteMaxPerm_apply_castSucc]
        have hsucc_rs : pos.succ ∈ runStarts π.1 := mem_runStarts_iff.2 fun _ => by
          rw [(Fin.ext (by simp [p, pos]) : (⟨pos.succ.1 - 1, by omega⟩ : Fin (m + 1)) = p),
            hval, gt_iff_lt, show π.1 p = Fin.last m from π.1.apply_symm_apply _]
          exact (σ pos).castSucc_lt_last
        have hpos_rl : σ pos ∈ rlMin σ := by
          have := hval ▸ apply_mem_rlMin_of_mem_runStarts π.2.1 hsucc_rs
          rwa [← insertMaxPerm_deleteMaxPerm π.1, castSucc_mem_rlMin_insertMaxPerm_iff] at this
        exact mem_erase.2 ⟨fun h => hpos0 (σ.injective
          (h.trans (apply_zero_of_isRunSorted hσ_rs hm).symm)), hpos_rl⟩
      Sum.inr ((((rlMin σ).erase ⟨0, hm⟩).orderIsoOfFin (recSucc_card_erase hm hσ_rs hrl_σ)).symm
        ⟨σ ⟨(π.1.symm (Fin.last m)).1, hp_lt⟩, hmem⟩, ⟨σ, hσ_rs, hrl_σ⟩)
  invFun
    | Sum.inl σ => ⟨insertMaxPerm (Fin.last m) σ.1, isRunSorted_insertMaxPerm_last hm σ.2.1,
        by rw [rlMinCount_def, rlMin_insertMaxPerm_last, card_insert_of_notMem (by simp),
          card_image_of_injective _ (Fin.castSucc_injective m), ← rlMinCount_def, σ.2.2]; omega⟩
    | Sum.inr (j, σ) =>
        let y := ((rlMin σ.1).erase ⟨0, hm⟩).orderIsoOfFin (recSucc_card_erase hm σ.2.1 σ.2.2) j
        let pos := runSortedRecPos hm σ.2.1 σ.2.2 j
        ⟨insertMaxPerm pos.castSucc σ.1, isRunSorted_insertMaxPerm_of_rlMin σ.2.1
            (fun h => (mem_erase.1 y.2).1 (by
              rw [← σ.1.apply_symm_apply y.1, show σ.1.symm y.1 = pos from rfl, h,
                apply_zero_of_isRunSorted σ.2.1 hm]))
            (by rw [show pos = runSortedRecPos hm σ.2.1 σ.2.2 j from rfl, runSortedRecPos,
              σ.1.apply_symm_apply]; exact (mem_erase.1 y.2).2),
          by rw [rlMinCount_def, rlMin_insertMaxPerm_of_lt (Fin.castSucc_lt_last pos),
            card_image_of_injective _ (Fin.castSucc_injective m), ← rlMinCount_def, σ.2.2]⟩
  left_inv π := by
    dsimp only; by_cases hp : π.1.symm (Fin.last m) = Fin.last m
    · simp only [hp, ↓reduceDIte]; apply Subtype.ext
      exact (congrArg (fun p => insertMaxPerm p (deleteMaxPerm π.1)) hp.symm).trans
        (insertMaxPerm_deleteMaxPerm π.1)
    · simp only [hp, ↓reduceDIte]; apply Subtype.ext; dsimp only [runSortedRecPos]
      rw [congrArg Subtype.val (Finset.orderIsoOfFin _ _ |>.apply_symm_apply _),
        (deleteMaxPerm π.1).symm_apply_apply]; exact insertMaxPerm_deleteMaxPerm π.1
  right_inv
    | Sum.inl σ => by
      dsimp only; have hp := insertMaxPerm_symm_last (Fin.last m) σ.1
      split_ifs; exact congrArg Sum.inl (Subtype.ext (deleteMaxPerm_insertMaxPerm _ _))
    | Sum.inr (j, ⟨σ, hσ, hcnt⟩) => by
      dsimp only; set pos := runSortedRecPos hm hσ hcnt j
      have hp_eq := insertMaxPerm_symm_last pos.castSucc σ
      have hp_ne : (insertMaxPerm pos.castSucc σ).symm (Fin.last m) ≠ Fin.last m := by
        rw [hp_eq]; exact Fin.ne_of_lt (Fin.castSucc_lt_last pos)
      split_ifs with h'; · exact (hp_ne h').elim
      have hσ_eq := deleteMaxPerm_insertMaxPerm pos.castSucc σ
      refine congrArg Sum.inr (Prod.ext ?_ (Subtype.ext hσ_eq))
      conv_rhs => rw [(OrderIso.symm_apply_apply
        (((rlMin σ).erase ⟨0, hm⟩).orderIsoOfFin (recSucc_card_erase hm hσ hcnt)) j).symm]
      have hpos_eq : (⟨((insertMaxPerm pos.castSucc σ).symm (Fin.last m)).1,
          Fin.lt_last_iff_ne_last.2 hp_ne⟩ : Fin m) = pos := Fin.ext (by simp [hp_eq])
      have hord : ∀ {S₁ S₂ : Finset (Fin m)} (hS : S₁ = S₂) {h₁ : #S₁ = r - 1} {h₂ : #S₂ = r - 1}
          {x₁ : ↥S₁} {x₂ : ↥S₂}, x₁.1 = x₂.1 →
          (S₁.orderIsoOfFin h₁).symm x₁ = (S₂.orderIsoOfFin h₂).symm x₂ := by
        intro S₁ S₂ hS h₁ h₂ x₁ x₂ hx; subst hS; exact congrArg _ (Subtype.ext hx)
      exact hord (congrArg (fun τ => (rlMin τ).erase ⟨0, hm⟩) hσ_eq) (by
        dsimp only; rw [hσ_eq, hpos_eq]; dsimp only [pos, runSortedRecPos]
        rw [σ.apply_symm_apply])

/-- Bijective recurrence decomposition for run-sorted permutations with `r` right-to-left minima
(`2 ≤ n`, `2 ≤ r`). -/
noncomputable def runSortedRlMinRecEquiv {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = r} ≃
      {π : Equiv.Perm (Fin (n - 1)) // IsRunSorted π ∧ rlMinCount π = r - 1} ⊕
        (Fin (r - 1) × {π : Equiv.Perm (Fin (n - 1)) // IsRunSorted π ∧ rlMinCount π = r}) :=
  (Equiv.cast (congrArg (fun k => {π : Equiv.Perm (Fin k) // IsRunSorted π ∧ rlMinCount π = r})
    (by omega : n = n - 1 + 1))).trans (runSortedRlMinRecEquivSucc (by omega : 1 ≤ n - 1) hr)

/-- Recurrence relation `h_{n,r} = h_{n-1,r-1} + (r-1) h_{n-1,r}` for `2 ≤ r ≤ n`. -/
theorem rlMinDistCount_recurrence {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    rlMinDistCount n r =
      rlMinDistCount (n - 1) (r - 1) + (r - 1) * rlMinDistCount (n - 1) r := by
  have hn : 2 ≤ n := le_trans hr hrn
  rw [rlMinDistCount_def, Fintype.card_congr (runSortedRlMinRecEquiv hn hr),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, rlMinDistCount_def, rlMinDistCount_def]

/-- Bijection between run-sorted permutations of `Fin (n + 1)` with `r + 1` right-to-left minima
and set partitions of `Fin n` with `r` blocks. -/
noncomputable def runSortedSuccRlMinEquivSetPartitionParts (n r : ℕ) :
    {π : Equiv.Perm (Fin (n + 1)) // IsRunSorted π ∧ rlMinCount π = r + 1} ≃
      {P : SetPartition n // #P.parts = r} where
  toFun π := ⟨(setPartitionEquivRunSortedSucc n).symm ⟨π.1, π.2.1⟩, by
    have h := rlMinCount_setPartitionEquivRunSortedSucc
      ((setPartitionEquivRunSortedSucc n).symm ⟨π.1, π.2.1⟩)
    simp only [Equiv.apply_symm_apply] at h; omega⟩
  invFun P := ⟨(setPartitionEquivRunSortedSucc n P.1).1, (setPartitionEquivRunSortedSucc n P.1).2,
    by rw [rlMinCount_setPartitionEquivRunSortedSucc, P.2]⟩
  left_inv π := Subtype.ext (congrArg (Subtype.val : {π // IsRunSorted π} → _)
    ((setPartitionEquivRunSortedSucc n).apply_symm_apply ⟨π.1, π.2.1⟩))
  right_inv P := Subtype.ext ((setPartitionEquivRunSortedSucc n).symm_apply_apply P.1)

@[simp] lemma runSortedSuccRlMinEquivSetPartitionParts_apply_coe (n r : ℕ)
    (π : {π : Equiv.Perm (Fin (n + 1)) // IsRunSorted π ∧ rlMinCount π = r + 1}) :
    (runSortedSuccRlMinEquivSetPartitionParts n r π).1 =
      (setPartitionEquivRunSortedSucc n).symm ⟨π.1, π.2.1⟩ := by
  simp [runSortedSuccRlMinEquivSetPartitionParts]

@[simp] lemma runSortedSuccRlMinEquivSetPartitionParts_symm_apply_coe (n r : ℕ)
    (P : {P : SetPartition n // #P.parts = r}) :
    ((runSortedSuccRlMinEquivSetPartitionParts n r).symm P).1 =
      (setPartitionEquivRunSortedSucc n P.1).1 := by
  simp [runSortedSuccRlMinEquivSetPartitionParts]

/-- Shifted Stirling evaluation `h_{n+1, r+1} = S(n, r)` for all `n, r : ℕ`. -/
theorem rlMinDistCount_succ_succ (n r : ℕ) :
    rlMinDistCount (n + 1) (r + 1) = Nat.stirlingSecond n r := by
  rw [rlMinDistCount_def, Fintype.card_congr (runSortedSuccRlMinEquivSetPartitionParts n r),
    Fintype.card_subtype]
  simpa using Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) r

/-- Shifted Stirling evaluation `h_{n,r} = S(n - 1, r - 1)` for `1 ≤ r ≤ n`. -/
theorem rlMinDistCount_eq_stirlingSecond {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    rlMinDistCount n r = Nat.stirlingSecond (n - 1) (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  exact rlMinDistCount_succ_succ m k

/-! ### Canonical-Form Bijective Recurrence and Equivalence -/

private lemma rgf_zero {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) (hn : 0 < n) :
    f ⟨0, hn⟩ = 0 := (isRestrictedGrowth_iff.1 hf).1 hn
private lemma rgf_prev {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) {i : Fin n} {m : ℕ}
    (hm : m < f i) : ∃ j < i, f j = m := (isRestrictedGrowth_iff.1 hf).2 i m hm
private lemma rgf_prev_cast {m : ℕ} {g : Fin (m + 1) → ℕ} (hg : IsRestrictedGrowth g)
    {i : Fin m} {v : ℕ} (hv : v < g i.castSucc) : ∃ t < i, g t.castSucc = v := by
  rcases rgf_prev hg hv with ⟨a, ha, hga⟩; cases a using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) ha).elim
  | cast t => exact ⟨t, Fin.castSucc_lt_castSucc_iff.1 ha, hga⟩
private lemma lrMax_injOn' {n : ℕ} (f : Fin n → ℕ) : Set.InjOn f (lrMax f) := fun i hi j hj h =>
  (lt_trichotomy i j).elim (fun hij => (ne_of_lt ((mem_lrMax_iff.1 hj) i hij) h).elim)
    (·.elim id fun hji => (ne_of_lt ((mem_lrMax_iff.1 hi) j hji) h.symm).elim)
private lemma exists_lrMax_le_eq' {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f)
    (i : Fin n) : ∃ m ∈ lrMax f, m ≤ i ∧ f m = f i := by
  set S := univ.filter fun j : Fin n => f j = f i
  have hSne : S.Nonempty := ⟨i, by simp [S]⟩; set m := S.min' hSne
  have hfm : f m = f i := (mem_filter.1 (min'_mem S hSne)).2
  refine ⟨m, mem_lrMax_iff.2 fun j hj => ?_, min'_le S i (by simp [S]), hfm⟩
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with hfeq | hgt
  · exact not_lt_of_ge (min'_le S j (by simp [S, hfeq.symm.trans hfm])) hj
  · rcases rgf_prev hf (hfm ▸ hgt) with ⟨k, hkj, hfk⟩
    exact not_lt_of_ge (min'_le S k (by simp [S, hfk])) (lt_trans hkj hj)
private lemma castSucc_mem_lrMax_of {m : ℕ} {g : Fin (m + 1) → ℕ} {i : Fin m}
    (h : ∀ t < i, g t.castSucc < g i.castSucc) : i.castSucc ∈ lrMax g :=
  mem_lrMax_iff.2 fun q hq => by cases q using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hq).elim
    | cast t => exact h t (Fin.castSucc_lt_castSucc_iff.1 hq)
private lemma mem_lrMax_snoc_cast {m : ℕ} {f : Fin m → ℕ} {v : ℕ} {a : Fin m}
    (h : a.castSucc ∈ lrMax (Fin.snoc f v)) : a ∈ lrMax f := mem_lrMax_iff.2 fun b hb => by
  simpa [Fin.snoc_castSucc] using
    (mem_lrMax_iff.1 h) b.castSucc (Fin.castSucc_lt_castSucc_iff.2 hb)
private lemma apply_le_prev_weakLrMax {m r : ℕ} {f : Fin m → ℕ} (hf : IsRestrictedGrowth f)
    (hw : #(weakLrMax f) = r) {j : Fin (r - 1)} {t : Fin m}
    (ht : t < ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1) :
    f t ≤ f ((weakLrMax f).orderIsoOfFin hw ⟨j.1, by omega⟩).1 := by
  set φ := (weakLrMax f).orderIsoOfFin hw
  set i₀ := (φ ⟨j.1, by omega⟩).1; set i₁ := (φ ⟨j.1 + 1, by omega⟩).1
  set S := (univ.filter (· < i₁)).image f
  have hSne : S.Nonempty := ⟨f t, mem_image_of_mem f (mem_filter.2 ⟨mem_univ t, ht⟩)⟩
  rcases mem_image.1 (max'_mem S hSne) with ⟨u, hu, hfu⟩
  rcases exists_lrMax_le_eq' hf u with ⟨p, hp_lr, hpu, hfp⟩
  have hpw := lrMax_subset_weakLrMax f hp_lr
  have hp_idx : φ.symm ⟨p, hpw⟩ < ⟨j.1 + 1, by omega⟩ := by
    rw [← φ.lt_iff_lt]; change (φ (φ.symm ⟨p, hpw⟩)).1 < i₁
    rw [OrderIso.apply_symm_apply]; exact lt_of_le_of_lt hpu (mem_filter.1 hu).2
  have hfp_le : f p ≤ f i₀ := by
    have hij : (φ (φ.symm ⟨p, hpw⟩)).1 ≤ (φ ⟨j.1, by omega⟩).1 :=
      φ.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 hp_idx))
    simpa using (eq_or_lt_of_le hij).elim (fun h => le_of_eq (congrArg f h)) fun h =>
      (mem_weakLrMax_iff.1 (φ ⟨j.1, by omega⟩).2) _ h
  have htu : f t ≤ f u := hfu ▸ le_max' S _ (mem_image_of_mem f (mem_filter.2 ⟨mem_univ t, ht⟩))
  omega
private lemma rgf_mem_weakLrMax_step {m r : ℕ} {f : Fin m → ℕ} (hf : IsRestrictedGrowth f)
    (hw : #(weakLrMax f) = r) (j : Fin (r - 1)) :
    let i₀ := ((weakLrMax f).orderIsoOfFin hw ⟨j.1, by omega⟩).1
    let i₁ := ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1
    f i₁ = f i₀ ∨ (i₁ ∈ lrMax f ∧ f i₁ = f i₀ + 1) := by
  intro i₀ i₁; set φ := (weakLrMax f).orderIsoOfFin hw
  have hi₀₁ : i₀ < i₁ := φ.lt_iff_lt.2 (by change j.1 < j.1 + 1; omega)
  have hle : f i₀ ≤ f i₁ := (mem_weakLrMax_iff.1 (φ ⟨j.1 + 1, by omega⟩).2) i₀ hi₀₁
  have hi₁_pos : 0 < i₁.1 := lt_of_le_of_lt (Nat.zero_le _) hi₀₁
  have hstep := (isRestrictedGrowth_iff_le_succ_max.1 hf).2 i₁ hi₁_pos
  have hmax_le : ((univ.filter (· < i₁)).image f).max'
      ⟨f ⟨0, lt_trans hi₁_pos i₁.2⟩, mem_image_of_mem f (mem_filter.2 ⟨mem_univ _, hi₁_pos⟩)⟩ ≤
      f i₀ := max'_le _ _ _ fun y hy => by
    rcases mem_image.1 hy with ⟨t, ht, rfl⟩
    exact apply_le_prev_weakLrMax hf hw (mem_filter.1 ht).2
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact Or.inl heq.symm
  · exact Or.inr ⟨mem_lrMax_iff.2 fun t ht =>
      lt_of_le_of_lt (apply_le_prev_weakLrMax hf hw ht) hlt, by omega⟩
private lemma pos_symm_orderIso_of_pos {m r : ℕ} (hm : 1 ≤ m) {f : Fin m → ℕ}
    (hw : #(weakLrMax f) = r) {k : Fin m} (hk_w : k ∈ weakLrMax f) (hk_pos : 0 < k.1) :
    0 < (((weakLrMax f).orderIsoOfFin hw).symm ⟨k, hk_w⟩).1 := by
  have h0 : (⟨0, hm⟩ : Fin m) ∈ weakLrMax f :=
    mem_weakLrMax_iff.2 fun t ht => (Nat.not_lt_zero t.1 ht).elim
  have h := Fin.lt_def.1 (((weakLrMax f).orderIsoOfFin hw).symm.lt_iff_lt.2
    (show (⟨⟨0, hm⟩, h0⟩ : ↥(weakLrMax f)) < ⟨k, hk_w⟩ from hk_pos))
  omega
private lemma init_isRestrictedGrowth {m : ℕ} {g : Fin (m + 1) → ℕ} (hg : IsRestrictedGrowth g) :
    IsRestrictedGrowth (Fin.init g) := isRestrictedGrowth_iff.2
  ⟨fun _ => rgf_zero hg (Nat.succ_pos m), fun _ _ h => rgf_prev_cast hg h⟩
private lemma isRestrictedGrowth_snoc_le {m : ℕ} (hm : 1 ≤ m) {f : Fin m → ℕ}
    (hf : IsRestrictedGrowth f) {v : ℕ} (hv : ∃ t : Fin m, f t = v) :
    IsRestrictedGrowth (Fin.snoc f v) := by
  rw [isRestrictedGrowth_iff]; refine ⟨fun h => by
    rw [show (⟨0, h⟩ : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from rfl,
      Fin.snoc_castSucc, rgf_zero hf hm], fun k val hval => ?_⟩
  cases k using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last] at hval; rcases hv with ⟨t, rfl⟩
    rcases rgf_prev hf hval with ⟨j, _, hfj⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simpa [Fin.snoc_castSucc] using hfj⟩
  | cast i =>
    rw [Fin.snoc_castSucc] at hval; rcases rgf_prev hf hval with ⟨j, hj, hfj⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by simpa [Fin.snoc_castSucc] using hfj⟩
private def shiftFrom {m : ℕ} (i₁ : Fin m) (v : ℕ) (f : Fin m → ℕ) (s : Fin m) : ℕ :=
  if i₁ ≤ s ∧ v ≤ f s then f s + 1 else f s
private def unshiftFrom {m : ℕ} (i₁ : Fin m) (v : ℕ) (g : Fin m → ℕ) (s : Fin m) : ℕ :=
  if i₁ ≤ s ∧ v < g s then g s - 1 else g s
private lemma unshiftFrom_shiftFrom {m : ℕ} (i₁ : Fin m) (v : ℕ) (f : Fin m → ℕ) :
    unshiftFrom i₁ v (shiftFrom i₁ v f) = f := by
  ext s; simp only [unshiftFrom, shiftFrom]; split_ifs <;> omega
private lemma shiftFrom_unshiftFrom {m : ℕ} {i₁ : Fin m} {v : ℕ} {g : Fin m → ℕ}
    (hne : ∀ s, i₁ ≤ s → g s ≠ v) : shiftFrom i₁ v (unshiftFrom i₁ v g) = g := by
  ext s; by_cases hs : i₁ ≤ s
  · have := hne s hs; simp only [shiftFrom, unshiftFrom, hs, true_and]; split_ifs <;> omega
  · simp [shiftFrom, unshiftFrom, hs]
private lemma shiftFrom_lt {m : ℕ} {i₁ s : Fin m} (v : ℕ) (f : Fin m → ℕ) (h : s < i₁) :
    shiftFrom i₁ v f s = f s := ite_eq_right_iff.2 fun hc => absurd hc.1 (not_le_of_gt h)
private lemma shiftFrom_ge {m : ℕ} {i₁ s : Fin m} {v : ℕ} {f : Fin m → ℕ} (h1 : i₁ ≤ s)
    (h2 : v ≤ f s) : shiftFrom i₁ v f s = f s + 1 := ite_eq_left_iff.2 fun h => (h ⟨h1, h2⟩).elim
private lemma unshiftFrom_lt {m : ℕ} {k₀ s : Fin m} (v : ℕ) (g : Fin m → ℕ) (h : s < k₀) :
    unshiftFrom k₀ v g s = g s := ite_eq_right_iff.2 fun hc => absurd hc.1 (not_le_of_gt h)
private lemma unshiftFrom_ge {m : ℕ} {k₀ s : Fin m} {v : ℕ} {g : Fin m → ℕ} (h1 : k₀ ≤ s)
    (h2 : v < g s) : unshiftFrom k₀ v g s = g s - 1 :=
  ite_eq_left_iff.2 fun h => (h ⟨h1, h2⟩).elim
private lemma weakLrMax_snoc_of_mem {m : ℕ} (f : Fin m → ℕ) (v : ℕ) (hv : ∀ t, f t ≤ v) :
    weakLrMax (Fin.snoc f v) = insert (Fin.last m) ((weakLrMax f).image Fin.castSucc) := by
  ext k; simp only [mem_weakLrMax_iff, mem_insert, mem_image]; cases k using Fin.lastCases with
  | last =>
    exact ⟨fun _ => Or.inl rfl, fun _ j hj => by
      cases j using Fin.lastCases with
      | last => exact (lt_irrefl _ hj).elim | cast t => simpa [Fin.snoc_castSucc] using hv t⟩
  | cast i =>
    simp only [Fin.ne_of_lt i.castSucc_lt_last, false_or, Fin.castSucc_inj, exists_eq_right]
    refine ⟨fun h j hj => by
      simpa [Fin.snoc_castSucc] using h j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj),
      fun h j hj => by cases j using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last i.castSucc) hj).elim
      | cast t => simpa [Fin.snoc_castSucc] using h t (Fin.castSucc_lt_castSucc_iff.1 hj)⟩
private lemma weakLrMax_snoc_of_lt {m : ℕ} (f : Fin m → ℕ) (v : ℕ) (hlt : ∃ t, v < f t) :
    weakLrMax (Fin.snoc f v) = (weakLrMax f).image Fin.castSucc := by
  ext k; simp only [mem_weakLrMax_iff, mem_image]; cases k using Fin.lastCases with
  | last =>
    refine iff_of_false (fun h => ?_) fun ⟨a, _, ha⟩ => Fin.ne_of_lt a.castSucc_lt_last ha
    rcases hlt with ⟨t, ht⟩; have := h t.castSucc (Fin.castSucc_lt_last t)
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at this; omega
  | cast i =>
    refine ⟨fun h => ⟨i, fun j hj => by
        simpa [Fin.snoc_castSucc] using h j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj), rfl⟩,
      fun ⟨a, ha, hae⟩ j hj => by cases j using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last i.castSucc) hj).elim
      | cast t =>
        rw [← Fin.castSucc_injective m hae] at hj ⊢
        simpa [Fin.snoc_castSucc] using ha t (Fin.castSucc_lt_castSucc_iff.1 hj)⟩
private lemma weakLrMax_eq_of_le_iff {m : ℕ} {f g : Fin m → ℕ}
    (h : ∀ q t : Fin m, q < t → (f q ≤ f t ↔ g q ≤ g t)) : weakLrMax f = weakLrMax g := by
  ext t; simp only [mem_weakLrMax_iff]; exact forall₂_congr fun q hqt => h q t hqt
private lemma shiftFrom_weakLrMax_eq {m r : ℕ} {f : Fin m → ℕ} (hf : IsRestrictedGrowth f)
    (hw : #(weakLrMax f) = r) (j : Fin (r - 1))
    (hfi₁ : f ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1 =
      f ((weakLrMax f).orderIsoOfFin hw ⟨j.1, by omega⟩).1) :
    let i₁ := ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1
    let v := f ((weakLrMax f).orderIsoOfFin hw ⟨j.1, by omega⟩).1
    weakLrMax (shiftFrom i₁ v f) = weakLrMax f := by
  intro i₁ v; refine weakLrMax_eq_of_le_iff fun q t hqt => ?_
  have hpre : ∀ u < i₁, f u ≤ v := fun u hu => apply_le_prev_weakLrMax hf hw hu
  simp only [shiftFrom]; split_ifs with h1 h2 h2
  · omega
  · have hne : t ≠ i₁ := fun h => h2 ⟨le_of_eq h.symm, by rw [h, hfi₁]⟩
    rcases lt_or_gt_of_ne hne with hti | hit
    · exact absurd (lt_trans hti (lt_of_le_of_lt h1.1 hqt)) (lt_irrefl _)
    · have hft : f t < v := not_le.1 fun h => h2 ⟨le_of_lt hit, h⟩; constructor <;> omega
  · have hne : q ≠ i₁ := fun h => h1 ⟨le_of_eq h.symm, by rw [h, hfi₁]⟩
    rcases lt_or_gt_of_ne hne with hqi | hiq
    · have := hpre q hqi; constructor <;> omega
    · have hfq : f q < v := not_le.1 fun h => h1 ⟨le_of_lt hiq, h⟩; constructor <;> omega
  · rfl
private lemma mem_lrMax_shiftFrom_iff {m r : ℕ} {f : Fin m → ℕ} (hf : IsRestrictedGrowth f)
    (hw : #(weakLrMax f) = r) {j : Fin (r - 1)} {v : ℕ}
    (hv : v = f ((weakLrMax f).orderIsoOfFin hw ⟨j.1, by omega⟩).1)
    (hfi₁ : f ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1 = v) {a : Fin m} :
    let i₁ := ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1
    a ∈ lrMax (shiftFrom i₁ v f) ↔ a = i₁ ∨ a ∈ lrMax f := by
  intro i₁; have hpre : ∀ t < i₁, f t ≤ v := fun t ht => hv ▸ apply_le_prev_weakLrMax hf hw ht
  simp only [mem_lrMax_iff]; refine ⟨fun h => ?_, fun ha b hb => ?_⟩
  · rcases eq_or_ne a i₁ with rfl | hne; · exact Or.inl rfl
    refine Or.inr fun b hb => ?_; have hlt := h b hb
    rcases lt_or_gt_of_ne hne with hai | hia
    · rwa [shiftFrom_lt v f hai, shiftFrom_lt v f (lt_trans hb hai)] at hlt
    · have hgt : v < f a := by
        have h0 := h i₁ hia; rw [shiftFrom_ge le_rfl (le_of_eq hfi₁.symm), hfi₁] at h0
        simp only [shiftFrom] at h0; split_ifs at h0 <;> omega
      rw [shiftFrom_ge (le_of_lt hia) (le_of_lt hgt)] at hlt; simp only [shiftFrom] at hlt
      split_ifs at hlt with hb1; · omega
      · by_cases hbi : i₁ ≤ b
        · exact lt_trans (not_le.1 fun hc => hb1 ⟨hbi, hc⟩) hgt
        · exact lt_of_le_of_lt (hpre b (lt_of_not_ge hbi)) hgt
  · rcases ha with rfl | ha
    · rw [shiftFrom_ge le_rfl (le_of_eq hfi₁.symm), hfi₁, shiftFrom_lt v f hb]
      exact lt_of_le_of_lt (hpre b hb) (Nat.lt_succ_self v)
    · have hab := ha b hb; rcases lt_trichotomy a i₁ with hai | rfl | hia
      · rwa [shiftFrom_lt v f hai, shiftFrom_lt v f (lt_trans hb hai)]
      · have h0 := hv ▸ ha _ (((weakLrMax f).orderIsoOfFin hw).lt_iff_lt.2
          (by change j.1 < j.1 + 1; omega))
        rw [hfi₁] at h0; exact (lt_irrefl _ h0).elim
      · have hgt : v < f a := hfi₁ ▸ ha i₁ hia
        rw [shiftFrom_ge (le_of_lt hia) (le_of_lt hgt)]
        simp only [shiftFrom]; split_ifs <;> omega
private lemma isRestrictedGrowth_shiftFrom {m r : ℕ} (hm : 1 ≤ m) {f : Fin m → ℕ}
    (hf : IsRestrictedGrowth f) (hw : #(weakLrMax f) = r) {j : Fin (r - 1)}
    (hfi₁ : f ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1 =
      f ((weakLrMax f).orderIsoOfFin hw ⟨j.1, by omega⟩).1) :
    let i₀ := ((weakLrMax f).orderIsoOfFin hw ⟨j.1, by omega⟩).1
    let i₁ := ((weakLrMax f).orderIsoOfFin hw ⟨j.1 + 1, by omega⟩).1
    IsRestrictedGrowth (shiftFrom i₁ (f i₀) f) := by
  intro i₀ i₁; set v := f i₀
  have hi₀₁ : i₀ < i₁ :=
    ((weakLrMax f).orderIsoOfFin hw).lt_iff_lt.2 (by change j.1 < j.1 + 1; omega)
  have hpre : ∀ t < i₁, f t ≤ v := fun t ht => apply_le_prev_weakLrMax hf hw ht
  rw [isRestrictedGrowth_iff]; refine ⟨fun _ => ?_, fun k val hval => ?_⟩
  · rw [shiftFrom_lt v f (Fin.lt_def.2 (lt_of_le_of_lt (Nat.zero_le _) hi₀₁))]
    exact rgf_zero hf hm
  · simp only [shiftFrom] at hval; split_ifs at hval with hk
    · by_cases hv0 : val = v
      · exact ⟨i₀, lt_of_lt_of_le hi₀₁ hk.1, (shiftFrom_lt v f hi₀₁).trans hv0.symm⟩
      · by_cases hv1 : val = v + 1
        · refine ⟨i₁, lt_of_le_of_ne hk.1 fun h => by subst h; rw [hv1, hfi₁] at hval; omega, ?_⟩
          rw [shiftFrom_ge le_rfl (le_of_eq hfi₁.symm), hfi₁, hv1]
        · have hlt' : (if v < val then val - 1 else val) < f k := by split_ifs <;> omega
          rcases rgf_prev hf hlt' with ⟨b, hbk, hfb⟩; refine ⟨b, hbk, ?_⟩
          by_cases hvv : v < val
          · simp only [hvv, ↓reduceIte] at hfb
            have hbi₁ : i₁ ≤ b := by_contra fun h => by have := hpre b (lt_of_not_ge h); omega
            rw [shiftFrom_ge hbi₁ (by omega), hfb]; omega
          · simp only [hvv, ↓reduceIte] at hfb; simp only [shiftFrom, hfb]; split_ifs <;> omega
    · rcases rgf_prev hf hval with ⟨b, hbk, hfb⟩
      have hnb : ¬(i₁ ≤ b ∧ v ≤ f b) := fun ⟨hb1, _⟩ => (lt_or_ge k i₁).elim
        (fun hki => not_lt_of_ge (le_trans hb1 (le_of_lt hbk)) hki) fun hik => hk ⟨hik, by omega⟩
      exact ⟨b, hbk, by rw [shiftFrom, ite_eq_right_iff.2 fun h => absurd h hnb, hfb]⟩
private lemma isMergingFreeRGF_snoc_shiftFrom {m r : ℕ} (hm : 1 ≤ m)
    {f : Fin m → ℕ} (hf : IsMergingFreeRGF f) (hw : weakLrMaxCount f = r) (j : Fin (r - 1)) :
    let hw' : #(weakLrMax f) = r := weakLrMaxCount_def f ▸ hw
    let i₀ := ((weakLrMax f).orderIsoOfFin hw' ⟨j.1, by omega⟩).1
    let i₁ := ((weakLrMax f).orderIsoOfFin hw' ⟨j.1 + 1, by omega⟩).1
    let f' := if i₁ ∈ lrMax f then f else shiftFrom i₁ (f i₀) f
    IsMergingFreeRGF (Fin.snoc f' (f i₀)) ∧ weakLrMaxCount (Fin.snoc f' (f i₀)) = r ∧
      (i₁ ∉ lrMax f → ∀ t : Fin m, i₁ ≤ t →
        Fin.snoc (α := fun _ : Fin (m + 1) => ℕ) f' (f i₀) t.castSucc ≠ f i₀) := by
  intro hw' i₀ i₁ f'; set v := f i₀
  rcases isMergingFreeRGF_iff.1 hf with ⟨hrgf, hmf⟩
  have hpre : ∀ t < i₁, f t ≤ v := fun t ht => apply_le_prev_weakLrMax hrgf hw' ht
  have hi₀₁ : i₀ < i₁ :=
    ((weakLrMax f).orderIsoOfFin hw').lt_iff_lt.2 (by change j.1 < j.1 + 1; omega)
  by_cases hi₁_lr : i₁ ∈ lrMax f
  · have hf' : f' = f := ite_eq_left_iff.2 fun h => (h hi₁_lr).elim
    have hfi₁ : f i₁ = v + 1 := (rgf_mem_weakLrMax_step hrgf hw' j).elim
      (fun h => (ne_of_lt ((mem_lrMax_iff.1 hi₁_lr) i₀ hi₀₁) h.symm).elim) (·.2)
    rw [hf']; refine ⟨isMergingFreeRGF_iff.2 ⟨isRestrictedGrowth_snoc_le hm hrgf ⟨i₀, rfl⟩,
      fun k hk hpos => ?_⟩, ?_, fun h => (h hi₁_lr).elim⟩
    · cases k using Fin.lastCases with
      | last =>
        have := (mem_lrMax_iff.1 hk) i₁.castSucc (Fin.castSucc_lt_last i₁)
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at this; omega
      | cast a =>
        rw [Fin.snoc_castSucc] at hpos ⊢
        rcases hmf a (mem_lrMax_snoc_cast hk) hpos with ⟨b, hba, hfb⟩
        exact ⟨b.castSucc, Fin.castSucc_lt_castSucc_iff.2 hba, by simpa [Fin.snoc_castSucc]⟩
    · rw [weakLrMaxCount_def, weakLrMax_snoc_of_lt f v ⟨i₁, by omega⟩,
        card_image_of_injective _ (Fin.castSucc_injective m), hw']
  · have hfi₁ : f i₁ = v := (rgf_mem_weakLrMax_step hrgf hw' j).elim id fun h => (hi₁_lr h.1).elim
    have hf' : f' = shiftFrom i₁ v f := ite_eq_right_iff.2 fun h => (hi₁_lr h).elim
    have hrgf' := isRestrictedGrowth_shiftFrom hm hrgf hw' hfi₁
    rw [hf']; refine ⟨isMergingFreeRGF_iff.2 ⟨isRestrictedGrowth_snoc_le hm hrgf'
      ⟨i₀, shiftFrom_lt v f hi₀₁⟩, fun k hk hpos => ?_⟩, ?_, fun _ t ht => ?_⟩
    · cases k using Fin.lastCases with
      | last =>
        have := (mem_lrMax_iff.1 hk) i₁.castSucc (Fin.castSucc_lt_last i₁)
        simp only [Fin.snoc_last, Fin.snoc_castSucc, shiftFrom, le_rfl, hfi₁, and_self,
          ↓reduceIte] at this; omega
      | cast a =>
        rw [Fin.snoc_castSucc] at hpos ⊢
        rcases (mem_lrMax_shiftFrom_iff hrgf hw' rfl hfi₁).1 (mem_lrMax_snoc_cast hk) with
          ha_eq | ha_f
        · exact ⟨Fin.last m, Fin.castSucc_lt_last a, by
            rw [Fin.snoc_last, ha_eq, shiftFrom_ge le_rfl (le_of_eq hfi₁.symm), hfi₁]; rfl⟩
        · have hne : a ≠ i₁ := fun heq => by
            subst heq; have := (mem_lrMax_iff.1 ha_f) i₀ hi₀₁; rw [hfi₁] at this; omega
          rcases lt_or_gt_of_ne hne with hai₁ | hi₁a
          · have hfa := shiftFrom_lt v f hai₁
            rw [hfa] at hpos ⊢; rcases hmf a ha_f hpos with ⟨b, hba, hfb⟩
            have := hpre a hai₁; refine ⟨b.castSucc, Fin.castSucc_lt_castSucc_iff.2 hba, ?_⟩
            simp only [Fin.snoc_castSucc, shiftFrom]; split_ifs <;> omega
          · have hfa_gt : v < f a := hfi₁ ▸ (mem_lrMax_iff.1 ha_f) i₁ hi₁a
            have hfa := shiftFrom_ge (le_of_lt hi₁a) (le_of_lt hfa_gt)
            rcases hmf a ha_f (by omega : 0 < f a) with ⟨b, hba, hfb⟩
            have hb_ge : i₁ ≤ b := by_contra fun h => by have := hpre b (lt_of_not_ge h); omega
            refine ⟨b.castSucc, Fin.castSucc_lt_castSucc_iff.2 hba, ?_⟩
            rw [Fin.snoc_castSucc, hfa, shiftFrom_ge hb_ge (by omega), hfb]; omega
    · rw [weakLrMaxCount_def, weakLrMax_snoc_of_lt _ v ⟨i₁, by simp [shiftFrom, hfi₁]⟩,
        card_image_of_injective _ (Fin.castSucc_injective m),
        shiftFrom_weakLrMax_eq hrgf hw' j hfi₁, hw']
    · simp only [Fin.snoc_castSucc, shiftFrom, ht, true_and]; split_ifs <;> omega
private lemma unshiftFrom_weakLrMax_eq {m : ℕ} {k₀ : Fin m} {v : ℕ} {g : Fin (m + 1) → ℕ}
    (hk₀_min : ∀ t < k₀, g t.castSucc ≤ v) (hf_ge : ∀ t, k₀ ≤ t → g t.castSucc ≠ v) :
    weakLrMax (unshiftFrom k₀ v (Fin.init g)) = weakLrMax (Fin.init g) := by
  refine weakLrMax_eq_of_le_iff fun q t hqt => ?_
  have hk_case : ∀ x : Fin m, ¬(k₀ ≤ x ∧ v < g x.castSucc) →
      (x < k₀ ∧ g x.castSucc ≤ v) ∨ (k₀ ≤ x ∧ g x.castSucc < v) := fun x hx => by
    rcases lt_or_ge x k₀ with hxk | hkx
    · exact Or.inl ⟨hxk, hk₀_min x hxk⟩
    · exact Or.inr ⟨hkx, lt_of_le_of_ne (not_lt.1 fun hc => hx ⟨hkx, hc⟩) (hf_ge x hkx)⟩
  by_cases h1 : k₀ ≤ q ∧ v < g q.castSucc <;> by_cases h2 : k₀ ≤ t ∧ v < g t.castSucc
  · rw [unshiftFrom_ge h1.1 h1.2, unshiftFrom_ge h2.1 h2.2]; simp only [Fin.init_def]
    constructor <;> omega
  · rcases hk_case t h2 with ⟨htk, _⟩ | ⟨_, hgt⟩
    · exact absurd (lt_of_le_of_lt h1.1 hqt) (not_lt_of_gt htk)
    · rw [unshiftFrom_ge h1.1 h1.2]; simp only [unshiftFrom, Fin.init_def, h2, ↓reduceIte]
      constructor <;> omega
  · rcases hk_case q h1 with ⟨hqk, hgq⟩ | ⟨_, hgq⟩
    · rw [unshiftFrom_lt v _ hqk, unshiftFrom_ge h2.1 h2.2]; simp only [Fin.init_def]
      constructor <;> omega
    · rw [unshiftFrom_ge h2.1 h2.2]; simp only [unshiftFrom, Fin.init_def, h1, ↓reduceIte]
      constructor <;> omega
  · simp only [unshiftFrom, Fin.init_def, h1, h2, ↓reduceIte]
private lemma unshiftFrom_isRestrictedGrowth {m : ℕ} {k₀ : Fin m} {v : ℕ}
    {g : Fin (m + 1) → ℕ} (hg : IsRestrictedGrowth g) (hk₀_pos : 0 < k₀.1)
    (hk₀_min : ∀ t < k₀, g t.castSucc ≤ v) (hk₀_val : g k₀.castSucc = v + 1) :
    IsRestrictedGrowth (unshiftFrom k₀ v (Fin.init g)) := by
  have hfk₀ : unshiftFrom k₀ v (Fin.init g) k₀ = v := by
    change (if k₀ ≤ k₀ ∧ v < g k₀.castSucc then g k₀.castSucc - 1 else g k₀.castSucc) = v
    rw [hk₀_val, ite_eq_left_iff.2 fun h => (h ⟨le_rfl, Nat.lt_succ_self v⟩).elim]; omega
  rw [isRestrictedGrowth_iff]; refine ⟨fun _ => ?_, fun i val hval => ?_⟩
  · rw [unshiftFrom_lt v (Fin.init g) (Fin.lt_def.2 hk₀_pos)]
    exact rgf_zero hg (Nat.succ_pos m)
  · by_cases hk : k₀ ≤ i ∧ v < g i.castSucc
    · rw [unshiftFrom_ge hk.1 (by change v < g i.castSucc; exact hk.2)] at hval
      change val < g i.castSucc - 1 at hval
      by_cases hv0 : val = v
      · refine ⟨k₀, lt_of_le_of_ne hk.1 fun h => ?_, hv0 ▸ hfk₀⟩
        subst h; rw [hk₀_val] at hval; omega
      · have hlt' : (if v < val then val + 1 else val) < g i.castSucc := by split_ifs <;> omega
        rcases rgf_prev_cast hg hlt' with ⟨t, hti, hgt⟩; refine ⟨t, hti, ?_⟩
        by_cases hvv : v < val
        · simp only [hvv, ↓reduceIte] at hgt
          have htk : k₀ ≤ t := by_contra fun h => by have := hk₀_min t (lt_of_not_ge h); omega
          rw [unshiftFrom_ge htk (by change v < g t.castSucc; omega)]
          change g t.castSucc - 1 = val; omega
        · simp only [hvv, ↓reduceIte] at hgt
          exact (ite_eq_right_iff.2 fun h => by
            change k₀ ≤ t ∧ v < g t.castSucc at h; rw [hgt] at h; omega).trans hgt
    · rw [unshiftFrom, Fin.init_def, ite_eq_right_iff.2 fun h => absurd h hk] at hval
      rcases rgf_prev_cast hg (by simpa using hval) with ⟨t, hti, hgt⟩; refine ⟨t, hti, ?_⟩
      have hnb : ¬(k₀ ≤ t ∧ v < g t.castSucc) := fun ⟨ht1, ht2⟩ => by
        change val < g i.castSucc at hval; exact hk ⟨le_trans ht1 (le_of_lt hti), by omega⟩
      exact (ite_eq_right_iff.2 fun h => absurd h hnb).trans hgt
private noncomputable def nextGtMin {m : ℕ} (g : Fin (m + 1) → ℕ)
    (hnw : Fin.last m ∉ weakLrMax g) : Fin m :=
  (univ.filter fun t : Fin m => g (Fin.last m) < g t.castSucc).min' <| by
    rw [mem_weakLrMax_iff] at hnw; push Not at hnw; rcases hnw with ⟨q, hq, hlt⟩
    cases q using Fin.lastCases with
    | last => exact (lt_irrefl _ hq).elim | cast t => exact ⟨t, mem_filter.2 ⟨mem_univ t, hlt⟩⟩
private lemma nextGtMin_gt {m : ℕ} {g : Fin (m + 1) → ℕ} (hnw : Fin.last m ∉ weakLrMax g) :
    g (Fin.last m) < g (nextGtMin g hnw).castSucc :=
  (mem_filter.1 <| min'_mem (univ.filter fun t : Fin m => g (Fin.last m) < g t.castSucc) _).2
private lemma apply_le_of_lt_nextGtMin {m : ℕ} {g : Fin (m + 1) → ℕ}
    (hnw : Fin.last m ∉ weakLrMax g) {t : Fin m} (ht : t < nextGtMin g hnw) :
    g t.castSucc ≤ g (Fin.last m) := by_contra fun hlt =>
  not_lt_of_ge (min'_le (univ.filter fun u : Fin m => g (Fin.last m) < g u.castSucc) t
    (mem_filter.2 ⟨mem_univ t, not_le.1 hlt⟩)) ht
private lemma nextGtMin_pos {m : ℕ} {g : Fin (m + 1) → ℕ} (hg : IsMergingFreeRGF g)
    (hnw : Fin.last m ∉ weakLrMax g) : 0 < (nextGtMin g hnw).1 :=
  Fin.pos_of_ne_zero fun h => by
    have hgt := nextGtMin_gt hnw
    rw [(Fin.ext (congrArg Fin.val h) : (nextGtMin g hnw).castSucc = ⟨0, Nat.succ_pos m⟩),
      rgf_zero (isMergingFreeRGF_iff.1 hg).1] at hgt; exact Nat.not_lt_zero _ hgt
private lemma nextGtMin_mem_lrMax {m : ℕ} {g : Fin (m + 1) → ℕ}
    (hnw : Fin.last m ∉ weakLrMax g) : (nextGtMin g hnw).castSucc ∈ lrMax g :=
  castSucc_mem_lrMax_of fun _ ht => lt_of_le_of_lt (apply_le_of_lt_nextGtMin hnw ht)
    (nextGtMin_gt hnw)
private lemma nextGtMin_apply {m : ℕ} {g : Fin (m + 1) → ℕ} (hg : IsMergingFreeRGF g)
    (hnw : Fin.last m ∉ weakLrMax g) : g (nextGtMin g hnw).castSucc = g (Fin.last m) + 1 := by
  have hk₀_pos := nextGtMin_pos hg hnw
  have hstep := (isRestrictedGrowth_iff_le_succ_max.1 (isMergingFreeRGF_iff.1 hg).1).2
    (nextGtMin g hnw).castSucc hk₀_pos
  have hmax : ((univ.filter (· < (nextGtMin g hnw).castSucc)).image g).max'
      ⟨g ⟨0, Nat.succ_pos m⟩, mem_image_of_mem g (mem_filter.2 ⟨mem_univ _, hk₀_pos⟩)⟩ ≤
      g (Fin.last m) := max'_le _ _ _ fun y hy => by
    rcases mem_image.1 hy with ⟨q, hq, rfl⟩; cases q using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) (mem_filter.1 hq).2).elim
    | cast t =>
      exact apply_le_of_lt_nextGtMin hnw (Fin.castSucc_lt_castSucc_iff.1 (mem_filter.1 hq).2)
  have hgt := nextGtMin_gt hnw; change g (nextGtMin g hnw).castSucc ≤ 1 + _ at hstep; omega
private noncomputable def recUnshiftFn {m : ℕ} (g : Fin (m + 1) → ℕ)
    (hnw : Fin.last m ∉ weakLrMax g) : Fin m → ℕ :=
  if ∃ b : Fin m, nextGtMin g hnw < b ∧ g b.castSucc = g (Fin.last m)
  then Fin.init g else unshiftFrom (nextGtMin g hnw) (g (Fin.last m)) (Fin.init g)
private lemma recUnshiftFn_weakLrMax {m : ℕ} {g : Fin (m + 1) → ℕ}
    (hnw : Fin.last m ∉ weakLrMax g) :
    weakLrMax (recUnshiftFn g hnw) = weakLrMax (Fin.init g) := by
  dsimp only [recUnshiftFn]; split_ifs with hex; · rfl
  · exact unshiftFrom_weakLrMax_eq (fun _ => apply_le_of_lt_nextGtMin hnw) fun t ht hgt =>
      (eq_or_lt_of_le ht).elim (fun heq => by rw [← heq] at hgt; have := nextGtMin_gt hnw; omega)
        fun hlt => hex ⟨t, hlt, hgt⟩
private lemma recUnshiftFn_weakLrMaxCount {m r : ℕ} {g : Fin (m + 1) → ℕ}
    (hw : weakLrMaxCount g = r) (hnw : Fin.last m ∉ weakLrMax g) :
    weakLrMaxCount (recUnshiftFn g hnw) = r := by
  have hw_g : weakLrMax g = (weakLrMax (Fin.init g)).image Fin.castSucc := by
    conv_lhs => rw [← Fin.snoc_init_self g]
    exact weakLrMax_snoc_of_lt (Fin.init g) (g (Fin.last m))
      ⟨nextGtMin g hnw, by simpa [Fin.init_def] using nextGtMin_gt hnw⟩
  rw [weakLrMaxCount_def, recUnshiftFn_weakLrMax,
    ← card_image_of_injective _ (Fin.castSucc_injective m), ← hw_g, ← weakLrMaxCount_def, hw]
private lemma nextGtMin_mem_weakLrMax_recUnshiftFn {m : ℕ} {g : Fin (m + 1) → ℕ}
    (hnw : Fin.last m ∉ weakLrMax g) : nextGtMin g hnw ∈ weakLrMax (recUnshiftFn g hnw) := by
  rw [recUnshiftFn_weakLrMax, mem_weakLrMax_iff]; intro t ht
  simpa [Fin.init_def] using le_of_lt ((mem_lrMax_iff.1 (nextGtMin_mem_lrMax hnw)) t.castSucc
    (Fin.castSucc_lt_castSucc_iff.2 ht))
private noncomputable def recUnshiftIdx {m r : ℕ} (hm : 1 ≤ m) {g : Fin (m + 1) → ℕ}
    (hg : IsMergingFreeRGF g) (hw : weakLrMaxCount g = r) (hnw : Fin.last m ∉ weakLrMax g) :
    Fin (r - 1) :=
  let hw' : #(weakLrMax (recUnshiftFn g hnw)) = r :=
    weakLrMaxCount_def _ ▸ recUnshiftFn_weakLrMaxCount hw hnw
  let idx := ((weakLrMax (recUnshiftFn g hnw)).orderIsoOfFin hw').symm
    ⟨nextGtMin g hnw, nextGtMin_mem_weakLrMax_recUnshiftFn hnw⟩
  have hpos := pos_symm_orderIso_of_pos hm hw' (nextGtMin_mem_weakLrMax_recUnshiftFn hnw)
    (nextGtMin_pos hg hnw)
  ⟨idx.1 - 1, by have hlt : idx.1 < r := idx.2; have hpos' : 0 < idx.1 := hpos; omega⟩
private lemma recUnshiftFn_step {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) {g : Fin (m + 1) → ℕ}
    (hg : IsMergingFreeRGF g) (hw : weakLrMaxCount g = r) (hnw : Fin.last m ∉ weakLrMax g) :
    let f := recUnshiftFn g hnw
    let hw' : #(weakLrMax f) = r := weakLrMaxCount_def _ ▸ recUnshiftFn_weakLrMaxCount hw hnw
    let j := recUnshiftIdx hm hg hw hnw
    nextGtMin g hnw = ((weakLrMax f).orderIsoOfFin hw' ⟨j.1 + 1, by omega⟩).1 ∧
      g (Fin.last m) = f ((weakLrMax f).orderIsoOfFin hw' ⟨j.1, by omega⟩).1 := by
  intro f hw' j; set φ := (weakLrMax f).orderIsoOfFin hw'
  have hj1 :
      (φ.symm ⟨nextGtMin g hnw, nextGtMin_mem_weakLrMax_recUnshiftFn hnw⟩).1 = j.1 + 1 := by
    have hpos := pos_symm_orderIso_of_pos hm hw' (nextGtMin_mem_weakLrMax_recUnshiftFn hnw)
      (nextGtMin_pos hg hnw)
    have : j.1 = (φ.symm ⟨nextGtMin g hnw, nextGtMin_mem_weakLrMax_recUnshiftFn hnw⟩).1 - 1 := rfl
    change 0 < (φ.symm ⟨nextGtMin g hnw,
      nextGtMin_mem_weakLrMax_recUnshiftFn hnw⟩).1 at hpos; omega
  have hk₀_eq : nextGtMin g hnw = (φ ⟨j.1 + 1, by omega⟩).1 := by
    rw [show (⟨j.1 + 1, by omega⟩ : Fin r) =
        φ.symm ⟨nextGtMin g hnw, nextGtMin_mem_weakLrMax_recUnshiftFn hnw⟩ from Fin.ext hj1.symm,
      OrderIso.apply_symm_apply]
  refine ⟨hk₀_eq, ?_⟩
  have hk₀_val := nextGtMin_apply hg hnw
  have hi₀_lt : (φ ⟨j.1, by omega⟩).1 < nextGtMin g hnw :=
    hk₀_eq ▸ φ.lt_iff_lt.2 (by change j.1 < j.1 + 1; omega)
  have hf_lt : ∀ {u : Fin m}, u < nextGtMin g hnw → f u = g u.castSucc := fun {u} hu => by
    dsimp only [f, recUnshiftFn]; split_ifs; exacts [rfl, unshiftFrom_lt _ _ hu]
  have hfi₀_le : f (φ ⟨j.1, by omega⟩).1 ≤ g (Fin.last m) :=
    (hf_lt hi₀_lt).symm ▸ apply_le_of_lt_nextGtMin hnw hi₀_lt
  rcases rgf_prev_cast (isMergingFreeRGF_iff.1 hg).1 (by rw [hk₀_val]; exact Nat.lt_succ_self _)
    with ⟨t, htk₀, hga⟩
  have htw : t ∈ weakLrMax f := mem_weakLrMax_iff.2 fun q hq => by
    rw [hf_lt (lt_trans hq htk₀), hf_lt htk₀, hga]
    exact apply_le_of_lt_nextGtMin hnw (lt_trans hq htk₀)
  have hti₀_idx : φ.symm ⟨t, htw⟩ ≤ ⟨j.1, by omega⟩ := by
    have h1 : φ.symm ⟨t, htw⟩ < ⟨j.1 + 1, by omega⟩ := by
      rw [← φ.lt_iff_lt, OrderIso.apply_symm_apply]
      change t < (φ ⟨j.1 + 1, by omega⟩).1; exact hk₀_eq ▸ htk₀
    exact Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 h1))
  have hti₀ : t ≤ (φ ⟨j.1, by omega⟩).1 := by
    have hle := φ.monotone hti₀_idx; rw [OrderIso.apply_symm_apply] at hle; exact hle
  have hle_fi₀ : g (Fin.last m) ≤ f (φ ⟨j.1, by omega⟩).1 := by
    rw [← hga, ← hf_lt htk₀]
    exact (eq_or_lt_of_le hti₀).elim (· ▸ le_rfl) ((mem_weakLrMax_iff.1 (φ ⟨j.1, by omega⟩).2) t)
  exact le_antisymm hle_fi₀ hfi₀_le
private lemma orderIso_eq_of_set_eq {m r : ℕ} {S₁ S₂ : Finset (Fin m)} (hS : S₁ = S₂)
    (h₁ : #S₁ = r) (h₂ : #S₂ = r) (a : Fin r) :
    (S₁.orderIsoOfFin h₁ a).1 = (S₂.orderIsoOfFin h₂ a).1 := by subst hS; rfl
private lemma mem_lrMax_unshiftFrom_of {m : ℕ} {k₀ : Fin m} {v : ℕ} {g : Fin (m + 1) → ℕ}
    (hk₀_min : ∀ t < k₀, g t.castSucc ≤ v) (hk₀_val : g k₀.castSucc = v + 1)
    {i : Fin m} (hi : i ∈ lrMax (unshiftFrom k₀ v (Fin.init g))) (hne : i ≠ k₀) :
    i.castSucc ∈ lrMax g := castSucc_mem_lrMax_of fun t ht => by
  have hlt := (mem_lrMax_iff.1 hi) t ht
  rcases lt_or_gt_of_ne hne with hik | hki
  · rw [unshiftFrom_lt v _ hik, unshiftFrom_lt v _ (lt_trans ht hik)] at hlt; exact hlt
  · have hgi : v + 1 < g i.castSucc := by
      have h0 := (mem_lrMax_iff.1 hi) k₀ hki
      rw [unshiftFrom_ge le_rfl (by change v < g k₀.castSucc; omega),
        show Fin.init g k₀ = v + 1 from hk₀_val] at h0
      change _ < if k₀ ≤ i ∧ v < g i.castSucc then g i.castSucc - 1 else g i.castSucc at h0
      split_ifs at h0 <;> omega
    rw [unshiftFrom_ge (le_of_lt hki) (by change v < g i.castSucc; omega)] at hlt
    change (if k₀ ≤ t ∧ v < g t.castSucc then g t.castSucc - 1 else g t.castSucc) <
      g i.castSucc - 1 at hlt
    split_ifs at hlt with ht1; · omega
    · by_cases htk : k₀ ≤ t
      · have : g t.castSucc ≤ v := not_lt.1 fun hc => ht1 ⟨htk, hc⟩; omega
      · exact lt_of_le_of_lt (hk₀_min t (lt_of_not_ge htk)) (by omega)
private lemma recUnshiftFn_isMergingFreeRGF {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    {g : Fin (m + 1) → ℕ} (hg : IsMergingFreeRGF g) (hw : weakLrMaxCount g = r)
    (hnw : Fin.last m ∉ weakLrMax g) : IsMergingFreeRGF (recUnshiftFn g hnw) := by
  set k₀ := nextGtMin g hnw; set v := g (Fin.last m)
  have hk₀_lr := nextGtMin_mem_lrMax hnw; have hk₀_val := nextGtMin_apply hg hnw
  rcases isMergingFreeRGF_iff.1 hg with ⟨hrgf, hmf⟩
  dsimp only [recUnshiftFn]; split_ifs with hex
  · rw [isMergingFreeRGF_iff]; refine ⟨init_isRestrictedGrowth hrgf, fun i hi hpos => ?_⟩
    have hi_g := castSucc_mem_lrMax_of (mem_lrMax_iff.1 hi)
    rcases eq_or_ne i k₀ with rfl | hne
    · rcases hex with ⟨b, hkb, hgb⟩
      exact ⟨b, hkb, by simp only [Fin.init_def]; rw [hgb, hk₀_val]; omega⟩
    · rcases hmf i.castSucc hi_g hpos with ⟨q, hqi, hgq⟩; cases q using Fin.lastCases with
      | last => exact absurd (Fin.castSucc_injective m (lrMax_injOn' g hi_g hk₀_lr
          ((by simp only [Fin.init_def] at hpos hgq; omega : g i.castSucc = v + 1).trans
            hk₀_val.symm))) hne
      | cast b => exact ⟨b, Fin.castSucc_lt_castSucc_iff.1 hqi, hgq⟩
  · set f := unshiftFrom k₀ v (Fin.init g)
    have hf_rgf := unshiftFrom_isRestrictedGrowth hrgf (nextGtMin_pos hg hnw)
      (fun _ => apply_le_of_lt_nextGtMin hnw) hk₀_val
    have hfn_eq : recUnshiftFn g hnw = f := ite_eq_right_iff.2 fun h => (hex h).elim
    have hwf : #(weakLrMax f) = r :=
      hfn_eq ▸ weakLrMaxCount_def _ ▸ recUnshiftFn_weakLrMaxCount hw hnw
    have hstep0 := recUnshiftFn_step hm hr hg hw hnw
    have hwf0 := congrArg weakLrMax hfn_eq; let idx := recUnshiftIdx hm hg hw hnw
    have hk₀_eq : k₀ = ((weakLrMax f).orderIsoOfFin hwf ⟨idx.1 + 1, by omega⟩).1 :=
      hstep0.1.trans (orderIso_eq_of_set_eq hwf0 _ _ _)
    have hv_eq : v = f ((weakLrMax f).orderIsoOfFin hwf ⟨idx.1, by omega⟩).1 :=
      hstep0.2.trans (by rw [orderIso_eq_of_set_eq hwf0 _ hwf ⟨idx.1, by omega⟩, hfn_eq])
    have hf_k₀ : f k₀ = v := by
      change (if k₀ ≤ k₀ ∧ v < g k₀.castSucc then g k₀.castSucc - 1 else g k₀.castSucc) = v
      rw [hk₀_val, ite_eq_left_iff.2 fun h => (h ⟨le_rfl, Nat.lt_succ_self v⟩).elim]; omega
    rw [isMergingFreeRGF_iff]; refine ⟨hf_rgf, fun i hi hpos => ?_⟩
    have hne : i ≠ k₀ := by
      rintro rfl; have hstep := rgf_mem_weakLrMax_step hf_rgf hwf idx
      have hi₀_lt : ((weakLrMax f).orderIsoOfFin hwf ⟨idx.1, by omega⟩).1 < k₀ := by
        rw [hk₀_eq]
        exact ((weakLrMax f).orderIsoOfFin hwf).lt_iff_lt.2 (by change idx.1 < idx.1 + 1; omega)
      have hlt := (mem_lrMax_iff.1 hi) _ hi₀_lt; rw [← hk₀_eq] at hstep
      rcases hstep with heq | ⟨_, hinc⟩
      · change f k₀ = f _ at heq; rw [hf_k₀, ← hv_eq] at heq; omega
      · change f k₀ = f _ + 1 at hinc; rw [hf_k₀, ← hv_eq] at hinc; omega
    have hi_g := mem_lrMax_unshiftFrom_of (fun _ => apply_le_of_lt_nextGtMin hnw) hk₀_val hi hne
    rcases lt_or_gt_of_ne hne with hik₀ | hk₀i
    · have hfi : f i = g i.castSucc := unshiftFrom_lt v (Fin.init g) hik₀
      rw [hfi] at hpos ⊢; rcases hmf i.castSucc hi_g hpos with ⟨q, hqi, hgq⟩
      cases q using Fin.lastCases with
      | last =>
        have := apply_le_of_lt_nextGtMin hnw hik₀
        exact absurd (Fin.castSucc_injective m (lrMax_injOn' g hi_g hk₀_lr
          ((by omega : g i.castSucc = v + 1).trans hk₀_val.symm))) (ne_of_lt hik₀)
      | cast b =>
        have := apply_le_of_lt_nextGtMin hnw hik₀
        refine ⟨b, Fin.castSucc_lt_castSucc_iff.1 hqi, ?_⟩
        simp only [f, unshiftFrom, Fin.init_def]; split_ifs <;> omega
    · have hgi_gt : v + 1 < g i.castSucc := by
        have h1 := (mem_lrMax_iff.1 hi) k₀ hk₀i; rw [hf_k₀] at h1
        simp only [f, unshiftFrom, Fin.init_def, le_of_lt hk₀i, true_and] at h1
        split_ifs at h1 <;> omega
      have hfi : f i = g i.castSucc - 1 :=
        unshiftFrom_ge (le_of_lt hk₀i) (by change v < g i.castSucc; omega)
      rcases hmf i.castSucc hi_g (by omega : 0 < g i.castSucc) with ⟨q, hqi, hgq⟩
      cases q using Fin.lastCases with
      | last => omega
      | cast b =>
        have hbk : k₀ ≤ b := by_contra fun h => by
          have := apply_le_of_lt_nextGtMin hnw (lt_of_not_ge h); omega
        refine ⟨b, Fin.castSucc_lt_castSucc_iff.1 hqi, ?_⟩
        simp only [f, unshiftFrom, Fin.init_def, hbk, true_and]; split_ifs <;> omega
private lemma mergingFreeRGF_init_of_mem {m : ℕ} {g : Fin (m + 1) → ℕ} (hg : IsMergingFreeRGF g)
    (hm : Fin.last m ∈ weakLrMax g) : IsMergingFreeRGF (Fin.init g) := by
  rcases isMergingFreeRGF_iff.1 hg with ⟨hrgf, hmf⟩; rw [isMergingFreeRGF_iff]
  refine ⟨init_isRestrictedGrowth hrgf, fun i hi hpos => ?_⟩
  rcases hmf i.castSucc (castSucc_mem_lrMax_of (mem_lrMax_iff.1 hi)) hpos with ⟨q, hqi, hgq⟩
  cases q using Fin.lastCases with
  | last => have := (mem_weakLrMax_iff.1 hm) i.castSucc (Fin.castSucc_lt_last i)
            simp only [Fin.init_def] at hpos hgq; omega
  | cast b => exact ⟨b, Fin.castSucc_lt_castSucc_iff.1 hqi, hgq⟩
private lemma last_eq_max_init_of_mem {m : ℕ} (hm : 1 ≤ m) {g : Fin (m + 1) → ℕ}
    (hg : IsMergingFreeRGF g) (hnw : Fin.last m ∈ weakLrMax g) {t₀ : Fin m}
    (ht₀ : ∀ u : Fin m, Fin.init g u ≤ Fin.init g t₀) : g (Fin.last m) = Fin.init g t₀ := by
  rcases isMergingFreeRGF_iff.1 hg with ⟨hrgf, hmf⟩
  refine le_antisymm ?_ ((mem_weakLrMax_iff.1 hnw) t₀.castSucc (Fin.castSucc_lt_last t₀))
  by_contra hlt
  have hlast_lr : Fin.last m ∈ lrMax g := mem_lrMax_iff.2 fun q hq => by
    cases q using Fin.lastCases with
    | last => exact (lt_irrefl _ hq).elim | cast u => exact lt_of_le_of_lt (ht₀ u) (not_le.1 hlt)
  have hm_pos : 0 < g (Fin.last m) := by
    have := rgf_zero hrgf (Nat.succ_pos m); have := ht₀ ⟨0, hm⟩; omega
  rcases hmf (Fin.last m) hlast_lr hm_pos with ⟨q, hq, _⟩
  exact (not_lt_of_ge (Fin.le_last q) hq).elim
private lemma isMergingFreeRGF_snoc_of_max {m : ℕ} {f : Fin m → ℕ} (hf : IsMergingFreeRGF f)
    (hm : 1 ≤ m) {v : ℕ} (hv_max : ∀ t, f t ≤ v) (hv_att : ∃ t, f t = v) :
    IsMergingFreeRGF (Fin.snoc f v) := by
  rcases isMergingFreeRGF_iff.1 hf with ⟨hrgf, hmf⟩; rw [isMergingFreeRGF_iff]
  refine ⟨isRestrictedGrowth_snoc_le hm hrgf hv_att, fun k hk hpos => ?_⟩
  cases k using Fin.lastCases with
  | last =>
    rw [mem_lrMax_iff, Fin.snoc_last] at hk; rcases hv_att with ⟨t, rfl⟩
    have := hk t.castSucc (Fin.castSucc_lt_last t); simp only [Fin.snoc_castSucc] at this
    have := hv_max t; omega
  | cast i =>
    rw [Fin.snoc_castSucc] at hpos ⊢
    rcases hmf i (mem_lrMax_snoc_cast hk) hpos with ⟨b, hbi, hfb⟩
    exact ⟨b.castSucc, Fin.castSucc_lt_castSucc_iff.2 hbi, by simpa [Fin.snoc_castSucc] using hfb⟩
private noncomputable def recSnocMax {m r : ℕ} (hm : 1 ≤ m)
    (f : {f : Fin m → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r - 1})
    (hr : 2 ≤ r) : {g : Fin (m + 1) → ℕ // IsMergingFreeRGF g ∧ weakLrMaxCount g = r} :=
  let hex : ∃ t₀ : Fin m, ∀ u : Fin m, f.1 u ≤ f.1 t₀ :=
    (exists_max_image (univ : Finset (Fin m)) f.1 ⟨⟨0, hm⟩, mem_univ _⟩).imp
      fun _ ht₀ u => ht₀.2 u (mem_univ u)
  let t₀ := Classical.choose hex; have hv := Classical.choose_spec hex
  ⟨Fin.snoc f.1 (f.1 t₀), isMergingFreeRGF_snoc_of_max f.2.1 hm hv ⟨t₀, rfl⟩, by
    rw [weakLrMaxCount_def, weakLrMax_snoc_of_mem f.1 (f.1 t₀) hv,
      card_insert_of_notMem (by simp), card_image_of_injective _ (Fin.castSucc_injective m),
      ← weakLrMaxCount_def, f.2.2]; omega⟩
private noncomputable def recSnocShift {m r : ℕ} (hm : 1 ≤ m) (j : Fin (r - 1))
    (f : {f : Fin m → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r}) :
    {g : Fin (m + 1) → ℕ // IsMergingFreeRGF g ∧ weakLrMaxCount g = r} :=
  let hw' : #(weakLrMax f.1) = r := weakLrMaxCount_def f.1 ▸ f.2.2
  let i₀ := ((weakLrMax f.1).orderIsoOfFin hw' ⟨j.1, by omega⟩).1
  let i₁ := ((weakLrMax f.1).orderIsoOfFin hw' ⟨j.1 + 1, by omega⟩).1
  let f' := if i₁ ∈ lrMax f.1 then f.1 else shiftFrom i₁ (f.1 i₀) f.1
  have hprops := isMergingFreeRGF_snoc_shiftFrom hm f.2.1 f.2.2 j
  ⟨Fin.snoc f' (f.1 i₀), hprops.1, hprops.2.1⟩
private lemma recSnocShift_props {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (j : Fin (r - 1))
    (f : {f : Fin m → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r}) :
    let g := (recSnocShift hm j f).1
    let hw' : #(weakLrMax f.1) = r := weakLrMaxCount_def f.1 ▸ f.2.2
    let i₁ := ((weakLrMax f.1).orderIsoOfFin hw' ⟨j.1 + 1, by omega⟩).1
    ∃ hnw : Fin.last m ∉ weakLrMax g, nextGtMin g hnw = i₁ ∧ recUnshiftFn g hnw = f.1 := by
  intro g hw' i₁
  set i₀ := ((weakLrMax f.1).orderIsoOfFin hw' ⟨j.1, by omega⟩).1
  set v := f.1 i₀; set f' := if i₁ ∈ lrMax f.1 then f.1 else shiftFrom i₁ v f.1
  have hg_eq : g = Fin.snoc f' v := rfl
  have hrgf := (isMergingFreeRGF_iff.1 f.2.1).1; have hmf := (isMergingFreeRGF_iff.1 f.2.1).2
  have hpre : ∀ t < i₁, f.1 t ≤ v := fun t ht => apply_le_prev_weakLrMax hrgf hw' ht
  have hfi₁_gt : v < f' i₁ := by
    by_cases h : i₁ ∈ lrMax f.1
    · simp only [f', h, ↓reduceIte]
      exact (mem_lrMax_iff.1 h) i₀
        (((weakLrMax f.1).orderIsoOfFin hw').lt_iff_lt.2 (by change j.1 < j.1 + 1; omega))
    · have hfi₁ : f.1 i₁ = v :=
        (rgf_mem_weakLrMax_step hrgf hw' j).elim id fun h' => (h h'.1).elim
      simp [f', h, shiftFrom, hfi₁]
  have hnw : Fin.last m ∉ weakLrMax g := by
    rw [hg_eq, weakLrMax_snoc_of_lt f' v ⟨i₁, hfi₁_gt⟩]; rintro h
    rcases mem_image.1 h with ⟨a, _, ha⟩; exact Fin.ne_of_lt a.castSucc_lt_last ha
  have hk₀_eq : nextGtMin g hnw = i₁ := le_antisymm
    (min'_le _ i₁ (mem_filter.2 ⟨mem_univ i₁, by
      simpa [hg_eq, Fin.snoc_last, Fin.snoc_castSucc] using hfi₁_gt⟩))
    (le_min' (univ.filter fun t : Fin m => g (Fin.last m) < g t.castSucc) _ i₁ fun t ht =>
      by_contra fun hlt => by
        have hgt := (mem_filter.1 ht).2; have hle_v := hpre t (not_le.1 hlt)
        have hft_le : f' t ≤ v := by
          by_cases h : i₁ ∈ lrMax f.1
          · simpa [f', h] using hle_v
          · simp only [f', h, ↓reduceIte, shiftFrom]; split_ifs <;> omega
        rw [hg_eq, Fin.snoc_last, Fin.snoc_castSucc] at hgt; omega)
  have hv_eq : g (Fin.last m) = v := by rw [hg_eq]; exact Fin.snoc_last (α := fun _ => ℕ) v f'
  have hex_iff : (∃ b : Fin m, nextGtMin g hnw < b ∧ g b.castSucc = g (Fin.last m)) ↔
      i₁ ∈ lrMax f.1 := by
    rw [hk₀_eq, hv_eq]; refine ⟨fun ⟨b, hkb, hgb⟩ => by_contra fun hnlr =>
        (isMergingFreeRGF_snoc_shiftFrom hm f.2.1 f.2.2 j).2.2 hnlr b (le_of_lt hkb) hgb,
      fun hi₁_lr => ?_⟩
    have hfi₁ : f.1 i₁ = v + 1 := (rgf_mem_weakLrMax_step hrgf hw' j).elim (fun h =>
      ((mem_lrMax_iff.1 hi₁_lr) i₀ (((weakLrMax f.1).orderIsoOfFin hw').lt_iff_lt.2
        (by change j.1 < j.1 + 1; omega))).ne h.symm |>.elim) (·.2)
    rcases hmf i₁ hi₁_lr (by omega : 0 < f.1 i₁) with ⟨b, hbi, hfb⟩
    exact ⟨b, hbi, by
      have : f' b = v := by simp [f', hi₁_lr, hfb, hfi₁]
      simpa [hg_eq, Fin.snoc_castSucc] using this⟩
  refine ⟨hnw, hk₀_eq, ?_⟩; dsimp only [recUnshiftFn]; by_cases h : i₁ ∈ lrMax f.1
  · rw [ite_eq_left_iff.2 fun h0 => (h0 (hex_iff.2 h)).elim, hg_eq]
    have hf'eq : f' = f.1 := ite_eq_left_iff.2 fun h0 => (h0 h).elim
    rw [hf'eq]; exact Fin.init_snoc (α := fun _ => ℕ) v f.1
  · rw [ite_eq_right_iff.2 fun h0 => (h (hex_iff.1 h0)).elim, hk₀_eq, hv_eq, hg_eq]
    have hf'eq : f' = shiftFrom i₁ v f.1 := ite_eq_right_iff.2 fun h0 => (h h0).elim
    rw [hf'eq, Fin.init_snoc (α := fun _ => ℕ) v (shiftFrom i₁ v f.1), unshiftFrom_shiftFrom]
private noncomputable def mergingFreeRGFWeakLrMaxRecEquivSucc {m r : ℕ} (hm : 1 ≤ m)
    (hr : 2 ≤ r) :
    {g : Fin (m + 1) → ℕ // IsMergingFreeRGF g ∧ weakLrMaxCount g = r} ≃
      {f : Fin m → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r - 1} ⊕
        (Fin (r - 1) × {f : Fin m → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r}) where
  toFun g :=
    if hnw : Fin.last m ∈ weakLrMax g.1 then
      have hcnt : weakLrMaxCount (Fin.init g.1) = r - 1 := by
        have hw_g : weakLrMax g.1 =
            insert (Fin.last m) ((weakLrMax (Fin.init g.1)).image Fin.castSucc) := by
          conv_lhs => rw [← Fin.snoc_init_self g.1]
          exact weakLrMax_snoc_of_mem _ _ fun t =>
            (mem_weakLrMax_iff.1 hnw) t.castSucc (Fin.castSucc_lt_last t)
        have h := g.2.2; rw [weakLrMaxCount_def, hw_g, card_insert_of_notMem (by simp),
          card_image_of_injective _ (Fin.castSucc_injective m), ← weakLrMaxCount_def] at h; omega
      Sum.inl ⟨Fin.init g.1, mergingFreeRGF_init_of_mem g.2.1 hnw, hcnt⟩
    else
      Sum.inr (recUnshiftIdx hm g.2.1 g.2.2 hnw,
        ⟨recUnshiftFn g.1 hnw, recUnshiftFn_isMergingFreeRGF hm hr g.2.1 g.2.2 hnw,
          recUnshiftFn_weakLrMaxCount g.2.2 hnw⟩)
  invFun
    | Sum.inl f => recSnocMax hm f hr
    | Sum.inr (j, f) => recSnocShift hm j f
  left_inv g := by
    dsimp only; by_cases hnw : Fin.last m ∈ weakLrMax g.1
    · simp only [hnw, ↓reduceDIte]; apply Subtype.ext; dsimp only [recSnocMax]
      set hex := (exists_max_image (univ : Finset (Fin m)) (Fin.init g.1)
        ⟨⟨0, hm⟩, mem_univ _⟩).imp fun _ ht₀ u => ht₀.2 u (mem_univ u)
      change Fin.snoc (Fin.init g.1) (Fin.init g.1 (Classical.choose hex)) = g.1
      rw [(last_eq_max_init_of_mem hm g.2.1 hnw (Classical.choose_spec hex)).symm]
      exact Fin.snoc_init_self g.1
    · simp only [hnw, ↓reduceDIte]; apply Subtype.ext; dsimp only [recSnocShift]
      set f := recUnshiftFn g.1 hnw; set k₀ := nextGtMin g.1 hnw; set v := g.1 (Fin.last m)
      have hstep := recUnshiftFn_step hm hr g.2.1 g.2.2 hnw
      have hwf : #(weakLrMax f) = r :=
        weakLrMaxCount_def _ ▸ recUnshiftFn_weakLrMaxCount g.2.2 hnw
      set j := recUnshiftIdx hm g.2.1 g.2.2 hnw
      have hj_lt : j.1 < r := Nat.lt_of_lt_of_le j.2 (Nat.sub_le r 1)
      have hi₁_eq : ((weakLrMax f).orderIsoOfFin hwf ⟨j.1 + 1, by omega⟩).1 = k₀ := hstep.1.symm
      have hi₀_eq : f ((weakLrMax f).orderIsoOfFin hwf ⟨j.1, hj_lt⟩).1 = v := hstep.2.symm
      change Fin.snoc (if ((weakLrMax f).orderIsoOfFin hwf ⟨j.1 + 1, by omega⟩).1 ∈ lrMax f
        then f else shiftFrom _ _ f) _ = g.1
      rw [hi₁_eq, show recUnshiftFn g.1 hnw ((weakLrMax (recUnshiftFn g.1 hnw)).orderIsoOfFin _
        ⟨j.1, hj_lt⟩).1 = v from hi₀_eq]
      by_cases hex : ∃ b : Fin m, k₀ < b ∧ g.1 b.castSucc = v
      · have hf_eq : f = Fin.init g.1 := ite_eq_left_iff.2 fun h => (h hex).elim
        have hk₀_lr : k₀ ∈ lrMax f := hf_eq ▸ mem_lrMax_iff.2 fun t ht => by
          simpa [Fin.init_def] using (mem_lrMax_iff.1 (nextGtMin_mem_lrMax hnw)) t.castSucc
            (Fin.castSucc_lt_castSucc_iff.2 ht)
        rw [ite_eq_left_iff.2 fun h => (h hk₀_lr).elim, hf_eq]; exact Fin.snoc_init_self g.1
      · have hf_eq : f = unshiftFrom k₀ v (Fin.init g.1) :=
          ite_eq_right_iff.2 fun h => (hex h).elim
        have hk₀_val' : g.1 k₀.castSucc = v + 1 := nextGtMin_apply g.2.1 hnw
        have hk₀_nlr : k₀ ∉ lrMax f := fun hlr => by
          have hk₀_val : f k₀ = v := by simp [hf_eq, unshiftFrom, Fin.init_def, hk₀_val']
          have hi₀_lt : ((weakLrMax f).orderIsoOfFin hwf ⟨j.1, hj_lt⟩).1 < k₀ := hi₁_eq ▸
            ((weakLrMax f).orderIsoOfFin hwf).lt_iff_lt.2 (by change j.1 < j.1 + 1; omega)
          have hlt := (mem_lrMax_iff.1 hlr) _ hi₀_lt; rw [hk₀_val, hi₀_eq] at hlt
          exact lt_irrefl _ hlt
        have hf_ge : ∀ t : Fin m, k₀ ≤ t → Fin.init g.1 t ≠ v := fun t ht hgt =>
          (eq_or_lt_of_le ht).elim (fun h_eq => by
            subst h_eq; simp only [Fin.init_def] at hgt; have := nextGtMin_gt hnw; omega)
            fun hlt => hex ⟨t, hlt, hgt⟩
        rw [ite_eq_right_iff.2 fun h => (hk₀_nlr h).elim, hf_eq, shiftFrom_unshiftFrom hf_ge]
        exact Fin.snoc_init_self g.1
  right_inv
    | Sum.inl f => by
      dsimp only [recSnocMax]
      set hex := (exists_max_image (univ : Finset (Fin m)) f.1 ⟨⟨0, hm⟩, mem_univ _⟩).imp
        fun _ ht₀ u => ht₀.2 u (mem_univ u)
      have hmem : Fin.last m ∈ weakLrMax (Fin.snoc f.1 (f.1 (Classical.choose hex))) := by
        rw [weakLrMax_snoc_of_mem f.1 _ (Classical.choose_spec hex)]; exact mem_insert_self _ _
      simp only [hmem, ↓reduceDIte]
      exact congrArg Sum.inl (Subtype.ext (Fin.init_snoc (α := fun _ => ℕ) _ _))
    | Sum.inr (j, f) => by
      dsimp only
      obtain ⟨hnw, hk₀_eq, hf_rec_eq⟩ := recSnocShift_props hm hr j f
      set g := recSnocShift hm j f
      change (if hnw' : Fin.last m ∈ weakLrMax g.1 then _ else _) = Sum.inr (j, f)
      rw [dite_eq_right (fun h => (hnw h).elim)]
      refine congrArg Sum.inr (Prod.ext ?_ (Subtype.ext hf_rec_eq))
      set hw' : #(weakLrMax f.1) = r := weakLrMaxCount_def f.1 ▸ f.2.2
      set j_rec := recUnshiftIdx hm g.2.1 g.2.2 hnw
      have hstep := recUnshiftFn_step hm hr g.2.1 g.2.2 hnw
      have hj_rec_lt : j_rec.1 + 1 < r := by have := j_rec.2; omega
      have hj_lt : j.1 + 1 < r := by have := j.2; omega
      have hord_i₁ : ((weakLrMax f.1).orderIsoOfFin hw' ⟨j_rec.1 + 1, hj_rec_lt⟩).1 =
          ((weakLrMax f.1).orderIsoOfFin hw' ⟨j.1 + 1, hj_lt⟩).1 :=
        (orderIso_eq_of_set_eq (congrArg weakLrMax hf_rec_eq.symm) hw' _ _).trans
          (hstep.1.symm.trans hk₀_eq)
      exact Fin.ext (Nat.succ_inj.1 (congrArg Fin.val
        (((weakLrMax f.1).orderIsoOfFin hw').injective (Subtype.ext hord_i₁))))

/-- Bijective recurrence decomposition for merging-free restricted growth functions (`2 ≤ n`,
`2 ≤ r`). -/
noncomputable def mergingFreeRGFWeakLrMaxRecEquiv {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    {f : Fin n → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r} ≃
      {f : Fin (n - 1) → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r - 1} ⊕
        (Fin (r - 1) × {f : Fin (n - 1) → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r}) :=
  (Equiv.cast (congrArg (fun k => {f : Fin k → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r})
    (by omega : n = n - 1 + 1))).trans
    (mergingFreeRGFWeakLrMaxRecEquivSucc (by omega : 1 ≤ n - 1) hr)

/-- Finite type structure on `{f : Fin n → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r}`. -/
instance instFintypeMergingFreeRGFWeakLrMax (n r : ℕ) :
    Fintype {f : Fin n → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r} :=
  Fintype.ofEquiv {f : {f : Fin n → ℕ // IsMergingFreeRGF f} // weakLrMaxCount f.1 = r}
    { toFun := fun f => ⟨f.1.1, f.1.2, f.2⟩, invFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Canonical-form recurrence for merging-free restricted growth functions with `r` weak
left-to-right maxima (`2 ≤ n`, `2 ≤ r`), deduced from `mergingFreeRGFWeakLrMaxRecEquiv`. -/
theorem card_mergingFreeRGF_weakLrMax_recurrence {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    Fintype.card {f : Fin n → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r} =
      Fintype.card {f : Fin (n - 1) → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r - 1} +
        (r - 1) * Fintype.card
          {f : Fin (n - 1) → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r} := by
  rw [Fintype.card_congr (mergingFreeRGFWeakLrMaxRecEquiv hn hr),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- For all `n, r : ℕ`, the number of merging-free restricted growth functions on `Fin n` with
`r` weak left-to-right maxima equals `rlMinDistCount n r`. -/
theorem card_mergingFreeRGF_weakLrMax_eq_rlMinDistCount (n r : ℕ) :
    Fintype.card {f : Fin n → ℕ // IsMergingFreeRGF f ∧ weakLrMaxCount f = r} =
      rlMinDistCount n r := by
  let e1 := mergingFreeEquivMergingFreeRGF n; let e2 := mergingFreeEquivRunSorted n
  rw [rlMinDistCount_def]; refine Fintype.card_congr
    { toFun := fun f => let P := e1.symm ⟨f.1, f.2.1⟩; ⟨(e2 P).1, (e2 P).2, by
        rw [rlMinCount_def, rlMin_mergingFreeEquivRunSorted_eq]
        change #(weakLrMax (e1 P).1) = r
        rw [e1.apply_symm_apply ⟨f.1, f.2.1⟩]; exact weakLrMaxCount_def f.1 ▸ f.2.2⟩
      invFun := fun π => let P := e2.symm ⟨π.1, π.2.1⟩; ⟨(e1 P).1, (e1 P).2, by
        rw [weakLrMaxCount_def, ← rlMin_mergingFreeEquivRunSorted_eq]
        change #(rlMin (e2 P).1) = r
        rw [e2.apply_symm_apply ⟨π.1, π.2.1⟩]; exact rlMinCount_def π.1 ▸ π.2.2⟩
      left_inv := fun f => Subtype.ext <| (congrArg (fun P => (e1 P).1)
        (e2.left_inv (e1.symm ⟨f.1, f.2.1⟩))).trans (congrArg Subtype.val (e1.apply_symm_apply _))
      right_inv := fun π => Subtype.ext <| (congrArg (fun P => (e2 P).1)
        (e1.left_inv (e2.symm ⟨π.1, π.2.1⟩))).trans
          (congrArg Subtype.val (e2.apply_symm_apply _)) }

end

end Papers.arxiv_2101_07081

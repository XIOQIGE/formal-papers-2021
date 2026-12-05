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

public import Mathlib.Combinatorics.Enumerative.Bell
public import Papers.arxiv_2101_07081.CanonicalForms
public import Papers.arxiv_2101_07081.Flattening
import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.Order.Partition.Finpartition

/-!
# Block Rotation Bijection and Right-to-Left Minima Bridge

Explicit bijection between set partitions of `Fin n` and run-sorted permutations of `Fin (n + 1)`
via block-minimum rotation and right-to-left minima segmentation, characterization of `IsRunSorted`
as the range of `flattenPartition`, and equality of right-to-left minima with weak left-to-right
maxima of the canonical form, from Fufa Beyene and Roberto Mantaci, *Merging-Free Partitions and
Run-Sorted Permutations* (`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.isRestrictedGrowth_iff_le_succ_max` and
  `Papers.arxiv_2101_07081.isRestrictedGrowth_iff_image_Iic_eq_Icc`: restricted growth function
  characterizations.
* `Papers.arxiv_2101_07081.setPartitionEquivRunSortedSucc`,
  `Papers.arxiv_2101_07081.rlMinCount_setPartitionEquivRunSortedSucc`,
  `Papers.arxiv_2101_07081.card_runSorted_succ`, and
  `Papers.arxiv_2101_07081.card_runSorted_succ_eq_card_setPartition`: explicit block-rotation
  bijection between `SetPartition n` and `{π : Equiv.Perm (Fin (n + 1)) // IsRunSorted π}` and
  shifted Bell counts.
* `Papers.arxiv_2101_07081.flattenPartition_isRunSorted_of_any` and
  `Papers.arxiv_2101_07081.isRunSorted_iff_mem_range_flattenPartition`: flattening
  characterization.
* `Papers.arxiv_2101_07081.rlMin_flattenPartition_eq_weakLrMax_canonicalForm` and
  `Papers.arxiv_2101_07081.rlMin_eq_weakLrMax_canonicalForm_unflattenPartition`: equality of
  `rlMin` with `weakLrMax` of the canonical form.

## Source correspondence

* Section 1.1 (`MFPRSP.tex`, lines 124–160, `arXiv:2101.07081v2`): restricted growth
  characterizations and Proposition 11 (``) via rotated block minima and right-to-left
  minima slashes.
* Section 4.1 (`MFPRSP.tex`, lines 312–324, `arXiv:2101.07081v2`): Proposition 28
  (``).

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

/-! ### Block-Rotation Bijection Between `SetPartition n` and Run-Sorted `Perm (Fin (n + 1))` -/

/-- One-line word in `Fin (n + 1)` obtained from `P : SetPartition n` by rotating each sorted
block's minimum to the end, concatenating, shifting entries by `Fin.succ`, and prepending `0`. -/
def rotatedPartitionWord {n : ℕ} (P : SetPartition n) : List (Fin (n + 1)) :=
  0 :: (((sortedBlocks P).map fun B =>
    (B.sort (· ≤ ·)).tail ++ (B.sort (· ≤ ·)).take 1).flatten.map Fin.succ)

lemma rotatedPartitionWord_def {n : ℕ} (P : SetPartition n) :
    rotatedPartitionWord P = 0 :: (((sortedBlocks P).map fun B =>
      (B.sort (· ≤ ·)).tail ++ (B.sort (· ≤ ·)).take 1).flatten.map Fin.succ) := by
  rw [rotatedPartitionWord]
private lemma rotate_sort_eq_snoc_min {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    (S.sort (· ≤ ·)).tail ++ (S.sort (· ≤ ·)).take 1 =
      (S.erase (S.min' hS)).sort (· ≤ ·) ++ [S.min' hS] := by
  cases hL : S.sort (· ≤ ·) with
  | nil => exact absurd (S.length_sort (· ≤ ·) ▸ hL ▸ rfl : 0 = #S) (ne_of_lt hS.card_pos)
  | cons a t =>
    rcases List.pairwise_cons.1 (hL ▸ pairwise_lt_sort_fin S) with ⟨ha_lt, ht_pw⟩
    have ha : a = S.min' hS := le_antisymm (le_min' S hS a fun y hy =>
      (List.mem_cons.1 (hL ▸ (mem_sort (· ≤ ·)).2 hy)).elim (fun h => le_of_eq h.symm)
        fun hyt => le_of_lt (ha_lt y hyt)) (min'_le S a ((mem_sort (· ≤ ·)).1 (hL ▸ by simp)))
    subst ha
    have ht : (S.erase (S.min' hS)).sort (· ≤ ·) = t := by
      have : Std.Antisymm (α := Fin n) (· < ·) := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
      exact (pairwise_lt_sort_fin _).eq_of_mem_iff ht_pw fun x => by
        rw [mem_sort, mem_erase]
        exact ⟨fun ⟨hne, hx⟩ => (List.mem_cons.1 (hL ▸ (mem_sort (· ≤ ·)).2 hx)).resolve_left hne,
          fun hx => ⟨ne_of_gt (ha_lt x hx), (mem_sort (· ≤ ·)).1 (hL ▸ by simp [hx])⟩⟩
    simp [ht]
private lemma perm_rotated_flattenWord {n : ℕ} (P : SetPartition n) :
    (((sortedBlocks P).map fun B =>
      (B.sort (· ≤ ·)).tail ++ (B.sort (· ≤ ·)).take 1).flatten).Perm (flattenWord P) := by
  rw [flattenWord_def]; induction sortedBlocks P with
  | nil => simp
  | cons B _ ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact List.Perm.append (by cases B.sort (· ≤ ·) <;> simp [List.perm_append_singleton]) ih

lemma length_rotatedPartitionWord {n : ℕ} (P : SetPartition n) :
    (rotatedPartitionWord P).length = n + 1 := by
  rw [rotatedPartitionWord_def, List.length_cons, List.length_map,
    (perm_rotated_flattenWord P).length_eq, length_flattenWord]

lemma nodup_rotatedPartitionWord {n : ℕ} (P : SetPartition n) :
    (rotatedPartitionWord P).Nodup := by
  rw [rotatedPartitionWord_def, List.nodup_cons]
  refine ⟨fun h => ?_,
    ((perm_rotated_flattenWord P).nodup_iff.2 (nodup_flattenWord P)).map (Fin.succ_injective n)⟩
  rcases List.mem_map.1 h with ⟨x, _, hx⟩; exact Fin.succ_ne_zero x hx

/-- Permutation in `Equiv.Perm (Fin (n + 1))` induced by `rotatedPartitionWord P`. -/
noncomputable def rotatedPartitionPerm {n : ℕ} (P : SetPartition n) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun i : Fin (n + 1) =>
      (rotatedPartitionWord P)[i.1]'(by rw [length_rotatedPartitionWord]; exact i.2))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => Fin.ext (Fin.mk.inj <|
      (List.nodup_iff_injective_getElem.1 (nodup_rotatedPartitionWord P))
        (a₁ := ⟨i.1, by rw [length_rotatedPartitionWord]; exact i.2⟩)
        (a₂ := ⟨j.1, by rw [length_rotatedPartitionWord]; exact j.2⟩) h), rfl⟩)

lemma rotatedPartitionPerm_def {n : ℕ} (P : SetPartition n) :
    rotatedPartitionPerm P = Equiv.ofBijective
      (fun i : Fin (n + 1) =>
        (rotatedPartitionWord P)[i.1]'(by rw [length_rotatedPartitionWord]; exact i.2))
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => Fin.ext (Fin.mk.inj <|
        (List.nodup_iff_injective_getElem.1 (nodup_rotatedPartitionWord P))
          (a₁ := ⟨i.1, by rw [length_rotatedPartitionWord]; exact i.2⟩)
          (a₂ := ⟨j.1, by rw [length_rotatedPartitionWord]; exact j.2⟩) h), rfl⟩) := by
  rw [rotatedPartitionPerm]

@[simp] lemma rotatedPartitionPerm_apply {n : ℕ} (P : SetPartition n) (i : Fin (n + 1)) :
    rotatedPartitionPerm P i =
      (rotatedPartitionWord P)[i.1]'(by rw [length_rotatedPartitionWord]; exact i.2) := by
  simp [rotatedPartitionPerm]

/-! ### Restricted Growth Characterizations -/

/-- Restricted growth characterization: `f 0 = 0` and every subsequent value satisfies
`f i ≤ 1 + max_{j < i} f j`. -/
theorem isRestrictedGrowth_iff_le_succ_max {n : ℕ} {f : Fin n → ℕ} :
    IsRestrictedGrowth f ↔
      (∀ hn : 0 < n, f ⟨0, hn⟩ = 0) ∧
        ∀ (i : Fin n) (hi : 0 < i.1),
          f i ≤ 1 + ((univ.filter (· < i)).image f).max'
            ⟨f ⟨0, lt_trans hi i.2⟩, mem_image_of_mem f (mem_filter.2 ⟨mem_univ _, hi⟩)⟩ := by
  rw [isRestrictedGrowth_iff]
  refine ⟨fun ⟨hf0, hprev⟩ => ⟨hf0, fun i hi => ?_⟩, fun ⟨hf0, hstep⟩ => ⟨hf0, fun i => ?_⟩⟩
  · by_cases hzi : f i = 0; · omega
    rcases hprev i (f i - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hzi) Nat.one_pos) with ⟨j, hji, _⟩
    have := le_max' ((univ.filter (· < i)).image f) _
      (mem_image_of_mem f (mem_filter.2 ⟨mem_univ j, hji⟩)); omega
  · suffices h : ∀ (k : ℕ) (hk : k < n) (m : ℕ),
        m < f ⟨k, hk⟩ → ∃ j < (⟨k, hk⟩ : Fin n), f j = m from fun m hm => h i.1 i.2 m hm
    intro k; refine Nat.strong_induction_on k fun k ih hk m hm => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [hf0 hk] at hm; exact (Nat.not_lt_zero m hm).elim
    · set S := (univ.filter (· < (⟨k, hk⟩ : Fin n))).image f
      have hle := hstep ⟨k, hk⟩ hkpos
      rcases mem_image.1 (max'_mem S ⟨f ⟨0, lt_trans hkpos hk⟩,
        mem_image_of_mem f (mem_filter.2 ⟨mem_univ _, hkpos⟩)⟩) with ⟨j₀, hj₀, hfj₀⟩
      have hj₀_lt : j₀.1 < k := (mem_filter.1 hj₀).2
      rcases eq_or_lt_of_le (show m ≤ f j₀ by dsimp [S] at hle hfj₀; omega) with rfl | hmlt
      · exact ⟨j₀, hj₀_lt, rfl⟩
      · rcases ih j₀.1 hj₀_lt j₀.2 m hmlt with ⟨j, hjj₀, hfj⟩
        exact ⟨j, lt_trans hjj₀ hj₀_lt, hfj⟩

/-- Restricted growth characterization: every initial prefix image `(Finset.Iic i).image f`
forms an integer interval `Finset.Icc 0 M`. -/
theorem isRestrictedGrowth_iff_image_Iic_eq_Icc {n : ℕ} {f : Fin n → ℕ} :
    IsRestrictedGrowth f ↔ ∀ i : Fin n, ∃ M : ℕ, (Finset.Iic i).image f = Finset.Icc 0 M := by
  rw [isRestrictedGrowth_iff]
  refine ⟨fun ⟨_, hprev⟩ i => ?_, fun h => ⟨fun hn => ?_, fun i m hm => ?_⟩⟩
  · set S := (Finset.Iic i).image f
    have hSne : S.Nonempty := ⟨f i, mem_image_of_mem f (mem_Iic.2 le_rfl)⟩
    refine ⟨S.max' hSne, Subset.antisymm (fun y hy => mem_Icc.2 ⟨Nat.zero_le y, le_max' S y hy⟩)
      fun m hm => ?_⟩
    rcases mem_image.1 (max'_mem S hSne) with ⟨k, hki, _⟩
    rcases eq_or_lt_of_le (mem_Icc.1 hm).2 with rfl | _; · exact max'_mem S hSne
    rcases hprev k m (by omega) with ⟨j, hjk, rfl⟩
    exact mem_image_of_mem f (mem_Iic.2 (le_trans (le_of_lt hjk) (mem_Iic.1 hki)))
  · rcases h ⟨0, hn⟩ with ⟨M, hM⟩
    have h0 : (0 : ℕ) ∈ Finset.Icc 0 M := mem_Icc.2 ⟨le_rfl, Nat.zero_le M⟩
    rw [← hM, mem_image] at h0; rcases h0 with ⟨j, hj, hfj⟩
    exact (Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.1 (mem_Iic.1 hj))) : j = ⟨0, hn⟩) ▸ hfj
  · rcases h i with ⟨M, hM⟩
    have hfi : f i ∈ Finset.Icc 0 M := hM ▸ mem_image_of_mem f (mem_Iic.2 le_rfl)
    have hmM : m ∈ Finset.Icc 0 M :=
      mem_Icc.2 ⟨Nat.zero_le m, le_trans (le_of_lt hm) (mem_Icc.1 hfi).2⟩
    rw [← hM, mem_image] at hmM; rcases hmM with ⟨j, hji, hfj⟩
    exact ⟨j, lt_of_le_of_ne (mem_Iic.1 hji) fun heq => ne_of_lt hm (hfj ▸ congrArg f heq), hfj⟩

private lemma minPart_eq_of_mem_blockMins {n : ℕ} {P : SetPartition n} {m : Fin n}
    (hm : m ∈ blockMins P) : (P.part m).min' (P.part_nonempty.2 (mem_univ m)) = m :=
  le_antisymm (min'_le _ m (P.mem_part_self.2 (mem_univ m)))
    (le_min' _ _ m (mem_blockMins_iff.1 hm))
private lemma canonicalForm_lt_iff {n : ℕ} (P : SetPartition n) {x y : Fin n} :
    canonicalForm P x < canonicalForm P y ↔
      (P.part x).min' (P.part_nonempty.2 (mem_univ x)) <
        (P.part y).min' (P.part_nonempty.2 (mem_univ y)) := by
  rw [canonicalForm_def, canonicalForm_def]
  refine ⟨fun hlt => by_contra fun hge => not_lt_of_ge (card_le_card fun m hm => mem_filter.2
    ⟨(mem_filter.1 hm).1, lt_of_lt_of_le (mem_filter.1 hm).2 (not_lt.1 hge)⟩) hlt, fun h =>
    card_lt_card ((ssubset_iff_of_subset fun m hm =>
      mem_filter.2 ⟨(mem_filter.1 hm).1, lt_trans (mem_filter.1 hm).2 h⟩).2
      ⟨_, mem_filter.2 ⟨partMin_mem_blockMins P x, h⟩, fun hm => lt_irrefl _ (mem_filter.1 hm).2⟩)⟩
private def rotWord {n : ℕ} (P : SetPartition n) : List (Fin n) :=
  (((blockMins P).sort (· ≤ ·)).map fun m => ((P.part m).erase m).sort (· ≤ ·) ++ [m]).flatten
private lemma rotatedPartitionWord_eq_rotWord {n : ℕ} (P : SetPartition n) :
    rotatedPartitionWord P = 0 :: ((rotWord P).map Fin.succ) := by
  rw [rotatedPartitionWord_def, sortedBlocks_def, rotWord, List.map_map]
  congr 2; congr 1; refine List.map_congr_left fun m hm => ?_
  simpa [minPart_eq_of_mem_blockMins ((mem_sort (· ≤ ·)).1 hm)] using
    rotate_sort_eq_snoc_min (P.part_nonempty.2 (mem_univ m))
private lemma length_rotWord_eq {n : ℕ} (P : SetPartition n) : (rotWord P).length = n := by
  have h := length_rotatedPartitionWord P
  rw [rotatedPartitionWord_eq_rotWord, List.length_cons, List.length_map] at h; omega
private lemma rotatedPartitionPerm_zero {n : ℕ} (P : SetPartition n) :
    rotatedPartitionPerm P 0 = 0 := by
  simp [rotatedPartitionPerm_apply, rotatedPartitionWord_eq_rotWord]
private lemma rotatedPartitionPerm_succ {n : ℕ} (P : SetPartition n) (i : Fin n) :
    rotatedPartitionPerm P i.succ =
      ((rotWord P)[i.1]'(by rw [length_rotWord_eq]; exact i.2)).succ := by
  simp [rotatedPartitionPerm_apply, rotatedPartitionWord_eq_rotWord]
private lemma part_eq_of_mem_univ {n : ℕ} {P : SetPartition n} {x m : Fin n} (h : x ∈ P.part m) :
    P.part x = P.part m := P.part_eq_of_mem (P.part_mem.2 (mem_univ m)) h
private lemma cf_eq_of_mem {n : ℕ} {P : SetPartition n} {x m : Fin n} (h : x ∈ P.part m) :
    canonicalForm P x = canonicalForm P m := (canonicalForm_eq_iff P x m).2 (part_eq_of_mem_univ h)
private lemma eq_of_blockMins_cf {n : ℕ} {P : SetPartition n} {x y : Fin n}
    (hx : x ∈ blockMins P) (hy : y ∈ blockMins P)
    (h : canonicalForm P x = canonicalForm P y) : x = y :=
  have hp := (canonicalForm_eq_iff P x y).1 h
  le_antisymm ((mem_blockMins_iff.1 hx) y (hp ▸ P.mem_part_self.2 (mem_univ y)))
    ((mem_blockMins_iff.1 hy) x (hp.symm ▸ P.mem_part_self.2 (mem_univ x)))
private def rotOrder {n : ℕ} (P : SetPartition n) (x y : Fin n) : Prop :=
  canonicalForm P x < canonicalForm P y ∨ (canonicalForm P x = canonicalForm P y ∧
    ((y ∈ blockMins P ∧ y < x) ∨ (x ∉ blockMins P ∧ y ∉ blockMins P ∧ x < y)))
private lemma rotOrder_asym {n : ℕ} (P : SetPartition n) {x y : Fin n}
    (h : rotOrder P x y) : ¬rotOrder P y x := by
  rcases h with hlt | ⟨_, ⟨hy, hlt⟩ | ⟨hx, _, hlt⟩⟩ <;>
    rintro (hlt' | ⟨_, ⟨hx', hlt'⟩ | ⟨hy', _, hlt'⟩⟩) <;>
    first | omega | exact hx hx' | exact hy' hy
private lemma pairwise_rotWord_lex {n : ℕ} (P : SetPartition n) :
    (rotWord P).Pairwise (rotOrder P) := by
  rw [rotWord, List.pairwise_flatten]; refine ⟨fun l hl => ?_, ?_⟩
  · rcases List.mem_map.1 hl with ⟨m, hm, rfl⟩; have hm_bm := (mem_sort (· ≤ ·)).1 hm
    have hnbm : ∀ z ∈ (P.part m).erase m, z ∉ blockMins P := fun z hz hzm =>
      (mem_erase.1 hz).1 (le_antisymm ((mem_blockMins_iff.1 hzm) m (part_eq_of_mem_univ
        (mem_erase.1 hz).2 ▸ P.mem_part_self.2 (mem_univ m)))
        ((mem_blockMins_iff.1 hm_bm) z (mem_erase.1 hz).2))
    rw [List.pairwise_append]; refine ⟨?_, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · exact (pairwise_lt_sort_fin _).imp_of_mem fun {x y} hx hy hxy =>
        Or.inr ⟨(cf_eq_of_mem (mem_erase.1 ((mem_sort (· ≤ ·)).1 hx)).2).trans
          (cf_eq_of_mem (mem_erase.1 ((mem_sort (· ≤ ·)).1 hy)).2).symm,
          Or.inr ⟨hnbm x ((mem_sort (· ≤ ·)).1 hx), hnbm y ((mem_sort (· ≤ ·)).1 hy), hxy⟩⟩
    · rw [List.mem_singleton.1 hy]; have hx' := mem_erase.1 ((mem_sort (· ≤ ·)).1 hx)
      exact Or.inr ⟨cf_eq_of_mem hx'.2,
        Or.inl ⟨hm_bm, lt_of_le_of_ne ((mem_blockMins_iff.1 hm_bm) x hx'.2) hx'.1.symm⟩⟩
  · rw [List.pairwise_map]; refine (pairwise_lt_sort_fin (blockMins P)).imp_of_mem
      fun {m₁ m₂} hm₁ hm₂ hm12 x hx y hy => Or.inl ((canonicalForm_lt_iff P).2 ?_)
    have hmem : ∀ {m z : Fin n}, z ∈ ((P.part m).erase m).sort (· ≤ ·) ++ [m] → z ∈ P.part m :=
      fun hz => (List.mem_append.1 hz).elim (fun h => (mem_erase.1 ((mem_sort (· ≤ ·)).1 h)).2)
        (fun h => (List.mem_singleton.1 h).symm ▸ P.mem_part_self.2 (mem_univ _))
    simpa [part_eq_of_mem_univ (hmem hx), part_eq_of_mem_univ (hmem hy),
      minPart_eq_of_mem_blockMins ((mem_sort (· ≤ ·)).1 hm₁),
      minPart_eq_of_mem_blockMins ((mem_sort (· ≤ ·)).1 hm₂)] using hm12
private lemma rotOrder_iff_lt {n : ℕ} (P : SetPartition n) {x y i j : Fin n}
    (hi : rotatedPartitionPerm P i.succ = x.succ)
    (hj : rotatedPartitionPerm P j.succ = y.succ) : i < j ↔ rotOrder P x y := by
  have hlex : ∀ {a b : Fin n}, a < b → rotOrder P
      ((rotatedPartitionPerm P a.succ).pred
        (by rw [rotatedPartitionPerm_succ]; exact Fin.succ_ne_zero _))
      ((rotatedPartitionPerm P b.succ).pred
        (by rw [rotatedPartitionPerm_succ]; exact Fin.succ_ne_zero _)) := fun {a b} hab => by
    simp only [rotatedPartitionPerm_succ, Fin.pred_succ]
    exact (List.pairwise_iff_getElem.1 (pairwise_rotWord_lex P)) a.1 b.1
      (by rw [length_rotWord_eq]; exact a.2) (by rw [length_rotWord_eq]; exact b.2) hab
  exact ⟨fun hij => by simpa [hi, hj] using hlex hij, fun hro => (lt_trichotomy i j).elim id
    (Or.elim · (fun heq => (rotOrder_asym P hro
      ((Fin.succ_injective _ (hi.symm.trans (heq ▸ hj))) ▸ hro)).elim)
      fun hgt => (rotOrder_asym P hro (by simpa [hi, hj] using hlex hgt)).elim)⟩
private noncomputable def predSymmSucc {n : ℕ} (P : SetPartition n) (x : Fin n) : Fin n :=
  ((rotatedPartitionPerm P).symm x.succ).pred fun h => Fin.succ_ne_zero x
    (by rw [← rotatedPartitionPerm_zero P, ← h, (rotatedPartitionPerm P).apply_symm_apply])
private lemma predSymmSucc_succ {n : ℕ} (P : SetPartition n) (x : Fin n) :
    (predSymmSucc P x).succ = (rotatedPartitionPerm P).symm x.succ := Fin.succ_pred _ _
private lemma rotatedPartitionPerm_predSymmSucc {n : ℕ} (P : SetPartition n) (x : Fin n) :
    rotatedPartitionPerm P (predSymmSucc P x).succ = x.succ := by
  rw [predSymmSucc_succ, (rotatedPartitionPerm P).apply_symm_apply]

/-- The right-to-left minima of `rotatedPartitionPerm P` are `0` together with the shifted block
minima `(blockMins P).image Fin.succ`. -/
theorem rlMin_rotatedPartitionPerm {n : ℕ} (P : SetPartition n) :
    rlMin (rotatedPartitionPerm P) = insert 0 ((blockMins P).image Fin.succ) := by
  set π := rotatedPartitionPerm P; have hπ0 : π 0 = 0 := rotatedPartitionPerm_zero P
  ext y; simp only [mem_rlMin_iff, mem_insert, mem_image]; cases y using Fin.cases with
  | zero =>
    have hs0 : π.symm 0 = 0 := π.injective (by rw [π.apply_symm_apply, hπ0])
    exact ⟨fun _ => Or.inl rfl, fun _ j hj => Fin.pos_of_ne_zero fun h =>
      Fin.ne_of_gt (hs0 ▸ hj) (π.injective (h.trans hπ0.symm))⟩
  | succ x =>
    simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]
    refine ⟨fun hrl => by_contra fun hx_nbm => ?_, fun hx_bm j hj => ?_⟩
    · set m := (P.part x).min' (P.part_nonempty.2 (mem_univ x))
      have hmx : m < x := lt_of_le_of_ne (min'_le _ x (P.mem_part_self.2 (mem_univ x)))
        fun h => hx_nbm (h ▸ partMin_mem_blockMins P x)
      have hik := (rotOrder_iff_lt P (rotatedPartitionPerm_predSymmSucc P x)
        (rotatedPartitionPerm_predSymmSucc P m)).2
        (Or.inr ⟨(cf_eq_of_mem (min'_mem _ _)).symm, Or.inl ⟨partMin_mem_blockMins P x, hmx⟩⟩)
      have hlt := hrl (predSymmSucc P m).succ
        (by rw [← predSymmSucc_succ P x]; exact Fin.succ_lt_succ_iff.2 hik)
      rw [rotatedPartitionPerm_predSymmSucc P m, Fin.succ_lt_succ_iff] at hlt
      exact lt_asymm hmx hlt
    · obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (show j ≠ 0 from fun h =>
        Fin.not_lt_zero (predSymmSucc P x).succ (by rwa [h, ← predSymmSucc_succ P x] at hj))
      set z := (π k.succ).pred (by rw [rotatedPartitionPerm_succ]; exact Fin.succ_ne_zero _)
      have hk : π k.succ = z.succ := (Fin.succ_pred _ _).symm
      rcases (rotOrder_iff_lt P (rotatedPartitionPerm_predSymmSucc P x) hk).1
          (Fin.succ_lt_succ_iff.1 (by rwa [← predSymmSucc_succ P x] at hj)) with
        hcf | ⟨hcf, ⟨hz_bm, hzx⟩ | ⟨hx_nbm, _⟩⟩
      · rw [hk, Fin.succ_lt_succ_iff]
        exact lt_of_lt_of_le (minPart_eq_of_mem_blockMins hx_bm ▸ (canonicalForm_lt_iff P).1 hcf)
          (min'_le _ z (P.mem_part_self.2 (mem_univ z)))
      · exact (Fin.ne_of_lt hzx (eq_of_blockMins_cf hx_bm hz_bm hcf).symm).elim
      · exact (hx_nbm hx_bm).elim

/-- For any set partition `P`, `rotatedPartitionPerm P` is run-sorted. -/
theorem rotatedPartitionPerm_isRunSorted {n : ℕ} (P : SetPartition n) :
    IsRunSorted (rotatedPartitionPerm P) := by
  set π := rotatedPartitionPerm P; rw [isRunSorted_iff]; intro i hi _ _ hij
  refine (mem_rlMin_iff.1 ?_) _ (by rwa [π.symm_apply_apply])
  cases i using Fin.cases with
  | zero => rw [rotatedPartitionPerm_zero, rlMin_rotatedPartitionPerm]; exact mem_insert_self _ _
  | succ i' =>
    rcases Nat.eq_zero_or_pos i'.1 with hi0 | hipos
    · have h0 := (mem_runStarts_iff.1 hi) (by simp [hi0])
      rw [(Fin.ext (by simp [hi0]) : (⟨i'.succ.1 - 1, by omega⟩ : Fin (n + 1)) = 0),
        rotatedPartitionPerm_zero] at h0; exact (Nat.not_lt_zero _ h0).elim
    · let k : Fin n := ⟨i'.1 - 1, by omega⟩
      have hne : ∀ q : Fin n, π q.succ ≠ 0 :=
        fun q => by rw [rotatedPartitionPerm_succ]; exact Fin.succ_ne_zero _
      set x := (π i'.succ).pred (hne i'); set u := (π k.succ).pred (hne k)
      have hx_eq : π i'.succ = x.succ := (Fin.succ_pred _ _).symm
      have hu_eq : π k.succ = u.succ := (Fin.succ_pred _ _).symm
      have hdec : x < u := by
        have h := (mem_runStarts_iff.1 hi) (Nat.succ_pos _)
        rwa [(Fin.ext (by dsimp [k]; omega) : (⟨i'.succ.1 - 1, by omega⟩ : Fin (n + 1)) = k.succ),
          hx_eq, hu_eq, gt_iff_lt, Fin.succ_lt_succ_iff] at h
      have hx_bm : x ∈ blockMins P := by_contra fun hx_nbm => by
        have hcf : canonicalForm P u < canonicalForm P x := by
          rcases (rotOrder_iff_lt P hu_eq hx_eq).1 (by change i'.1 - 1 < i'.1; omega) with
            h | ⟨_, ⟨h, _⟩ | ⟨_, _, h⟩⟩
          exacts [h, (hx_nbm h).elim, (lt_asymm hdec h).elim]
        set m := (P.part u).min' (P.part_nonempty.2 (mem_univ u))
        have hcf_mu : canonicalForm P m = canonicalForm P u := cf_eq_of_mem (min'_mem _ _)
        rcases eq_or_lt_of_le (min'_le _ u (P.mem_part_self.2 (mem_univ u))) with heq | hmu
        · exact lt_asymm hdec (lt_of_lt_of_le (heq ▸ (canonicalForm_lt_iff P).1 hcf)
            (min'_le _ x (P.mem_part_self.2 (mem_univ x))))
        · have hkj := (rotOrder_iff_lt P hu_eq (rotatedPartitionPerm_predSymmSucc P m)).2
            (Or.inr ⟨hcf_mu.symm, Or.inl ⟨partMin_mem_blockMins P u, hmu⟩⟩)
          have hji' := (rotOrder_iff_lt P (rotatedPartitionPerm_predSymmSucc P m) hx_eq).2
            (Or.inl (hcf_mu ▸ hcf))
          have h1 : k.1 < (predSymmSucc P m).1 := hkj
          have h2 : (predSymmSucc P m).1 < i'.1 := hji'
          dsimp [k] at h1; omega
      rw [hx_eq, rlMin_rotatedPartitionPerm]; exact mem_insert_of_mem (mem_image_of_mem _ hx_bm)

private lemma exists_next_rminSet {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ∃ s ∈ π.rminSet, j ≤ s ∧ (∀ t ∈ π.rminSet, t < s → t < j) := by
  set S := {s ∈ π.rminSet | j ≤ s}
  have hS : S.Nonempty := ⟨Fin.last n, mem_filter.2
    ⟨(Equiv.Perm.mem_rminSet_iff π _).2
      ((Equiv.Perm.isRightToLeftMinAt_iff π _).2 fun q hq =>
        (not_lt_of_ge (Fin.le_last q) hq).elim),
      Fin.le_last j⟩⟩
  exact ⟨S.min' hS, (mem_filter.1 (min'_mem S hS)).1, (mem_filter.1 (min'_mem S hS)).2,
    fun t ht hts => by_contra fun hle =>
      not_lt_of_ge (min'_le S t (mem_filter.2 ⟨ht, le_of_not_gt hle⟩)) hts⟩
private def slashBlock {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (s : Fin (n + 1)) : Finset (Fin n) :=
  univ.filter fun x => π.symm x.succ ≤ s ∧ ∀ t ∈ π.rminSet, t < s → t < π.symm x.succ
private lemma slashBlock_zero {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (hπ0 : π 0 = 0) :
    slashBlock π 0 = ∅ := by
  ext x; simp only [slashBlock, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
  intro hle _; exact Fin.succ_ne_zero x (by rw [← hπ0,
    ← (Fin.ext (Nat.eq_zero_of_le_zero hle) : π.symm x.succ = 0), π.apply_symm_apply])

/-- Inverse of `rotatedPartitionPerm`: constructs a `SetPartition n` from `π : Perm (Fin (n + 1))`
by placing a slash after each right-to-left minimum, deleting `0`, and shifting down by `1`. -/
def rlMinSlashPartition {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : SetPartition n :=
  Finpartition.ofExistsUnique ((π.rminSet.image (slashBlock π)).erase ∅)
    (fun _ _ => subset_univ _)
    (fun a _ => by
      rcases exists_next_rminSet π (π.symm a.succ) with ⟨s₀, hs₀, hjs₀, hafter⟩
      have ha_in : a ∈ slashBlock π s₀ := by
        simp only [slashBlock, mem_filter, mem_univ, true_and]; exact ⟨hjs₀, hafter⟩
      refine ⟨slashBlock π s₀, ⟨mem_erase.2 ⟨nonempty_iff_ne_empty.1 ⟨a, ha_in⟩,
        mem_image_of_mem _ hs₀⟩, ha_in⟩, fun B ⟨hB, haB⟩ => ?_⟩
      rcases mem_image.1 (mem_erase.1 hB).2 with ⟨s, hs, rfl⟩
      simp only [slashBlock, mem_filter, mem_univ, true_and] at haB
      have hss₀ : s = s₀ := le_antisymm
        (by_contra fun hlt => not_lt_of_ge hjs₀ (haB.2 s₀ hs₀ (lt_of_not_ge hlt)))
        (by_contra fun hlt => not_lt_of_ge haB.1 (hafter s hs (lt_of_not_ge hlt)))
      subst hss₀; rfl)
    (fun h => (mem_erase.1 h).1 rfl)

lemma rlMinSlashPartition_def {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    (rlMinSlashPartition π).parts =
      ((univ.filter fun s : Fin (n + 1) => ∀ j, s < j → π s < π j).image fun s =>
        univ.filter fun x : Fin n => π.symm x.succ ≤ s ∧
          ∀ t ∈ univ.filter fun u : Fin (n + 1) => ∀ j, u < j → π u < π j,
            t < s → t < π.symm x.succ).erase ∅ := by
  rw [rlMinSlashPartition, Finpartition.ofExistsUnique_parts]; congr 1
private lemma parts_rlMinSlashPartition {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    (rlMinSlashPartition π).parts = (π.rminSet.image (slashBlock π)).erase ∅ := by
  rw [rlMinSlashPartition]; exact Finpartition.ofExistsUnique_parts _ _ _ _
private lemma rlMinSlashPartition_rotatedPartitionPerm {n : ℕ} (P : SetPartition n) :
    rlMinSlashPartition (rotatedPartitionPerm P) = P := by
  set π := rotatedPartitionPerm P
  have hrl_pos : π.rminSet = insert 0 ((blockMins P).image fun m => π.symm m.succ) := by
    ext s; rw [Equiv.Perm.mem_rminSet_iff, Equiv.Perm.isRightToLeftMinAt_iff,
      show (∀ j, s < j → π s < π j) ↔ π s ∈ rlMin π from by
        rw [mem_rlMin_iff, π.symm_apply_apply], rlMin_rotatedPartitionPerm]
    simp only [mem_insert, mem_image]
    exact ⟨by rintro (h0 | ⟨m, hm, h⟩); exacts [Or.inl (π.injective
        (h0.trans (rotatedPartitionPerm_zero P).symm)),
        Or.inr ⟨m, hm, π.injective (by rw [π.apply_symm_apply, h])⟩],
      by rintro (rfl | ⟨m, hm, rfl⟩); exacts [Or.inl (rotatedPartitionPerm_zero P),
        Or.inr ⟨m, hm, (π.apply_symm_apply m.succ).symm⟩]⟩
  have hmem_in : ∀ {m y : Fin n}, m ∈ blockMins P → y ∈ P.part m →
      y ∈ slashBlock π (π.symm m.succ) := fun {m y} hm hy => by
    simp only [slashBlock, mem_filter, mem_univ, true_and]; refine ⟨?_, fun t ht hts => ?_⟩
    · exact (eq_or_lt_of_le ((mem_blockMins_iff.1 hm) y hy)).elim (· ▸ le_rfl) fun hmy => by
        rw [← predSymmSucc_succ P y, ← predSymmSucc_succ P m, Fin.succ_le_succ_iff]
        exact le_of_lt ((rotOrder_iff_lt P (rotatedPartitionPerm_predSymmSucc P y)
          (rotatedPartitionPerm_predSymmSucc P m)).2
          (Or.inr ⟨cf_eq_of_mem hy, Or.inl ⟨hm, hmy⟩⟩))
    · rcases mem_insert.1 (hrl_pos ▸ ht) with rfl | hm'
      · rw [← predSymmSucc_succ P y]; exact Fin.succ_pos _
      · rcases mem_image.1 hm' with ⟨m', hm'_bm, hm'_eq⟩
        have hcf : canonicalForm P m' < canonicalForm P m := by
          rcases (rotOrder_iff_lt P (rotatedPartitionPerm_predSymmSucc P m')
              (rotatedPartitionPerm_predSymmSucc P m)).1 (Fin.succ_lt_succ_iff.1 <| by
                rw [predSymmSucc_succ, predSymmSucc_succ,
                  ← show π = rotatedPartitionPerm P from rfl, hm'_eq]
                exact hts) with
            h | ⟨hcf, ⟨_, hmlt⟩ | ⟨h', _⟩⟩
          exacts [h, (Fin.ne_of_lt hmlt (eq_of_blockMins_cf hm'_bm hm hcf).symm).elim,
            (h' hm'_bm).elim]
        rw [← hm'_eq, ← predSymmSucc_succ P m', ← predSymmSucc_succ P y, Fin.succ_lt_succ_iff]
        exact (rotOrder_iff_lt P (rotatedPartitionPerm_predSymmSucc P m')
          (rotatedPartitionPerm_predSymmSucc P y)).2 (Or.inl (cf_eq_of_mem hy ▸ hcf))
  have hslash : ∀ m ∈ blockMins P, slashBlock π (π.symm m.succ) = P.part m := fun m hm => by
    ext x; refine ⟨fun hx => ?_, fun hx => hmem_in hm hx⟩
    set m' := (P.part x).min' (P.part_nonempty.2 (mem_univ x))
    have hpm' : P.part m' = P.part x := part_eq_of_mem_univ (min'_mem _ _)
    have hx' := hmem_in (partMin_mem_blockMins P x) (hpm' ▸ P.mem_part_self.2 (mem_univ x))
    have hsm_eq : π.symm m.succ = π.symm m'.succ := le_antisymm
      (by_contra fun hgt => not_lt_of_ge (mem_filter.1 hx').2.1 ((mem_filter.1 hx).2.2 _
        (hrl_pos ▸ mem_insert_of_mem (mem_image_of_mem _ (partMin_mem_blockMins P x)))
        (not_le.1 hgt)))
      (by_contra fun hgt => not_lt_of_ge (mem_filter.1 hx).2.1 ((mem_filter.1 hx').2.2 _
        (hrl_pos ▸ mem_insert_of_mem (mem_image_of_mem _ hm)) (not_le.1 hgt)))
    exact ((Fin.succ_injective _ (π.symm.injective hsm_eq)) ▸ hpm') ▸
      P.mem_part_self.2 (mem_univ x)
  apply Finpartition.ext; ext B
  rw [parts_rlMinSlashPartition, mem_erase, mem_image, hrl_pos]; simp only [mem_insert, mem_image]
  refine ⟨?_, fun hB => ?_⟩
  · rintro ⟨hBne, s, rfl | ⟨m, hm, rfl⟩, rfl⟩
    · exact (hBne (slashBlock_zero (rotatedPartitionPerm_zero P))).elim
    · rw [hslash m hm]; exact P.part_mem.2 (mem_univ m)
  · rcases (by simpa [sortedBlocks_def] using mem_sortedBlocks_iff.2 hB) with ⟨m, hm, rfl⟩
    exact ⟨(P.nonempty_of_mem_parts hB).ne_empty, π.symm m.succ, Or.inr ⟨m, hm, rfl⟩, hslash m hm⟩
private lemma slash_prev_lt {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) {s j : Fin (n + 1)}
    (hs : s ∈ π.rminSet) (hjs : j < s) (hj_after : ∀ t ∈ π.rminSet, t < s → t < j) :
    π s < π j := by
  by_contra hle; have hj_lt_s : π j < π s :=
    lt_of_le_of_ne (not_lt.1 hle) fun h => Fin.ne_of_lt hjs (π.injective h)
  set S' := univ.filter fun j' : Fin (n + 1) => j' < s ∧ ∀ t ∈ π.rminSet, t < s → t < j'
  have hjS' : j ∈ S' := mem_filter.2 ⟨mem_univ _, hjs, hj_after⟩
  rcases exists_min_image S' π ⟨j, hjS'⟩ with ⟨j₀, hj₀S', hj₀_min⟩
  have hj₀_lt_s : π j₀ < π s := lt_of_le_of_lt (hj₀_min j hjS') hj_lt_s
  have hj₀_rl : j₀ ∈ π.rminSet :=
    (Equiv.Perm.mem_rminSet_iff π _).2 <| (Equiv.Perm.isRightToLeftMinAt_iff π _).2 fun q hq => by
      rcases lt_trichotomy q s with hqs | rfl | hsq
      · exact lt_of_le_of_ne (hj₀_min q (mem_filter.2 ⟨mem_univ _, hqs,
          fun t ht hts => lt_trans ((mem_filter.1 hj₀S').2.2 t ht hts) hq⟩))
          fun h => Fin.ne_of_lt hq (π.injective h)
      · exact hj₀_lt_s
      · exact lt_trans hj₀_lt_s
          (((Equiv.Perm.isRightToLeftMinAt_iff π _).1
            ((Equiv.Perm.mem_rminSet_iff π _).1 hs)) q hsq)
  exact lt_irrefl j₀ ((mem_filter.1 hj₀S').2.2 j₀ hj₀_rl (mem_filter.1 hj₀S').2.1)
private lemma slashBlock_part_blockMin {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    {s : Fin (n + 1)} (hs : s ∈ π.rminSet.erase 0) {m : Fin n}
    (hm : m.succ = π s) :
    (rlMinSlashPartition π).part m = slashBlock π s ∧ m ∈ blockMins (rlMinSlashPartition π) := by
  set P := rlMinSlashPartition π
  have hm_in : m ∈ slashBlock π s := by
    simp only [slashBlock, mem_filter, mem_univ, true_and, hm, π.symm_apply_apply]
    exact ⟨le_rfl, fun _ _ => id⟩
  have hmem_s : slashBlock π s ∈ P.parts := by
    dsimp [P]; rw [parts_rlMinSlashPartition]
    exact mem_erase.2 ⟨Finset.Nonempty.ne_empty ⟨m, hm_in⟩,
      mem_image_of_mem _ (mem_erase.1 hs).2⟩
  have hpeq := P.part_eq_of_mem hmem_s hm_in
  refine ⟨hpeq, mem_blockMins_iff.2 fun y hy => ?_⟩; rw [hpeq] at hy
  simp only [slashBlock, mem_filter, mem_univ, true_and] at hy
  rcases eq_or_lt_of_le hy.1 with heq | hlt
  · exact le_of_eq (Fin.succ_injective _ (π.symm.injective
      (heq.trans (by rw [hm, π.symm_apply_apply])))).symm
  · have hv := slash_prev_lt π (mem_erase.1 hs).2 hlt hy.2
    rw [← hm, π.apply_symm_apply, Fin.succ_lt_succ_iff] at hv; exact le_of_lt hv
private lemma rotatedPartitionPerm_rlMinSlashPartition {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) : rotatedPartitionPerm (rlMinSlashPartition π) = π := by
  set P := rlMinSlashPartition π
  have hπ0 : π 0 = 0 := apply_zero_of_isRunSorted hπ (Nat.succ_pos n)
  have hπ_ne0 : ∀ i : Fin n, π i.succ ≠ 0 :=
    fun i h => Fin.succ_ne_zero i (π.injective (h.trans hπ0.symm))
  have hs_succ : ∀ {s : Fin (n + 1)}, s ∈ π.rminSet.erase 0 → ∃ m : Fin n, m.succ = π s :=
    fun {s} hs => let ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero fun h =>
      (mem_erase.1 hs).1 (π.injective (h.trans hπ0.symm)); ⟨m, hm.symm⟩
  have hbm_iff : ∀ m : Fin n, m ∈ blockMins P ↔
      ∃ s ∈ π.rminSet.erase 0, m.succ = π s := fun m => ⟨fun hm => by
    have hpm := P.part_mem.2 (mem_univ m); have hpm' := hpm
    rw [show P = rlMinSlashPartition π from rfl, parts_rlMinSlashPartition] at hpm'
    rcases mem_image.1 (mem_erase.1 hpm').2 with ⟨s, hs_rl, hsb⟩
    have hs_er : s ∈ π.rminSet.erase 0 := mem_erase.2
      ⟨by rintro rfl; exact P.ne_empty hpm ((slashBlock_zero hπ0) ▸ hsb.symm), hs_rl⟩
    rcases hs_succ hs_er with ⟨m', hm'⟩; rcases slashBlock_part_blockMin hs_er hm' with
      ⟨hp, hm'_bm⟩
    exact ⟨s, hs_er, (le_antisymm ((mem_blockMins_iff.1 hm) m' (by
      rw [← hsb, ← hp]; exact P.mem_part_self.2 (mem_univ _)))
      ((mem_blockMins_iff.1 hm'_bm) m (hp ▸ hsb ▸ P.mem_part_self.2 (mem_univ _)))) ▸ hm'⟩,
    fun ⟨s, hs, hm_eq⟩ => (slashBlock_part_blockMin hs hm_eq).2⟩
  have hinfo : ∀ a : Fin n, ∃ s ∈ π.rminSet.erase 0, ∃ m : Fin n, a.succ ≤ s ∧
      (∀ t ∈ π.rminSet, t < s → t < a.succ) ∧ m.succ = π s ∧ m ∈ blockMins P ∧
      (π a.succ).pred (hπ_ne0 a) ∈ P.part m := fun a => by
    rcases exists_next_rminSet π a.succ with ⟨s, hs_rl, has, h_after⟩
    have hs_er := mem_erase.2 ⟨Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos a) has), hs_rl⟩
    rcases hs_succ hs_er with ⟨m, hm⟩; rcases slashBlock_part_blockMin hs_er hm with
      ⟨hp, hm_bm⟩
    refine ⟨s, hs_er, m, has, h_after, hm, hm_bm, ?_⟩
    rw [hp]; simp only [slashBlock, mem_filter, mem_univ, true_and, Fin.succ_pred]
    rw [π.symm_apply_apply]; exact ⟨has, h_after⟩
  let L₂ : List (Fin n) := (List.finRange n).map fun i => (π i.succ).pred (hπ_ne0 i)
  have hL₂_pw : L₂.Pairwise (rotOrder P) := by
    rw [List.pairwise_map]
    refine ((List.pairwise_iff_getElem.2 fun i j _ _ hij => by simpa using hij :
      (List.finRange n).Pairwise (· < ·))).imp_of_mem fun {a b} _ _ hab => ?_
    set j₁ := a.succ; set j₂ := b.succ; have hj₁₂ : j₁ < j₂ := Fin.succ_lt_succ_iff.2 hab
    set x := (π j₁).pred (hπ_ne0 a); set y := (π j₂).pred (hπ_ne0 b)
    have hxs : x.succ = π j₁ := Fin.succ_pred _ _; have hys : y.succ = π j₂ := Fin.succ_pred _ _
    rcases hinfo a with ⟨s₁, hs₁_er, m₁, _, hafter₁, hm₁, hm₁_bm, hx_part⟩
    rcases hinfo b with ⟨s₂, hs₂_er, m₂, hj₂_s₂, hafter₂, hm₂, hm₂_bm, hy_part⟩
    have hs_le : s₁ ≤ s₂ := by_contra fun hlt => not_lt_of_ge (le_trans (le_of_lt hj₁₂) hj₂_s₂)
      (hafter₁ s₂ (mem_erase.1 hs₂_er).2 (not_le.1 hlt))
    rcases lt_or_eq_of_le hs_le with hs_lt | rfl
    · refine Or.inl ((canonicalForm_lt_iff P).2 ?_)
      have hmin_eq : ∀ {m z : Fin n}, m ∈ blockMins P → z ∈ P.part m →
          (P.part z).min' (P.part_nonempty.2 (mem_univ z)) = m := fun hm hz => by
        simp only [part_eq_of_mem_univ hz]; exact minPart_eq_of_mem_blockMins hm
      rw [hmin_eq hm₁_bm hx_part, hmin_eq hm₂_bm hy_part, ← Fin.succ_lt_succ_iff, hm₁, hm₂]
      exact ((Equiv.Perm.isRightToLeftMinAt_iff π _).1
        ((Equiv.Perm.mem_rminSet_iff π _).1 (mem_erase.1 hs₁_er).2)) s₂ hs_lt
    · have hcf_eq : canonicalForm P x = canonicalForm P y := (cf_eq_of_mem hx_part).trans
        ((Fin.succ_injective _ (hm₁.trans hm₂.symm)) ▸ (cf_eq_of_mem hy_part).symm)
      have hj₁_lt : j₁ < s₁ := lt_of_lt_of_le hj₁₂ hj₂_s₂
      rcases eq_or_lt_of_le hj₂_s₂ with rfl | hj₂_lt
      · refine Or.inr ⟨hcf_eq, Or.inl ⟨(hbm_iff y).2 ⟨j₂, hs₂_er, hys⟩, ?_⟩⟩
        rw [← Fin.succ_lt_succ_iff, hys, hxs]
        exact slash_prev_lt π (mem_erase.1 hs₁_er).2 hj₁_lt hafter₁
      · have hnbm : ∀ (c : Fin n) (hlt : c.succ < s₁)
            (ha : ∀ t ∈ π.rminSet, t < s₁ → t < c.succ),
            (π c.succ).pred (hπ_ne0 c) ∉ blockMins P :=
          fun c hlt ha h => by
            rcases (hbm_iff _).1 h with ⟨s', hs', hs'_eq⟩
            exact lt_irrefl c.succ (ha c.succ ((π.injective
              (hs'_eq.symm.trans (Fin.succ_pred _ _))) ▸ (mem_erase.1 hs').2) hlt)
        refine Or.inr ⟨hcf_eq, Or.inr ⟨hnbm a hj₁_lt hafter₁, hnbm b hj₂_lt hafter₂, ?_⟩⟩
        rw [← Fin.succ_lt_succ_iff, hxs, hys]
        refine apply_lt_of_no_runStart π hj₁₂ fun k hk1 hk2 hk_rs => ?_
        have hs₁_pos := Fin.pos_of_ne_zero (mem_erase.1 hs₁_er).1
        have hs₁_rs : s₁ ∈ runStarts π := mem_runStarts_iff.2 fun _ =>
          slash_prev_lt π (mem_erase.1 hs₁_er).2 (by change s₁.1 - 1 < s₁.1; omega)
            fun t ht hts => lt_of_lt_of_le (hafter₂ t ht hts)
              (by have : j₂.1 < s₁.1 := hj₂_lt; change j₂.1 ≤ s₁.1 - 1; omega)
        exact lt_asymm ((isRunSorted_iff.1 hπ) k hk_rs s₁ hs₁_rs (lt_of_le_of_lt hk2 hj₂_lt))
          (slash_prev_lt π (mem_erase.1 hs₁_er).2 (lt_of_le_of_lt hk2 hj₂_lt)
            fun t ht hts => lt_trans (hafter₁ t ht hts) hk1)
  have hword : rotWord P = L₂ := by
    have : Std.Irrefl (rotOrder P) := ⟨fun _ h => rotOrder_asym P h h⟩
    have : Std.Antisymm (rotOrder P) := ⟨fun _ _ h₁ h₂ => (rotOrder_asym P h₁ h₂).elim⟩
    exact (pairwise_rotWord_lex P).eq_of_mem_iff hL₂_pw fun w => ⟨fun _ => by
      obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero fun h =>
        Fin.succ_ne_zero w (by rw [← hπ0, ← h, π.apply_symm_apply])
      exact List.mem_map.2 ⟨i, List.mem_finRange i, Fin.succ_injective _
        (by rw [Fin.succ_pred, ← hi, π.apply_symm_apply])⟩, fun _ => by
      exact (Fin.succ_injective _ (by rw [← rotatedPartitionPerm_succ,
        rotatedPartitionPerm_predSymmSucc]) :
        (rotWord P)[(predSymmSucc P w).1]'(by
          rw [length_rotWord_eq]; exact (predSymmSucc P w).2) = w) ▸ List.getElem_mem _⟩
  apply Equiv.ext; intro i; cases i using Fin.cases with
  | zero => rw [rotatedPartitionPerm_zero, hπ0]
  | succ k =>
    have hget := Option.some.inj (by
      simpa [L₂, List.getElem?_eq_getElem, length_rotWord_eq, k.2] using
        congrArg (fun L : List (Fin n) => L[k.1]?) hword)
    rw [rotatedPartitionPerm_succ, hget, Fin.succ_pred]

/-- Explicit bijection between `SetPartition n` and run-sorted permutations of `Fin (n + 1)`
via block-minimum rotation and right-to-left minima segmentation. -/
noncomputable def setPartitionEquivRunSortedSucc (n : ℕ) :
    SetPartition n ≃ {π : Equiv.Perm (Fin (n + 1)) // IsRunSorted π} where
  toFun P := ⟨rotatedPartitionPerm P, rotatedPartitionPerm_isRunSorted P⟩
  invFun π := rlMinSlashPartition π.1
  left_inv P := rlMinSlashPartition_rotatedPartitionPerm P
  right_inv π := Subtype.ext (rotatedPartitionPerm_rlMinSlashPartition π.2)

@[simp] lemma setPartitionEquivRunSortedSucc_apply {n : ℕ} (P : SetPartition n) :
    (setPartitionEquivRunSortedSucc n P).1 = rotatedPartitionPerm P := by
  simp [setPartitionEquivRunSortedSucc]

@[simp] lemma setPartitionEquivRunSortedSucc_symm_apply {n : ℕ}
    (π : {π : Equiv.Perm (Fin (n + 1)) // IsRunSorted π}) :
    (setPartitionEquivRunSortedSucc n).symm π = rlMinSlashPartition π.1 := by
  simp [setPartitionEquivRunSortedSucc]

/-- Right-to-left minima of `(setPartitionEquivRunSortedSucc n P).1`. -/
theorem rlMin_setPartitionEquivRunSortedSucc {n : ℕ} (P : SetPartition n) :
    rlMin (setPartitionEquivRunSortedSucc n P).1 = insert 0 ((blockMins P).image Fin.succ) := by
  simp [rlMin_rotatedPartitionPerm]

/-- Under `setPartitionEquivRunSortedSucc`, the number of right-to-left minima equals
`#P.parts + 1`. -/
theorem rlMinCount_setPartitionEquivRunSortedSucc {n : ℕ} (P : SetPartition n) :
    rlMinCount (setPartitionEquivRunSortedSucc n P).1 = #P.parts + 1 := by
  rw [rlMinCount_def, rlMin_setPartitionEquivRunSortedSucc, card_insert_of_notMem (by simp),
    card_image_of_injective _ (Fin.succ_injective n), card_blockMins]

/-- Run-sorted permutations of `Fin (n + 1)` are enumerated by the shifted Bell number
`Nat.bell n`. -/
theorem card_runSorted_succ (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (n + 1)) // IsRunSorted π} = Nat.bell n := by
  rw [← Fintype.card_congr (setPartitionEquivRunSortedSucc n), Finpartition.card_finpartition]
  simp

/-- Run-sorted permutations of `Fin (n + 1)` and set partitions of `Fin n` have equal
cardinality. -/
theorem card_runSorted_succ_eq_card_setPartition (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (n + 1)) // IsRunSorted π} =
      Fintype.card (SetPartition n) :=
  Fintype.card_congr (setPartitionEquivRunSortedSucc n).symm

/-! ### Right-to-Left Minima of Flattened Partitions vs Weak Left-to-Right Maxima -/

private lemma flattenPartition_lex_of_lt {n : ℕ} (P : SetPartition n) {a b : Fin n}
    (hab : a < b) :
    canonicalForm P (flattenPartition P a) < canonicalForm P (flattenPartition P b) ∨
      (canonicalForm P (flattenPartition P a) = canonicalForm P (flattenPartition P b) ∧
        flattenPartition P a < flattenPartition P b) := by
  have hpw : (flattenWord P).Pairwise (fun x y => canonicalForm P x < canonicalForm P y ∨
      (canonicalForm P x = canonicalForm P y ∧ x < y)) := by
    rw [flattenWord_def, sortedBlocks_def, List.map_map, List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_map.1 hl with ⟨m, _, rfl⟩
      exact (pairwise_lt_sort_fin (P.part m)).imp_of_mem fun {x y} hx hy hxy =>
        Or.inr ⟨(cf_eq_of_mem ((mem_sort (· ≤ ·)).1 hx)).trans
          (cf_eq_of_mem ((mem_sort (· ≤ ·)).1 hy)).symm, hxy⟩
    · rw [List.pairwise_map]; refine (pairwise_lt_sort_fin (blockMins P)).imp_of_mem
        fun {m₁ m₂} hm₁ hm₂ hm12 x hx y hy => Or.inl ((canonicalForm_lt_iff P).2 ?_)
      simp only [Function.comp_apply, mem_sort] at hm₁ hm₂ hx hy
      simpa [part_eq_of_mem_univ hx, part_eq_of_mem_univ hy,
        minPart_eq_of_mem_blockMins hm₁, minPart_eq_of_mem_blockMins hm₂] using hm12
  simpa [flattenPartition_apply] using (List.pairwise_iff_getElem.1 hpw) a.1 b.1
    (by rw [length_flattenWord]; exact a.2) (by rw [length_flattenWord]; exact b.2) hab

/-- Flattening any set partition `P` produces a run-sorted permutation. -/
theorem flattenPartition_isRunSorted_of_any {n : ℕ} (P : SetPartition n) :
    IsRunSorted (flattenPartition P) := by
  have hmono : ∀ {a b : Fin n}, a ≤ b →
      canonicalForm P (flattenPartition P a) ≤ canonicalForm P (flattenPartition P b) :=
    fun {a b} hab => (eq_or_lt_of_le hab).elim (fun h => le_of_eq (congrArg _ (congrArg _ h)))
      fun h => (flattenPartition_lex_of_lt P h).elim le_of_lt fun h' => le_of_eq h'.1
  have hbm : ∀ i ∈ runStarts (flattenPartition P), flattenPartition P i ∈ blockMins P :=
    fun i hi => mem_blockMins_iff.2 fun y hy => by_contra fun hlt => by
      have hlt : y < flattenPartition P i := not_le.1 hlt
      have hfeq := cf_eq_of_mem hy; set k := (flattenPartition P).symm y
      have hne : k ≠ i := fun h =>
        ne_of_lt hlt (by rw [← h, (flattenPartition P).apply_symm_apply])
      rcases lt_or_gt_of_ne hne with hki | hik
      · set j : Fin n := ⟨i.1 - 1, by omega⟩
        have hcf_lt : canonicalForm P (flattenPartition P j) <
            canonicalForm P (flattenPartition P i) :=
          (flattenPartition_lex_of_lt P (by change i.1 - 1 < i.1; omega)).elim id fun h =>
            (lt_asymm ((mem_runStarts_iff.1 hi) (lt_of_le_of_lt (Nat.zero_le _) hki)) h.2).elim
        have hle_kj := hmono (show k ≤ j by change k.1 ≤ i.1 - 1; have : k.1 < i.1 := hki; omega)
        rw [(flattenPartition P).apply_symm_apply, hfeq] at hle_kj; omega
      · rcases flattenPartition_lex_of_lt P hik with hflt | ⟨_, hylt⟩
        · rw [(flattenPartition P).apply_symm_apply] at hflt; omega
        · rw [(flattenPartition P).apply_symm_apply] at hylt; exact lt_asymm hlt hylt
  rw [isRunSorted_iff]; intro i hi j hj hij
  have hm_i := hbm i hi; have hm_j := hbm j hj
  have hne_part : P.part (flattenPartition P i) ≠ P.part (flattenPartition P j) := fun heq => by
    have h1 := minPart_eq_of_mem_blockMins hm_i; have h2 := minPart_eq_of_mem_blockMins hm_j
    simp only [heq] at h1; exact ne_of_lt hij ((flattenPartition P).injective (h1.symm.trans h2))
  have hcf_lt : canonicalForm P (flattenPartition P i) < canonicalForm P (flattenPartition P j) :=
    (flattenPartition_lex_of_lt P hij).elim id fun h =>
      ((mt (canonicalForm_eq_iff P _ _).1 hne_part) h.1).elim
  by_contra hge
  have hlt_ji := lt_of_le_of_ne (not_lt.1 hge) fun h =>
    ne_of_lt hij ((flattenPartition P).injective h.symm)
  exact lt_asymm hcf_lt ((canonicalForm_lt_iff P).2
    (by simpa [minPart_eq_of_mem_blockMins hm_i, minPart_eq_of_mem_blockMins hm_j] using hlt_ji))

/-- A permutation `π : Equiv.Perm (Fin n)` is run-sorted if and only if it lies in the range of
`flattenPartition`. -/
theorem isRunSorted_iff_mem_range_flattenPartition {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsRunSorted π ↔ π ∈ Set.range (@flattenPartition n) :=
  ⟨fun hπ => ⟨unflattenPartition π, flattenPartition_unflattenPartition hπ⟩,
    fun ⟨P, hP⟩ => hP ▸ flattenPartition_isRunSorted_of_any P⟩

/-- For any set partition `P`, the right-to-left minima of `flattenPartition P` coincide with the
weak left-to-right maxima of `canonicalForm P`. -/
theorem rlMin_flattenPartition_eq_weakLrMax_canonicalForm {n : ℕ} (P : SetPartition n) :
    rlMin (flattenPartition P) = weakLrMax (canonicalForm P) := by
  ext x; rw [mem_rlMin_iff, mem_weakLrMax_iff]; refine ⟨fun hrl t htx => ?_, fun hwl j hj => ?_⟩
  · rcases lt_trichotomy ((flattenPartition P).symm t) ((flattenPartition P).symm x) with
      hlt | heq | hgt
    · have h := flattenPartition_lex_of_lt P hlt
      rw [(flattenPartition P).apply_symm_apply, (flattenPartition P).apply_symm_apply] at h
      exact h.elim le_of_lt fun h => le_of_eq h.1
    · exact (ne_of_lt htx ((flattenPartition P).symm.injective heq)).elim
    · have h := hrl _ hgt; rw [(flattenPartition P).apply_symm_apply] at h
      exact (lt_asymm htx h).elim
  · have h := flattenPartition_lex_of_lt P hj; rw [(flattenPartition P).apply_symm_apply] at h
    rcases h with hflt | ⟨_, hxlt⟩
    · by_contra hle; rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
      · exact ne_of_lt hj (by rw [← heq, (flattenPartition P).symm_apply_apply])
      · exact not_lt_of_ge (hwl (flattenPartition P j) hlt) hflt
    · exact hxlt

/-- Flattening preserves the cardinality between right-to-left minima and weak left-to-right
maxima of the canonical form. -/
theorem rlMinCount_flattenPartition_eq_weakLrMaxCount_canonicalForm {n : ℕ} (P : SetPartition n) :
    rlMinCount (flattenPartition P) = weakLrMaxCount (canonicalForm P) := by
  rw [rlMinCount_def, weakLrMaxCount_def, rlMin_flattenPartition_eq_weakLrMax_canonicalForm]

/-- Compatibility of `rlMin` and `weakLrMax` across `mergingFreeEquivRunSorted` and
`mergingFreeEquivMergingFreeRGF`. -/
theorem rlMin_mergingFreeEquivRunSorted_eq {n : ℕ}
    (P : {P : SetPartition n // IsMergingFree P}) :
    rlMin (mergingFreeEquivRunSorted n P).1 =
      weakLrMax (mergingFreeEquivMergingFreeRGF n P).1 := by
  simp [rlMin_flattenPartition_eq_weakLrMax_canonicalForm]

/-- For any run-sorted permutation `π`, `rlMin π` coincides with `weakLrMax` of the canonical form
of `unflattenPartition π`. -/
theorem rlMin_eq_weakLrMax_canonicalForm_unflattenPartition {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) : rlMin π = weakLrMax (canonicalForm (unflattenPartition π)) := by
  conv_lhs => rw [← flattenPartition_unflattenPartition hπ]
  exact rlMin_flattenPartition_eq_weakLrMax_canonicalForm (unflattenPartition π)

/-- For any run-sorted permutation `π`, `rlMinCount π` equals `weakLrMaxCount` of the canonical
form of `unflattenPartition π`. -/
theorem rlMinCount_eq_weakLrMaxCount_canonicalForm_unflattenPartition {n : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    rlMinCount π = weakLrMaxCount (canonicalForm (unflattenPartition π)) := by
  rw [rlMinCount_def, weakLrMaxCount_def, rlMin_eq_weakLrMax_canonicalForm_unflattenPartition hπ]


end

end Papers.arxiv_2101_07081

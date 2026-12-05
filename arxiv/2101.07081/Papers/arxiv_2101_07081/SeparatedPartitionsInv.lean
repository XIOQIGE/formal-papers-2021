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
public import Papers.arxiv_2101_07081.SeparatedPartitions
import Papers.arxiv_2101_07081.BlockRotation
import Papers.arxiv_2101_07081.CanonicalForms
import Papers.arxiv_2101_07081.Flattening
import TauCeti.Order.Partition.Finpartition

/-!
# Inverse Bijection `θ⁻¹` and Shifted Stirling Enumeration for Separated Partitions

This module formalizes the inverse bijection `θ⁻¹` from run-sorted permutations of `Fin n` to
separated set partitions of `Fin n` obtained by splitting before right-to-left minima (`π.rminSet`)
and shifting elements upward, the verified inverse example `13625784 → 136/258/47`, Theorem 38
bijectivities preserving block count and right-to-left minima count, and Munagi's shifted Stirling
enumeration `Nat.stirlingSecond (n - 1) (k - 1)`, from Fufa Beyene and Roberto Mantaci,
*Merging-Free Partitions and Run-Sorted Permutations* (`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.rlMinPos`, `Papers.arxiv_2101_07081.slashBeforePos`,
  `Papers.arxiv_2101_07081.rlMinBlock`, `Papers.arxiv_2101_07081.rlMinSlashBeforeBlocks`,
  `Papers.arxiv_2101_07081.thetaInvStep`, `Papers.arxiv_2101_07081.thetaInvSplit`,
  `Papers.arxiv_2101_07081.thetaInvLoop`, `Papers.arxiv_2101_07081.thetaInvBlocks`, and
  `Papers.arxiv_2101_07081.thetaInvMap`: the inverse bijection `θ⁻¹`.
* `Papers.arxiv_2101_07081.examplePerm13625784`: verified inverse example (`13625784`).
* `Papers.arxiv_2101_07081.thetaInvMap_isSeparatedPartition`,
  `Papers.arxiv_2101_07081.thetaInvMap_thetaMap`,
  `Papers.arxiv_2101_07081.thetaMap_thetaInvMap`,
  `Papers.arxiv_2101_07081.separatedPartitionEquivRunSorted`, and
  `Papers.arxiv_2101_07081.separatedPartitionPartsEquivRunSortedRlMin`: Theorem 38 bijections.
* `Papers.arxiv_2101_07081.card_separatedPartition_parts` and
  `Papers.arxiv_2101_07081.card_runSorted_rlMinCount`: Munagi's shifted Stirling enumeration
  `Nat.stirlingSecond (n - 1) (k - 1)`.

## Source correspondence

* Section 4.3 (`MFPRSP.tex`, lines 440–488, `arXiv:2101.07081v2`): inverse map `θ⁻¹`,
  Theorem 38, and shifted Stirling enumeration.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

private def predFin {n : ℕ} (b : Fin n) : Fin n := ⟨b.1 - 1, by omega⟩

private lemma mem_thetaMoveSet_pred {n : ℕ} {prev B : Finset (Fin n)} {b : Fin n} :
    b ∈ thetaMoveSet prev B ↔ b ∈ B ∧ (∃ h : B.Nonempty, b ≠ B.min' h) ∧ 0 < b.1 ∧
      predFin b ∈ prev := mem_thetaMoveSet_iff

/-! ### Inverse Map `θ⁻¹` (`rlMinSlashBeforeBlocks`, `thetaInvMap`) -/

/-- Positions of right-to-left minima in a permutation `π : Equiv.Perm (Fin n)`. -/
abbrev rlMinPos {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  π.rminSet

lemma rlMinPos_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rlMinPos π = univ.filter fun i => ∀ j, i < j → π i < π j := by
  rw [rlMinPos, Equiv.Perm.rminSet_def]
  simp only [Equiv.Perm.isRightToLeftMinAt_iff]

lemma mem_rlMinPos_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ rlMinPos π ↔ ∀ j, i < j → π i < π j := by
  rw [rlMinPos, Equiv.Perm.mem_rminSet_iff, Equiv.Perm.isRightToLeftMinAt_iff]

/-- Block-starting positions obtained by inserting a slash before every right-to-left minimum
(and at index `0` if `n > 0` for arbitrary permutations). -/
def slashBeforePos {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => i.1 = 0 ∨ ∀ j, i < j → π i < π j

lemma slashBeforePos_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    slashBeforePos π = univ.filter fun i => i.1 = 0 ∨ ∀ j, i < j → π i < π j := by
  rw [slashBeforePos]

lemma mem_slashBeforePos_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ slashBeforePos π ↔ i.1 = 0 ∨ ∀ j, i < j → π i < π j := by simp [slashBeforePos]

/-- The block of `π` starting at split position `s` and ending before the next split position. -/
def rlMinBlock {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) : Finset (Fin n) :=
  univ.filter fun x => ∃ i : Fin n, π i = x ∧ s ≤ i ∧ ∀ t ∈ slashBeforePos π, s < t → i < t

lemma rlMinBlock_def {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) :
    rlMinBlock π s = univ.filter fun x =>
      ∃ i : Fin n, π i = x ∧ s ≤ i ∧ ∀ t ∈ slashBeforePos π, s < t → i < t := by rw [rlMinBlock]

/-- The initial block decomposition of `π` obtained by inserting a slash before each right-to-left
minimum. -/
def rlMinSlashBeforeBlocks {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Finset (Fin n)) :=
  ((slashBeforePos π).sort (· ≤ ·)).map (rlMinBlock π)

lemma rlMinSlashBeforeBlocks_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rlMinSlashBeforeBlocks π = ((slashBeforePos π).sort (· ≤ ·)).map (rlMinBlock π) := by
  rw [rlMinSlashBeforeBlocks]

/-- Single step of the inner increasing-order loop of `θ⁻¹`, testing whether `b - 1` lies in
`prev ∪ state.1` and if so moving `b` from `state.1` to `state.2`. -/
def thetaInvStep {n : ℕ} (prev : Finset (Fin n)) (state : Finset (Fin n) × Finset (Fin n))
    (b : Fin n) : Finset (Fin n) × Finset (Fin n) :=
  if 0 < b.1 then if predFin b ∈ prev ∪ state.1 then (state.1.erase b, insert b state.2)
    else state else state

lemma thetaInvStep_def {n : ℕ} (prev : Finset (Fin n))
    (state : Finset (Fin n) × Finset (Fin n)) (b : Fin n) :
    thetaInvStep prev state b = if 0 < b.1 then
      if (⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) b.2⟩ : Fin n) ∈ prev ∪ state.1 then
        (state.1.erase b, insert b state.2) else state else state := by rw [thetaInvStep, predFin]

/-- Inner loop of `θ⁻¹` on a block `C`, returning `(stay, moved)` after scanning `C \ {min(C)}` in
increasing order. -/
def thetaInvSplit {n : ℕ} (prev C : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  if hC : C.Nonempty then ((C.erase (C.min' hC)).sort (· ≤ ·)).foldl (thetaInvStep prev) (C, ∅)
  else (C, ∅)

lemma thetaInvSplit_def {n : ℕ} (prev C : Finset (Fin n)) :
    thetaInvSplit prev C = if hC : C.Nonempty then
      ((C.erase (C.min' hC)).sort (· ≤ ·)).foldl (thetaInvStep prev) (C, ∅) else (C, ∅) := by
  rw [thetaInvSplit]

/-- Right-to-left pass over the block list implementing the outer loop `i = k, ..., 1` of
`θ⁻¹`. -/
def thetaInvLoop {n : ℕ} (prev : Finset (Fin n)) :
    List (Finset (Fin n)) → List (Finset (Fin n))
  | [] => [] | [C] => [C]
  | C₀ :: C₁ :: rest =>
    (thetaInvLoop (prev ∪ C₀) (C₁ :: rest)).casesOn [C₀] fun C₁' rest' =>
      (thetaInvSplit prev C₀).1 :: (C₁' ∪ (thetaInvSplit prev C₀).2) :: rest'

lemma thetaInvLoop_nil {n : ℕ} (prev : Finset (Fin n)) :
    thetaInvLoop prev [] = [] := by rw [thetaInvLoop]

lemma thetaInvLoop_singleton {n : ℕ} (prev C : Finset (Fin n)) :
    thetaInvLoop prev [C] = [C] := by rw [thetaInvLoop]

lemma thetaInvLoop_cons_cons {n : ℕ} (prev C₀ C₁ : Finset (Fin n))
    (rest : List (Finset (Fin n))) : thetaInvLoop prev (C₀ :: C₁ :: rest) =
      (thetaInvLoop (prev ∪ C₀) (C₁ :: rest)).casesOn [C₀] fun C₁' rest' =>
        (thetaInvSplit prev C₀).1 :: (C₁' ∪ (thetaInvSplit prev C₀).2) :: rest' := by
  rw [thetaInvLoop]

/-- The block list produced by `θ⁻¹` on `π : Equiv.Perm (Fin n)`. -/
def thetaInvBlocks {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Finset (Fin n)) :=
  thetaInvLoop ∅ (rlMinSlashBeforeBlocks π)

lemma thetaInvBlocks_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    thetaInvBlocks π = thetaInvLoop ∅ (rlMinSlashBeforeBlocks π) := by rw [thetaInvBlocks]

private lemma invSplit_foldl_spec {n : ℕ} (p : Finset (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (s₀ m₀ : Finset (Fin n)) (hd₀ : Disjoint s₀ m₀)
    (hs₀ : ∀ x ∈ l, x ∈ s₀) (hm₀ : ∀ x ∈ l, x ∉ m₀) :
    let res := l.foldl (thetaInvStep p) (s₀, m₀)
    res.1 ∪ res.2 = s₀ ∪ m₀ ∧ Disjoint res.1 res.2 ∧
    (∀ z, z ∉ l → (z ∈ res.1 ↔ z ∈ s₀) ∧ (z ∈ res.2 ↔ z ∈ m₀)) ∧
    (∀ b ∈ l, b ∈ res.2 ↔ 0 < b.1 ∧ predFin b ∈ p ∪ res.1) := by
  induction l generalizing s₀ m₀ with | nil => simp [hd₀] | cons a t ih =>
    rcases List.pairwise_cons.1 hl with ⟨ha_lt, ht⟩; let s₁ := thetaInvStep p (s₀, m₀) a
    have han : a ∉ t := fun h => lt_irrefl a (ha_lt a h)
    have hs₁ {w} (hwa : w ≠ a) : (w ∈ s₁.1 ↔ w ∈ s₀) ∧ (w ∈ s₁.2 ↔ w ∈ m₀) := by
      simp only [s₁, thetaInvStep_def]; split_ifs <;> simp [mem_erase, mem_insert, hwa]
    have h1 : s₁.1 ∪ s₁.2 = s₀ ∪ m₀ ∧ Disjoint s₁.1 s₁.2 ∧
        (∀ x ∈ t, x ∈ s₁.1) ∧ (∀ x ∈ t, x ∉ s₁.2) := by
      simp only [s₁, thetaInvStep_def]; split_ifs
      · refine ⟨by ext y; simp only [mem_union, mem_erase, mem_insert]; rcases eq_or_ne y a with
            rfl | _ <;> simp [hs₀ _ List.mem_cons_self, *],
          disjoint_insert_right.2 ⟨notMem_erase a s₀, Disjoint.mono_left (erase_subset _ _) hd₀⟩,
          fun x hx => mem_erase.2 ⟨fun h => han (h ▸ hx), hs₀ _ (.tail _ hx)⟩,
          fun x hx h => (mem_insert.1 h).elim (fun h => han (h ▸ hx)) (hm₀ _ (.tail _ hx))⟩
      all_goals exact ⟨rfl, hd₀, fun _ h => hs₀ _ (.tail _ h), fun _ h => hm₀ _ (.tail _ h)⟩
    rcases ih ht s₁.1 s₁.2 h1.2.1 h1.2.2.1 h1.2.2.2 with ⟨hU, hD, hN, hB⟩
    refine ⟨hU.trans h1.1, hD, fun z hz => by simpa only [List.foldl_cons] using
      ⟨(hN z fun h => hz (.tail _ h)).1.trans (hs₁ fun h => hz (h ▸ List.mem_cons_self)).1,
       (hN z fun h => hz (.tail _ h)).2.trans (hs₁ fun h => hz (h ▸ List.mem_cons_self)).2⟩,
      fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hbt; swap; · exact hB b hbt
    have hap : predFin b ∉ t := fun hm =>
      absurd (Fin.lt_def.1 (ha_lt _ hm)) (by dsimp [predFin]; omega)
    have hb0 := hm₀ b List.mem_cons_self; simp only [List.foldl_cons]
    rw [(hN b han).2, mem_union, (hN (predFin b) hap).1]; simp only [s₁, thetaInvStep_def]
    split_ifs with hpos hmem
    · exact ⟨fun _ => ⟨hpos, (mem_union.1 hmem).elim Or.inl fun hs => Or.inr (mem_erase.2
        ⟨fun h => by have := congrArg Fin.val h; dsimp [predFin] at this; omega, hs⟩)⟩,
        fun _ => mem_insert_self _ _⟩
    · exact ⟨fun h => (hb0 h).elim, fun ⟨_, hp⟩ => (hmem (mem_union.2 hp)).elim⟩
    · exact ⟨fun h => (hb0 h).elim, fun ⟨h, _⟩ => (hpos h).elim⟩

private lemma invSplit_spec {n : ℕ} (p C : Finset (Fin n)) (hC : C.Nonempty) :
    (thetaInvSplit p C).1 ∪ (thetaInvSplit p C).2 = C ∧
    Disjoint (thetaInvSplit p C).1 (thetaInvSplit p C).2 ∧ C.min' hC ∈ (thetaInvSplit p C).1 ∧
    ∀ b ∈ C, b ≠ C.min' hC →
      (b ∈ (thetaInvSplit p C).2 ↔ 0 < b.1 ∧ predFin b ∈ p ∪ (thetaInvSplit p C).1) := by
  have h := invSplit_foldl_spec p ((C.erase (C.min' hC)).sort (· ≤ ·)) (pw_lt_sort _) C ∅
    (disjoint_empty_right C) (fun _ hx => mem_of_mem_erase ((mem_sort (· ≤ ·)).1 hx))
    fun _ _ => notMem_empty _
  simp only [thetaInvSplit_def, hC, ↓reduceDIte, union_empty] at h ⊢
  exact ⟨h.1, h.2.1, (h.2.2.1 _ fun hm => (notMem_erase _ _) ((mem_sort (· ≤ ·)).1 hm)).1.2
    (min'_mem _ _), fun b hb hne => h.2.2.2 b ((mem_sort (· ≤ ·)).2 (mem_erase.2 ⟨hne, hb⟩))⟩

private def iPair {n : ℕ} (p : Finset (Fin n)) (L : List (Finset (Fin n))) (i : ℕ) :
    Finset (Fin n) × Finset (Fin n) :=
  if _ : i + 1 < L.length then thetaInvSplit (p ∪ (L.take i).foldl (· ∪ ·) ∅) L[i]
  else if _ : i < L.length then (L[i], ∅) else (∅, ∅)

private lemma iPair_step {n} (p C₀ : Finset (Fin n)) (t : List (Finset (Fin n))) (r : ℕ) :
    iPair (p ∪ C₀) t r = iPair p (C₀ :: t) (r + 1) := by
  simp only [iPair, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
    List.take_succ_cons, foldl_union_cons, union_assoc]

private lemma iPair_split {n} (p) (L : List (Finset (Fin n))) {i} (h : i + 1 < L.length) :
    iPair p L i = thetaInvSplit (p ∪ (L.take i).foldl (· ∪ ·) ∅) L[i] := by simp [iPair, h]

private lemma iPair_last {n} (p) (L : List (Finset (Fin n))) {i} (hn : ¬ i + 1 < L.length)
    (hi : i < L.length) : iPair p L i = (L[i], ∅) := by simp [iPair, hn, hi]

private lemma iPair_union {n} (p) (L : List (Finset (Fin n))) {i} (hi : i < L.length)
    (hne : L[i].Nonempty) : (iPair p L i).1 ∪ (iPair p L i).2 = L[i] :=
  if h : i + 1 < L.length then (iPair_split p L h) ▸ (invSplit_spec _ _ hne).1
  else by rw [iPair_last p L h hi, union_empty]

private lemma iPair_fst {n} (p) (L : List (Finset (Fin n))) {i} (hi : i < L.length)
    (hne : L[i].Nonempty) : (iPair p L i).1 ⊆ L[i] := (iPair_union p L hi hne) ▸ subset_union_left

private lemma iPair_snd {n} (p) (L : List (Finset (Fin n))) {i} (hi : i < L.length)
    (hne : L[i].Nonempty) : (iPair p L i).2 ⊆ L[i] := (iPair_union p L hi hne) ▸ subset_union_right

private lemma iPair_snd_nil {n} (p) (L : List (Finset (Fin n))) {i} (hn : ¬ i + 1 < L.length) :
    (iPair p L i).2 = ∅ := by simp only [iPair, hn, ↓reduceDIte]; split_ifs <;> rfl

private lemma iPair_disj {n} (p) (L : List (Finset (Fin n))) {i} (hi : i < L.length)
    (hne : L[i].Nonempty) : Disjoint (iPair p L i).1 (iPair p L i).2 :=
  if h : i + 1 < L.length then (iPair_split p L h) ▸ (invSplit_spec _ _ hne).2.1
  else by rw [iPair_last p L h hi]; exact disjoint_empty_right _

private lemma iPair_min {n} (p) (L : List (Finset (Fin n))) {i} (hi : i < L.length)
    (hne : L[i].Nonempty) : L[i].min' hne ∈ (iPair p L i).1 :=
  if h : i + 1 < L.length then (iPair_split p L h) ▸ (invSplit_spec _ _ hne).2.2.1
  else by rw [iPair_last p L h hi]; exact min'_mem _ _

private lemma iPair_mem_snd {n} (p) (L : List (Finset (Fin n))) {i} (h : i + 1 < L.length)
    (hne : L[i].Nonempty) {b : Fin n} (hb : b ∈ L[i]) (hb_ne : b ≠ L[i].min' hne) :
    b ∈ (iPair p L i).2 ↔
      0 < b.1 ∧ predFin b ∈ (p ∪ (L.take i).foldl (· ∪ ·) ∅) ∪ (iPair p L i).1 :=
  (iPair_split p L h) ▸ (invSplit_spec _ _ hne).2.2.2 b hb hb_ne

private lemma slashBeforePos_cover {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ s ∈ slashBeforePos π, s ≤ i ∧ ∀ t ∈ slashBeforePos π, s < t → i < t := by
  let S := {s ∈ slashBeforePos π | s ≤ i}
  have hSne : S.Nonempty := ⟨⟨0, i.pos⟩,
    mem_filter.2 ⟨mem_slashBeforePos_iff.2 (Or.inl rfl), Nat.zero_le _⟩⟩
  have hs₀ := mem_filter.1 (max'_mem S hSne)
  exact ⟨S.max' hSne, hs₀.1, hs₀.2, fun t ht hst =>
    Nat.lt_of_not_ge fun hge => not_lt_of_ge (le_max' S t (mem_filter.2 ⟨ht, hge⟩)) hst⟩

private lemma rlMinBlocks_bas {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ B ∈ rlMinSlashBeforeBlocks π, B.Nonempty) ∧ (rlMinSlashBeforeBlocks π).Pairwise Disjoint ∧
    ∀ x : Fin n, ∃ B ∈ rlMinSlashBeforeBlocks π, x ∈ B := by
  refine ⟨fun B hB => let ⟨s, _, hs⟩ := (rlMinSlashBeforeBlocks_def π ▸ List.mem_map).1 hB
    hs ▸ ⟨π s, by simp [rlMinBlock_def]⟩, ?_, fun x => ?_⟩
  · rw [rlMinSlashBeforeBlocks_def, List.pairwise_map]
    refine (pw_lt_sort _).imp_of_mem fun {s₁ s₂} _ hs₂ hlt => disjoint_left.2 fun x hx1 hx2 => by
      simp only [rlMinBlock_def, mem_filter, mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨i, rfl, _, hit⟩; rcases hx2 with ⟨j, hij, hs₂j, _⟩
      exact not_lt_of_ge hs₂j ((π.injective hij) ▸ hit s₂ ((mem_sort (· ≤ ·)).1 hs₂) hlt)
  · rcases slashBeforePos_cover π (π.symm x) with ⟨s, hs, hle, hlt⟩
    exact ⟨rlMinBlock π s, (rlMinSlashBeforeBlocks_def π ▸ List.mem_map).2
      ⟨s, (mem_sort (· ≤ ·)).2 hs, rfl⟩, by
      simp only [rlMinBlock_def, mem_filter, mem_univ, true_and]
      exact ⟨π.symm x, π.apply_symm_apply x, hle, hlt⟩⟩

private lemma rlMinBlock_ne {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ}
    (hi : i < (rlMinSlashBeforeBlocks π).length) : ((rlMinSlashBeforeBlocks π)[i]'hi).Nonempty :=
  (rlMinBlocks_bas π).1 _ (List.getElem_mem hi)

private lemma invLoop_len_get {n : ℕ} (p : Finset (Fin n)) (L : List (Finset (Fin n))) :
    (thetaInvLoop p L).length = L.length ∧ ∀ i (_ : i < L.length)
      (hiR : i < (thetaInvLoop p L).length), (thetaInvLoop p L)[i]'hiR =
        (iPair p L i).1 ∪ (if 0 < i then (iPair p L (i - 1)).2 else ∅) := by
  cases L with | nil => simp [thetaInvLoop_nil] | cons C₀ t => cases t with
    | nil => rw [thetaInvLoop_singleton]; exact ⟨rfl, fun i hi _ => by
        obtain rfl : i = 0 := Nat.lt_one_iff.1 (by simpa using hi); simp [iPair]⟩
    | cons C₁ rest =>
      rcases invLoop_len_get (p ∪ C₀) (C₁ :: rest) with ⟨hlen_t, hget_R'⟩
      obtain ⟨C₁', rest', hR'_eq⟩ := List.exists_cons_of_ne_nil
        (List.ne_nil_iff_length_pos.2 (by rw [hlen_t]; simp))
      rw [thetaInvLoop_cons_cons, hR'_eq]
      refine ⟨congrArg (· + 1) ((congrArg List.length hR'_eq).symm.trans hlen_t), fun i hiL _ => ?_⟩
      cases i with
      | zero => simp [iPair]
      | succ r =>
        have hr_lt : r < (C₁ :: rest).length := by simpa using hiL
        have hr_R' : r < (thetaInvLoop (p ∪ C₀) (C₁ :: rest)).length := hlen_t ▸ hr_lt
        cases r with
        | zero =>
          have h0 : C₁' = (iPair (p ∪ C₀) (C₁ :: rest) 0).1 := by
            simpa [hR'_eq] using hget_R' 0 (by simp) (by rw [hlen_t]; simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.zero_lt_succ, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [h0, iPair_step]; simp [iPair]
        | succ r' =>
          simpa only [hR'_eq, List.getElem_cons_succ, Nat.zero_lt_succ, ↓reduceIte,
            Nat.add_sub_cancel, iPair_step] using hget_R' (r' + 1) hr_lt hr_R'

private lemma invLoop_spec {n : ℕ} (p : Finset (Fin n)) (L : List (Finset (Fin n)))
    (hne : ∀ B ∈ L, B.Nonempty) (hdisj : L.Pairwise Disjoint) : let R := thetaInvLoop p L
    R.length = L.length ∧ (∀ B ∈ R, B.Nonempty) ∧ R.Pairwise Disjoint ∧
    (∀ x, (∃ B ∈ R, x ∈ B) ↔ ∃ B ∈ L, x ∈ B) ∧ ∀ i (_ : i < L.length) (hiR : i < R.length),
      R[i]'hiR = (iPair p L i).1 ∪ (if 0 < i then (iPair p L (i - 1)).2 else ∅) := by
  obtain ⟨hlen, hget⟩ := invLoop_len_get p L
  have hn {k} (hk : k < L.length) := hne _ (List.getElem_mem hk)
  have hf {k} (hk : k < L.length) := iPair_fst p L hk (hn hk)
  have hs {k} (hk : k < L.length) := iPair_snd p L hk (hn hk)
  refine ⟨hlen, fun B hB => let ⟨i, hiR, e⟩ := List.mem_iff_getElem.1 hB
      e ▸ hget i (hlen ▸ hiR) hiR ▸ ⟨_, mem_union_left _ (iPair_min p L (hlen ▸ hiR) (hn _))⟩,
    List.pairwise_iff_getElem.2 fun i j hiR hjR hij => by
      have hiL : i < L.length := hlen ▸ hiR; have hjL : j < L.length := hlen ▸ hjR
      rw [hget i hiL hiR, hget j hjL hjR, disjoint_union_left, disjoint_union_right,
        disjoint_union_right]; simp only [show 0 < j by omega, ↓reduceIte]
      refine ⟨⟨Disjoint.mono (hf hiL) (hf hjL) (disj_symm hdisj hiL hjL (by omega)),
        (eq_or_lt_of_le (by omega : i ≤ j - 1)).elim (fun e => e ▸ iPair_disj p L hiL (hn hiL))
          fun _ => Disjoint.mono (hf hiL) (hs _) (disj_symm hdisj hiL (by omega) (by omega))⟩,
        if hi0 : 0 < i then by simpa [hi0] using ⟨Disjoint.mono (hs _) (hf hjL)
          (disj_symm hdisj (by omega) hjL (by omega)), Disjoint.mono (hs _) (hs _)
          (disj_symm hdisj (by omega) (by omega) (by omega))⟩ else by simp [hi0]⟩,
    fun x => ⟨fun ⟨B, hB, hx⟩ => by
      rcases List.mem_iff_getElem.1 hB with ⟨i, hiR, rfl⟩
      have hiL : i < L.length := hlen ▸ hiR; rw [hget i hiL hiR] at hx
      rcases mem_union.1 hx with h1 | h2; · exact ⟨L[i], List.getElem_mem hiL, hf hiL h1⟩
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by simp [h] at h2
      exact ⟨L[i - 1], List.getElem_mem (by omega), hs (by omega) (by simpa [hi0] using h2)⟩,
    fun ⟨B, hB, hx⟩ => by
      rcases List.mem_iff_getElem.1 hB with ⟨i, hiL, rfl⟩
      have hiR : i < (thetaInvLoop p L).length := hlen.symm ▸ hiL
      rcases mem_union.1 ((iPair_union p L hiL (hn hiL)).symm ▸ hx) with h1 | h2
      · exact ⟨_, List.getElem_mem hiR, hget i hiL hiR ▸ mem_union_left _ h1⟩
      · have hi1 : i + 1 < L.length := Nat.lt_of_not_ge fun hge =>
          notMem_empty x (iPair_snd_nil p L (not_lt_of_ge hge) ▸ h2)
        exact ⟨_, List.getElem_mem (hlen.symm ▸ hi1),
          hget (i + 1) hi1 (hlen.symm ▸ hi1) ▸ mem_union_right _ (by simp [h2])⟩⟩, hget⟩

private lemma thetaInvBlocks_spec {n : ℕ} (π : Equiv.Perm (Fin n)) :
    let C := rlMinSlashBeforeBlocks π; let B := thetaInvBlocks π
    B.length = C.length ∧ (∀ b ∈ B, b.Nonempty) ∧ B.Pairwise Disjoint ∧
    (∀ x : Fin n, ∃ b ∈ B, x ∈ b) ∧ ∀ i (_ : i < C.length) (hiB : i < B.length),
      B[i]'hiB = (iPair ∅ C i).1 ∪ (if 0 < i then (iPair ∅ C (i - 1)).2 else ∅) :=
  have hc := rlMinBlocks_bas π; have hsp := invLoop_spec ∅ _ hc.1 hc.2.1
  ⟨hsp.1, hsp.2.1, hsp.2.2.1, fun x => (hsp.2.2.2.1 x).2 (hc.2.2 x), hsp.2.2.2.2⟩

/-- Reconstruct a separated set partition from a run-sorted permutation `π : Equiv.Perm (Fin n)`
by `θ⁻¹`. -/
def thetaInvMap {n : ℕ} (π : Equiv.Perm (Fin n)) : SetPartition n :=
  Finpartition.ofExistsUnique (thetaInvBlocks π).toFinset (fun _ _ => subset_univ _)
    (fun a _ => let hsp := thetaInvBlocks_spec π; let ⟨B, hB, haB⟩ := hsp.2.2.2.1 a
      ⟨B, ⟨List.mem_toFinset.2 hB, haB⟩, fun _ ⟨hB', haB'⟩ => by
        rcases List.mem_iff_getElem.1 (List.mem_toFinset.1 hB') with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.1 hB with ⟨j, hj, rfl⟩
        rcases eq_or_ne i j with rfl | hij; { rfl }
        exact (disjoint_left.1 (disj_symm hsp.2.2.1 hi hj hij) haB' haB).elim⟩)
    fun hB => let ⟨x, hx⟩ := (thetaInvBlocks_spec π).2.1 _ (List.mem_toFinset.1 hB)
      nonempty_iff_ne_empty.1 ⟨x, hx⟩ rfl

private lemma parts_thetaInvMap {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (thetaInvMap π).parts = (thetaInvBlocks π).toFinset := by
  rw [thetaInvMap, Finpartition.ofExistsUnique_parts]

/-! ### Verified Inverse Example (`13625784 → 136/258/47`) -/

/-- The run-sorted permutation `13625784` of `Fin 8` (`[0, 2, 5, 1, 4, 6, 7, 3]`). -/
def examplePerm13625784 : Equiv.Perm (Fin 8) :=
  { toFun := fun i => ([0, 2, 5, 1, 4, 6, 7, 3] : List (Fin 8))[i.1]'(by simp [i.2])
    invFun := fun i => ([0, 3, 1, 7, 4, 2, 5, 6] : List (Fin 8))[i.1]'(by simp [i.2])
    left_inv := by decide, right_inv := by decide }

/-- Verification that `examplePerm13625784` is run-sorted. -/
theorem examplePerm13625784_isRunSorted : IsRunSorted examplePerm13625784 := by
  rw [isRunSorted_iff, runStarts_def]; decide

/-- Initial right-to-left-minima split of `13625784` is `[{0, 2, 5}, {1, 4, 6, 7}, {3}]`
(`136/2578/4`). -/
theorem rlMinSlashBeforeBlocks_examplePerm13625784 :
    rlMinSlashBeforeBlocks examplePerm13625784 = [{0, 2, 5}, {1, 4, 6, 7}, {3}] := by
  have hs : slashBeforePos examplePerm13625784 = {0, 3, 7} := by rw [slashBeforePos_def]; decide
  rw [rlMinSlashBeforeBlocks_def, hs, sort_eq_of_pairwise_lt _ [0, 3, 7] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, rlMinBlock_def, hs]; decide

/-- Inverse image of `13625784` under `thetaInvMap` has sorted blocks
`[{0, 2, 5}, {1, 4, 7}, {3, 6}]` (`136/258/47`). -/
theorem sortedBlocks_thetaInvMap_examplePerm13625784 :
    sortedBlocks (thetaInvMap examplePerm13625784) = [{0, 2, 5}, {1, 4, 7}, {3, 6}] := by
  let A : Finset (Fin 8) := {0, 2, 5}; let B : Finset (Fin 8) := {1, 4, 6, 7}
  let C : Finset (Fin 8) := {1, 4, 7}; let D : Finset (Fin 8) := {3, 6}
  have hm0 : A.min' ⟨0, by decide⟩ = 0 := min'_eq_of_mem_le (by decide) (by decide)
  have hmC : C.min' ⟨1, by decide⟩ = 1 := min'_eq_of_mem_le (by decide) (by decide)
  have hmD : D.min' ⟨3, by decide⟩ = 3 := min'_eq_of_mem_le (by decide) (by decide)
  have hsp1 : thetaInvSplit A B = (C, {6}) := by
    rw [thetaInvSplit_def]; simp only [show B.Nonempty from ⟨1, by decide⟩, ↓reduceDIte,
      min'_eq_of_mem_le (by decide : (1 : Fin 8) ∈ B) (by decide),
      sort_eq_of_pairwise_lt (B.erase 1) [4, 6, 7] (by decide) (by decide), List.foldl_cons,
      List.foldl_nil, thetaInvStep_def]; decide
  have hsp0 : thetaInvSplit ∅ A = (A, ∅) := by
    rw [thetaInvSplit_def]; simp only [show A.Nonempty from ⟨0, by decide⟩, ↓reduceDIte, hm0,
      sort_eq_of_pairwise_lt (A.erase 0) [2, 5] (by decide) (by decide), List.foldl_cons,
      List.foldl_nil, thetaInvStep_def]; decide
  have hblk : thetaInvBlocks examplePerm13625784 = [A, C, D] := by
    rw [thetaInvBlocks_def, rlMinSlashBeforeBlocks_examplePerm13625784, thetaInvLoop_cons_cons,
      thetaInvLoop_cons_cons, thetaInvLoop_singleton, empty_union, hsp1, hsp0]; decide
  refine sortedBlocks_eq_of_list _ (by simp) (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩,
        by change A.min' _ < C.min' _; rw [hm0, hmC]; decide⟩,
      ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by change A.min' _ < D.min' _; rw [hm0, hmD]; decide⟩⟩,
      ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by change C.min' _ < D.min' _; rw [hmC, hmD]; decide⟩⟩)
    fun X => by rw [parts_thetaInvMap, List.mem_toFinset, hblk]

/-! ### Separatedness of `thetaInvMap π` and Bijectivity of `θ` -/

private lemma lt_of_no_runStart {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i < j)
    (hno : ∀ k : Fin n, i < k → k ≤ j → k ∉ runStarts π) : π i < π j := by
  have hj := hno j hij le_rfl; rw [mem_runStarts_iff] at hj; push Not at hj
  rcases hj with ⟨hj0, hle⟩; let j' : Fin n := ⟨j.1 - 1, by omega⟩
  have h2 : π j' < π j := lt_of_le_of_ne hle fun h => by
    have := congrArg Fin.val (π.injective h); dsimp [j'] at this; omega
  exact (by have : i.1 < j.1 := hij; dsimp [j']; omega : i.1 ≤ j'.1).eq_or_lt.elim
    (fun e => (Fin.ext e : i = j') ▸ h2) fun hlt => lt_trans (lt_of_no_runStart π (Fin.lt_def.2
      hlt) fun k hik hk => hno k hik (le_trans hk (Fin.le_def.2 (by dsimp [j']; omega)))) h2
termination_by j.1
decreasing_by exact Nat.sub_lt hj0 Nat.one_pos

private lemma runStarts_subset_rlMinPos {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    runStarts π ⊆ rlMinPos π := fun s hs => mem_rlMinPos_iff.2 fun j hsj => by
  let S := {t ∈ runStarts π | t ≤ j}; have hsS : s ∈ S := mem_filter.2 ⟨hs, le_of_lt hsj⟩
  set t := S.max' ⟨s, hsS⟩; have ht := mem_filter.1 (max'_mem S ⟨s, hsS⟩)
  have hle : π s ≤ π t := (le_max' S s hsS).eq_or_lt.elim (· ▸ le_rfl)
    fun h => le_of_lt (isRunSorted_iff.1 hπ s hs t ht.1 h)
  exact ht.2.eq_or_lt.elim (fun h => isRunSorted_iff.1 hπ s hs j (h ▸ ht.1) hsj) fun h =>
    lt_of_le_of_lt hle (lt_of_no_runStart π h fun k htk hkj hk =>
      not_lt_of_ge (le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) htk)

private lemma slashBeforePos_eq_rlMinPos {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    slashBeforePos π = rlMinPos π := ext fun _ => by
  rw [mem_slashBeforePos_iff, mem_rlMinPos_iff]
  exact ⟨(·.elim (fun _ => mem_rlMinPos_iff.1 (runStarts_subset_rlMinPos hπ
    (mem_runStarts_iff.2 fun h => by omega))) id), Or.inr⟩

private def slashChunk {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => s ≤ i ∧ ∀ t ∈ slashBeforePos π, s < t → i < t

private lemma pw_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.2 fun _ _ _ _ hij => by simpa using hij

private lemma sort_rlMinBlock_eq {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    (s : Fin n) : (rlMinBlock π s).sort (· ≤ ·) = (slashChunk π s).map π :=
  eq_of_pw_lt_iff (pw_lt_sort _) (List.pairwise_map.2 <| ((pw_lt_finRange n).filter _).imp_of_mem
    fun {i j} hi hj hij => lt_of_no_runStart π hij fun k hik hkj hk => by
      simp only [slashChunk, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        at hi hj
      exact not_lt_of_ge hkj (hj.2 k (slashBeforePos_eq_rlMinPos hπ ▸
        runStarts_subset_rlMinPos hπ hk) (lt_of_le_of_lt hi.1 hik))) fun x => by
    simp only [mem_sort, rlMinBlock_def, mem_filter, mem_univ, true_and, List.mem_map,
      slashChunk, List.mem_filter, List.mem_finRange, decide_eq_true_eq]
    exact ⟨fun ⟨i, a, b, c⟩ => ⟨i, ⟨b, c⟩, a⟩, fun ⟨i, ⟨b, c⟩, a⟩ => ⟨i, a, b, c⟩⟩

private lemma flatten_map_slashChunk {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (((slashBeforePos π).sort (· ≤ ·)).map (slashChunk π)).flatten = List.finRange n :=
  eq_of_pw_lt_iff (List.pairwise_flatten.2 ⟨fun l hl => by
      rcases List.mem_map.1 hl with ⟨s, _, rfl⟩; exact (pw_lt_finRange n).filter _,
    List.pairwise_map.2 <| (pw_lt_sort (slashBeforePos π)).imp_of_mem
      fun {s₁ s₂} _ hs₂ hs12 a ha b hb => by
        simp only [slashChunk, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          at ha hb
        exact lt_of_lt_of_le (ha.2 s₂ ((mem_sort (· ≤ ·)).1 hs₂) hs12) hb.1⟩) (pw_lt_finRange n)
    fun i => let ⟨s, hs, hsi, hlt⟩ := slashBeforePos_cover π i; iff_true_right (List.mem_finRange i)
      |>.2 (List.mem_flatten.2 ⟨slashChunk π s, List.mem_map.2 ⟨s, (mem_sort (· ≤ ·)).2 hs, rfl⟩,
        by simpa [slashChunk] using ⟨hsi, hlt⟩⟩)

private lemma fBlocks_rlMinSlash {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    ((rlMinSlashBeforeBlocks π).map (·.sort (· ≤ ·))).flatten = List.ofFn π := by
  rw [rlMinSlashBeforeBlocks_def, List.map_map, show ((slashBeforePos π).sort
      (· ≤ ·)).map ((fun B => B.sort (· ≤ ·)) ∘ rlMinBlock π) = ((slashBeforePos π).sort
      (· ≤ ·)).map ((List.map π) ∘ slashChunk π) from List.map_congr_left fun s _ =>
    sort_rlMinBlock_eq hπ s, ← List.map_map, ← List.map_flatten, flatten_map_slashChunk,
    ← List.ofFn_eq_map]

private lemma rlMinBlocks_rs {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    let C := rlMinSlashBeforeBlocks π
    C.Pairwise (fun A B => ∃ hA hB, A.min' hA < B.min' hB) ∧
    (∀ r (hr : r + 1 < C.length), ∀ x ∈ C[r],
      x ≠ C[r].min' (rlMinBlock_ne π (Nat.lt_of_succ_lt hr)) →
      C[r + 1].min' (rlMinBlock_ne π hr) < x) ∧
    ∀ (hn : 0 < C.length) x, x ∈ C[C.length - 1]'(Nat.sub_lt hn Nat.one_pos) →
      x = (C[C.length - 1]'(Nat.sub_lt hn Nat.one_pos)).min' (rlMinBlock_ne π _) := by
  let S := (slashBeforePos π).sort (· ≤ ·); let C := rlMinSlashBeforeBlocks π
  have hlen : C.length = S.length := by simp [C, rlMinSlashBeforeBlocks_def, S]
  have hSB := slashBeforePos_eq_rlMinPos hπ
  have hSw := List.pairwise_iff_getElem.1 (pw_lt_sort (slashBeforePos π))
  have hget r (hr : r < C.length) : C[r] = rlMinBlock π (S[r]'(hlen ▸ hr)) := by
    simp [C, rlMinSlashBeforeBlocks_def, S]
  have hmin r (hr : r < C.length) :
      ∃ hne : C[r].Nonempty, C[r].min' hne = π (S[r]'(hlen ▸ hr)) := by
    have hs_rl := hSB ▸ (mem_sort (· ≤ ·)).1 (List.getElem_mem (hlen ▸ hr))
    refine ⟨rlMinBlock_ne π hr, min'_eq_of_mem_le (by simp [hget r hr, rlMinBlock_def])
      fun y hy => ?_⟩
    rw [hget r hr, rlMinBlock_def, mem_filter] at hy; rcases hy.2 with ⟨i, rfl, hsi, _⟩
    exact hsi.eq_or_lt.elim (· ▸ le_rfl) fun h => le_of_lt (mem_rlMinPos_iff.1 hs_rl i h)
  refine ⟨List.pairwise_iff_getElem.2 fun i j hi hj hij => ⟨(hmin i hi).1, (hmin j hj).1,
    (hmin i hi).2 ▸ (hmin j hj).2 ▸ mem_rlMinPos_iff.1 (hSB ▸ (mem_sort (· ≤ ·)).1
      (List.getElem_mem (hlen ▸ hi))) _ (hSw i j (hlen ▸ hi) (hlen ▸ hj) hij)⟩, ?_, ?_⟩
  · intro r hr x hx hne; have hrC := Nat.lt_of_succ_lt hr
    have hrS : r < S.length := hlen ▸ hrC; have hr1S : r + 1 < S.length := hlen ▸ hr
    rw [min'_eq rfl (rlMinBlock_ne π hr) (hmin (r + 1) hr).1, (hmin (r + 1) hr).2]
    rw [hget r hrC, rlMinBlock_def, mem_filter] at hx; rcases hx.2 with ⟨i, rfl, hsi, hit⟩
    have hsi_lt : S[r]'hrS < i :=
      lt_of_le_of_ne hsi fun h => hne ((hmin r hrC).2 ▸ congrArg π h.symm)
    have hit_n : i < S[r + 1]'hr1S := hit _ ((mem_sort (· ≤ ·)).1 (List.getElem_mem hr1S))
      (hSw r (r + 1) hrS hr1S (Nat.lt_succ_self r))
    have hbet {z} (hz : z ∈ rlMinPos π) (h1 : S[r]'hrS < z) (h2 : z < S[r + 1]'hr1S) : False := by
      rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 (hSB ▸ hz)) with ⟨q, hqS, hqz⟩
      have ha {a b} (ha : a < S.length) (hb : b < S.length) (h : S[a]'ha < S[b]'hb) : a < b :=
        Nat.lt_of_not_ge fun hg => hg.eq_or_lt.elim (fun e => lt_irrefl _ (getElem_idx e hb ha ▸ h))
          fun hba => lt_asymm h (hSw b a hb ha hba)
      have := ha hrS hqS (hqz.symm ▸ h1); have := ha hqS hr1S (hqz.symm ▸ h2); omega
    refine lt_of_not_ge fun hle => hbet (mem_rlMinPos_iff.2 fun j hij => ?_) hsi_lt hit_n
    have hx_lt := lt_of_le_of_ne hle fun h => ne_of_lt hit_n (π.injective h)
    rcases lt_trichotomy j (S[r + 1]'hr1S) with hj1 | rfl | hj2
    · exact lt_of_no_runStart π hij fun k hik hkj hk =>
        hbet (runStarts_subset_rlMinPos hπ hk) (lt_trans hsi_lt hik) (lt_of_le_of_lt hkj hj1)
    · exact hx_lt
    · exact lt_trans hx_lt (mem_rlMinPos_iff.1 (hSB ▸ (mem_sort (· ≤ ·)).1
        (List.getElem_mem hr1S)) j hj2)
  · intro hn x hx; let mx : Fin n := ⟨n - 1, Nat.sub_lt (S[0]'(hlen ▸ hn)).pos Nat.one_pos⟩
    rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 <| (mem_slashBeforePos_iff (i := mx)).2 <|
      Or.inr fun j hj => by have : n - 1 < j.1 := hj; omega) with ⟨q, hqS, hq⟩
    have hr_l : C.length - 1 < C.length := Nat.sub_lt hn Nat.one_pos
    have hle : mx ≤ S[C.length - 1]'(hlen ▸ hr_l) := hq ▸ (by have : q < S.length := hqS; omega :
      q ≤ C.length - 1).eq_or_lt.elim (· ▸ le_rfl) fun hlt =>
        le_of_lt (hSw _ _ hqS (hlen ▸ hr_l) hlt)
    rw [hget (C.length - 1) hr_l, rlMinBlock_def, mem_filter] at hx
    rcases hx.2 with ⟨i, rfl, hsi, _⟩
    exact (le_antisymm (le_trans (Fin.le_def.2 (by dsimp [mx]; omega)) hle) hsi).symm ▸
      (hmin (C.length - 1) hr_l).2.symm

private lemma last_fst_eq_min' {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) {i : ℕ}
    (hi : i < (rlMinSlashBeforeBlocks π).length) (_ : ¬ i + 1 < (rlMinSlashBeforeBlocks π).length)
    {b : Fin n} (hb : b ∈ (iPair ∅ (rlMinSlashBeforeBlocks π) i).1) :
    b = ((rlMinSlashBeforeBlocks π)[i]'hi).min' (rlMinBlock_ne π hi) := by
  have hil : i = (rlMinSlashBeforeBlocks π).length - 1 := by omega
  have hl : (rlMinSlashBeforeBlocks π).length - 1 < (rlMinSlashBeforeBlocks π).length := by omega
  exact ((rlMinBlocks_rs hπ).2.2 (by omega) b ((getElem_idx hil hi hl).symm ▸
    iPair_fst ∅ _ hi (rlMinBlock_ne π hi) hb)).trans
    (min'_eq (getElem_idx hil hi hl).symm (rlMinBlock_ne π hl) (rlMinBlock_ne π hi))

private lemma invBlocks_sorted {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    let C := rlMinSlashBeforeBlocks π; let B := thetaInvBlocks π
    B.length = C.length ∧ (∀ r (hrC : r < C.length) (hrB : r < B.length),
      ∃ hneB : (B[r]'hrB).Nonempty, ∃ hneC : (C[r]'hrC).Nonempty,
        (B[r]'hrB).min' hneB = (C[r]'hrC).min' hneC) ∧
    sortedBlocks (thetaInvMap π) = thetaInvBlocks π := by
  let C := rlMinSlashBeforeBlocks π; let B := thetaInvBlocks π
  have hsp := thetaInvBlocks_spec π; have hcr := rlMinBlocks_rs hπ
  have hmin r (hrC : r < C.length) (hrB : r < B.length) : ∃ hneB : (B[r]'hrB).Nonempty,
      ∃ hneC : (C[r]'hrC).Nonempty, (B[r]'hrB).min' hneB = (C[r]'hrC).min' hneC := by
    have hneC := rlMinBlock_ne π hrC; have hneB := hsp.2.1 _ (List.getElem_mem hrB)
    have hgetB := hsp.2.2.2.2 r hrC hrB
    refine ⟨hneB, hneC, (min'_eq hgetB hneB (hgetB ▸ hneB)).trans
      (min'_eq_of_mem_le (mem_union_left _ (iPair_min ∅ C hrC hneC)) fun y hy => ?_)⟩
    rcases mem_union.1 hy with hy1 | hy2; { exact min'_le _ _ (iPair_fst ∅ C hrC hneC hy1) }
    split_ifs at hy2 with hr0; swap; { exact (notMem_empty y hy2).elim }
    have hr1C : r - 1 < C.length := Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrC
    have hnp := rlMinBlock_ne π hr1C; have hr1' : r - 1 + 1 < C.length := by omega
    exact le_of_lt ((min'_eq (getElem_idx (by omega) hr1' hrC) (rlMinBlock_ne π hr1') hneC) ▸
      hcr.2.1 (r - 1) hr1' y (iPair_snd ∅ C hr1C hnp hy2) fun heq =>
        disjoint_left.1 (iPair_disj ∅ C hr1C hnp) (heq ▸ iPair_min ∅ C hr1C hnp) hy2)
  refine ⟨hsp.1, hmin, sortedBlocks_eq_of_list _ hsp.2.1 (List.pairwise_iff_getElem.2 fun i j hi hj
    hij => let ⟨_, _, hmi⟩ := hmin i (hsp.1 ▸ hi) hi; let ⟨_, _, hmj⟩ := hmin j (hsp.1 ▸ hj) hj
      ⟨_, _, hmi ▸ hmj ▸ min'_lt_pw hcr.1 (hsp.1 ▸ hi) (hsp.1 ▸ hj) hij _ _⟩)
    fun D => by rw [parts_thetaInvMap, List.mem_toFinset]⟩

/-- The inverse map `θ⁻¹` maps every run-sorted permutation to a separated partition. -/
theorem thetaInvMap_isSeparatedPartition {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    IsSeparatedPartition (thetaInvMap π) := by
  rw [isSeparatedPartition_iff_forall_parts]; intro D hD x hx b hb hbx
  rw [parts_thetaInvMap, List.mem_toFinset] at hD; let C := rlMinSlashBeforeBlocks π
  have hc := (rlMinBlocks_bas π).2.1; have hsp := thetaInvBlocks_spec π
  rcases List.mem_iff_getElem.1 hD with ⟨i, hiB, rfl⟩; have hiC : i < C.length := hsp.1 ▸ hiB
  have hne := rlMinBlock_ne π hiC; have hget := hsp.2.2.2.2 i hiC hiB; rw [hget] at hx hb
  rcases (invBlocks_sorted hπ).2.1 i hiC hiB with ⟨hneBi, _, hmi⟩
  have hb_nm : b ≠ C[i].min' hne := fun heq => by
    have hle : (thetaInvBlocks π)[i].min' hneBi ≤ x := min'_le _ _ (by rwa [hget])
    rw [hmi, ← heq] at hle; exact lt_irrefl _ (lt_of_le_of_lt hle (Fin.lt_def.2 (by omega)))
  have hx_eq : x = predFin b := Fin.ext (by dsimp [predFin]; omega)
  rcases mem_union.1 hb with hb_s | hb_m
  · have hi1 : i + 1 < C.length := by by_contra h; exact hb_nm (last_fst_eq_min' hπ hiC h hb_s)
    have hxn : x ∉ (∅ ∪ (C.take i).foldl (· ∪ ·) ∅) ∪ (iPair ∅ C i).1 := fun hm =>
      disjoint_left.1 (iPair_disj ∅ C hiC hne) hb_s ((iPair_mem_snd ∅ C hi1 hne
        (iPair_fst ∅ C hiC hne hb_s) hb_nm).2 ⟨by omega, hx_eq ▸ hm⟩)
    rcases mem_union.1 hx with hxs | hxm; { exact hxn (mem_union_right _ hxs) }
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by simp [h] at hxm
    exact hxn (mem_union_left _ (mem_union_right _ ((mem_take_union C i x).2
      ⟨i - 1, by omega, by omega, iPair_snd ∅ C (by omega) (rlMinBlock_ne π _)
        (by simpa [hi0] using hxm)⟩)))
  · split_ifs at hb_m with hi0; swap; { exact notMem_empty b hb_m }
    have hp : i - 1 < C.length := Nat.lt_trans (Nat.sub_lt hi0 Nat.one_pos) hiC
    have hnp := rlMinBlock_ne π hp
    have hb_ne' : b ≠ C[i - 1].min' hnp := fun h =>
      disjoint_left.1 (iPair_disj ∅ C hp hnp) (h ▸ iPair_min ∅ C hp hnp) hb_m
    have hxin := (iPair_mem_snd ∅ C (by omega) hnp (iPair_snd ∅ C hp hnp hb_m) hb_ne').1 hb_m
    have hxC : x ∈ C[i] ∨ x ∈ (iPair ∅ C (i - 1)).2 := (mem_union.1 hx).imp
      (fun h => iPair_fst ∅ C hiC hne h) fun h => by simpa [hi0] using h
    rcases mem_union.1 (hx_eq ▸ hxin.2) with hxp | hxs'
    · rcases (mem_take_union C (i - 1) x).1 (by rwa [empty_union] at hxp) with ⟨j, _, hjC, hxCj⟩
      exact hxC.elim (fun h => disjoint_left.1 (disj_symm hc hjC hiC (by omega)) hxCj h)
        fun h => disjoint_left.1 (disj_symm hc hjC hp (by omega)) hxCj (iPair_snd ∅ C hp hnp h)
    · exact hxC.elim (fun h => disjoint_left.1 (disj_symm hc hp hiC (by omega))
        (iPair_fst ∅ C hp hnp hxs') h) (disjoint_left.1 (iPair_disj ∅ C hp hnp) hxs')

private lemma rlMinSlashBeforeBlocks_thetaMap {n : ℕ} {P : SetPartition n}
    (hP : IsSeparatedPartition P) : rlMinSlashBeforeBlocks (thetaMap P) = thetaBlocks P := by
  let L := sortedBlocks P; let T := thetaBlocks P; let π := thetaMap P
  have hs := sortedBlocks_spec P; have ht := thetaBlocks_spec P
  have hlen : T.length = L.length := (length_thetaBlocks P).trans (length_sortedBlocks P).symm
  have hrl : (slashBeforePos π).sort (· ≤ ·) =
      T.attach.map fun B => π.symm (B.1.min' (ht.1 B.1 B.2)) := by
    refine eq_of_pw_lt_iff (pw_lt_sort _) (List.pairwise_iff_getElem.2 fun i j hi hj hij => by
      simpa using (symm_lt_thetaMap P (by simpa using hi) (by simpa using hj)
        (min'_mem _ _) (min'_mem _ _)).2 (Or.inl hij)) fun s => by
      rw [mem_sort, slashBeforePos_eq_rlMinPos (thetaMap_isRunSorted P), mem_rlMinPos_iff,
        show (∀ j, s < j → π s < π j) ↔ π s ∈ rlMin π by rw [mem_rlMin_iff, π.symm_apply_apply],
        rlMin_thetaMap hP]; simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
      refine ⟨fun hm => ?_, fun ⟨B, hBT, hse⟩ => ?_⟩
      · rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hm) with ⟨r, hrM, hmr⟩
        have hr : r < L.length := by simpa [L, sortedBlocks_def] using hrM
        have hrT : r < T.length := hlen ▸ hr; refine ⟨T[r]'hrT, List.getElem_mem hrT, ?_⟩
        rw [(ht.2.2.2.2 r hr hrT).2, (hs.2.2.2.2 r hr).2, hmr, π.symm_apply_apply]
      · rcases List.mem_iff_getElem.1 hBT with ⟨r, hrT, rfl⟩; have hr : r < L.length := hlen ▸ hrT
        rw [show π s = L[r].min' (hs.1 _ (List.getElem_mem hr)) by
          rw [← hse, π.apply_symm_apply, (ht.2.2.2.2 r hr hrT).2], (hs.2.2.2.2 r hr).2]
        exact (mem_sort (· ≤ ·)).1 (List.getElem_mem (by simpa [L, sortedBlocks_def] using hr))
  rw [rlMinSlashBeforeBlocks_def, hrl]; apply List.ext_getElem (by simp [T]) fun r _ hr2 => ?_
  have hrT : r < T.length := by simpa using hr2
  simp only [List.getElem_map, List.getElem_attach]; ext x
  simp only [rlMinBlock_def, mem_filter, mem_univ, true_and]
  have hlt_idx {a b} (ha : a < T.length) (hb : b < T.length) {y : Fin n} (hy : y ∈ T[a])
      (h : π.symm y < π.symm (T[b].min' (ht.1 _ (List.getElem_mem hb)))) : a < b :=
    ((symm_lt_thetaMap P ha hb hy (min'_mem _ _)).1 h).elim id fun ⟨e, hlt⟩ => by
      subst e; exact absurd hlt (not_lt_of_ge (min'_le _ _ hy))
  refine ⟨?_, fun hx => ⟨π.symm x, π.apply_symm_apply x, le_of_not_gt fun h =>
    lt_irrefl r (hlt_idx hrT hrT hx h), fun t hts hlt => ?_⟩⟩
  · rintro ⟨i, hpi, hsi, hit⟩; obtain rfl : i = π.symm x := (π.symm_apply_eq.2 hpi.symm).symm
    rcases ht.2.2.2.1 x with ⟨B, hBT, hxB⟩; rcases List.mem_iff_getElem.1 hBT with ⟨q, qT, rfl⟩
    rcases lt_trichotomy r q with hrq | rfl | hqr
    · exact (lt_irrefl q (hlt_idx qT qT hxB (hit _ ((mem_sort (· ≤ ·)).1 (hrl ▸
        List.mem_map.2 ⟨⟨T[q], List.getElem_mem qT⟩, List.mem_attach _ _, rfl⟩))
        ((symm_lt_thetaMap P hrT qT (min'_mem _ _) (min'_mem _ _)).2 (Or.inl hrq))))).elim
    · exact hxB
    · exact absurd ((symm_lt_thetaMap P qT hrT hxB (min'_mem _ _)).2 (Or.inl hqr))
        (not_lt_of_ge hsi)
  · rcases List.mem_map.1 (hrl ▸ (mem_sort (· ≤ ·)).2 hts) with ⟨⟨B, hBT⟩, _, rfl⟩
    rcases List.mem_iff_getElem.1 hBT with ⟨q, hqT, rfl⟩
    refine (symm_lt_thetaMap P hrT hqT hx (min'_mem _ _)).2 <| Or.inl <|
      Nat.lt_of_not_ge fun hqr => hqr.eq_or_lt.elim (fun e => by subst e; exact lt_irrefl _ hlt)
        fun hlt_qr => lt_asymm hlt
          ((symm_lt_thetaMap P hqT hrT (min'_mem _ _) (min'_mem _ _)).2 (Or.inl hlt_qr))

private lemma take_union_theta {n : ℕ} (P : SetPartition n) {i : ℕ}
    (hi : i ≤ (sortedBlocks P).length) : ((thetaBlocks P).take i).foldl (· ∪ ·) ∅ =
      ((sortedBlocks P).take i).foldl (· ∪ ·) ∅ ∪ tMoved (sortedBlocks P) i := by
  let L := sortedBlocks P; let T := thetaBlocks P
  have hlen : T.length = L.length := (length_thetaBlocks P).trans (length_sortedBlocks P).symm
  have hmv {r} (_ : r ≤ i) {x} (hx : x ∈ tMoved L r) :
      ∃ j < i, ∃ hj : j < T.length, x ∈ T[j]'hj := by
    rcases r.eq_zero_or_pos with rfl | hr; · simp [tMoved_zero] at hx
    have hr1 : r - 1 < T.length := hlen ▸ Nat.lt_of_lt_of_le (by omega) hi
    exact ⟨r - 1, by omega, hr1, (getElem_thetaBlocks P (hlen ▸ hr1) hr1).symm ▸
      by rw [Nat.sub_add_cancel hr]; exact mem_union_right _ hx⟩
  ext x; rw [mem_take_union, mem_union, mem_take_union]; refine ⟨fun ⟨j, hji, hjT, hxB⟩ => ?_, ?_⟩
  · rw [getElem_thetaBlocks P (hlen ▸ hjT) hjT] at hxB; rcases mem_union.1 hxB with h1 | h2
    · exact Or.inl ⟨j, hji, hlen ▸ hjT, (mem_sdiff.1 h1).1⟩
    · exact (Nat.succ_le_of_lt hji).eq_or_lt.elim (fun e => Or.inr (e ▸ h2)) fun h =>
        Or.inl ⟨j + 1, h, by omega, tMoved_sub _ (by omega) h2⟩
  · rintro (⟨j, hji, hjL, hxB⟩ | hx2); swap; · exact hmv le_rfl hx2
    exact if hxm : x ∈ tMoved L j then hmv (le_of_lt hji) hxm else ⟨j, hji, hlen ▸ hjL,
      (getElem_thetaBlocks P hjL (hlen ▸ hjL)) ▸ mem_union_left _ (mem_sdiff.2 ⟨hxB, hxm⟩)⟩

/-- Applying `θ⁻¹` after `θ` recovers every separated partition. -/
theorem thetaInvMap_thetaMap {n : ℕ} {P : SetPartition n} (hP : IsSeparatedPartition P) :
    thetaInvMap (thetaMap P) = P := by
  let L := sortedBlocks P; let T := thetaBlocks P
  have hs := sortedBlocks_spec P; have ht := thetaBlocks_spec P
  have hlen : T.length = L.length := (length_thetaBlocks P).trans (length_sortedBlocks P).symm
  have hsplit_eq (i : ℕ) (hi1 : i + 1 < L.length) :
      thetaInvSplit (∅ ∪ (T.take i).foldl (· ∪ ·) ∅) (T[i]'(hlen ▸ by omega)) =
        (L[i] \ tMoved L i, tMoved L (i + 1)) := by
    have hiL : i < L.length := Nat.lt_of_succ_lt hi1; have hiT : i < T.length := hlen ▸ hiL
    let M0 := tMoved L i; let M1 := tMoved L (i + 1)
    have hneT := ht.1 _ (List.getElem_mem hiT); have hT_eq := getElem_thetaBlocks P hiL hiT
    have hspl := invSplit_spec (∅ ∪ (T.take i).foldl (· ∪ ·) ∅) T[i] hneT
    set res := thetaInvSplit (∅ ∪ (T.take i).foldl (· ∪ ·) ∅) T[i]
    have hprev_eq := take_union_theta P (le_of_lt hiL)
    have hmov_eq : res.2 = M1 := by
      suffices h : ∀ k (hk : k < n), (⟨k, hk⟩ ∈ res.2 ↔ ⟨k, hk⟩ ∈ M1) from ext fun b => h b.1 b.2
      intro k hk; induction k using Nat.strong_induction_on with | ind k ih =>
      let b : Fin n := ⟨k, hk⟩; let p := predFin b
      have hb_min (hM : b ∈ M1) : b ≠ T[i].min' hneT := fun e => by
        rw [e, (ht.2.2.2.2 i hiL hiT).2] at hM; exact not_lt_of_ge (min'_le _ _
          (tMoved_sub L hi1 hM)) (min'_lt_pw hs.2.2.1 hiL hi1 (by omega) _ _)
      refine ⟨fun hb1 => ?_, fun hb2 => ?_⟩
      · have hbT : b ∈ T[i] := (hspl.1 ▸ subset_union_right) hb1
        have hb_minT : b ≠ T[i].min' hneT := fun e =>
          disjoint_left.1 hspl.2.1 (by change b ∈ res.1; rw [e]; exact hspl.2.2.1) hb1
        rcases mem_union.1 (hT_eq ▸ hbT) with hbL | hbM; swap; · exact hbM
        have hbin := (hspl.2.2.2 b hbT hb_minT).1 hb1
        have hp_nLi : p ∉ L[i] := fun hm => (isSeparatedPartition_iff_forall_parts.1 hP) L[i]
          (mem_sortedBlocks_iff.1 (List.getElem_mem hiL)) p hm b (mem_sdiff.1 hbL).1
          (by dsimp [p, predFin]; have := hbin.1; omega)
        rcases mem_union.1 hbin.2 with hxp | hp_r1
        · rw [empty_union, hprev_eq] at hxp; rcases mem_union.1 hxp with hm | h
          · rcases Nat.eq_zero_or_pos i with rfl | hi0; { simp at hm }
            exact ((mem_sdiff.1 hbL).2 <| show b ∈ M0 by
              change b ∈ tMoved L i; rw [tMoved_pos hi0 hiL, mem_thetaMoveSet_pred]
              exact ⟨(mem_sdiff.1 hbL).1, ⟨hs.1 _ (List.getElem_mem hiL),
                fun e => hb_minT ((ht.2.2.2.2 i hiL hiT).2 ▸ e)⟩, hbin.1, hm⟩).elim
          · exact (hp_nLi (tMoved_sub L hiL h)).elim
        · exact (disjoint_left.1 hspl.2.1 hp_r1 ((ih p.1 (Nat.sub_lt hbin.1 Nat.one_pos) p.2).2
            ((mem_union.1 (hT_eq ▸ (hspl.1 ▸ subset_union_left) hp_r1)).resolve_left
              fun h => hp_nLi (mem_sdiff.1 h).1))).elim
      · have hbM1 : b ∈ tMoved L (i + 1) := hb2
        rw [tMoved_pos (Nat.zero_lt_succ i) hi1, mem_thetaMoveSet_pred] at hbM1
        refine (hspl.2.2.2 b (hT_eq ▸ mem_union_right _ hb2) (hb_min hb2)).2 ⟨hbM1.2.2.1, ?_⟩
        rcases (mem_take_union L (i + 1) _).1 hbM1.2.2.2 with ⟨j, hj, hjL, hp_Bj⟩
        rcases (by omega : j ≤ i).eq_or_lt with hji | hlt
        · have hp_Li : p ∈ L[i] := getElem_idx hji hjL hiL ▸ hp_Bj
          if hpM0 : p ∈ M0 then
            exact mem_union_left _ (by rw [empty_union, hprev_eq]; exact mem_union_right _ hpM0)
          else exact mem_union_right _ ((mem_union.1 (hspl.1.symm ▸ hT_eq ▸ mem_union_left _
            (mem_sdiff.2 ⟨hp_Li, hpM0⟩))).resolve_right fun hm => disjoint_left.1
            (disj_symm hs.2.1 hiL hi1 (by omega)) hp_Li (tMoved_sub L hi1
              ((ih p.1 (Nat.sub_lt hbM1.2.2.1 Nat.one_pos) p.2).1 hm)))
        · refine mem_union_left _ ?_; rw [empty_union, hprev_eq]
          exact mem_union_left _ ((mem_take_union L i _).2 ⟨j, hlt, lt_trans hlt hiL, hp_Bj⟩)
    exact Prod.ext (by rw [← union_sdiff_cancel_right hspl.2.1, hspl.1, hT_eq, hmov_eq,
      union_sdiff_cancel_right (Disjoint.mono sdiff_subset (tMoved_sub L hi1)
        (disj_symm hs.2.1 hiL hi1 (by omega)))]) hmov_eq
  have hsp := thetaInvBlocks_spec (thetaMap P); rw [rlMinSlashBeforeBlocks_thetaMap hP] at hsp
  refine Finpartition.ext <| parts_thetaInvMap _ ▸ ext fun B => ?_
  rw [List.mem_toFinset, show thetaInvBlocks (thetaMap P) = L from List.ext_getElem
    (hsp.1.trans hlen) fun i hiB hiL => by
      have hiT : i < T.length := hlen ▸ hiL; rw [hsp.2.2.2.2 i hiT hiB]
      rw [show (iPair ∅ T i).1 = L[i] \ tMoved L i from
        if hi1 : i + 1 < L.length then by rw [iPair_split _ _ (hlen ▸ hi1), hsplit_eq i hi1]
        else by rw [iPair_last _ _ (hlen ▸ hi1) hiT]; dsimp only; rw [getElem_thetaBlocks P
          hiL hiT, tMoved_le L (Nat.le_of_not_lt hi1), union_empty],
        show (if 0 < i then (iPair ∅ T (i - 1)).2 else ∅) = tMoved L i from by
          split_ifs with hi0
          · rw [iPair_split _ _ (by omega), hsplit_eq (i - 1) (by omega)]
            simp [Nat.sub_add_cancel hi0]
          · simp [show i = 0 by omega, tMoved_zero], sdiff_union_of_subset (tMoved_sub L hiL)],
    mem_sortedBlocks_iff]

private lemma take_union_inv {n : ℕ} (C : List (Finset (Fin n))) (hne : ∀ B ∈ C, B.Nonempty)
    (hdisj : C.Pairwise Disjoint) {j : ℕ} (hjC : j < C.length) :
    ((thetaInvLoop ∅ C).take j).foldl (· ∪ ·) ∅ =
      (C.take j).foldl (· ∪ ·) ∅ \ (iPair ∅ C (j - 1)).2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0; { simp }
  have hsp := invLoop_spec ∅ C hne hdisj; let L := thetaInvLoop ∅ C
  have hj1 : j - 1 < C.length := Nat.lt_trans (Nat.sub_lt hj0 Nat.one_pos) hjC
  have hnj1 := hne _ (List.getElem_mem hj1); ext x; rw [mem_take_union, mem_sdiff, mem_take_union]
  refine ⟨fun ⟨r, hrj, hrL, hxB⟩ => ?_, fun ⟨⟨r, hrj, hrC, hxB⟩, hnx⟩ => ?_⟩
  · have hrC : r < C.length := hsp.1 ▸ hrL; have hnr := hne _ (List.getElem_mem hrC)
    rw [hsp.2.2.2.2 r hrC hrL] at hxB; rcases mem_union.1 hxB with hx1 | hx2
    · exact ⟨⟨r, hrj, hrC, iPair_fst ∅ C hrC hnr hx1⟩, fun hxm =>
        if e : r = j - 1 then disjoint_left.1 (iPair_disj ∅ C hrC hnr) hx1 (e ▸ hxm)
        else disjoint_left.1 (disj_symm hdisj hrC hj1 e) (iPair_fst ∅ C hrC hnr hx1)
          (iPair_snd ∅ C hj1 hnj1 hxm)⟩
    · split_ifs at hx2 with hr0; swap; { exact (notMem_empty x hx2).elim }
      have hxC := iPair_snd ∅ C (by omega) (hne _ (List.getElem_mem (by omega))) hx2
      exact ⟨⟨r - 1, by omega, by omega, hxC⟩, fun hxm => disjoint_left.1
        (disj_symm hdisj (by omega) hj1 (by omega)) hxC (iPair_snd ∅ C hj1 hnj1 hxm)⟩
  · have hrL : r < L.length := hsp.1 ▸ hrC
    rw [← iPair_union ∅ C hrC (hne _ (List.getElem_mem hrC))] at hxB
    rcases (by omega : r ≤ j - 1).eq_or_lt with rfl | hlt
    · exact ⟨j - 1, by omega, hrL, (hsp.2.2.2.2 (j - 1) hrC hrL).symm ▸
        mem_union_left _ ((mem_union.1 hxB).resolve_right hnx)⟩
    · rcases mem_union.1 hxB with hx1 | hx2
      · exact ⟨r, hrj, hrL, hsp.2.2.2.2 r hrC hrL ▸ mem_union_left _ hx1⟩
      · have hr1L : r + 1 < L.length := hsp.1 ▸ by omega
        exact ⟨r + 1, by omega, hr1L,
          hsp.2.2.2.2 (r + 1) (by omega) hr1L ▸ mem_union_right _ (by simp [hx2])⟩

/-- Applying `θ` after `θ⁻¹` recovers every run-sorted permutation. -/
theorem thetaMap_thetaInvMap {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π) :
    thetaMap (thetaInvMap π) = π := by
  let C := rlMinSlashBeforeBlocks π; let L := thetaInvBlocks π
  have hc := rlMinBlocks_bas π; have hsp := thetaInvBlocks_spec π
  have hbm := invBlocks_sorted hπ; have hcr := rlMinBlocks_rs hπ
  have hrC {k} (hk : k < C.length) : C[k].Nonempty := rlMinBlock_ne π hk
  have hL_eq : sortedBlocks (thetaInvMap π) = L := hbm.2.2
  have hmoved (j : ℕ) (hj : j ≤ C.length) : tMoved (sortedBlocks (thetaInvMap π)) j =
      if 0 < j ∧ j < C.length then (iPair ∅ C (j - 1)).2 else ∅ := by
    by_cases hj0 : 0 < j ∧ j < C.length
    · have hjL : j < L.length := hsp.1 ▸ hj0.2; have hj1 : j - 1 < C.length := by omega
      have hprev : (L.take j).foldl (· ∪ ·) ∅ = (C.take j).foldl (· ∪ ·) ∅ \
          (iPair ∅ C (j - 1)).2 := by
        simpa [L, thetaInvBlocks_def] using take_union_inv C hc.1 hc.2.1 hj0.2
      rw [tMoved_pos hj0.1 (hL_eq ▸ hjL)]
      simp only [hL_eq, hj0.1, hj0.2, and_self, ↓reduceIte]
      have hj_get := hsp.2.2.2.2 j hj0.2 hjL; have hneLj := hsp.2.1 _ (List.getElem_mem hjL)
      have hneCj := hrC hj0.2; have hnp := hrC hj1
      rcases hbm.2.1 j hj0.2 hjL with ⟨hneLj', hneCj', hmj⟩
      ext b; rw [mem_thetaMoveSet_pred, hprev]; constructor
      · rintro ⟨hbL, ⟨_, hb_ne⟩, hpos, hb1⟩; rw [hj_get] at hbL
        rcases mem_union.1 hbL with hbs | hbm'; swap; { simpa [hj0.1] using hbm' }
        exfalso; refine disjoint_left.1 (iPair_disj ∅ C hj0.2 hneCj) hbs ?_
        if hj' : j + 1 < C.length then
          exact (iPair_mem_snd ∅ C hj' hneCj (iPair_fst ∅ C hj0.2 hneCj hbs) fun e =>
            hb_ne (hmj ▸ e)).2 ⟨hpos, by
              rw [empty_union]; exact mem_union_left _ (mem_sdiff.1 hb1).1⟩
        else exact (hb_ne (hmj ▸ last_fst_eq_min' hπ hj0.2 hj' hbs)).elim
      · intro hbm0
        have hbC := iPair_snd ∅ C hj1 hnp hbm0; have hj_rl : j - 1 + 1 < C.length := by omega
        have hb_np : b ≠ C[j - 1].min' hnp := fun e =>
          disjoint_left.1 (iPair_disj ∅ C hj1 hnp) (e ▸ iPair_min ∅ C hj1 hnp) hbm0
        have hlt_b : C[j].min' hneCj' < b :=
          (min'_eq (getElem_idx (by omega) hj_rl hj0.2) (hrC hj_rl) hneCj') ▸
            hcr.2.1 (j - 1) hj_rl b hbC hb_np
        have hbin := (iPair_mem_snd ∅ C hj_rl hnp hbC hb_np).1 hbm0
        refine ⟨hj_get ▸ mem_union_right _ (by simpa [hj0.1]), ⟨hneLj, fun e => lt_irrefl b
          (lt_of_eq_of_lt (e.trans ((min'_eq rfl hneLj hneLj').trans hmj)) hlt_b)⟩, hbin.1,
          mem_sdiff.2 ?_⟩
        rcases mem_union.1 hbin.2 with hp | hs
        · rw [empty_union, mem_take_union] at hp; rcases hp with ⟨r, _, _, hxCr⟩
          exact ⟨(mem_take_union C j _).2 ⟨r, by omega, by omega, hxCr⟩, fun hm => disjoint_left.1
            (disj_symm hc.2.1 (by omega) hj1 (by omega)) hxCr (iPair_snd ∅ C hj1 hnp hm)⟩
        · exact ⟨(mem_take_union C j _).2 ⟨j - 1, by omega, hj1, iPair_fst ∅ C hj1 hnp hs⟩,
            fun hm => disjoint_left.1 (iPair_disj ∅ C hj1 hnp) hs hm⟩
    · exact (Nat.eq_zero_or_pos j).elim (fun h => by simp [h, tMoved_zero]) fun _ => by
        have hjC : C.length ≤ j := by omega
        rw [tMoved_le _ (by rw [hL_eq, hsp.1]; exact hjC)]; simp [not_lt_of_ge hjC]
  have hT_eq_C : thetaBlocks (thetaInvMap π) = C := by
    apply List.ext_getElem (by rw [length_thetaBlocks, ← length_sortedBlocks, hL_eq, hsp.1])
    intro i hiT hiC; have hiL : i < L.length := hsp.1 ▸ hiC
    have hsi : i < (sortedBlocks (thetaInvMap π)).length := hL_eq ▸ hiL
    rw [getElem_thetaBlocks _ hsi hiT, hmoved i (le_of_lt hiC), hmoved (i + 1) hiC,
      getElem_eq hL_eq hsi hiL, hsp.2.2.2.2 i hiC hiL]
    simp only [hiC, and_true, Nat.add_sub_cancel]
    have hdisj_i : Disjoint (iPair ∅ C i).1 (if 0 < i then (iPair ∅ C (i - 1)).2 else ∅) :=
      if hi0 : 0 < i then by
        have hi1C : i - 1 < C.length := by omega
        simpa [hi0] using Disjoint.mono (iPair_fst ∅ C hiC (hrC hiC))
          (iPair_snd ∅ C hi1C (hrC hi1C)) (disj_symm hc.2.1 hiC hi1C (by omega))
      else by simp [hi0]
    rw [show (if 0 < i + 1 ∧ i + 1 < C.length then (iPair ∅ C i).2 else ∅) = (iPair ∅ C i).2
      from by split_ifs with h <;> first | rfl | exact (iPair_snd_nil ∅ C (by omega)).symm,
      union_sdiff_cancel_right hdisj_i, iPair_union ∅ C hiC (hrC hiC)]
  apply Equiv.ext; intro k; rw [thetaMap_apply]
  have hword : thetaWord (thetaInvMap π) = List.ofFn π :=
    (thetaWord_def _).trans (hT_eq_C ▸ fBlocks_rlMinSlash hπ)
  simpa using getElem_eq hword (i := k.1) (by rw [length_thetaWord]; exact k.2) (by simp [k.2])

/-- Explicit equivalence `{P : SetPartition n // IsSeparatedPartition P} ≃
{π : Equiv.Perm (Fin n) // IsRunSorted π}` induced by `θ` and `θ⁻¹`. -/
noncomputable def separatedPartitionEquivRunSorted (n : ℕ) :
    {P : SetPartition n // IsSeparatedPartition P} ≃
      {π : Equiv.Perm (Fin n) // IsRunSorted π} where
  toFun P := ⟨thetaMap P.1, thetaMap_isRunSorted P.1⟩
  invFun π := ⟨thetaInvMap π.1, thetaInvMap_isSeparatedPartition π.2⟩
  left_inv P := Subtype.ext (thetaInvMap_thetaMap P.2)
  right_inv π := Subtype.ext (thetaMap_thetaInvMap π.2)

@[simp] lemma separatedPartitionEquivRunSorted_apply {n : ℕ}
    (P : {P : SetPartition n // IsSeparatedPartition P}) :
    (separatedPartitionEquivRunSorted n P).1 = thetaMap P.1 := by
  simp [separatedPartitionEquivRunSorted]

@[simp] lemma separatedPartitionEquivRunSorted_symm_apply {n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // IsRunSorted π}) :
    ((separatedPartitionEquivRunSorted n).symm π).1 = thetaInvMap π.1 := by
  simp [separatedPartitionEquivRunSorted]

/-- Explicit equivalence preserving block count on separated partitions and right-to-left minima
count on run-sorted permutations. -/
noncomputable def separatedPartitionPartsEquivRunSortedRlMin (n k : ℕ) :
    {P : SetPartition n // IsSeparatedPartition P ∧ #P.parts = k} ≃
      {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = k} where
  toFun P := ⟨thetaMap P.1, thetaMap_isRunSorted P.1, (rlMinCount_thetaMap P.2.1).trans P.2.2⟩
  invFun π := ⟨thetaInvMap π.1, thetaInvMap_isSeparatedPartition π.2.1, by
    rw [← rlMinCount_thetaMap (thetaInvMap_isSeparatedPartition π.2.1),
      thetaMap_thetaInvMap π.2.1, π.2.2]⟩
  left_inv P := Subtype.ext (thetaInvMap_thetaMap P.2.1)
  right_inv π := Subtype.ext (thetaMap_thetaInvMap π.2.1)

@[simp] lemma separatedPartitionPartsEquivRunSortedRlMin_apply {n k : ℕ}
    (P : {P : SetPartition n // IsSeparatedPartition P ∧ #P.parts = k}) :
    (separatedPartitionPartsEquivRunSortedRlMin n k P).1 = thetaMap P.1 := by
  simp [separatedPartitionPartsEquivRunSortedRlMin]

@[simp] lemma separatedPartitionPartsEquivRunSortedRlMin_symm_apply {n k : ℕ}
    (π : {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = k}) :
    ((separatedPartitionPartsEquivRunSortedRlMin n k).symm π).1 = thetaInvMap π.1 := by
  simp [separatedPartitionPartsEquivRunSortedRlMin]

/-! ### Munagi's Shifted Stirling Enumeration -/

private lemma weakLrMaxCount_alphaMap {m : ℕ} {f : Fin m → ℕ} (hf : IsRestrictedGrowth f) :
    weakLrMaxCount (alphaMap f) = lrMaxCount f + 1 := by
  have heq : weakLrMax (alphaMap f) = insert 0 ((lrMax f).image Fin.succ) := by
    ext k; simp only [mem_weakLrMax_iff, mem_insert, mem_image]; cases k using Fin.cases with
    | zero => simp | succ i =>
      simp only [Fin.succ_ne_zero, Fin.succ_inj, exists_eq_right, false_or,
        lrMax_eq_weakLrMax_alphaTail hf, mem_weakLrMax_iff]
      refine ⟨fun h j hj => by simpa using h j.succ (Fin.succ_lt_succ_iff.2 hj), fun h k hk => ?_⟩
      cases k using Fin.cases with | zero => simp | succ j => simpa using h j (by simpa using hk)
  rw [weakLrMaxCount_def, heq, card_insert_of_notMem (by simp),
    card_image_of_injective _ (Fin.succ_injective m), lrMaxCount_def]

private def subEquiv {α β : Type*} {P : α → Prop} {Q : β → Prop} (R₁ : α → Prop)
    (R₂ : β → Prop) (e : {a // P a} ≃ {b // Q b}) (h : ∀ x, R₁ x.1 ↔ R₂ (e x).1) :
    {a // P a ∧ R₁ a} ≃ {b // Q b ∧ R₂ b} :=
  ⟨fun a => ⟨(e ⟨a.1, a.2.1⟩).1, (e ⟨a.1, a.2.1⟩).2, (h ⟨a.1, a.2.1⟩).1 a.2.2⟩,
    fun b => ⟨(e.symm ⟨b.1, b.2.1⟩).1, (e.symm ⟨b.1, b.2.1⟩).2,
      (h _).2 (by simpa [e.apply_symm_apply] using b.2.2)⟩,
    fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩

/-- Munagi's shifted Stirling enumeration: for `1 ≤ k ≤ n`, the number of separated partitions
of `Fin n` into `k` blocks equals `Nat.stirlingSecond (n - 1) (k - 1)`. -/
theorem card_separatedPartition_parts {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fintype.card {P : SetPartition n // IsSeparatedPartition P ∧ #P.parts = k} =
      Nat.stirlingSecond (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hlr (R : SetPartition m) : lrMaxCount (canonicalForm R) = #R.parts := by
    rw [lrMaxCount_def, ← card_blockMins R]; congr 1; ext i; exact mem_lrMax_canonicalForm_iff R i
  have heq4 : {f : Fin m → ℕ // IsRestrictedGrowth f ∧ lrMaxCount f = k - 1} ≃
      {R : SetPartition m // #R.parts = k - 1} :=
    ⟨fun f => ⟨partitionOfWord f.1, (hlr _).symm.trans
        (by rw [canonicalForm_partitionOfWord f.2.1, f.2.2])⟩,
      fun R => ⟨canonicalForm R.1, canonicalForm_isRestrictedGrowth R.1, by rw [hlr, R.2]⟩,
      fun f => Subtype.ext (canonicalForm_partitionOfWord f.2.1),
      fun R => Subtype.ext <| Finpartition.ext_of_part fun a _ => by
        rw [part_partitionOfWord]; ext b; simp only [mem_filter, mem_univ, true_and,
          canonicalForm_eq_iff]
        exact ⟨fun h => h ▸ R.1.mem_part_self.2 (mem_univ b),
          fun hb => R.1.part_eq_of_mem (R.1.part_mem.2 (mem_univ a)) hb⟩⟩
  rw [Fintype.card_congr ((((separatedPartitionPartsEquivRunSortedRlMin (m + 1) k).trans
    (subEquiv (fun Q => rlMinCount (flattenPartition Q) = k) (fun π => rlMinCount π = k)
      (mergingFreeEquivRunSorted (m + 1)) fun _ => by simp).symm).trans
    (subEquiv (fun Q => rlMinCount (flattenPartition Q) = k) (fun g => weakLrMaxCount g = k)
      (mergingFreeEquivMergingFreeRGF (m + 1)) fun _ => by
        simp [rlMinCount_def, weakLrMaxCount_def,
          rlMin_flattenPartition_eq_weakLrMax_canonicalForm])).trans
    ((subEquiv (fun f => lrMaxCount f = k - 1) (fun g => weakLrMaxCount g = k)
      (rgfEquivMergingFreeRGFSucc m) fun f => by
        simp [weakLrMaxCount_alphaMap f.2]; omega).symm.trans heq4)), Fintype.card_subtype]
  simpa using Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin m)) (k - 1)

/-- For `1 ≤ k ≤ n`, the number of run-sorted permutations of `Fin n` with `k` right-to-left
minima equals `Nat.stirlingSecond (n - 1) (k - 1)`. -/
theorem card_runSorted_rlMinCount {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = k} =
      Nat.stirlingSecond (n - 1) (k - 1) := by
  rw [← Fintype.card_congr (separatedPartitionPartsEquivRunSortedRlMin n k),
    card_separatedPartition_parts hk hkn]

end

end Papers.arxiv_2101_07081

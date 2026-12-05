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

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.RestrictedGrowth
public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Partition.Finpartition
import TauCeti.Order.Partition.Finpartition

/-!
# Basic Definitions for Merging-Free Partitions and Run-Sorted Permutations

Core definitions, canonical representations, permutation statistics, and the fundamental
flattening bijection between merging-free set partitions and run-sorted permutations from
Fufa Beyene and Roberto Mantaci, *Merging-Free Partitions and Run-Sorted Permutations*
(`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.SetPartition`: set partitions of `Fin n` via `Finpartition`.
* `Papers.arxiv_2101_07081.blockMins` and `Papers.arxiv_2101_07081.sortedBlocks`: block
  minima and the ordered block representation `B_1 / ... / B_k`.
* `Papers.arxiv_2101_07081.IsMergingFree`: merging-free condition `min(B_{i+1}) < max(B_i)`.
* `Papers.arxiv_2101_07081.canonicalForm` and
  `Papers.arxiv_2101_07081.IsRestrictedGrowth`: canonical encodings and restricted growth
  functions (`RGF`, via `Combinatorics.IsRestrictedGrowth`), with `setPartitionEquivRGF`,
  `setPartitionEquivRestrictedGrowthSeq`, and `canonicalForm_eq_equivRestrictedGrowthSeq`.
* `Papers.arxiv_2101_07081.lrMax` and `Papers.arxiv_2101_07081.weakLrMax`: strict and weak
  left-to-right maxima of integer words, with `mem_lrMax_iff_isRecord`.
* `Papers.arxiv_2101_07081.rlMin`, `Papers.arxiv_2101_07081.runStarts`,
  `Papers.arxiv_2101_07081.runCount`, and `Papers.arxiv_2101_07081.IsRunSorted`: permutation
  statistics (wired to `Equiv.Perm.rminSet`, `Equiv.Perm.rmin`, `Equiv.Perm.IsDescentAt`, and
  `Equiv.Perm.descentCount`) and run-sorted permutations.
* `Papers.arxiv_2101_07081.flattenPartition` and `Papers.arxiv_2101_07081.unflattenPartition`:
  flattening operation and its inverse map on run-sorted permutations.

## Source correspondence

* Section 1.1 (`MFPRSP.tex`, lines 116–164, `arXiv:2101.07081v2`): Definitions 1, 2, 3, 5, 7, 8,
  9, Examples 4, 6, 12, and Remark 10.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-- A set partition of `[n] = {0, ..., n - 1}` represented as a `Finpartition` of `univ`. -/
abbrev SetPartition (n : ℕ) : Type := Finpartition (Finset.univ : Finset (Fin n))

/-- The set of minimum elements of the blocks of a set partition `P` of `Fin n`. -/
def blockMins {n : ℕ} (P : SetPartition n) : Finset (Fin n) :=
  univ.filter fun m => ∀ y ∈ P.part m, m ≤ y

lemma mem_blockMins_iff {n : ℕ} {P : SetPartition n} {m : Fin n} :
    m ∈ blockMins P ↔ ∀ y ∈ P.part m, m ≤ y := by
  simp [blockMins]

lemma partMin_mem_blockMins {n : ℕ} (P : SetPartition n) (i : Fin n) :
    (P.part i).min' (P.part_nonempty.2 (mem_univ i)) ∈ blockMins P := by
  rw [mem_blockMins_iff]
  intro y hy
  have hpart : P.part ((P.part i).min' (P.part_nonempty.2 (mem_univ i))) = P.part i :=
    P.eq_of_mem_parts (P.part_mem.2 (mem_univ _)) (P.part_mem.2 (mem_univ i))
      (P.mem_part_self.2 (mem_univ _)) (min'_mem _ _)
  rw [hpart] at hy
  exact min'_le _ y hy

lemma card_blockMins {n : ℕ} (P : SetPartition n) : #(blockMins P) = #P.parts := by
  rw [← P.card_filter_forall_mem_part_ge]
  congr 1
  ext
  simp [blockMins]

/-- The ordered block representation `B_1 / ... / B_k` of `P`, sorted by block minima. -/
def sortedBlocks {n : ℕ} (P : SetPartition n) : List (Finset (Fin n)) :=
  ((blockMins P).sort (· ≤ ·)).map P.part

lemma length_sortedBlocks {n : ℕ} (P : SetPartition n) :
    (sortedBlocks P).length = #P.parts := by
  simp [sortedBlocks, card_blockMins]

lemma mem_sortedBlocks_iff {n : ℕ} {P : SetPartition n} {B : Finset (Fin n)} :
    B ∈ sortedBlocks P ↔ B ∈ P.parts := by
  simp only [sortedBlocks, List.mem_map, mem_sort]
  constructor
  · rintro ⟨m, _, rfl⟩
    exact P.part_mem.2 (mem_univ m)
  · intro hB
    have hne := P.nonempty_of_mem_parts hB
    refine ⟨B.min' hne, ?_, ?_⟩
    · have hpart : P.part (B.min' hne) = B :=
        P.eq_of_mem_parts (P.part_mem.2 (mem_univ _)) hB
          (P.mem_part_self.2 (mem_univ _)) (min'_mem _ _)
      rw [mem_blockMins_iff, hpart]
      intro y hy
      exact min'_le _ y hy
    · exact P.eq_of_mem_parts (P.part_mem.2 (mem_univ _)) hB
        (P.mem_part_self.2 (mem_univ _)) (min'_mem _ _)

/-- A set partition `P` is merging-free if `max(B_i) > min(B_{i+1})` for consecutive blocks
`B_i, B_{i+1}` in its block representation. -/
def IsMergingFree {n : ℕ} (P : SetPartition n) : Prop :=
  ∀ m₁ ∈ blockMins P, ∀ m₂ ∈ blockMins P, m₁ < m₂ →
    (∀ m ∈ blockMins P, m ≤ m₁ ∨ m₂ ≤ m) →
    m₂ < (P.part m₁).max' (P.part_nonempty.2 (mem_univ m₁))

lemma isMergingFree_iff {n : ℕ} {P : SetPartition n} :
    IsMergingFree P ↔
      ∀ m₁ ∈ blockMins P, ∀ m₂ ∈ blockMins P, m₁ < m₂ →
        (∀ m ∈ blockMins P, m ≤ m₁ ∨ m₂ ≤ m) →
        m₂ < (P.part m₁).max' (P.part_nonempty.2 (mem_univ m₁)) :=
  Iff.rfl

instance instDecidableIsMergingFree {n : ℕ} : DecidablePred (@IsMergingFree n) :=
  fun _ => decidable_of_iff' _ isMergingFree_iff

/-- Canonical form `f_1 ... f_n` of a set partition `P` over `Fin n` (0-indexed block label). -/
def canonicalForm {n : ℕ} (P : SetPartition n) (i : Fin n) : ℕ :=
  #{m ∈ blockMins P | m < (P.part i).min' (P.part_nonempty.2 (mem_univ i))}

lemma canonicalForm_eq_iff {n : ℕ} (P : SetPartition n) (i j : Fin n) :
    canonicalForm P i = canonicalForm P j ↔ P.part i = P.part j := by
  set a := (P.part i).min' (P.part_nonempty.2 (mem_univ i))
  set b := (P.part j).min' (P.part_nonempty.2 (mem_univ j))
  have ha : a ∈ blockMins P := partMin_mem_blockMins P i
  have hb : b ∈ blockMins P := partMin_mem_blockMins P j
  constructor
  · intro h
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : {m ∈ blockMins P | m < a} ⊂ {m ∈ blockMins P | m < b} := by
          rw [ssubset_iff_of_subset (fun x hx => by
            simp only [mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 hlt⟩)]
          refine ⟨a, ?_, ?_⟩
          · simp [ha, hlt]
          · simp
        exact ne_of_lt (card_lt_card hsub) h
      · have hsub : {m ∈ blockMins P | m < b} ⊂ {m ∈ blockMins P | m < a} := by
          rw [ssubset_iff_of_subset (fun x hx => by
            simp only [mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 hgt⟩)]
          refine ⟨b, ?_, ?_⟩
          · simp [hb, hgt]
          · simp
        exact ne_of_gt (card_lt_card hsub) h
    have hai : a ∈ P.part i := min'_mem _ _
    have hbj : b ∈ P.part j := min'_mem _ _
    rw [← hab] at hbj
    exact P.eq_of_mem_parts (P.part_mem.2 (mem_univ i)) (P.part_mem.2 (mem_univ j)) hai hbj
  · intro h
    simp [canonicalForm, h]

/-- A restricted growth function (`RGF`) over `Fin n`, defined via
`Combinatorics.IsRestrictedGrowth`. -/
abbrev IsRestrictedGrowth {n : ℕ} (f : Fin n → ℕ) : Prop :=
  Combinatorics.IsRestrictedGrowth f

lemma isRestrictedGrowth_iff {n : ℕ} {f : Fin n → ℕ} :
    IsRestrictedGrowth f ↔
      (∀ h : 0 < n, f ⟨0, h⟩ = 0) ∧ ∀ i : Fin n, ∀ m < f i, ∃ j < i, f j = m := by
  dsimp [IsRestrictedGrowth]
  rw [Combinatorics.isRestrictedGrowth_def]
  constructor
  · intro hf
    let π : Combinatorics.RestrictedGrowthSeq n := ⟨f, hf⟩
    exact ⟨fun h => π.apply_zero h, fun i _ hm => π.exists_lt_apply_eq_of_lt i hm⟩
  · rintro ⟨_, hprev⟩ i
    cases hfi : f i with
    | zero => simp
    | succ m =>
      obtain ⟨j, hji, hfj⟩ := hprev i m (by omega)
      have hjmem : j ∈ Finset.univ.filter (· < i) := mem_filter.2 ⟨mem_univ j, hji⟩
      exact (Nat.le_of_eq (by omega)).trans (Finset.le_sup (f := fun k => f k + 1) hjmem)

lemma canonicalForm_isRestrictedGrowth {n : ℕ} (P : SetPartition n) :
    IsRestrictedGrowth (canonicalForm P) := by
  rw [isRestrictedGrowth_iff]
  refine ⟨fun hn => ?_, fun i m hm => ?_⟩
  · have h0 : (P.part ⟨0, hn⟩).min' (P.part_nonempty.2 (mem_univ _)) = ⟨0, hn⟩ :=
      le_antisymm (min'_le _ _ (P.mem_part_self.2 (mem_univ _))) (Nat.zero_le _)
    have hemp : {m ∈ blockMins P | m < (⟨0, hn⟩ : Fin n)} = ∅ := by
      ext x
      simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
      intro _
      exact Nat.zero_le _
    simp [canonicalForm, h0, hemp]
  · set F := {x ∈ blockMins P | x < (P.part i).min' (P.part_nonempty.2 (mem_univ i))}
    set S := F.sort (· ≤ ·)
    have hlen : m < S.length := by simpa [S, F, canonicalForm] using hm
    refine ⟨S[m], ?_, ?_⟩
    · have hmem : S[m] ∈ S := List.getElem_mem hlen
      simp only [S, F, mem_sort, mem_filter] at hmem
      exact lt_of_lt_of_le hmem.2 (min'_le _ i (P.mem_part_self.2 (mem_univ i)))
    · have hmem : S[m] ∈ S := List.getElem_mem hlen
      simp only [S, F, mem_sort, mem_filter] at hmem
      have hmin : (P.part S[m]).min' (P.part_nonempty.2 (mem_univ _)) = S[m] := by
        rw [mem_blockMins_iff] at hmem
        exact le_antisymm (min'_le _ _ (P.mem_part_self.2 (mem_univ _)))
          (le_min' _ _ _ fun y hy => hmem.1 y hy)
      have heq_set : {x ∈ blockMins P | x < S[m]} = (S.take m).toFinset := by
        ext x
        simp only [mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨hx1, hx2⟩
          have hxS : x ∈ S := (mem_sort (· ≤ ·)).2 (mem_filter.2 ⟨hx1, lt_trans hx2 hmem.2⟩)
          rcases List.mem_iff_getElem.1 hxS with ⟨r, hr, rfl⟩
          have hrm : r < m := by
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · exact lt_irrefl _ hx2
            · have hle : S[m] ≤ S[r] :=
                (List.pairwise_iff_getElem.1 (F.pairwise_sort (· ≤ ·))) m r hlen hr hgt
              exact not_lt_of_ge hle hx2
          exact List.mem_take_iff_getElem.2 ⟨r, Nat.lt_min.2 ⟨hrm, hr⟩, rfl⟩
        · intro hx
          rcases List.mem_take_iff_getElem.1 hx with ⟨r, hr, rfl⟩
          have hrm : r < m := (Nat.lt_min.1 hr).1
          have hr_lt : r < S.length := (Nat.lt_min.1 hr).2
          have hrS : S[r] ∈ S := List.getElem_mem hr_lt
          simp only [S, F, mem_sort, mem_filter] at hrS
          refine ⟨hrS.1, ?_⟩
          have hlt : S[r] ≠ S[m] := fun h => by
            have hinj := (List.nodup_iff_injective_getElem.1 (sort_nodup F (· ≤ ·)))
              (a₁ := ⟨r, hr_lt⟩) (a₂ := ⟨m, hlen⟩) h
            have hreq : r = m := congrArg Fin.val hinj
            omega
          exact lt_of_le_of_ne
            ((List.pairwise_iff_getElem.1 (F.pairwise_sort (· ≤ ·))) r m hr_lt hlen hrm) hlt
      simp only [canonicalForm, hmin, heq_set]
      rw [List.toFinset_card_of_nodup ((sort_nodup F (· ≤ ·)).take), List.length_take,
        Nat.min_eq_left (le_of_lt hlen)]

/-- Build a `SetPartition n` from any function `f : Fin n → ℕ` by taking its fibers. -/
def partitionOfWord {n : ℕ} (f : Fin n → ℕ) : SetPartition n :=
  Finpartition.ofExistsUnique
    ((univ.image f).image fun c => univ.filter fun i => f i = c)
    (fun _ _ => subset_univ _)
    (fun a _ => by
      refine ⟨univ.filter fun i => f i = f a, ⟨?_, ?_⟩, ?_⟩
      · exact mem_image.2 ⟨f a, mem_image_of_mem f (mem_univ a), rfl⟩
      · simp
      · rintro B ⟨hB, haB⟩
        rcases mem_image.1 hB with ⟨c, _, rfl⟩
        simp only [mem_filter, mem_univ, true_and] at haB
        subst haB
        rfl)
    (by
      intro hB
      rcases mem_image.1 hB with ⟨c, hc, hceq⟩
      rcases mem_image.1 hc with ⟨a, _, rfl⟩
      exact nonempty_iff_ne_empty.1 ⟨a, by simp⟩ hceq)

lemma part_partitionOfWord {n : ℕ} (f : Fin n → ℕ) (a : Fin n) :
    (partitionOfWord f).part a = univ.filter fun i => f i = f a := by
  apply (partitionOfWord f).eq_of_mem_parts ((partitionOfWord f).part_mem.2 (mem_univ a))
  · exact mem_image.2 ⟨f a, mem_image_of_mem f (mem_univ a), rfl⟩
  · exact (partitionOfWord f).mem_part_self.2 (mem_univ a)
  · simp

lemma canonicalForm_partitionOfWord {n : ℕ} {f : Fin n → ℕ} (hf : IsRestrictedGrowth f) :
    canonicalForm (partitionOfWord f) = f := by
  have hstep := (isRestrictedGrowth_iff.1 hf).2
  ext i
  set P := partitionOfWord f
  have hpart : ∀ x, P.part x = univ.filter fun y => f y = f x := part_partitionOfWord f
  have hmin_eq : ∀ x, (P.part x).min' (P.part_nonempty.2 (mem_univ x)) =
      (univ.filter fun y => f y = f x).min' ⟨x, by simp⟩ := by
    intro x
    simp [P, hpart]
  have hblockMins_eq : blockMins P =
      univ.filter fun m => ∀ j < m, f j ≠ f m := by
    ext m
    simp only [mem_blockMins_iff, hpart, mem_filter, mem_univ, true_and]
    constructor
    · intro h j hjm hfj
      exact not_le_of_gt hjm (h j hfj)
    · intro h y hfy
      by_contra hlt
      push Not at hlt
      exact h y hlt hfy
  have hmap_bij : {m ∈ blockMins P | m < (P.part i).min' (P.part_nonempty.2 (mem_univ i))}.image f =
      Finset.range (f i) := by
    ext v
    simp only [mem_image, mem_filter, hblockMins_eq, hmin_eq, mem_range]
    constructor
    · rintro ⟨m, ⟨⟨_, hm_first⟩, hm_lt⟩, rfl⟩
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hle : (univ.filter fun y => f y = f i).min' ⟨i, by simp⟩ ≤ m :=
          min'_le _ m (by simp [heq])
        exact not_lt_of_ge hle hm_lt
      · rcases hstep m (f i) hgt with ⟨j, hjm, hfj⟩
        have hle : (univ.filter fun y => f y = f i).min' ⟨i, by simp⟩ ≤ j :=
          min'_le _ j (by simp [hfj])
        exact not_lt_of_ge (le_trans hle (le_of_lt hjm)) hm_lt
    · intro hv
      set S := univ.filter fun y => f y = v
      have hSne : S.Nonempty := by
        rcases hstep i v hv with ⟨j, _, hfj⟩
        exact ⟨j, by simp [S, hfj]⟩
      have hmin_val : f (S.min' hSne) = v := (mem_filter.1 (min'_mem S hSne)).2
      refine ⟨S.min' hSne, ⟨⟨mem_univ _, ?_⟩, ?_⟩, hmin_val⟩
      · intro j hjm hfj
        have hjS : j ∈ S := by simp [S, hfj, hmin_val]
        exact not_lt_of_ge (min'_le _ j hjS) hjm
      · refine (lt_min'_iff _ _).2 fun y hy => ?_
        simp only [mem_filter, mem_univ, true_and] at hy
        by_contra hge
        push Not at hge
        have hne : y ≠ S.min' hSne := by
          intro heq
          rw [heq, hmin_val] at hy
          exact ne_of_lt hv hy
        have hlt : y < S.min' hSne := lt_of_le_of_ne hge hne
        have hvy : v < f y := by rw [hy]; exact hv
        rcases hstep y v hvy with ⟨w, hwy, hfw⟩
        have hwS : w ∈ S := by simp [S, hfw]
        exact not_lt_of_ge (min'_le _ w hwS) (lt_trans hwy hlt)
  have hinj : Set.InjOn f ({m ∈ blockMins P |
      m < (P.part i).min' (P.part_nonempty.2 (mem_univ i))} : Finset (Fin n)) := by
    intro m₁ hm₁ m₂ hm₂ hfeq
    rw [mem_coe, mem_filter] at hm₁ hm₂
    have hm₁' := hm₁.1
    have hm₂' := hm₂.1
    rw [hblockMins_eq, mem_filter] at hm₁' hm₂'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm₂'.2 m₁ hlt hfeq
    · exact hm₁'.2 m₂ hgt hfeq.symm
  rw [canonicalForm, ← card_image_of_injOn hinj, hmap_bij, card_range]

/-- Bijection between set partitions of `Fin n` and restricted growth functions over `Fin n`. -/
def setPartitionEquivRGF (n : ℕ) :
    SetPartition n ≃ {f : Fin n → ℕ // IsRestrictedGrowth f} where
  toFun P := ⟨canonicalForm P, canonicalForm_isRestrictedGrowth P⟩
  invFun f := partitionOfWord f.1
  left_inv P := by
    refine Finpartition.ext_of_part (P := partitionOfWord (canonicalForm P)) (Q := P) ?_
    intro a _
    rw [part_partitionOfWord]
    ext b
    simp only [mem_filter, mem_univ, true_and, canonicalForm_eq_iff]
    constructor
    · intro h
      rw [← h]
      exact P.mem_part_self.2 (mem_univ b)
    · intro hb
      exact P.eq_of_mem_parts (P.part_mem.2 (mem_univ b)) (P.part_mem.2 (mem_univ a))
        (P.mem_part_self.2 (mem_univ b)) hb
  right_inv f := Subtype.ext (canonicalForm_partitionOfWord f.2)

/-- Canonical equivalence between set partitions of `Fin n` and
`Combinatorics.RestrictedGrowthSeq n`. -/
@[expose] noncomputable def setPartitionEquivRestrictedGrowthSeq (n : ℕ) :
    SetPartition n ≃ Combinatorics.RestrictedGrowthSeq n :=
  Finpartition.equivRestrictedGrowthSeq n

lemma setPartitionEquivRestrictedGrowthSeq_def (n : ℕ) :
    setPartitionEquivRestrictedGrowthSeq n = Finpartition.equivRestrictedGrowthSeq n :=
  rfl

@[simp]
lemma setPartitionEquivRestrictedGrowthSeq_apply (n : ℕ) (P : SetPartition n) :
    setPartitionEquivRestrictedGrowthSeq n P = Finpartition.equivRestrictedGrowthSeq n P :=
  rfl

@[simp]
lemma setPartitionEquivRestrictedGrowthSeq_symm_apply (n : ℕ)
    (π : Combinatorics.RestrictedGrowthSeq n) :
    (setPartitionEquivRestrictedGrowthSeq n).symm π =
      (Finpartition.equivRestrictedGrowthSeq n).symm π :=
  rfl

/-- `canonicalForm P` agrees pointwise with `Finpartition.equivRestrictedGrowthSeq n P`. -/
theorem canonicalForm_eq_equivRestrictedGrowthSeq {n : ℕ} (P : SetPartition n) (i : Fin n) :
    canonicalForm P i = (Finpartition.equivRestrictedGrowthSeq n P) i := by
  rw [canonicalForm, Finpartition.equivRestrictedGrowthSeq_apply_apply]
  have hPi : (P.part i).Nonempty := P.part_nonempty.2 (mem_univ i)
  refine Finset.card_bij (fun m _ => P.part m) ?_ ?_ ?_
  · intro m hm
    rw [mem_filter] at hm
    rcases hm with ⟨hm_min, hm_lt⟩
    refine mem_filter.2 ⟨P.part_mem.2 (mem_univ m), ?_⟩
    have hm_ne : (P.part m).Nonempty := P.part_nonempty.2 (mem_univ m)
    have hm_eq : (P.part m).min' hm_ne = m :=
      le_antisymm (min'_le _ m (P.mem_part_self.2 (mem_univ m)))
        (le_min' _ _ _ fun y hy => (mem_blockMins_iff.1 hm_min) y hy)
    rw [← Finset.coe_min' hm_ne, ← Finset.coe_min' hPi, hm_eq]
    exact WithTop.coe_lt_coe.2 hm_lt
  · intro m₁ hm₁ m₂ hm₂ hpart
    rw [mem_filter] at hm₁ hm₂
    exact le_antisymm
      ((mem_blockMins_iff.1 hm₁.1) m₂ (hpart ▸ P.mem_part_self.2 (mem_univ m₂)))
      ((mem_blockMins_iff.1 hm₂.1) m₁ (hpart.symm ▸ P.mem_part_self.2 (mem_univ m₁)))
  · intro B hB
    rw [mem_filter] at hB
    rcases hB with ⟨hBP, hBlt⟩
    have hBne : B.Nonempty := P.nonempty_of_mem_parts hBP
    set m := B.min' hBne
    have hpart_m : P.part m = B :=
      P.eq_of_mem_parts (P.part_mem.2 (mem_univ m)) hBP
        (P.mem_part_self.2 (mem_univ m)) (B.min'_mem hBne)
    refine ⟨m, mem_filter.2 ⟨mem_blockMins_iff.2 fun y hy => ?_, ?_⟩, hpart_m⟩
    · rw [hpart_m] at hy
      exact B.min'_le y hy
    · rw [← Finset.coe_min' hBne, ← Finset.coe_min' hPi] at hBlt
      exact WithTop.coe_lt_coe.1 hBlt

/-- Strict left-to-right maxima indices of a word `f : Fin n → ℕ`. -/
def lrMax {n : ℕ} (f : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun i => ∀ j < i, f j < f i

/-- Weak left-to-right maxima indices of a word `f : Fin n → ℕ`. -/
def weakLrMax {n : ℕ} (f : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun i => ∀ j < i, f j ≤ f i

/-- Number of strict left-to-right maxima of `f`. -/
def lrMaxCount {n : ℕ} (f : Fin n → ℕ) : ℕ := #(lrMax f)

/-- Number of weak left-to-right maxima of `f`. -/
def weakLrMaxCount {n : ℕ} (f : Fin n → ℕ) : ℕ := #(weakLrMax f)

lemma mem_lrMax_iff {n : ℕ} {f : Fin n → ℕ} {i : Fin n} :
    i ∈ lrMax f ↔ ∀ j < i, f j < f i := by
  simp [lrMax]

/-- Strict left-to-right maxima of `π : Combinatorics.RestrictedGrowthSeq n` coincide with
`π.IsRecord`. -/
theorem mem_lrMax_iff_isRecord {n : ℕ} (π : Combinatorics.RestrictedGrowthSeq n) (i : Fin n) :
    i ∈ lrMax (π : Fin n → ℕ) ↔ π.IsRecord i := by
  rw [mem_lrMax_iff, Combinatorics.RestrictedGrowthSeq.isRecord_def]

lemma mem_weakLrMax_iff {n : ℕ} {f : Fin n → ℕ} {i : Fin n} :
    i ∈ weakLrMax f ↔ ∀ j < i, f j ≤ f i := by
  simp [weakLrMax]

lemma lrMax_subset_weakLrMax {n : ℕ} (f : Fin n → ℕ) : lrMax f ⊆ weakLrMax f := by
  intro i hi
  rw [mem_weakLrMax_iff]
  rw [mem_lrMax_iff] at hi
  exact fun j hj => le_of_lt (hi j hj)

/-- Right-to-left minima values of a permutation `π : Equiv.Perm (Fin n)`. -/
@[expose] def rlMin {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  π.rminSet.image π

/-- Number of right-to-left minima of `π`. -/
def rlMinCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := #(rlMin π)

lemma rlMin_eq_image_rminSet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rlMin π = π.rminSet.image π :=
  rfl

lemma rlMin_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rlMin π = (univ.filter fun i => ∀ j, i < j → π i < π j).image π := by
  rw [rlMin_eq_image_rminSet, Equiv.Perm.rminSet_def]
  simp only [Equiv.Perm.isRightToLeftMinAt_iff]

lemma mem_rlMin_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {x : Fin n} :
    x ∈ rlMin π ↔ ∀ j, π.symm x < j → x < π j := by
  simp only [rlMin_def, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩ j hj
    rw [Equiv.symm_apply_apply] at hj
    exact hi j hj
  · intro h
    refine ⟨π.symm x, ?_, π.apply_symm_apply x⟩
    intro j hj
    rw [π.apply_symm_apply]
    exact h j hj

/-- The number of right-to-left minima `rlMinCount π` equals `π.rmin`. -/
theorem rlMinCount_eq_rmin {n : ℕ} (π : Equiv.Perm (Fin n)) : rlMinCount π = π.rmin := by
  rw [rlMinCount, rlMin_eq_image_rminSet, card_image_of_injective _ π.injective,
    Equiv.Perm.rmin_def]

/-- Starting positions of maximal increasing runs of `π : Equiv.Perm (Fin n)`. -/
def runStarts {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∀ h : 0 < i.1, π ⟨i.1 - 1, by omega⟩ > π i

/-- Number of maximal increasing runs of `π : Equiv.Perm (Fin n)`. -/
def runCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := #(runStarts π)

lemma mem_runStarts_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ runStarts π ↔ ∀ h : 0 < i.1, π ⟨i.1 - 1, by omega⟩ > π i := by
  simp [runStarts]

/-- Run starts of `π` are index `0` together with positions immediately following a descent. -/
theorem mem_runStarts_iff_isDescentAt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ runStarts π ↔ i.1 = 0 ∨ ∃ hi : 0 < i.1, π.IsDescentAt ⟨i.1 - 1, by omega⟩ := by
  rw [mem_runStarts_iff]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simp [hi0]
  · simp only [Equiv.Perm.isDescentAt_iff]
    constructor
    · intro h
      refine Or.inr ⟨hipos, ⟨by omega, ?_⟩⟩
      have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [heq]
      exact h hipos
    · rintro (h0 | ⟨_, hlt, hdesc⟩) _
      · omega
      · have heq : (⟨i.1 - 1 + 1, hlt⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [heq] at hdesc
        exact hdesc

/-- For `0 < n`, the number of maximal increasing runs equals `π.descentCount + 1`. -/
theorem runCount_eq_descentCount_add_one {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    runCount π = π.descentCount + 1 := by
  have hz : (⟨0, hn⟩ : Fin n) ∈ runStarts π :=
    (mem_runStarts_iff_isDescentAt π ⟨0, hn⟩).2 (Or.inl rfl)
  have hbij : #(π.descentSet) = #((runStarts π).erase ⟨0, hn⟩) := by
    refine Finset.card_bij (fun j _ => ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hlt, _⟩ := (Equiv.Perm.isDescentAt_iff π j).1
        ((Equiv.Perm.mem_descentSet_iff π j).1 hj)
      have hmod : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt hlt
      refine mem_erase.2 ⟨fun heq => ?_, (mem_runStarts_iff_isDescentAt π _).2 (Or.inr ⟨?_, ?_⟩)⟩
      · have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      · dsimp
        omega
      · have hpred : (⟨(j.1 + 1) % n - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [hpred]
        exact (Equiv.Perm.mem_descentSet_iff π j).1 hj
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨hlt₁, _⟩ := (Equiv.Perm.isDescentAt_iff π j₁).1
        ((Equiv.Perm.mem_descentSet_iff π j₁).1 hj₁)
      obtain ⟨hlt₂, _⟩ := (Equiv.Perm.isDescentAt_iff π j₂).1
        ((Equiv.Perm.mem_descentSet_iff π j₂).1 hj₂)
      have hval := congrArg Fin.val heq
      dsimp at hval
      rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
      exact Fin.ext (by omega)
    · intro k hk
      rcases mem_erase.1 hk with ⟨hkz, hk_run⟩
      have hkpos : 0 < k.1 := by
        by_contra hle
        exact hkz (Fin.ext (by dsimp; omega))
      rcases (mem_runStarts_iff_isDescentAt π k).1 hk_run with hk0 | ⟨_, hdesc⟩
      · omega
      · refine ⟨⟨k.1 - 1, by omega⟩, (Equiv.Perm.mem_descentSet_iff π _).2 hdesc, ?_⟩
        exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  rw [runCount, ← card_erase_add_one hz, ← hbij, Equiv.Perm.descentCount_def]

/-- A permutation `π : Equiv.Perm (Fin n)` is run-sorted if the minima of its runs
(which occur at the start of each run) are strictly increasing. -/
def IsRunSorted {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i ∈ runStarts π, ∀ j ∈ runStarts π, i < j → π i < π j

lemma isRunSorted_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    IsRunSorted π ↔ ∀ i ∈ runStarts π, ∀ j ∈ runStarts π, i < j → π i < π j :=
  Iff.rfl

instance instDecidableIsRunSorted {n : ℕ} : DecidablePred (@IsRunSorted n) :=
  fun _ => decidable_of_iff' _ isRunSorted_iff

/-- Flattening word of a set partition `P` obtained by sorting each block in increasing order
and concatenating the sorted blocks in increasing order of their minima. -/
def flattenWord {n : ℕ} (P : SetPartition n) : List (Fin n) :=
  ((sortedBlocks P).map fun B => B.sort (· ≤ ·)).flatten

lemma length_flattenWord {n : ℕ} (P : SetPartition n) : (flattenWord P).length = n := by
  have hsum : ∑ B ∈ blockMins P, #(P.part B) = n := by
    have hbij : (blockMins P).image P.part = P.parts := by
      ext B
      simp only [mem_image]
      constructor
      · rintro ⟨m, _, rfl⟩
        exact P.part_mem.2 (mem_univ m)
      · intro hB
        rcases mem_sortedBlocks_iff.2 hB |> fun h => by
          simpa [sortedBlocks] using h with ⟨m, hm, rfl⟩
        exact ⟨m, hm, rfl⟩
    have hinj : Set.InjOn P.part (blockMins P) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [mem_coe, mem_blockMins_iff] at hm₁ hm₂
      exact le_antisymm (hm₁ m₂ (heq ▸ P.mem_part_self.2 (mem_univ m₂)))
        (hm₂ m₁ (heq.symm ▸ P.mem_part_self.2 (mem_univ m₁)))
    calc ∑ B ∈ blockMins P, #(P.part B)
        = ∑ B ∈ (blockMins P).image P.part, #B := (sum_image hinj).symm
      _ = ∑ B ∈ P.parts, #B := by rw [hbij]
      _ = #(P.parts.biUnion id) :=
          (card_biUnion (fun _ h₁ _ h₂ hne => P.disjoint h₁ h₂ hne)).symm
      _ = #(univ : Finset (Fin n)) := by rw [P.biUnion_parts]
      _ = n := by simp
  have hsort_sum :
      (((blockMins P).sort (· ≤ ·)).map fun m => #(P.part m)).sum =
        ∑ B ∈ blockMins P, #(P.part B) := by
    rw [← List.sum_toFinset _ (sort_nodup (blockMins P) (· ≤ ·))]
    congr 1
    ext x
    simp
  simp only [flattenWord, sortedBlocks, List.map_map, List.length_flatten,
    Function.comp_def, length_sort]
  rw [hsort_sum, hsum]

lemma nodup_flattenWord {n : ℕ} (P : SetPartition n) : (flattenWord P).Nodup := by
  simp only [flattenWord, sortedBlocks, List.map_map, Function.comp_def]
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    rcases List.mem_map.1 hl with ⟨m, _, rfl⟩
    exact sort_nodup _ (· ≤ ·)
  · rw [List.pairwise_map]
    refine (sort_nodup (blockMins P) (· ≤ ·)).imp_of_mem ?_
    intro m₁ m₂ hm₁ hm₂ hne
    rw [List.disjoint_iff_ne]
    intro x hx y hy hxy
    simp only [mem_sort] at hx hy hm₁ hm₂
    subst hxy
    have hpart : P.part m₁ = P.part m₂ :=
      P.eq_of_mem_parts (P.part_mem.2 (mem_univ m₁)) (P.part_mem.2 (mem_univ m₂)) hx hy
    rw [mem_blockMins_iff] at hm₁ hm₂
    exact hne (le_antisymm (hm₁ m₂ (hpart ▸ P.mem_part_self.2 (mem_univ m₂)))
      (hm₂ m₁ (hpart.symm ▸ P.mem_part_self.2 (mem_univ m₁))))

/-- Flattening a set partition `P` of `Fin n` to a permutation `Equiv.Perm (Fin n)`. -/
noncomputable def flattenPartition {n : ℕ} (P : SetPartition n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => (flattenWord P)[i.1]'(by rw [length_flattenWord]; exact i.2))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j h => ?_, rfl⟩
      have h1 := (List.nodup_iff_injective_getElem.1 (nodup_flattenWord P))
        (a₁ := ⟨i.1, by rw [length_flattenWord]; exact i.2⟩)
        (a₂ := ⟨j.1, by rw [length_flattenWord]; exact j.2⟩) h
      exact Fin.ext (Fin.mk.inj h1))

lemma flattenPartition_apply {n : ℕ} (P : SetPartition n) (i : Fin n) :
    flattenPartition P i = (flattenWord P)[i.1]'(by rw [length_flattenWord]; exact i.2) := by
  simp [flattenPartition]

/-- Inverse of `flattenPartition` on a run-sorted permutation `π`: splits `π` at `runStarts π`
into blocks. -/
def unflattenBlocks {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  (runStarts π).image fun s =>
    univ.filter fun x =>
      ∃ i : Fin n, π i = x ∧ s ≤ i ∧ ∀ t ∈ runStarts π, s < t → i < t

/-- Reconstruct a merging-free set partition from a run-sorted permutation `π`. -/
def unflattenPartition {n : ℕ} (π : Equiv.Perm (Fin n)) : SetPartition n :=
  Finpartition.ofExistsUnique
    (unflattenBlocks π)
    (fun _ _ => subset_univ _)
    (fun a _ => by
      set pos := π.symm a
      set S := {s ∈ runStarts π | s ≤ pos}
      have hSne : S.Nonempty := by
        refine ⟨⟨0, pos.pos⟩, ?_⟩
        simp only [S, mem_filter, mem_runStarts_iff]
        exact ⟨fun h => (Nat.not_lt_zero _ h).elim, Nat.zero_le _⟩
      set s₀ := S.max' hSne
      have hs₀_mem : s₀ ∈ S := max'_mem S hSne
      simp only [S, mem_filter] at hs₀_mem
      refine ⟨univ.filter fun x =>
          ∃ i : Fin n, π i = x ∧ s₀ ≤ i ∧ ∀ t ∈ runStarts π, s₀ < t → i < t,
        ⟨mem_image.2 ⟨s₀, hs₀_mem.1, rfl⟩, ?_⟩, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        refine ⟨pos, π.apply_symm_apply a, hs₀_mem.2, fun t ht hst => ?_⟩
        by_contra hge
        push Not at hge
        have htS : t ∈ S := by simp [S, ht, hge]
        exact not_lt_of_ge (le_max' S t htS) hst
      · rintro B ⟨hB, haB⟩
        rcases mem_image.1 hB with ⟨s, hs, rfl⟩
        simp only [mem_filter, mem_univ, true_and] at haB
        rcases haB with ⟨i, hpi, hsi, hit⟩
        have hipos : i = pos := π.injective (hpi.trans (π.apply_symm_apply a).symm)
        subst hipos
        have hss₀ : s = s₀ := by
          apply le_antisymm
          · exact le_max' S s (by simp [S, hs, hsi])
          · by_contra hlt
            push Not at hlt
            exact not_lt_of_ge hs₀_mem.2 (hit s₀ hs₀_mem.1 hlt)
        subst hss₀
        rfl)
    (by
      intro hB
      rcases mem_image.1 hB with ⟨s, _, hseq⟩
      refine nonempty_iff_ne_empty.1 ⟨π s, ?_⟩ hseq
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨s, rfl, le_rfl, fun _ _ hst => hst⟩)

lemma blockMins_def {n : ℕ} (P : SetPartition n) :
    blockMins P = univ.filter fun m => ∀ y ∈ P.part m, m ≤ y := by
  rw [blockMins]

lemma sortedBlocks_def {n : ℕ} (P : SetPartition n) :
    sortedBlocks P = ((blockMins P).sort (· ≤ ·)).map P.part := by
  rw [sortedBlocks]

lemma canonicalForm_def {n : ℕ} (P : SetPartition n) (i : Fin n) :
    canonicalForm P i =
      #{m ∈ blockMins P | m < (P.part i).min' (P.part_nonempty.2 (mem_univ i))} := by
  rw [canonicalForm]

lemma lrMax_def {n : ℕ} (f : Fin n → ℕ) :
    lrMax f = univ.filter fun i => ∀ j < i, f j < f i := by
  rw [lrMax]

lemma weakLrMax_def {n : ℕ} (f : Fin n → ℕ) :
    weakLrMax f = univ.filter fun i => ∀ j < i, f j ≤ f i := by
  rw [weakLrMax]

lemma lrMaxCount_def {n : ℕ} (f : Fin n → ℕ) : lrMaxCount f = #(lrMax f) := by
  rw [lrMaxCount]

lemma weakLrMaxCount_def {n : ℕ} (f : Fin n → ℕ) : weakLrMaxCount f = #(weakLrMax f) := by
  rw [weakLrMaxCount]

lemma rlMinCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) : rlMinCount π = #(rlMin π) := by
  rw [rlMinCount]

lemma runStarts_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    runStarts π = univ.filter fun i => ∀ h : 0 < i.1, π ⟨i.1 - 1, by omega⟩ > π i := by
  rw [runStarts]

lemma runCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) : runCount π = #(runStarts π) := by
  rw [runCount]

lemma flattenWord_def {n : ℕ} (P : SetPartition n) :
    flattenWord P = ((sortedBlocks P).map fun B => B.sort (· ≤ ·)).flatten := by
  rw [flattenWord]

lemma unflattenBlocks_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    unflattenBlocks π = (runStarts π).image fun s =>
      univ.filter fun x => ∃ i : Fin n, π i = x ∧ s ≤ i ∧ ∀ t ∈ runStarts π, s < t → i < t := by
  rw [unflattenBlocks]

lemma unflattenPartition_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    unflattenPartition π = Finpartition.ofExistsUnique
      (unflattenBlocks π)
      (fun _ _ => subset_univ _)
      (fun a _ => by
        set pos := π.symm a
        set S := {s ∈ runStarts π | s ≤ pos}
        have hSne : S.Nonempty := by
          refine ⟨⟨0, pos.pos⟩, ?_⟩
          simp only [S, mem_filter, mem_runStarts_iff]
          exact ⟨fun h => (Nat.not_lt_zero _ h).elim, Nat.zero_le _⟩
        set s₀ := S.max' hSne
        have hs₀_mem : s₀ ∈ S := max'_mem S hSne
        simp only [S, mem_filter] at hs₀_mem
        refine ⟨univ.filter fun x =>
            ∃ i : Fin n, π i = x ∧ s₀ ≤ i ∧ ∀ t ∈ runStarts π, s₀ < t → i < t,
          ⟨mem_image.2 ⟨s₀, hs₀_mem.1, rfl⟩, ?_⟩, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨pos, π.apply_symm_apply a, hs₀_mem.2, fun t ht hst => ?_⟩
          by_contra hge
          push Not at hge
          have htS : t ∈ S := by simp [S, ht, hge]
          exact not_lt_of_ge (le_max' S t htS) hst
        · rintro B ⟨hB, haB⟩
          rcases mem_image.1 hB with ⟨s, hs, rfl⟩
          simp only [mem_filter, mem_univ, true_and] at haB
          rcases haB with ⟨i, hpi, hsi, hit⟩
          have hipos : i = pos := π.injective (hpi.trans (π.apply_symm_apply a).symm)
          subst hipos
          have hss₀ : s = s₀ := by
            apply le_antisymm
            · exact le_max' S s (by simp [S, hs, hsi])
            · by_contra hlt
              push Not at hlt
              exact not_lt_of_ge hs₀_mem.2 (hit s₀ hs₀_mem.1 hlt)
          subst hss₀
          rfl)
      (by
        intro hB
        rcases mem_image.1 hB with ⟨s, _, hseq⟩
        refine nonempty_iff_ne_empty.1 ⟨π s, ?_⟩ hseq
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨s, rfl, le_rfl, fun _ _ hst => hst⟩) := by
  rw [unflattenPartition]

end

end Papers.arxiv_2101_07081

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SymmetricPowerMoments
public import PaperLib.LinearAlgebra.SymmetricPower.CycleIndex
public import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Nat.Factorial.NatCast

/-!
# Ordered Partitions and Spherical Rayleigh Moment Formula (`arXiv:2106.03810v1`)

This module defines the zero-padded ordered-partition sets $S^k_l$, their centralizer weights
$z_\beta$, and the explicit equivalence with integer partitions `k.Partition`, and derives the
ordered-partition cycle-index formulas for symmetric tensor power traces and complex spherical
Rayleigh moments under standard Lean axioms.

## Main declarations

- `orderedPartitionFinset`, `orderedPartitionFinset_def`, `mem_orderedPartitionFinset`: finite
  set $S^k_l$ of nonincreasing `k`-tuples summing to `k` with `l` positive entries.
- `orderedPartitionCentralizer`, `orderedPartitionCentralizer_def`,
  `orderedPartitionCentralizer_pos`, `orderedPartitionCentralizer_dvd_factorial`: centralizer
  weight $z_\beta$ of an ordered partition tuple.
- `partitionEquivSigmaOrderedPartition`,
  `orderedPartitionCentralizer_partitionEquivSigmaOrderedPartition`,
  `prod_nonzero_partitionEquivSigmaOrderedPartition`, `prod_filter_ne_zero_eq_prod_lt`:
  weight-preserving equivalence between `k.Partition` and $\Sigma_l S^k_l$.
- `trace_symm_eq_sum_orderedPartition`: ordered-partition cycle-index trace formula for
  symmetric tensor powers.
- `integral_complexSphere_rayleigh_pow_eq_sum_orderedPartition`: spherical Rayleigh moment
  formula on `MeasureTheory.complexSphereMeasure n`.

## Source correspondence

Corresponds to Eq. (1.1) in `main.tex`
(`arXiv:2106.03810v1`, line 83).

## Formalization Notes

None in these declarations; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2106_03810

/-! ### Zero-Padded Ordered Partitions `S^k_l` and Centralizer Weights -/

section OrderedPartitions

/-- The finite set `S^k_l` of nonincreasing `k`-tuples `β : Fin k → ℕ` summing to `k` whose first
`l` entries are nonzero and remaining entries vanish. -/
@[expose] def orderedPartitionFinset (k l : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter fun β ↦
    Antitone β ∧ (∑ i : Fin k, β i = k) ∧
      (∀ i : Fin k, i.val < l → β i ≠ 0) ∧ (∀ i : Fin k, l ≤ i.val → β i = 0)

/-- Definitional expansion of `orderedPartitionFinset`. -/
theorem orderedPartitionFinset_def (k l : ℕ) :
    orderedPartitionFinset k l =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter fun β ↦
        Antitone β ∧ (∑ i : Fin k, β i = k) ∧
          (∀ i : Fin k, i.val < l → β i ≠ 0) ∧ (∀ i : Fin k, l ≤ i.val → β i = 0) :=
  rfl

/-- Membership characterization for `orderedPartitionFinset k l`. -/
@[simp]
theorem mem_orderedPartitionFinset {k l : ℕ} {β : Fin k → ℕ} :
    β ∈ orderedPartitionFinset k l ↔
      Antitone β ∧ (∑ i : Fin k, β i = k) ∧
        (∀ i : Fin k, i.val < l → β i ≠ 0) ∧ (∀ i : Fin k, l ≤ i.val → β i = 0) := by
  rw [orderedPartitionFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hle : β i ≤ ∑ j : Fin k, β j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The centralizer weight `z_β` of an ordered partition tuple `β : Fin k → ℕ`, computed over its
nonzero parts. -/
@[expose] def orderedPartitionCentralizer (k : ℕ) (β : Fin k → ℕ) : ℕ :=
  ∏ j ∈ (Finset.univ.filter fun i : Fin k ↦ β i ≠ 0).image β,
    j ^ (Finset.univ.filter fun i : Fin k ↦ β i = j).card *
      Nat.factorial (Finset.univ.filter fun i : Fin k ↦ β i = j).card

/-- Definitional expansion of `orderedPartitionCentralizer`. -/
theorem orderedPartitionCentralizer_def (k : ℕ) (β : Fin k → ℕ) :
    orderedPartitionCentralizer k β =
      ∏ j ∈ (Finset.univ.filter fun i : Fin k ↦ β i ≠ 0).image β,
        j ^ (Finset.univ.filter fun i : Fin k ↦ β i = j).card *
          Nat.factorial (Finset.univ.filter fun i : Fin k ↦ β i = j).card :=
  rfl

/-- The centralizer weight `orderedPartitionCentralizer k β` is strictly positive. -/
theorem orderedPartitionCentralizer_pos (k : ℕ) (β : Fin k → ℕ) :
    0 < orderedPartitionCentralizer k β := by
  rw [orderedPartitionCentralizer_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have hne : β i ≠ 0 := (Finset.mem_filter.mp hi).2
  exact mul_pos (pow_pos (Nat.pos_of_ne_zero hne) _) (Nat.factorial_pos _)

private lemma list_getD_of_lt {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma list_getD_of_le {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : L.length ≤ i) :
    L.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, hi]

private def partitionToOrderedTuple (k : ℕ) (p : k.Partition) : Fin k → ℕ :=
  fun i ↦ (p.parts.sort (· ≥ ·)).getD i.val 0

private lemma partitionToOrderedTuple_mem (k : ℕ) (p : k.Partition) :
    p.parts.card ∈ Finset.Icc (min 1 k) k ∧
      partitionToOrderedTuple k p ∈ orderedPartitionFinset k p.parts.card := by
  set L := p.parts.sort (· ≥ ·)
  have hL_perm : (L : Multiset ℕ) = p.parts := p.parts.sort_eq (· ≥ ·)
  have hL_len : L.length = p.parts.card := by simp [L]
  have hcard_le : p.parts.card ≤ k := by
    have h1 : ∀ m : Multiset ℕ, (∀ x ∈ m, 0 < x) → m.card ≤ m.sum := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        intro hm
        have ha : 0 < a := hm a (Multiset.mem_cons_self a m)
        have ihm := ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
        simp only [Multiset.card_cons, Multiset.sum_cons]
        omega
    exact (h1 p.parts (fun _ hx ↦ p.parts_pos hx)).trans_eq p.parts_sum
  have hcard_mem : p.parts.card ∈ Finset.Icc (min 1 k) k := by
    rw [Finset.mem_Icc]
    refine ⟨?_, hcard_le⟩
    rcases Nat.eq_zero_or_pos k with rfl | _hk
    · simp
    · have hne : p.parts ≠ 0 :=
        fun h0 ↦ by have h := p.parts_sum; rw [h0, Multiset.sum_zero] at h; omega
      have hpos : 0 < p.parts.card := Multiset.card_pos.mpr hne
      omega
  refine ⟨hcard_mem, mem_orderedPartitionFinset.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    dsimp only [partitionToOrderedTuple]
    by_cases hj : j.val < L.length
    · have hi : i.val < L.length := lt_of_le_of_lt hij hj
      rw [list_getD_of_lt _ _ hi, list_getD_of_lt _ _ hj]
      exact (Multiset.pairwise_sort p.parts (· ≥ ·)).rel_get_of_le hij
    · rw [list_getD_of_le _ _ (not_lt.mp hj)]
      exact Nat.zero_le _
  · dsimp only [partitionToOrderedTuple]
    have hsplit : (∑ i : Fin k, L.getD i.val 0) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < L.length), L.getD i.val 0) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < L.length), L.getD i.val 0) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val < L.length)
        (fun i : Fin k ↦ L.getD i.val 0)).symm
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < L.length),
        L.getD i.val 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        list_getD_of_le _ _ (not_lt.mp (Finset.mem_filter.mp hi).2)
    have hle_k : L.length ≤ k := hL_len ▸ hcard_le
    have hmain : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < L.length), L.getD i.val 0) =
        L.sum := by
      rw [← Fin.sum_univ_getElem L]
      refine Finset.sum_bij (fun (i : Fin k) hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hle_k⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi ↦ list_getD_of_lt _ _ (Finset.mem_filter.mp hi).2)
    have hsumL : L.sum = k := by
      simpa [← Multiset.sum_coe, hL_perm] using p.parts_sum
    rw [hsplit, hzero, add_zero, hmain, hsumL]
  · intro i hi
    have hiL : i.val < L.length := hL_len ▸ hi
    dsimp only [partitionToOrderedTuple]
    rw [list_getD_of_lt _ _ hiL]
    have hmem : L[i.val] ∈ p.parts := by
      rw [← hL_perm]
      exact Multiset.mem_coe.mpr (List.getElem_mem _)
    exact (p.parts_pos hmem).ne'
  · intro i hi
    have hiL : L.length ≤ i.val := hL_len ▸ hi
    exact list_getD_of_le _ _ hiL

private def orderedTupleToPartition (k l : ℕ) (hl : l ∈ Finset.Icc (min 1 k) k)
    (β : Fin k → ℕ) (hβ : β ∈ orderedPartitionFinset k l) : k.Partition := by
  have hl_le : l ≤ k := (Finset.mem_Icc.mp hl).2
  have hmem := mem_orderedPartitionFinset.mp hβ
  let L : List ℕ := List.ofFn fun j : Fin l ↦ β ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩
  refine ⟨(L : Multiset ℕ), ?_, ?_⟩
  · intro a ha
    rw [Multiset.mem_coe, List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact Nat.pos_of_ne_zero (hmem.2.2.1 ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩ j.isLt)
  · rw [Multiset.sum_coe, List.sum_ofFn]
    have hsplit : (∑ i : Fin k, β i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < l), β i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < l), β i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val < l) β).symm
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < l), β i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hmem.2.2.2 i (not_lt.mp (Finset.mem_filter.mp hi).2)
    have hbij : (∑ j : Fin l, β ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < l), β i :=
      Finset.sum_bij (fun (j : Fin l) _ ↦ ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← add_zero (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < l), β i),
      ← hzero, ← hsplit, hmem.2.1]

private lemma sigma_icc_ext {α : Type*} {P : ℕ → Prop} {a b : ℕ}
    {ha : P a} {hb : P b} {x y : α} (hab : a = b) (hxy : x = y) :
    (⟨⟨a, ha⟩, x⟩ : Σ _ : { n : ℕ // P n }, α) = ⟨⟨b, hb⟩, y⟩ := by
  subst hab hxy
  rfl

/-- Explicit equivalence between `k.Partition` and the dependent sigma subtype of ordered
nonincreasing `k`-tuple partitions `S^k_l` over `l ∈ Finset.Icc (min 1 k) k`. -/
def partitionEquivSigmaOrderedPartition (k : ℕ) :
    k.Partition ≃
      { x : Σ _ : Finset.Icc (min 1 k) k, (Fin k → ℕ) //
        x.2 ∈ orderedPartitionFinset k x.1.1 } where
  toFun p :=
    ⟨⟨⟨p.parts.card, (partitionToOrderedTuple_mem k p).1⟩, partitionToOrderedTuple k p⟩,
      (partitionToOrderedTuple_mem k p).2⟩
  invFun q := orderedTupleToPartition k q.1.1.1 q.1.1.2 q.1.2 q.2
  left_inv p := by
    ext a
    dsimp only [orderedTupleToPartition, partitionToOrderedTuple]
    set L := p.parts.sort (· ≥ ·)
    have hL_perm : (L : Multiset ℕ) = p.parts := p.parts.sort_eq (· ≥ ·)
    have hL_len : L.length = p.parts.card := by simp [L]
    have hlist : (List.ofFn fun j : Fin p.parts.card ↦
        (p.parts.sort (· ≥ ·)).getD j.val 0) = L := by
      refine List.ext_getElem (by simp [hL_len]) fun i hi1 hi2 ↦ ?_
      simp [L]
    rw [hlist, hL_perm]
  right_inv q := by
    rcases q with ⟨⟨⟨l, hl⟩, β⟩, hβ⟩
    apply Subtype.ext
    dsimp only [orderedTupleToPartition, partitionToOrderedTuple]
    have hl_le : l ≤ k := (Finset.mem_Icc.mp hl).2
    have hmem := mem_orderedPartitionFinset.mp hβ
    dsimp only at hmem
    let L : List ℕ := List.ofFn fun j : Fin l ↦ β ⟨j.val, lt_of_lt_of_le j.isLt hl_le⟩
    have hcard : ((L : Multiset ℕ).card) = l := by simp [L]
    have hL_sorted : L.Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [L, List.getElem_ofFn]
      exact hmem.1 (Fin.mk_le_mk.mpr hij.le)
    have hperm : ((L : Multiset ℕ).sort (· ≥ ·)).Perm L :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq (L : Multiset ℕ) (· ≥ ·))
    have hsort_eq : (L : Multiset ℕ).sort (· ≥ ·) = L :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
        (Multiset.pairwise_sort _ _) hL_sorted
    have hfun : (fun i : Fin k ↦ ((L : Multiset ℕ).sort (· ≥ ·)).getD i.val 0) = β := by
      funext i
      rw [hsort_eq]
      by_cases hi : i.val < l
      · have hiL : i.val < L.length := by simp [L, hi]
        rw [list_getD_of_lt _ _ hiL]
        simp [L]
      · have hiL : L.length ≤ i.val := by simp [L]; omega
        rw [list_getD_of_le _ _ hiL, hmem.2.2.2 i (not_lt.mp hi)]
    exact sigma_icc_ext hcard hfun

private lemma partitionEquivSigmaOrderedPartition_fst (k : ℕ) (p : k.Partition) :
    (partitionEquivSigmaOrderedPartition k p).1.1.1 = p.parts.card :=
  rfl

private lemma partitionEquivSigmaOrderedPartition_snd (k : ℕ) (p : k.Partition) :
    (partitionEquivSigmaOrderedPartition k p).1.2 = partitionToOrderedTuple k p :=
  rfl

private lemma multiset_of_orderedPartition (k : ℕ) (p : k.Partition) :
    (Finset.univ.filter fun i : Fin k ↦ i.val < p.parts.card).val.map
        (partitionToOrderedTuple k p) =
      p.parts := by
  set L := p.parts.sort (· ≥ ·)
  have hL_perm : (L : Multiset ℕ) = p.parts := p.parts.sort_eq (· ≥ ·)
  have hL_len : L.length = p.parts.card := by simp [L]
  have hcard_le : p.parts.card ≤ k := (Finset.mem_Icc.mp (partitionToOrderedTuple_mem k p).1).2
  let idxList : List (Fin k) := List.ofFn fun j : Fin p.parts.card ↦
    ⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩
  have hlist : idxList.map (partitionToOrderedTuple k p) = L := by
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp [hL_len]) fun i _ hi2 ↦ ?_
    rw [List.getElem_ofFn]
    exact list_getD_of_lt L 0 hi2
  have hnodup : idxList.Nodup :=
    List.nodup_ofFn.mpr fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
  have hfinset :
      (Finset.univ.filter fun i : Fin k ↦ i.val < p.parts.card) = idxList.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, idxList,
      List.mem_ofFn]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hfilter : (Finset.univ.filter fun i : Fin k ↦ i.val < p.parts.card).val =
      (idxList : Multiset (Fin k)) := by
    rw [hfinset, List.toFinset_val, List.dedup_eq_self.mpr hnodup]
  rw [hfilter, Multiset.map_coe, hlist, hL_perm]

/-- `partitionEquivSigmaOrderedPartition k` preserves the centralizer weight. -/
theorem orderedPartitionCentralizer_partitionEquivSigmaOrderedPartition (k : ℕ)
    (p : k.Partition) :
    orderedPartitionCentralizer k (partitionEquivSigmaOrderedPartition k p).1.2 =
      p.centralizerProd := by
  rw [partitionEquivSigmaOrderedPartition_snd]
  set β := partitionToOrderedTuple k p
  have hmem := mem_orderedPartitionFinset.mp (partitionToOrderedTuple_mem k p).2
  have hfilt_eq : (Finset.univ.filter fun i : Fin k ↦ β i ≠ 0) =
      Finset.univ.filter fun i : Fin k ↦ i.val < p.parts.card := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ not_le.mp fun hle ↦ hne (hmem.2.2.2 i hle), hmem.2.2.1 i⟩
  have hmset := multiset_of_orderedPartition k p
  rw [orderedPartitionCentralizer_def, Nat.Partition.centralizerProd_def, hfilt_eq]
  have himage : (Finset.univ.filter fun i : Fin k ↦ i.val < p.parts.card).image β =
      p.parts.toFinset := by
    conv_rhs => rw [← hmset, Multiset.toFinset_map, Finset.val_toFinset]
  rw [himage]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_ne : j ≠ 0 := (p.parts_pos (Multiset.mem_toFinset.mp hj)).ne'
  have hfilt_j : (Finset.univ.filter fun i : Fin k ↦ β i = j) =
      (Finset.univ.filter fun i : Fin k ↦ i.val < p.parts.card).filter fun i ↦ β i = j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hij ↦ ⟨?_, hij⟩, fun h ↦ h.2⟩
    rw [← hij] at hj_ne
    exact not_le.mp fun hle ↦ hj_ne (hmem.2.2.2 i hle)
  have hcount : (Finset.univ.filter fun i : Fin k ↦ β i = j).card = p.parts.count j := by
    rw [hfilt_j]
    conv_rhs => rw [← hmset, Multiset.count_map]
    simp [Finset.card_def, Finset.filter_val, eq_comm]
    rfl
  rw [hcount]

/-- For every ordered partition tuple `β ∈ orderedPartitionFinset k l` with `l ∈ Icc (min 1 k) k`,
`orderedPartitionCentralizer k β` divides `k!`. -/
theorem orderedPartitionCentralizer_dvd_factorial {k l : ℕ} (hl : l ∈ Finset.Icc (min 1 k) k)
    {β : Fin k → ℕ} (hβ : β ∈ orderedPartitionFinset k l) :
    orderedPartitionCentralizer k β ∣ Nat.factorial k := by
  let p : k.Partition :=
    (partitionEquivSigmaOrderedPartition k).symm ⟨⟨⟨l, hl⟩, β⟩, hβ⟩
  have hp_eq : (partitionEquivSigmaOrderedPartition k p).1.2 = β := by
    have happ := (partitionEquivSigmaOrderedPartition k).apply_symm_apply ⟨⟨⟨l, hl⟩, β⟩, hβ⟩
    exact congrArg Sigma.snd (congrArg Subtype.val happ)
  rw [← hp_eq, orderedPartitionCentralizer_partitionEquivSigmaOrderedPartition]
  exact p.centralizerProd_dvd_factorial

/-- `partitionEquivSigmaOrderedPartition k` preserves the product over nonzero parts. -/
theorem prod_nonzero_partitionEquivSigmaOrderedPartition {M : Type*} [CommMonoid M]
    (k : ℕ) (p : k.Partition) (g : ℕ → M) :
    (∏ i ∈ Finset.univ.filter
        (fun i : Fin k ↦ i.val < (partitionEquivSigmaOrderedPartition k p).1.1.1),
        g ((partitionEquivSigmaOrderedPartition k p).1.2 i)) =
      (p.parts.map g).prod := by
  rw [partitionEquivSigmaOrderedPartition_fst, partitionEquivSigmaOrderedPartition_snd]
  conv_rhs => rw [← multiset_of_orderedPartition k p, Multiset.map_map, Function.comp_def]
  exact Finset.prod_eq_multiset_prod _ _

/-- For `β ∈ orderedPartitionFinset k l`, filtering nonzero entries agrees with filtering
`i.val < l`. -/
theorem prod_filter_ne_zero_eq_prod_lt {M : Type*} [CommMonoid M] {k l : ℕ}
    {β : Fin k → ℕ} (hβ : β ∈ orderedPartitionFinset k l) (g : ℕ → M) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ β i ≠ 0), g (β i)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < l), g (β i) := by
  have hmem := mem_orderedPartitionFinset.mp hβ
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hne ↦ not_le.mp fun hle ↦ hne (hmem.2.2.2 i hle), hmem.2.2.1 i⟩

end OrderedPartitions

/-! ### Ordered-Partition Cycle-Index Formulas for Traces and Spherical Rayleigh Moments -/

section TraceAndRayleigh

/-- **Ordered-partition cycle-index trace formula for symmetric tensor powers.** Over any
field `K` of characteristic zero and any finite-dimensional `K`-vector space `V`,
$$\mathrm{tr}(\vee^k f)
  = \sum_{l = \min(1,k)}^k \sum_{\beta \in S^k_l}
      z_\beta^{-1} \prod_{j : j < l} \mathrm{tr}(f^{\beta_j}).$$ -/
theorem trace_symm_eq_sum_orderedPartition {K : Type} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] V) (k : ℕ) :
    LinearMap.trace K (Sym[K]^k V) (SymmetricPower.map (ι := Fin k) f) =
      ∑ l ∈ Finset.Icc (min 1 k) k,
        ∑ β ∈ orderedPartitionFinset k l,
          ((orderedPartitionCentralizer k β : K)⁻¹) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < l),
              LinearMap.trace K V (f ^ β i) := by
  rw [SymmetricPower.trace_map_eq_sum_partition]
  have hbij : (∑ p : k.Partition,
      ((p.centralizerProd : K)⁻¹) *
        (p.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod) =
      ∑ x ∈ (Finset.Icc (min 1 k) k).attach.sigma (fun l ↦ orderedPartitionFinset k l.1),
        ((orderedPartitionCentralizer k x.2 : K)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < x.1.1),
            LinearMap.trace K V (f ^ x.2 i) := by
    refine Finset.sum_bij (fun p _ ↦ (partitionEquivSigmaOrderedPartition k p).1)
      (fun p _ ↦ Finset.mem_sigma.mpr
        ⟨Finset.mem_attach _ _, (partitionEquivSigmaOrderedPartition k p).2⟩)
      (fun p₁ _ p₂ _ h ↦ (partitionEquivSigmaOrderedPartition k).injective (Subtype.ext h))
      (fun x hx ↦
        ⟨(partitionEquivSigmaOrderedPartition k).symm ⟨x, (Finset.mem_sigma.mp hx).2⟩,
          Finset.mem_univ _,
          congrArg Subtype.val ((partitionEquivSigmaOrderedPartition k).apply_symm_apply
            ⟨x, (Finset.mem_sigma.mp hx).2⟩)⟩)
      fun p _ ↦ ?_
    rw [orderedPartitionCentralizer_partitionEquivSigmaOrderedPartition,
      prod_nonzero_partitionEquivSigmaOrderedPartition k p
        (fun m ↦ LinearMap.trace K V (f ^ m))]
  rw [hbij, Finset.sum_sigma]
  exact Finset.sum_attach (Finset.Icc (min 1 k) k) fun l ↦
    ∑ β ∈ orderedPartitionFinset k l,
      ((orderedPartitionCentralizer k β : K)⁻¹) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < l),
          LinearMap.trace K V (f ^ β i)

/-- **Ordered-partition cycle-index spherical Rayleigh moment formula.** For `0 < n`, any
`B : Matrix (Fin n) (Fin n) ℂ`, and `k : ℕ`,
$$\int_{S^{2n-1}} \langle \xi, B\xi \rangle_{\mathbb{C}}^k \, d\sigma(\xi)
  = \frac{1}{(n + k - 1)_k} \sum_{l = \min(1,k)}^k \sum_{\beta \in S^k_l}
      \frac{k!}{z_\beta} \prod_{j : j < l} \mathrm{tr}(B^{\beta_j}).$$ -/
theorem integral_complexSphere_rayleigh_pow_eq_sum_orderedPartition {n : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∫ ξ, ⟪ξ.val, B.toEuclideanLin ξ.val⟫_ℂ ^ k ∂(complexSphereMeasure n) =
      (Nat.descFactorial (n + k - 1) k : ℂ)⁻¹ *
        ∑ l ∈ Finset.Icc (min 1 k) k,
          ∑ β ∈ orderedPartitionFinset k l,
            ((Nat.factorial k / orderedPartitionCentralizer k β : ℕ) : ℂ) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < l), (B ^ β j).trace := by
  rw [integral_complexSphere_rayleigh_pow_eq_trace_symm hn B k,
    trace_symm_eq_sum_orderedPartition]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
  have htr_pow : ∀ m : ℕ,
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) (B.toEuclideanLin ^ m) = (B ^ m).trace := by
    intro m
    have hpow : B.toEuclideanLin ^ m = (B ^ m).toEuclideanLin := by
      induction m with
      | zero =>
        ext x i
        simp [Matrix.toEuclideanLin]
      | succ m ih =>
        rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih]
        ext x i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hpow, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.trace_toLin_eq (B ^ m) (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  simp_rw [htr_pow]
  have hz_dvd : orderedPartitionCentralizer k β ∣ Nat.factorial k :=
    orderedPartitionCentralizer_dvd_factorial hl hβ
  have hz_ne : (orderedPartitionCentralizer k β : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (orderedPartitionCentralizer_pos k β).ne'
  have hchoose_ne : (Nat.choose (n + k - 1) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdesc : (Nat.descFactorial (n + k - 1) k : ℂ) =
      (Nat.factorial k : ℂ) * (Nat.choose (n + k - 1) k : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + k - 1) k
  have hdiv : ((Nat.factorial k / orderedPartitionCentralizer k β : ℕ) : ℂ) =
      (Nat.factorial k : ℂ) / (orderedPartitionCentralizer k β : ℂ) :=
    Nat.cast_div hz_dvd hz_ne
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [hdesc, hdiv]
  field_simp

end TraceAndRayleigh

end Papers.arxiv_2106_03810

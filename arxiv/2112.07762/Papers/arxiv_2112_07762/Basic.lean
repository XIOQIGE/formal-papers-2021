module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, "Proofs of Two Formulas of
   Vladeta Jovovic", arXiv:2112.07762, https://arxiv.org/abs/2112.07762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Combinatorics.Enumerative.Partition

/-!
# Basic Definitions and Counting Decompositions for Jovovic's Partition Formulas

This module sets up the partition families, counting sequences, basic combinatorial
decompositions, and concrete numerical examples from Aritram Dhar's paper
*"Proofs of Two Formulas of Vladeta Jovovic"* (`arXiv:2112.07762`, verified in Lean with standard
axioms).

## Main declarations

- `Papers.arxiv_2112_07762.smallestPartAtLeastSet`, `Papers.arxiv_2112_07762.aSeqM`,
  `Papers.arxiv_2112_07762.aSet`, `Papers.arxiv_2112_07762.aSeq`: partitions of `n` in which the
  smallest part occurs at least `m` times (specialized to `m = 2` for $\mathcal{A}_n$ and $a(n)$).
- `Papers.arxiv_2112_07762.bSeqInt`, `Papers.arxiv_2112_07762.bSeq`: the difference sequence
  $b(n) = 2 p(n) - p(n + 1)$ in `ℤ` and its natural-number counterpart.
- `Papers.arxiv_2112_07762.cSet`, `Papers.arxiv_2112_07762.cSeq`,
  `Papers.arxiv_2112_07762.dSet`, `Papers.arxiv_2112_07762.dSeq`: partitions of `n` whose
  smallest part occurs once ($\mathcal{C}_n$, $c(n)$) and partitions of `n + 1` with no part equal
  to `1` ($\mathcal{D}_n$, $d(n)$).
- `Papers.arxiv_2112_07762.fixedDiffSet`, `Papers.arxiv_2112_07762.pFixedDiff`,
  `Papers.arxiv_2112_07762.fSet`: partitions of `n` with fixed difference `t` between largest and
  smallest parts ($p(n, t)$), specialized to `(2 * n, n)` for $\mathcal{F}_n$.
- `Papers.arxiv_2112_07762.restrictedGe`, `Papers.arxiv_2112_07762.pGe`: partitions of `n`
  with all parts at least `k`.
- `Papers.arxiv_2112_07762.aSeq_add_cSeq`, `Papers.arxiv_2112_07762.card_partition_add_dSeq`:
  the basic counting decompositions $a(n) + c(n) = p(n)$ and $p(n) + d(n) = p(n + 1)$.
- `Papers.arxiv_2112_07762.smallestPartAtLeastFiberEquiv`,
  `Papers.arxiv_2112_07762.aSeqM_eq_sum`, `Papers.arxiv_2112_07762.aSeq_eq_sum`:
  decomposition of $a_m(n)$ and $a(n)$ by smallest part.
- `Papers.arxiv_2112_07762.card_partition_two`, `Papers.arxiv_2112_07762.card_partition_three`,
  `Papers.arxiv_2112_07762.card_partition_four`, `Papers.arxiv_2112_07762.card_partition_five`,
  `Papers.arxiv_2112_07762.card_partition_six`, `Papers.arxiv_2112_07762.card_partition_seven`,
  `Papers.arxiv_2112_07762.aSeq_six`, `Papers.arxiv_2112_07762.bSeqInt_six`,
  `Papers.arxiv_2112_07762.pFixedDiff_twelve_six`: concrete numerical values illustrated in the
  paper.

## Source correspondence

Formalizes the definitions, elementary decompositions, and numerical examples from
`arXiv:2112.07762`:

- Section 1 (Introduction): `card_partition_five` ($p(5) = 7$).
- Section 2 (Main Formulas): `aSet`, `aSeq`, `bSeqInt`, `bSeq`, `fixedDiffSet`, `pFixedDiff`,
  `aSeq_six`, `card_partition_six`, `card_partition_seven`, `bSeqInt_six`,
  `pFixedDiff_twelve_six`.
- Section 3 (Analytic Proof of Formula 1) and Section 6 (Conclusion):
  `smallestPartAtLeastSet`, `aSeqM`, `restrictedGe`, `pGe`, `smallestPartAtLeastFiberEquiv`,
  `aSeqM_eq_sum`, `aSeq_eq_sum`.
- Section 4 (Bijective Proof of Formula 1): `cSet`, `cSeq`, `dSet`, `dSeq`, `aSeq_add_cSeq`,
  `card_partition_add_dSeq`.
- Section 5 (Bijective Proof of Formula 2): `fSet`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2112_07762

/-! ### Partition Families and Counting Functions -/

/-- The finset of partitions of `n` in which the smallest part occurs at least `m` times. -/
def smallestPartAtLeastSet (n m : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun π ↦ m ≤ π.parts.count π.smallestPart

/-- Definitional unfolding of `smallestPartAtLeastSet`. -/
theorem smallestPartAtLeastSet_def (n m : ℕ) :
    smallestPartAtLeastSet n m = Finset.univ.filter fun π ↦ m ≤ π.parts.count π.smallestPart :=
  rfl

/-- Membership characterization for `smallestPartAtLeastSet`. -/
@[simp, grind =]
theorem mem_smallestPartAtLeastSet {n m : ℕ} {π : n.Partition} :
    π ∈ smallestPartAtLeastSet n m ↔ m ≤ π.parts.count π.smallestPart := by
  simp [smallestPartAtLeastSet_def]

@[simp]
theorem smallestPartAtLeastSet_zero_right (n : ℕ) :
    smallestPartAtLeastSet n 0 = Finset.univ := by
  ext π
  simp

@[simp]
theorem smallestPartAtLeastSet_zero (m : ℕ) :
    smallestPartAtLeastSet 0 m = if m = 0 then Finset.univ else ∅ := by
  split_ifs with hm
  · subst hm
    exact smallestPartAtLeastSet_zero_right 0
  · ext π
    simp [hm]

/-- The number `a_m(n)` of partitions of `n` whose smallest part occurs at least `m` times. -/
def aSeqM (m n : ℕ) : ℕ :=
  (smallestPartAtLeastSet n m).card

/-- Definitional unfolding of `aSeqM`. -/
theorem aSeqM_def (m n : ℕ) : aSeqM m n = (smallestPartAtLeastSet n m).card :=
  rfl

@[simp]
theorem aSeqM_zero_left (n : ℕ) : aSeqM 0 n = Fintype.card n.Partition := by
  simp [aSeqM_def]

@[simp]
theorem aSeqM_zero (m : ℕ) : aSeqM m 0 = if m = 0 then 1 else 0 := by
  rw [aSeqM_def, smallestPartAtLeastSet_zero]
  split_ifs <;> simp

/-- The finset $\mathcal{A}_n$ of partitions of `n` whose smallest part occurs at least twice. -/
def aSet (n : ℕ) : Finset n.Partition :=
  smallestPartAtLeastSet n 2

/-- Definitional unfolding of `aSet`. -/
theorem aSet_def (n : ℕ) : aSet n = smallestPartAtLeastSet n 2 :=
  rfl

/-- Filter characterization of `aSet`. -/
theorem aSet_eq_filter (n : ℕ) :
    aSet n = Finset.univ.filter fun π ↦ 2 ≤ π.parts.count π.smallestPart :=
  rfl

/-- Membership characterization for `aSet`. -/
@[simp, grind =]
theorem mem_aSet {n : ℕ} {π : n.Partition} :
    π ∈ aSet n ↔ 2 ≤ π.parts.count π.smallestPart := by
  simp [aSet_def]

@[simp]
theorem aSet_zero : aSet 0 = ∅ := by
  simp [aSet_def]

/-- The sequence `a(n)` counting partitions of `n` whose smallest part occurs at least twice. -/
def aSeq (n : ℕ) : ℕ :=
  (aSet n).card

/-- Definitional unfolding of `aSeq`. -/
theorem aSeq_def (n : ℕ) : aSeq n = (aSet n).card :=
  rfl

/-- Identification of `aSeq n` with `aSeqM 2 n`. -/
theorem aSeq_eq_aSeqM (n : ℕ) : aSeq n = aSeqM 2 n :=
  rfl

@[simp]
theorem aSeq_zero : aSeq 0 = 0 := by
  simp [aSeq_def]

/-- The integer-valued sequence `b(n) = 2 * p(n) - p(n + 1)`. -/
def bSeqInt (n : ℕ) : ℤ :=
  2 * (Fintype.card n.Partition : ℤ) - (Fintype.card (n + 1).Partition : ℤ)

/-- Definitional unfolding of `bSeqInt`. -/
theorem bSeqInt_def (n : ℕ) :
    bSeqInt n = 2 * (Fintype.card n.Partition : ℤ) - (Fintype.card (n + 1).Partition : ℤ) :=
  rfl

@[simp]
theorem bSeqInt_zero : bSeqInt 0 = 1 := by
  simp [bSeqInt_def]

/-- The natural-number truncated counterpart `2 * p(n) - p(n + 1)` of `b(n)`. -/
def bSeq (n : ℕ) : ℕ :=
  2 * Fintype.card n.Partition - Fintype.card (n + 1).Partition

/-- Definitional unfolding of `bSeq`. -/
theorem bSeq_def (n : ℕ) :
    bSeq n = 2 * Fintype.card n.Partition - Fintype.card (n + 1).Partition :=
  rfl

@[simp]
theorem bSeq_zero : bSeq 0 = 1 := by
  simp [bSeq_def]

/-- When `p(n + 1) ≤ 2 * p(n)`, casting `bSeq n` to `ℤ` agrees with `bSeqInt n`. -/
theorem coe_bSeq_eq_bSeqInt {n : ℕ}
    (h : Fintype.card (n + 1).Partition ≤ 2 * Fintype.card n.Partition) :
    (bSeq n : ℤ) = bSeqInt n := by
  rw [bSeq_def, bSeqInt_def, Int.ofNat_sub h]
  push_cast
  rfl

/-- The finset $\mathcal{C}_n$ of partitions of `n` whose smallest part occurs exactly once. -/
def cSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun π ↦ π.parts.count π.smallestPart = 1

/-- Definitional unfolding of `cSet`. -/
theorem cSet_def (n : ℕ) :
    cSet n = Finset.univ.filter fun π ↦ π.parts.count π.smallestPart = 1 :=
  rfl

/-- Membership characterization for `cSet`. -/
@[simp, grind =]
theorem mem_cSet {n : ℕ} {π : n.Partition} :
    π ∈ cSet n ↔ π.parts.count π.smallestPart = 1 := by
  simp [cSet_def]

@[simp]
theorem cSet_zero : cSet 0 = ∅ := by
  ext π
  simp

/-- The sequence `c(n)` counting partitions of `n` whose smallest part occurs exactly once. -/
def cSeq (n : ℕ) : ℕ :=
  (cSet n).card

/-- Definitional unfolding of `cSeq`. -/
theorem cSeq_def (n : ℕ) : cSeq n = (cSet n).card :=
  rfl

@[simp]
theorem cSeq_zero : cSeq 0 = 0 := by
  simp [cSeq_def]

/-- The finset $\mathcal{D}_n$ of partitions of `n + 1` not containing `1` as a part. -/
def dSet (n : ℕ) : Finset (n + 1).Partition :=
  Finset.univ.filter fun π ↦ 1 ∉ π.parts

/-- Definitional unfolding of `dSet`. -/
theorem dSet_def (n : ℕ) : dSet n = Finset.univ.filter fun π ↦ 1 ∉ π.parts :=
  rfl

/-- Membership characterization for `dSet`. -/
@[simp, grind =]
theorem mem_dSet {n : ℕ} {π : (n + 1).Partition} : π ∈ dSet n ↔ 1 ∉ π.parts := by
  simp [dSet_def]

@[simp]
theorem dSet_zero : dSet 0 = ∅ := by
  ext π
  simp

/-- The sequence `d(n)` counting partitions of `n + 1` not containing `1` as a part. -/
def dSeq (n : ℕ) : ℕ :=
  (dSet n).card

/-- Definitional unfolding of `dSeq`. -/
theorem dSeq_def (n : ℕ) : dSeq n = (dSet n).card :=
  rfl

@[simp]
theorem dSeq_zero : dSeq 0 = 0 := by
  simp [dSeq_def]

/-- The finset of partitions of `n` whose largest and smallest parts differ by `t`. -/
def fixedDiffSet (n t : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun π ↦ π.largestPart - π.smallestPart = t

/-- Definitional unfolding of `fixedDiffSet`. -/
theorem fixedDiffSet_def (n t : ℕ) :
    fixedDiffSet n t = Finset.univ.filter fun π ↦ π.largestPart - π.smallestPart = t :=
  rfl

/-- Membership characterization for `fixedDiffSet`. -/
@[simp, grind =]
theorem mem_fixedDiffSet {n t : ℕ} {π : n.Partition} :
    π ∈ fixedDiffSet n t ↔ π.largestPart - π.smallestPart = t := by
  simp [fixedDiffSet_def]

@[simp]
theorem fixedDiffSet_zero (t : ℕ) :
    fixedDiffSet 0 t = if t = 0 then Finset.univ else ∅ := by
  split_ifs with ht
  · subst ht
    ext π
    simp [Subsingleton.elim π default]
  · ext π
    simp [eq_comm, ht]

/-- The number `p(n, t)` of partitions of `n` whose largest and smallest parts differ by `t`. -/
def pFixedDiff (n t : ℕ) : ℕ :=
  (fixedDiffSet n t).card

/-- Definitional unfolding of `pFixedDiff`. -/
theorem pFixedDiff_def (n t : ℕ) : pFixedDiff n t = (fixedDiffSet n t).card :=
  rfl

@[simp]
theorem pFixedDiff_zero (t : ℕ) : pFixedDiff 0 t = if t = 0 then 1 else 0 := by
  rw [pFixedDiff_def, fixedDiffSet_zero]
  split_ifs <;> simp

/-- The finset $\mathcal{F}_n$ of partitions of `2 * n` whose largest and smallest parts differ by
`n`. -/
def fSet (n : ℕ) : Finset (2 * n).Partition :=
  fixedDiffSet (2 * n) n

/-- Definitional unfolding of `fSet`. -/
theorem fSet_def (n : ℕ) : fSet n = fixedDiffSet (2 * n) n :=
  rfl

/-- Membership characterization for `fSet`. -/
@[simp, grind =]
theorem mem_fSet {n : ℕ} {π : (2 * n).Partition} :
    π ∈ fSet n ↔ π.largestPart - π.smallestPart = n := by
  simp [fSet_def]

@[simp]
theorem fSet_zero : fSet 0 = Finset.univ := by
  simp [fSet_def]

/-- The finset of partitions of `n` in which every part is at least `k`. -/
def restrictedGe (k n : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n (k ≤ ·)

/-- Definitional unfolding of `restrictedGe`. -/
theorem restrictedGe_def (k n : ℕ) : restrictedGe k n = Nat.Partition.restricted n (k ≤ ·) :=
  rfl

/-- Membership characterization for `restrictedGe`. -/
@[simp, grind =]
theorem mem_restrictedGe {k n : ℕ} {π : n.Partition} :
    π ∈ restrictedGe k n ↔ ∀ a ∈ π.parts, k ≤ a := by
  simp [restrictedGe_def, Nat.Partition.restricted]

@[simp]
theorem restrictedGe_zero_left (n : ℕ) : restrictedGe 0 n = Finset.univ := by
  ext π
  simp

@[simp]
theorem restrictedGe_one (n : ℕ) : restrictedGe 1 n = Finset.univ := by
  ext π
  simp only [mem_restrictedGe, Finset.mem_univ, iff_true]
  intro a ha
  exact π.parts_pos ha

@[simp]
theorem restrictedGe_zero (k : ℕ) : restrictedGe k 0 = Finset.univ := by
  ext π
  simp [Subsingleton.elim π default]

/-- The number of partitions of `n` in which every part is at least `k`. -/
def pGe (k n : ℕ) : ℕ :=
  (restrictedGe k n).card

/-- Definitional unfolding of `pGe`. -/
theorem pGe_def (k n : ℕ) : pGe k n = (restrictedGe k n).card :=
  rfl

@[simp]
theorem pGe_zero_left (n : ℕ) : pGe 0 n = Fintype.card n.Partition := by
  simp [pGe_def]

@[simp]
theorem pGe_one (n : ℕ) : pGe 1 n = Fintype.card n.Partition := by
  simp [pGe_def]

@[simp]
theorem pGe_zero (k : ℕ) : pGe k 0 = 1 := by
  simp [pGe_def]

/-! ### Elementary Counting Decompositions -/

/-- For `n ≥ 1`, every partition of `n` has its smallest part occurring at least twice or exactly
once, yielding `a(n) + c(n) = p(n)`. -/
theorem aSeq_add_cSeq {n : ℕ} (hn : 1 ≤ n) :
    aSeq n + cSeq n = Fintype.card n.Partition := by
  rw [aSeq_def, cSeq_def, ← Finset.card_union_of_disjoint, ← Finset.card_univ]
  · congr 1
    ext π
    simp only [Finset.mem_union, mem_aSet, mem_cSet, Finset.mem_univ, iff_true]
    have hmem : π.smallestPart ∈ π.parts := Nat.Partition.smallestPart_mem_parts hn π
    have hpos : 1 ≤ π.parts.count π.smallestPart := Multiset.count_pos.mpr hmem
    omega
  · rw [Finset.disjoint_left]
    intro π hA hC
    simp only [mem_aSet, mem_cSet] at hA hC
    omega

/-- Splitting partitions of `n + 1` according to whether `1` occurs as a part gives
`p(n) + d(n) = p(n + 1)`. -/
theorem card_partition_add_dSeq (n : ℕ) :
    Fintype.card n.Partition + dSeq n = Fintype.card (n + 1).Partition := by
  let withOne : Finset (n + 1).Partition := Finset.univ.filter fun π ↦ 1 ∈ π.parts
  have hpart : withOne.card + (dSet n).card = Fintype.card (n + 1).Partition := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
    · congr 1
      ext π
      simp only [withOne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_dSet,
        iff_true]
      exact em _
    · rw [Finset.disjoint_left]
      intro π h1 hnot1
      simp only [withOne, Finset.mem_filter, Finset.mem_univ, true_and, mem_dSet] at h1 hnot1
      exact hnot1 h1
  have hcard : withOne.card = Fintype.card n.Partition := by
    have hsub : withOne.card = Fintype.card {π : (n + 1).Partition // 1 ∈ π.parts} := by
      rw [Fintype.card_subtype]
    rw [hsub]
    simpa using Fintype.card_congr
      (Nat.Partition.partitionWithPartEquiv (n := n + 1) (a := 1) le_rfl (by omega))
  rw [← hcard, dSeq_def]
  exact hpart

/-! ### Smallest-Part Decomposition for `a_m(n)` -/

/-- When `k` occurs at least `m` times in `π.parts`, `Multiset.replicate m k ≤ π.parts`. -/
theorem replicate_le_parts_of_le_count {n m k : ℕ} {π : n.Partition}
    (hcount : m ≤ π.parts.count k) : Multiset.replicate m k ≤ π.parts := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_replicate]
  split_ifs with hka
  · subst hka
    exact hcount
  · exact Nat.zero_le _

/-- For `1 ≤ m`, `1 ≤ k`, and `m * k ≤ n`, partitions of `n` with smallest part `k` appearing at
least `m` times biject with partitions of `n - m * k` into parts at least `k`, by removing and
re-inserting `m` copies of `k`. -/
def smallestPartAtLeastFiberEquiv {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : m * k ≤ n) :
    {π : n.Partition // π.smallestPart = k ∧ m ≤ π.parts.count k} ≃
      ↥(restrictedGe k (n - m * k)) where
  toFun := fun ⟨π, hmin, hcount⟩ ↦
    have hle : Multiset.replicate m k ≤ π.parts := replicate_le_parts_of_le_count hcount
    let q : (n - m * k).Partition :=
      { parts := π.parts - Multiset.replicate m k
        parts_pos := fun ha ↦ π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
        parts_sum := by
          have hsum := congrArg Multiset.sum (tsub_add_cancel_of_le hle)
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
          omega }
    ⟨q, by
      rw [mem_restrictedGe]
      intro a ha
      have ha_mem : a ∈ π.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) ha
      exact hmin ▸ Nat.Partition.smallestPart_le_of_mem ha_mem⟩
  invFun := fun ⟨q, hq⟩ ↦
    let π : n.Partition :=
      { parts := Multiset.replicate m k + q.parts
        parts_pos := by
          intro a ha
          rcases Multiset.mem_add.mp ha with ha1 | ha2
          · rw [(Multiset.mem_replicate.mp ha1).2]
            exact hk
          · exact q.parts_pos ha2
        parts_sum := by
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum]
          omega }
    have hmin : π.smallestPart = k := by
      rw [Nat.Partition.smallestPart_eq_iff hk]
      refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)), ?_⟩
      intro a ha
      rcases Multiset.mem_add.mp ha with ha1 | ha2
      · rw [(Multiset.mem_replicate.mp ha1).2]
      · exact (mem_restrictedGe.mp hq) a ha2
    have hcount : m ≤ π.parts.count k := by
      change m ≤ (Multiset.replicate m k + q.parts).count k
      rw [Multiset.count_add, Multiset.count_replicate_self]
      omega
    ⟨π, hmin, hcount⟩
  left_inv := by
    rintro ⟨π, hmin, hcount⟩
    ext1
    apply Nat.Partition.ext
    have hle : Multiset.replicate m k ≤ π.parts := replicate_le_parts_of_le_count hcount
    change (Multiset.replicate m k + (π.parts - Multiset.replicate m k)) = π.parts
    rw [add_comm]
    exact tsub_add_cancel_of_le hle
  right_inv := by
    rintro ⟨q, hq⟩
    ext1
    apply Nat.Partition.ext
    change (Multiset.replicate m k + q.parts) - Multiset.replicate m k = q.parts
    exact add_tsub_cancel_left _ _

@[simp]
theorem smallestPartAtLeastFiberEquiv_apply_parts {n m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : m * k ≤ n)
    (π : {π : n.Partition // π.smallestPart = k ∧ m ≤ π.parts.count k}) :
    (smallestPartAtLeastFiberEquiv hm hk hmk π).1.parts = π.1.parts - Multiset.replicate m k :=
  rfl

@[simp]
theorem smallestPartAtLeastFiberEquiv_symm_apply_parts {n m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : m * k ≤ n)
    (q : ↥(restrictedGe k (n - m * k))) :
    ((smallestPartAtLeastFiberEquiv hm hk hmk).symm q).1.parts =
      Multiset.replicate m k + q.1.parts :=
  rfl

/-- For `n ≥ 1` and `m ≥ 1`, partitioning `smallestPartAtLeastSet n m` by the smallest part `k`
expresses `a_m(n)` as the finite sum `∑ k ∈ Icc 1 n, (if m * k ≤ n then pGe k (n - m * k) else 0)`.
-/
theorem aSeqM_eq_sum {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    aSeqM m n = ∑ k ∈ Finset.Icc 1 n, (if m * k ≤ n then pGe k (n - m * k) else 0) := by
  rw [aSeqM_def]
  have hmaps : ∀ π ∈ smallestPartAtLeastSet n m, π.smallestPart ∈ Finset.Icc 1 n := by
    intro π _
    exact Finset.mem_Icc.mpr ⟨Nat.Partition.smallestPart_pos hn π, Nat.Partition.smallestPart_le π⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  split_ifs with hmk
  · have hfib :
        ({π ∈ smallestPartAtLeastSet n m | π.smallestPart = k} : Finset n.Partition).card =
          Fintype.card {π : n.Partition // π.smallestPart = k ∧ m ≤ π.parts.count k} := by
      rw [Fintype.card_subtype]
      congr 1
      ext π
      simp only [Finset.mem_filter, mem_smallestPartAtLeastSet, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hcount, hmin⟩
        exact ⟨hmin, hmin ▸ hcount⟩
      · rintro ⟨hmin, hcount⟩
        exact ⟨hmin.symm ▸ hcount, hmin⟩
    rw [hfib, Fintype.card_congr (smallestPartAtLeastFiberEquiv hm hk_pos hmk),
      Fintype.card_coe, pGe_def]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, mem_smallestPartAtLeastSet] at hπ
    have hcount : m ≤ π.parts.count k := hπ.2 ▸ hπ.1
    have hle : Multiset.replicate m k ≤ π.parts := replicate_le_parts_of_le_count hcount
    have hsum : (Multiset.replicate m k).sum ≤ π.parts.sum := by
      have hsub := tsub_add_cancel_of_le hle
      have hs := congrArg Multiset.sum hsub
      rw [Multiset.sum_add] at hs
      omega
    simp only [Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
    exact hmk hsum

/-- Specialization of `aSeqM_eq_sum` to `m = 2`: for `n ≥ 1`,
`a(n) = ∑ k ∈ Icc 1 n, (if 2 * k ≤ n then pGe k (n - 2 * k) else 0)`. -/
theorem aSeq_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    aSeq n = ∑ k ∈ Finset.Icc 1 n, (if 2 * k ≤ n then pGe k (n - 2 * k) else 0) :=
  aSeqM_eq_sum hn (by omega)

/-! ### Concrete Numerical Examples from the Paper -/

private theorem card_partition_zero : Fintype.card (Nat.Partition 0) = 1 :=
  Fintype.card_unique

private theorem card_partition_one : Fintype.card (Nat.Partition 1) = 1 :=
  Fintype.card_unique

private theorem two_mul_pentagonal_le_iff {k : ℤ} {n : ℕ} :
    pentagonal k ≤ n ↔ k * (3 * k - 1) ≤ 2 * (n : ℤ) := by
  rw [← Int.ofNat_le, ← Int.mul_le_mul_left (a := 2) (by omega), two_mul_natCast_pentagonal]

private theorem abs_le_two_of_pentagonal_le_seven {k : ℤ} (h : pentagonal k ≤ 7) :
    -2 ≤ k ∧ k ≤ 2 := by
  rw [two_mul_pentagonal_le_iff] at h
  have h1 : -2 ≤ k := by
    by_contra! hlt
    have hk : 3 ≤ -k := by omega
    have hmul : 10 ≤ -(3 * k - 1) := by omega
    have hprod : 30 ≤ (-k) * (-(3 * k - 1)) := by
      calc (30 : ℤ) = 3 * 10 := by norm_num
        _ ≤ (-k) * (-(3 * k - 1)) := Int.mul_le_mul hk hmul (by norm_num) (by omega)
    have heq : (-k) * (-(3 * k - 1)) = k * (3 * k - 1) := by ring
    omega
  have h2 : k ≤ 2 := by
    by_contra! hlt
    have hk : 3 ≤ k := by omega
    have hmul : 8 ≤ 3 * k - 1 := by omega
    have hprod : 24 ≤ k * (3 * k - 1) := by
      calc (24 : ℤ) = 3 * 8 := by norm_num
        _ ≤ k * (3 * k - 1) := Int.mul_le_mul hk hmul (by norm_num) (by omega)
    omega
  exact ⟨h1, h2⟩

private theorem filter_pentagonal_eq_pair {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    (Finset.Icc (-(n : ℕ) : ℤ) (n : ℕ)).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) =
      {-1, 1} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hne, hp⟩
    have hbd := abs_le_two_of_pentagonal_le_seven (hp.trans (by omega))
    rw [two_mul_pentagonal_le_iff] at hp
    rcases (by omega : k = -2 ∨ k = -1 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl)
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      rw [two_mul_pentagonal_le_iff]
      omega
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      rw [two_mul_pentagonal_le_iff]
      omega

private theorem filter_pentagonal_eq_triple {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≤ 6) :
    (Finset.Icc (-(n : ℕ) : ℤ) (n : ℕ)).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) =
      {-1, 1, 2} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hne, hp⟩
    have hbd := abs_le_two_of_pentagonal_le_seven (hp.trans (by omega))
    rw [two_mul_pentagonal_le_iff] at hp
    rcases (by omega : k = -2 ∨ k = -1 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      rw [two_mul_pentagonal_le_iff]
      omega
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      rw [two_mul_pentagonal_le_iff]
      omega
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      rw [two_mul_pentagonal_le_iff]
      omega

/-- The number of partitions of `2` (`Fintype.card (Nat.Partition 2)`) is `2`. -/
theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 2) (by omega)
  have hp_neg1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
  have hp_1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
  rw [filter_pentagonal_eq_pair le_rfl (by omega), Finset.sum_pair (by decide)] at h
  rw [show (-1 : ℤ) - 1 = -2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    show (Int.negOnePow (-2) : ℤ) = 1 by decide,
    show (Int.negOnePow 0 : ℤ) = 1 by decide,
    hp_neg1, hp_1, card_partition_zero, card_partition_one] at h
  omega

/-- The number of partitions of `3` (`Fintype.card (Nat.Partition 3)`) is `3`. -/
theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 3) (by omega)
  have hp_neg1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
  have hp_1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
  rw [filter_pentagonal_eq_pair (by omega) (by omega), Finset.sum_pair (by decide)] at h
  rw [show (-1 : ℤ) - 1 = -2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    show (Int.negOnePow (-2) : ℤ) = 1 by decide,
    show (Int.negOnePow 0 : ℤ) = 1 by decide,
    hp_neg1, hp_1, card_partition_one, card_partition_two] at h
  omega

/-- The number of partitions of `4` (`Fintype.card (Nat.Partition 4)`) is `5`. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 4) (by omega)
  have hp_neg1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
  have hp_1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
  rw [filter_pentagonal_eq_pair (by omega) le_rfl, Finset.sum_pair (by decide)] at h
  rw [show (-1 : ℤ) - 1 = -2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    show (Int.negOnePow (-2) : ℤ) = 1 by decide,
    show (Int.negOnePow 0 : ℤ) = 1 by decide,
    hp_neg1, hp_1, card_partition_two, card_partition_three] at h
  omega

/-- The number of partitions of `5` (`Fintype.card (Nat.Partition 5)`) is `7`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 5) (by omega)
  have hp_neg1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
  have hp_1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
  have hp_2 : pentagonal 2 = 5 := by norm_num [pentagonal_def]
  rw [filter_pentagonal_eq_triple le_rfl (by omega), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  rw [show (-1 : ℤ) - 1 = -2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    show (2 : ℤ) - 1 = 1 by rfl,
    show (Int.negOnePow (-2) : ℤ) = 1 by decide,
    show (Int.negOnePow 0 : ℤ) = 1 by decide,
    show (Int.negOnePow 1 : ℤ) = -1 by decide,
    hp_neg1, hp_1, hp_2, card_partition_zero, card_partition_three, card_partition_four] at h
  omega

/-- The number of partitions of `6` (`Fintype.card (Nat.Partition 6)`) is `11`. -/
theorem card_partition_six : Fintype.card (Nat.Partition 6) = 11 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 6) (by omega)
  have hp_neg1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
  have hp_1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
  have hp_2 : pentagonal 2 = 5 := by norm_num [pentagonal_def]
  rw [filter_pentagonal_eq_triple (by omega) le_rfl, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  rw [show (-1 : ℤ) - 1 = -2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    show (2 : ℤ) - 1 = 1 by rfl,
    show (Int.negOnePow (-2) : ℤ) = 1 by decide,
    show (Int.negOnePow 0 : ℤ) = 1 by decide,
    show (Int.negOnePow 1 : ℤ) = -1 by decide,
    hp_neg1, hp_1, hp_2, card_partition_one, card_partition_four, card_partition_five] at h
  omega

/-- The number of partitions of `7` (`Fintype.card (Nat.Partition 7)`) is `15`. -/
theorem card_partition_seven : Fintype.card (Nat.Partition 7) = 15 := by
  have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 7) (by omega)
  have hf :
      (Finset.Icc (-(7 : ℕ) : ℤ) (7 : ℕ)).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ 7) =
        {-2, -1, 1, 2} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hne, hp⟩
      have hbd := abs_le_two_of_pentagonal_le_seven hp
      omega
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨⟨by omega, by omega⟩, by omega, two_mul_pentagonal_le_iff.mpr (by norm_num)⟩
  have hp_neg2 : pentagonal (-2) = 7 := by norm_num [pentagonal_def]
  have hp_neg1 : pentagonal (-1) = 2 := by norm_num [pentagonal_def]
  have hp_1 : pentagonal 1 = 1 := by norm_num [pentagonal_def]
  have hp_2 : pentagonal 2 = 5 := by norm_num [pentagonal_def]
  rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  rw [show (-2 : ℤ) - 1 = -3 by rfl, show (-1 : ℤ) - 1 = -2 by rfl,
    show (1 : ℤ) - 1 = 0 by rfl, show (2 : ℤ) - 1 = 1 by rfl,
    show (Int.negOnePow (-3) : ℤ) = -1 by decide,
    show (Int.negOnePow (-2) : ℤ) = 1 by decide,
    show (Int.negOnePow 0 : ℤ) = 1 by decide,
    show (Int.negOnePow 1 : ℤ) = -1 by decide,
    hp_neg2, hp_neg1, hp_1, hp_2, card_partition_zero, card_partition_two,
    card_partition_five, card_partition_six] at h
  omega

private theorem pGe_two_two : pGe 2 2 = 1 := by
  have hsub : restrictedGe 2 2 = {Nat.Partition.indiscrete 2} := by
    ext π
    simp only [mem_restrictedGe, Finset.mem_singleton, Nat.Partition.ext_iff]
    constructor
    · intro h
      have hcard : π.parts.card ≤ 1 := by
        have hsum := π.parts.card_nsmul_le_sum (a := 2) h
        rw [smul_eq_mul, π.parts_sum] at hsum
        omega
      have hpos : 0 < π.parts.card := by
        rw [Multiset.card_pos]
        intro h0
        have := congrArg Multiset.sum h0
        simp [π.parts_sum] at this
      have h1 : π.parts.card = 1 := by omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
      have hasum := π.parts_sum
      rw [ha, Multiset.sum_singleton] at hasum
      subst hasum
      simp [ha]
    · rintro h a ha
      rw [h, Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at ha
      omega
  rw [pGe_def, hsub, Finset.card_singleton]

/-- The count `aSeq 1` of partitions of `1` whose smallest part occurs at least twice is `0`. -/
theorem aSeq_one : aSeq 1 = 0 := by
  rw [aSeq_eq_sum le_rfl]
  simp

/-- The count `aSeq 2` of partitions of `2` whose smallest part occurs at least twice is `1`. -/
theorem aSeq_two : aSeq 2 = 1 := by
  rw [aSeq_eq_sum (by omega)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  simp

/-- The count `aSeq 6` of partitions of `6` whose smallest part occurs at least twice is `7`. -/
theorem aSeq_six : aSeq 6 = 7 := by
  rw [aSeq_eq_sum (by omega)]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp [pGe_two_two, card_partition_four]

/-- The value `bSeqInt 1 = 0` (i.e., `2 * p(1) - p(2) = 0` for the partition count `p`). -/
theorem bSeqInt_one : bSeqInt 1 = 0 := by
  simp [bSeqInt_def, card_partition_two]

/-- The value `bSeqInt 2 = 1` (i.e., `2 * p(2) - p(3) = 1` for the partition count `p`). -/
theorem bSeqInt_two : bSeqInt 2 = 1 := by
  rw [bSeqInt_def, card_partition_two, card_partition_three]
  norm_num

/-- The value `bSeqInt 6 = 7` (i.e., `2 * p(6) - p(7) = 7` for the partition count `p`). -/
theorem bSeqInt_six : bSeqInt 6 = 7 := by
  simp [bSeqInt_def, card_partition_six, card_partition_seven]

private theorem parts_decomp_smallest_largest {n : ℕ} (π : n.Partition)
    (hsl : π.smallestPart < π.largestPart) :
    π.smallestPart ::ₘ π.largestPart ::ₘ
      ((π.parts.erase π.smallestPart).erase π.largestPart) = π.parts := by
  have hn : 0 < n := by
    by_contra! h0
    have h0' : n = 0 := by omega
    subst h0'
    simp at hsl
  have hs_mem : π.smallestPart ∈ π.parts := Nat.Partition.smallestPart_mem_parts hn π
  have hl_mem : π.largestPart ∈ π.parts := Nat.Partition.largestPart_mem_parts hn π
  have hl_mem' : π.largestPart ∈ π.parts.erase π.smallestPart :=
    (Multiset.mem_erase_of_ne hsl.ne').mpr hl_mem
  rw [Multiset.cons_erase hl_mem', Multiset.cons_erase hs_mem]

/-- The number `pFixedDiff 2 1` of partitions of `2` whose largest and smallest parts differ
by `1` equals `0`. -/
theorem pFixedDiff_two_one : pFixedDiff 2 1 = 0 := by
  rw [pFixedDiff_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rw [mem_fixedDiffSet] at hπ
  have hs_pos : 1 ≤ π.smallestPart := Nat.Partition.smallestPart_pos (by omega) π
  have hsl : π.smallestPart < π.largestPart := by omega
  have hsum := congrArg Multiset.sum (parts_decomp_smallest_largest π hsl)
  simp only [Multiset.sum_cons, π.parts_sum] at hsum
  omega

/-- The number `pFixedDiff 4 2` of partitions of `4` whose largest and smallest parts differ
by `2` equals `1`. -/
theorem pFixedDiff_four_two : pFixedDiff 4 2 = 1 := by
  let witness : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {3, 1} (by decide)
  have hw : witness.parts = {3, 1} := by simp [witness, Multiset.filter_eq_self]
  have hset : fixedDiffSet 4 2 = {witness} := by
    ext π
    simp only [mem_fixedDiffSet, Finset.mem_singleton, Nat.Partition.ext_iff]
    constructor
    · intro h
      have hs_pos : 1 ≤ π.smallestPart := Nat.Partition.smallestPart_pos (by omega) π
      have hsl : π.smallestPart < π.largestPart := by omega
      have hdecomp := parts_decomp_smallest_largest π hsl
      have hsum := congrArg Multiset.sum hdecomp
      simp only [Multiset.sum_cons, π.parts_sum] at hsum
      have hs1 : π.smallestPart = 1 := by omega
      have hl3 : π.largestPart = 3 := by omega
      have hrem0 : ((π.parts.erase π.smallestPart).erase π.largestPart).sum = 0 := by omega
      have hrem_empty : (π.parts.erase π.smallestPart).erase π.largestPart = 0 := by
        rw [Multiset.sum_eq_zero_iff] at hrem0
        exact Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
          have ha_pos := π.parts_pos (Multiset.erase_subset _ _ (Multiset.erase_subset _ _ ha))
          have ha0 := hrem0 a ha
          omega
      rw [hrem_empty, hs1, hl3] at hdecomp
      rw [← hdecomp, hw]
      exact Multiset.pair_comm 1 3
    · intro h
      have hs : witness.smallestPart = 1 := by
        rw [Nat.Partition.smallestPart_eq_iff (by omega), hw]
        simp
      have hl : witness.largestPart = 3 := by
        rw [Nat.Partition.largestPart_eq_iff (by omega), hw]
        simp
      have hπ : π = witness := Nat.Partition.ext h
      subst hπ
      omega
  rw [pFixedDiff_def, hset, Finset.card_singleton]

private def part93 : (12 : ℕ).Partition where
  parts := {9, 3}
  parts_pos := by simp
  parts_sum := by decide

private theorem part93_smallest : part93.smallestPart = 3 := by
  rw [Nat.Partition.smallestPart_eq_iff (by omega)]
  simp [part93]

private theorem part93_largest : part93.largestPart = 9 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  simp [part93]

private def part822 : (12 : ℕ).Partition where
  parts := {8, 2, 2}
  parts_pos := by simp
  parts_sum := by decide

private theorem part822_smallest : part822.smallestPart = 2 := by
  rw [Nat.Partition.smallestPart_eq_iff (by omega)]
  simp [part822]

private theorem part822_largest : part822.largestPart = 8 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  simp [part822]

private def part17 (q : (4 : ℕ).Partition) : (12 : ℕ).Partition where
  parts := 1 ::ₘ 7 ::ₘ q.parts
  parts_pos := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha1
    · omega
    · rcases Multiset.mem_cons.mp ha1 with rfl | ha2
      · omega
      · exact q.parts_pos ha2
  parts_sum := by simp [q.parts_sum]

private theorem part17_smallest (q : (4 : ℕ).Partition) : (part17 q).smallestPart = 1 := by
  rw [Nat.Partition.smallestPart_eq_iff (by omega)]
  refine ⟨by simp [part17], fun a ha ↦ (part17 q).parts_pos ha⟩

private theorem part17_largest (q : (4 : ℕ).Partition) : (part17 q).largestPart = 7 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  refine ⟨by simp [part17], fun a ha ↦ ?_⟩
  change a ∈ (1 ::ₘ 7 ::ₘ q.parts) at ha
  rcases Multiset.mem_cons.mp ha with rfl | ha1
  · omega
  · rcases Multiset.mem_cons.mp ha1 with rfl | ha2
    · omega
    · exact (q.le_of_mem_parts ha2).trans (by omega)

private def fixedDiff12_6Equiv :
    ↥(fixedDiffSet 12 6) ≃ Unit ⊕ Unit ⊕ (4 : ℕ).Partition where
  toFun := fun ⟨π, hπ⟩ ↦
    have hdiff : π.largestPart - π.smallestPart = 6 := mem_fixedDiffSet.mp hπ
    have hs_pos : 1 ≤ π.smallestPart := Nat.Partition.smallestPart_pos (by omega) π
    have hsl : π.smallestPart < π.largestPart := by omega
    have hsum := congrArg Multiset.sum (parts_decomp_smallest_largest π hsl)
    have hsum' : π.smallestPart + π.largestPart +
        ((π.parts.erase π.smallestPart).erase π.largestPart).sum = 12 := by
      simp only [Multiset.sum_cons, π.parts_sum] at hsum
      omega
    if hs3 : π.smallestPart = 3 then Sum.inl ()
    else if hs2 : π.smallestPart = 2 then Sum.inr (Sum.inl ())
    else
      Sum.inr (Sum.inr
        { parts := (π.parts.erase π.smallestPart).erase π.largestPart
          parts_pos := fun ha ↦
            π.parts_pos (Multiset.erase_subset _ _ (Multiset.erase_subset _ _ ha))
          parts_sum := by omega })
  invFun := fun x ↦ match x with
    | Sum.inl () => ⟨part93, by rw [mem_fixedDiffSet, part93_smallest, part93_largest]⟩
    | Sum.inr (Sum.inl ()) =>
      ⟨part822, by rw [mem_fixedDiffSet, part822_smallest, part822_largest]⟩
    | Sum.inr (Sum.inr q) =>
      ⟨part17 q, by rw [mem_fixedDiffSet, part17_smallest q, part17_largest q]⟩
  left_inv := by
    rintro ⟨π, hπ⟩
    have hdiff : π.largestPart - π.smallestPart = 6 := mem_fixedDiffSet.mp hπ
    have hs_pos : 1 ≤ π.smallestPart := Nat.Partition.smallestPart_pos (by omega) π
    have hsl : π.smallestPart < π.largestPart := by omega
    have hdecomp := parts_decomp_smallest_largest π hsl
    have hsum := congrArg Multiset.sum hdecomp
    have hsum' : π.smallestPart + π.largestPart +
        ((π.parts.erase π.smallestPart).erase π.largestPart).sum = 12 := by
      simp only [Multiset.sum_cons, π.parts_sum] at hsum
      omega
    dsimp
    split_ifs with hs3 hs2
    · ext1
      apply Nat.Partition.ext
      have hl9 : π.largestPart = 9 := by omega
      have hrem0 : ((π.parts.erase π.smallestPart).erase π.largestPart).sum = 0 := by omega
      have hrem_empty : (π.parts.erase π.smallestPart).erase π.largestPart = 0 := by
        rw [Multiset.sum_eq_zero_iff] at hrem0
        exact Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
          have ha_pos := π.parts_pos (Multiset.erase_subset _ _ (Multiset.erase_subset _ _ ha))
          have ha0 := hrem0 a ha
          omega
      rw [hrem_empty, hs3, hl9] at hdecomp
      change part93.parts = π.parts
      rw [← hdecomp]
      exact Multiset.pair_comm 9 3
    · ext1
      apply Nat.Partition.ext
      have hl8 : π.largestPart = 8 := by omega
      set r := (π.parts.erase π.smallestPart).erase π.largestPart
      have hrsum : r.sum = 2 := by omega
      have hrge : ∀ a ∈ r, 2 ≤ a := fun a ha ↦ by
        have ha' : a ∈ π.parts := Multiset.erase_subset _ _ (Multiset.erase_subset _ _ ha)
        exact hs2 ▸ Nat.Partition.smallestPart_le_of_mem ha'
      have hrcard_le : r.card ≤ 1 := by
        have h := r.card_nsmul_le_sum (a := 2) hrge
        rw [smul_eq_mul, hrsum] at h
        omega
      have hrcard_pos : 0 < r.card := by
        rw [Multiset.card_pos]
        intro h0
        have := congrArg Multiset.sum h0
        simp [hrsum] at this
      have hrcard1 : r.card = 1 := by omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hrcard1
      have hasum := hrsum
      rw [ha, Multiset.sum_singleton] at hasum
      subst hasum
      rw [ha, hs2, hl8] at hdecomp
      change part822.parts = π.parts
      rw [← hdecomp]
      change 8 ::ₘ 2 ::ₘ {2} = 2 ::ₘ 8 ::ₘ {2}
      exact Multiset.cons_swap 8 2 {2}
    · ext1
      apply Nat.Partition.ext
      have hs1 : π.smallestPart = 1 := by omega
      have hl7 : π.largestPart = 7 := by omega
      change (part17 _).parts = π.parts
      dsimp [part17]
      rw [← hs1, ← hl7]
      exact hdecomp
  right_inv := by
    rintro (⟨⟩ | ⟨⟩ | q)
    · dsimp
      split_ifs with h3 h2
      · rfl
      · exfalso; exact h3 part93_smallest
      · exfalso; exact h3 part93_smallest
    · dsimp
      split_ifs with h3 h2
      · exfalso; rw [part822_smallest] at h3; omega
      · rfl
      · exfalso; exact h2 part822_smallest
    · dsimp
      split_ifs with h3 h2
      · exfalso; rw [part17_smallest] at h3; omega
      · exfalso; rw [part17_smallest] at h2; omega
      · congr 2
        ext1
        change ((part17 q).parts.erase (part17 q).smallestPart).erase (part17 q).largestPart =
          q.parts
        rw [part17_smallest, part17_largest]
        dsimp [part17]
        rw [Multiset.erase_cons_head, Multiset.erase_cons_head]

/-- The number `pFixedDiff 12 6` of partitions of `12` whose largest and smallest parts
differ by `6` equals `7`. -/
theorem pFixedDiff_twelve_six : pFixedDiff 12 6 = 7 := by
  rw [pFixedDiff_def, ← Fintype.card_coe, Fintype.card_congr fixedDiff12_6Equiv]
  simp [card_partition_four]

end Papers.arxiv_2112_07762

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Recurrent Sums and
   Partition Identities", arXiv:2101.09089 (v1), https://arxiv.org/abs/2101.09089, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.167-199. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09089.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_09089.PartitionIdentities
import Papers.arxiv_2101_09089.Variation

/-!
# Reduction Theorem for Equal-Sequence Recurrent Sums and Particular Cases

This module formalizes the reduction theorem expressing equal-sequence recurrent sums
$\hat{R}_{m, q, n}$ in terms of non-recurrent power sums over integer partitions, together with
its corollaries, binomial-coefficient partition identities, and explicit formulas for orders
$m = 1, 2, 3, 4$, from Sections 4.2 and 4.3 of Roudy El Haddad, *Recurrent Sums and Partition
Identities* (`arXiv:2101.09089v1`).

## Main declarations

- `Papers.arxiv_2101_09089.reduction_theorem`: the reduction theorem expressing
  $\hat{R}_{m, q, n}$ as a partition-weighted sum of products of power sums
  $\sum_{N=q}^n a_N^i$, proved by induction on $n$ via the binomial theorem, sub-partition
  reindexing, the binomial-shifted partition identity, and the equal-sequence variation formula.
- `Papers.arxiv_2101_09089.reduction_theorem_one`: specialization of `reduction_theorem` to
  lower bound $q = 1$.
- `Papers.arxiv_2101_09089.sum_partition_choose_formula`: binomial-coefficient partition
  identity $\sum_{\sum i y_i = m} \prod_{i=1}^m \frac{1}{y_i!} (n / i)^{y_i} = \binom{n+m-1}{m}$.
- `Papers.arxiv_2101_09089.sum_partition_choose_one`,
  `Papers.arxiv_2101_09089.sum_partition_choose_two`,
  `Papers.arxiv_2101_09089.sum_partition_choose_three`: explicit evaluations for $n = 1, 2, 3$.
- `Papers.arxiv_2101_09089.partition_sum_one`,
  `Papers.arxiv_2101_09089.partition_sum_two`,
  `Papers.arxiv_2101_09089.partition_sum_three`,
  `Papers.arxiv_2101_09089.partition_sum_four`: explicit evaluations of the partition sum for an
  arbitrary sequence $s : \mathbb{N} \to R$ at $m = 1, 2, 3, 4$.
- `Papers.arxiv_2101_09089.sameRecurrentSum_one_reduction`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_two_reduction`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_three_reduction`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_four_reduction`: explicit reduction formulas for
  equal-sequence recurrent sums of orders $m = 1, 2, 3, 4$.

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`):
  - Section 4.2: Theorem 4.1 (``, L980–1104), Corollary 4.1
    (``, L1106–1111), Corollary 4.2 (``, L1114–1131),
    and Examples for $n = 1, 2, 3$ (L1132–1152).
  - Section 4.3: Particular cases for $m = 1, 2, 3, 4$ (L1154–1183), stated for general lower
    bound $q$ (with $q = 1$ as a direct specialization).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09089

/-! ### Auxiliary lemmas for the inductive proof of the reduction theorem -/

private theorem partition_sum_empty {R : Type*} [Field R] (m : ℕ) (hm : 1 ≤ m) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
      (1 / ((p.parts.count i).factorial : R)) * ((1 / (i : R)) * 0) ^ p.parts.count i) = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hne : p.parts ≠ 0 := by
    intro h0
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
  have hiIcc : i ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨p.parts_pos hi, Nat.Partition.le_of_mem_parts hi⟩
  have hcnt : p.parts.count i ≠ 0 := Multiset.count_ne_zero.mpr hi
  refine Finset.prod_eq_zero hiIcc ?_
  rw [mul_zero, zero_pow hcnt, mul_zero]

private theorem reduction_base_case {R : Type*} [Field R] [CharZero R]
    (a : ℕ → R) (m q : ℕ) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
      (1 / ((p.parts.count i).factorial : R)) *
        ((1 / (i : R)) * ∑ N ∈ Finset.Icc q q, a N ^ i) ^ p.parts.count i) = a q ^ m := by
  have : Algebra ℚ R := (Rat.castHom R).toAlgebra
  have hterm : ∀ p : Nat.Partition m,
      (∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q q, a N ^ i) ^ p.parts.count i) =
      a q ^ m * ∏ i ∈ Finset.Icc 1 m,
        (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
    intro p
    calc
      (∏ i ∈ Finset.Icc 1 m,
          (1 / ((p.parts.count i).factorial : R)) *
            ((1 / (i : R)) * ∑ N ∈ Finset.Icc q q, a N ^ i) ^ p.parts.count i)
        = ∏ i ∈ Finset.Icc 1 m,
            (a q ^ (i * p.parts.count i) *
              ((1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.Icc_self, Finset.sum_singleton, mul_pow, one_div_pow, ← pow_mul]
          ring
      _ = (∏ i ∈ Finset.Icc 1 m, a q ^ (i * p.parts.count i)) *
            ∏ i ∈ Finset.Icc 1 m,
              (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) :=
          Finset.prod_mul_distrib
      _ = a q ^ (∑ i ∈ Finset.Icc 1 m, i * p.parts.count i) *
            ∏ i ∈ Finset.Icc 1 m,
              (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = a q ^ m * ∏ i ∈ Finset.Icc 1 m,
            (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
          rw [sum_mul_partCount p]
  simp_rw [hterm, ← Finset.mul_sum, sum_partition_weight (R := R) m, mul_one]

private def vecToPartition {m j : ℕ} (f : Finset.Icc 1 m → ℕ)
    (hsum : ∑ i : Finset.Icc 1 m, i.1 * f i = j) : Nat.Partition j where
  parts := ∑ i : Finset.Icc 1 m, Multiset.replicate (f i) i.1
  parts_pos := fun {k} hk ↦ by
    obtain ⟨i, _, hki⟩ := Multiset.mem_sum.mp hk
    rw [Multiset.mem_replicate] at hki
    have hi := (Finset.mem_Icc.mp i.2).1
    omega
  parts_sum := by
    rw [Multiset.sum_sum, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private theorem vecToPartition_count {m j : ℕ} (f : Finset.Icc 1 m → ℕ)
    (hsum : ∑ i : Finset.Icc 1 m, i.1 * f i = j) (k : ℕ) :
    (vecToPartition f hsum).parts.count k =
      if hk : k ∈ Finset.Icc 1 m then f ⟨k, hk⟩ else 0 := by
  change (∑ i : Finset.Icc 1 m, Multiset.replicate (f i) i.1).count k = _
  rw [Multiset.count_sum']
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hval : i.1 ≠ k := fun h ↦ hne (Subtype.ext h)
      simp [Multiset.count_replicate, hval]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hval : i.1 ≠ k := fun h ↦ hk (h ▸ i.2)
    simp [Multiset.count_replicate, hval]

private theorem prod_expand_subpartitions {R : Type*} [Field R]
    (a : ℕ → R) (m q n : ℕ) (hqn : q ≤ n + 1) (p : Nat.Partition m) :
    (∏ i ∈ Finset.Icc 1 m,
      (1 / ((p.parts.count i).factorial : R)) *
        ((1 / (i : R)) * ∑ N ∈ Finset.Icc q (n + 1), a N ^ i) ^ p.parts.count i) =
    ∑ j ∈ Finset.range (m + 1), ∑ φ : Nat.Partition j,
      a (n + 1) ^ (m - j) *
        (∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q n, a N ^ i) ^ φ.parts.count i) *
        (∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (φ.parts.count i) : R) /
            ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) := by
  let S : ℕ → R := fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i
  let A : (i : Finset.Icc 1 m) → ℕ → R := fun i c ↦
    ((p.parts.count i.1).choose c : R) /
      ((i.1 : R) ^ p.parts.count i.1 * ((p.parts.count i.1).factorial : R)) *
      S i.1 ^ c * a (n + 1) ^ (i.1 * (p.parts.count i.1 - c))
  have h1 :
      (∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q (n + 1), a N ^ i) ^ p.parts.count i) =
      ∏ i : Finset.Icc 1 m, ∑ c ∈ Finset.range (p.parts.count i.1 + 1), A i c := by
    rw [← Finset.prod_coe_sort (Finset.Icc 1 m)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_Icc_succ_top hqn, mul_pow, one_div_pow, add_pow, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [A, S]
    rw [← pow_mul]
    ring
  let box : Finset (Finset.Icc 1 m → ℕ) :=
    Fintype.piFinset fun i : Finset.Icc 1 m ↦ Finset.range (p.parts.count i.1 + 1)
  rw [h1, Finset.prod_univ_sum]
  change (∑ f ∈ box, ∏ i : Finset.Icc 1 m, A i (f i)) = _
  have hterm : ∀ f ∈ box,
      (∏ i : Finset.Icc 1 m, A i (f i)) =
      a (n + 1) ^ (m - ∑ i : Finset.Icc 1 m, i.1 * f i) *
        (∏ i : Finset.Icc 1 m, S i.1 ^ f i) *
        (∏ i : Finset.Icc 1 m,
          ((p.parts.count i.1).choose (f i) : R) /
            ((i.1 : R) ^ p.parts.count i.1 * ((p.parts.count i.1).factorial : R))) := by
    intro f hf
    have hle : ∀ i : Finset.Icc 1 m, f i ≤ p.parts.count i.1 := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))
    have hsum_sub :
        (∑ i : Finset.Icc 1 m, i.1 * (p.parts.count i.1 - f i)) =
          m - ∑ i : Finset.Icc 1 m, i.1 * f i := by
      have hadd :
          (∑ i : Finset.Icc 1 m, i.1 * (p.parts.count i.1 - f i)) +
            (∑ i : Finset.Icc 1 m, i.1 * f i) = m := by
        rw [← Finset.sum_add_distrib]
        calc
          (∑ i : Finset.Icc 1 m, (i.1 * (p.parts.count i.1 - f i) + i.1 * f i))
            = ∑ i : Finset.Icc 1 m, i.1 * p.parts.count i.1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_add, Nat.sub_add_cancel (hle i)]
          _ = ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i :=
              Finset.sum_coe_sort (Finset.Icc 1 m) (fun i ↦ i * p.parts.count i)
          _ = m := sum_mul_partCount p
      omega
    calc
      (∏ i : Finset.Icc 1 m, A i (f i))
        = (∏ i : Finset.Icc 1 m,
            ((p.parts.count i.1).choose (f i) : R) /
              ((i.1 : R) ^ p.parts.count i.1 * ((p.parts.count i.1).factorial : R))) *
          (∏ i : Finset.Icc 1 m, S i.1 ^ f i) *
          (∏ i : Finset.Icc 1 m, a (n + 1) ^ (i.1 * (p.parts.count i.1 - f i))) := by
          simp only [A, Finset.prod_mul_distrib]
      _ = a (n + 1) ^ (m - ∑ i : Finset.Icc 1 m, i.1 * f i) *
            (∏ i : Finset.Icc 1 m, S i.1 ^ f i) *
            (∏ i : Finset.Icc 1 m,
              ((p.parts.count i.1).choose (f i) : R) /
                ((i.1 : R) ^ p.parts.count i.1 * ((p.parts.count i.1).factorial : R))) := by
          rw [Finset.prod_pow_eq_pow_sum, hsum_sub]
          ring
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ f ∈ box, (∑ i : Finset.Icc 1 m, i.1 * f i) ∈ Finset.range (m + 1) := by
    intro f hf
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc
      ∑ i : Finset.Icc 1 m, i.1 * f i
        ≤ ∑ i : Finset.Icc 1 m, i.1 * p.parts.count i.1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left i.1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i)))
      _ = ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i :=
          Finset.sum_coe_sort (Finset.Icc 1 m) (fun i ↦ i * p.parts.count i)
      _ = m := sum_mul_partCount p
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilter_eq :
      (∑ φ : Nat.Partition j,
        a (n + 1) ^ (m - j) *
          (∏ i ∈ Finset.Icc 1 m, S i ^ φ.parts.count i) *
          (∏ i ∈ Finset.Icc 1 m,
            ((p.parts.count i).choose (φ.parts.count i) : R) /
              ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)))) =
      ∑ φ : Nat.Partition j with ∀ i ∈ Finset.Icc 1 m, φ.parts.count i ≤ p.parts.count i,
        a (n + 1) ^ (m - j) *
          (∏ i ∈ Finset.Icc 1 m, S i ^ φ.parts.count i) *
          (∏ i ∈ Finset.Icc 1 m,
            ((p.parts.count i).choose (φ.parts.count i) : R) /
              ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun φ _ hnp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnp
    push Not at hnp
    obtain ⟨i, hi, hlt⟩ := hnp
    have hzero :
        (∏ k ∈ Finset.Icc 1 m,
          ((p.parts.count k).choose (φ.parts.count k) : R) /
            ((k : R) ^ p.parts.count k * ((p.parts.count k).factorial : R))) = 0 :=
      Finset.prod_eq_zero hi (by simp [Nat.choose_eq_zero_of_lt hlt])
    rw [hzero, mul_zero]
  rw [hfilter_eq]
  refine Finset.sum_bij (fun f hf ↦ vecToPartition f (Finset.mem_filter.mp hf).2) ?_ ?_ ?_ ?_
  · intro f hf
    have hfbox : f ∈ box := (Finset.mem_filter.mp hf).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    rw [vecToPartition_count, dite_eq_left hi]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hfbox ⟨i, hi⟩))
  · intro f₁ hf₁ f₂ hf₂ heq
    funext i
    have hparts : (vecToPartition f₁ (Finset.mem_filter.mp hf₁).2).parts.count i.1 =
        (vecToPartition f₂ (Finset.mem_filter.mp hf₂).2).parts.count i.1 := by
      rw [heq]
    simpa [vecToPartition_count, i.2] using hparts
  · intro φ hφ
    have hdom := (Finset.mem_filter.mp hφ).2
    let f : Finset.Icc 1 m → ℕ := fun i ↦ φ.parts.count i.1
    have hsum : ∑ i : Finset.Icc 1 m, i.1 * f i = j := by
      rw [Finset.sum_coe_sort (Finset.Icc 1 m) (fun i ↦ i * φ.parts.count i)]
      calc
        ∑ i ∈ Finset.Icc 1 m, i * φ.parts.count i
          = ∑ i ∈ Finset.Icc 1 j, i * φ.parts.count i := by
            symm
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right hjm) fun i hi hni ↦ ?_
            rw [Finset.mem_Icc] at hi hni
            rw [partCount_eq_zero_of_gt φ (by omega), mul_zero]
        _ = j := sum_mul_partCount φ
    have hfmem : f ∈ box.filter (fun g ↦ ∑ i : Finset.Icc 1 m, i.1 * g i = j) := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hsum⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hdom i.1 i.2))
    refine ⟨f, hfmem, ?_⟩
    apply Nat.Partition.ext
    ext k
    rw [vecToPartition_count]
    split_ifs with hk
    · rfl
    · rw [Finset.mem_Icc] at hk
      rcases k.eq_zero_or_pos with rfl | hkpos
      · symm
        exact Multiset.count_eq_zero.mpr fun hmem ↦ (φ.parts_pos hmem).false
      · symm
        exact partCount_eq_zero_of_gt φ (by omega)
  · intro f hf
    have hsum : ∑ i : Finset.Icc 1 m, i.1 * f i = j := (Finset.mem_filter.mp hf).2
    rw [← Finset.prod_coe_sort (Finset.Icc 1 m), ← Finset.prod_coe_sort (Finset.Icc 1 m)]
    congr 1
    · congr 1
      · rw [hsum]
      · exact Finset.prod_congr rfl fun i _ ↦ by rw [vecToPartition_count, dite_eq_left i.2]
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [vecToPartition_count, dite_eq_left i.2]

private theorem reduction_step {R : Type*} [Field R] [CharZero R]
    (a : ℕ → R) (m q n : ℕ) (hqn : q ≤ n + 1)
    (ih : ∀ j, sameRecurrentSum a j q n =
      ∑ φ : Nat.Partition j, ∏ i ∈ Finset.Icc 1 j,
        (1 / ((φ.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ φ.parts.count i) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
      (1 / ((p.parts.count i).factorial : R)) *
        ((1 / (i : R)) * ∑ N ∈ Finset.Icc q (n + 1), a N ^ i) ^ p.parts.count i) =
    sameRecurrentSum a m q (n + 1) := by
  have : Algebra ℚ R := (Rat.castHom R).toAlgebra
  let S : ℕ → R := fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i
  calc
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q (n + 1), a N ^ i) ^ p.parts.count i)
      = ∑ p : Nat.Partition m, ∑ j ∈ Finset.range (m + 1), ∑ φ : Nat.Partition j,
          a (n + 1) ^ (m - j) * (∏ i ∈ Finset.Icc 1 m, S i ^ φ.parts.count i) *
            (∏ i ∈ Finset.Icc 1 m,
              ((p.parts.count i).choose (φ.parts.count i) : R) /
                ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) :=
        Finset.sum_congr rfl fun p _ ↦ prod_expand_subpartitions a m q n hqn p
    _ = ∑ j ∈ Finset.range (m + 1), ∑ p : Nat.Partition m, ∑ φ : Nat.Partition j,
          a (n + 1) ^ (m - j) * (∏ i ∈ Finset.Icc 1 m, S i ^ φ.parts.count i) *
            (∏ i ∈ Finset.Icc 1 m,
              ((p.parts.count i).choose (φ.parts.count i) : R) /
                ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range (m + 1), ∑ φ : Nat.Partition j, ∑ p : Nat.Partition m,
          a (n + 1) ^ (m - j) * (∏ i ∈ Finset.Icc 1 m, S i ^ φ.parts.count i) *
            (∏ i ∈ Finset.Icc 1 m,
              ((p.parts.count i).choose (φ.parts.count i) : R) /
                ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j ∈ Finset.range (m + 1), a (n + 1) ^ (m - j) *
          ∑ φ : Nat.Partition j, ∏ i ∈ Finset.Icc 1 j,
            (1 / ((φ.parts.count i).factorial : R)) * ((1 / (i : R)) * S i) ^ φ.parts.count i := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        rw [← Finset.mul_sum, sum_partition_choose_weight (R := R) φ hjm, mul_assoc,
          ← Finset.prod_mul_distrib]
        congr 1
        symm
        refine Finset.prod_subset (Finset.Icc_subset_Icc_right hjm) ?_ |>.trans ?_
        · intro i hi hni
          rw [Finset.mem_Icc] at hi hni
          rw [partCount_eq_zero_of_gt φ (by omega)]
          simp
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_pow, one_div_pow]
          ring
    _ = ∑ j ∈ Finset.range (m + 1), a (n + 1) ^ (m - j) * sameRecurrentSum a j q n :=
        Finset.sum_congr rfl fun j _ ↦ by rw [ih j]
    _ = sameRecurrentSum a m q (n + 1) := (sameRecurrentSum_variation a m hqn).symm

/-! ### Reduction theorem and corollaries -/

/-- The reduction theorem for equal-sequence recurrent sums: for any sequence $a : \mathbb{N} \to R$
over a field of characteristic zero and any $m, q, n \in \mathbb{N}$, the nested recurrent sum
$\hat{R}_{m, q, n}$ equals the partition sum
$\sum_{p \vdash m} \prod_{i=1}^m \frac{1}{y_i!} \left(\frac{1}{i} \sum_{N=q}^n a_N^i\right)^{y_i}$,
where $y_i$ denotes the multiplicity of part $i$ in $p$. -/
theorem reduction_theorem {R : Type*} [Field R] [CharZero R] (a : ℕ → R) (m q n : ℕ) :
    sameRecurrentSum a m q n =
      ∑ p : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / ((p.parts.count i).factorial : R)) *
            ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i := by
  by_cases hlt : n < q
  · rcases m.eq_zero_or_pos with rfl | hmpos
    · simp
    · rw [sameRecurrentSum_of_lt a hmpos hlt]
      symm
      simpa [Finset.Icc_eq_empty_of_lt hlt] using partition_sum_empty (R := R) m hmpos
  · have hqn : q ≤ n := Nat.le_of_not_lt hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqn
    clear hlt hqn
    induction d generalizing m with
    | zero =>
      rw [Nat.add_zero, sameRecurrentSum_self, reduction_base_case]
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact (reduction_step a m q (q + d) (by omega) ih).symm

/-- Specialization of `reduction_theorem` to lower bound $q = 1$. -/
theorem reduction_theorem_one {R : Type*} [Field R] [CharZero R] (a : ℕ → R) (m n : ℕ) :
    sameRecurrentSum a m 1 n =
      ∑ p : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / ((p.parts.count i).factorial : R)) *
            ((1 / (i : R)) * ∑ N ∈ Finset.Icc 1 n, a N ^ i) ^ p.parts.count i :=
  reduction_theorem a m 1 n

/-- Binomial-coefficient partition identity: for all $m, n \in \mathbb{N}$,
$\sum_{p \vdash m} \prod_{i=1}^m \frac{1}{y_i!} (n / i)^{y_i} = \binom{n + m - 1}{m}$. -/
theorem sum_partition_choose_formula {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    (∑ p : Nat.Partition m,
      ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) * ((n : R) / (i : R)) ^ p.parts.count i) =
      ((n + m - 1).choose m : R) := by
  have h := reduction_theorem_one (fun _ ↦ (1 : R)) m n
  rw [sameRecurrentSum_const_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
    one_div_mul_eq_div]

/-- Evaluation of the binomial-coefficient partition identity at $n = 1$: the cycle-index sum over
partitions of $m$ equals $1$. -/
theorem sum_partition_choose_one {R : Type*} [Field R] [CharZero R] (m : ℕ) :
    (∑ p : Nat.Partition m,
      ∏ i ∈ Finset.Icc 1 m,
        (1 : R) / (((p.parts.count i).factorial : R) * (i : R) ^ p.parts.count i)) = 1 := by
  have h := sum_partition_choose_formula (R := R) m 1
  have hcast : ((1 + m - 1).choose m : R) = 1 := by
    rw [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one]
  rw [hcast] at h
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_).trans h
  rw [Nat.cast_one, one_div_pow]
  ring

/-- Evaluation of the binomial-coefficient partition identity at $n = 2$:
$\sum_{p \vdash m} \prod_{i=1}^m \frac{2^{y_i}}{y_i!\, i^{y_i}} = m + 1$. -/
theorem sum_partition_choose_two {R : Type*} [Field R] [CharZero R] (m : ℕ) :
    (∑ p : Nat.Partition m,
      ∏ i ∈ Finset.Icc 1 m,
        (2 : R) ^ p.parts.count i /
          (((p.parts.count i).factorial : R) * (i : R) ^ p.parts.count i)) = (m : R) + 1 := by
  have h := sum_partition_choose_formula (R := R) m 2
  have hcast : ((2 + m - 1).choose m : R) = (m : R) + 1 := by
    have hsub : 2 + m - 1 = m + 1 := by omega
    rw [hsub, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  rw [hcast] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_ofNat, div_pow]
  ring

/-- Evaluation of the binomial-coefficient partition identity at $n = 3$:
$\sum_{p \vdash m} \prod_{i=1}^m \frac{3^{y_i}}{y_i!\, i^{y_i}} = \frac{(m + 1)(m + 2)}{2}$. -/
theorem sum_partition_choose_three {R : Type*} [Field R] [CharZero R] (m : ℕ) :
    (∑ p : Nat.Partition m,
      ∏ i ∈ Finset.Icc 1 m,
        (3 : R) ^ p.parts.count i /
          (((p.parts.count i).factorial : R) * (i : R) ^ p.parts.count i)) =
      ((m : R) + 1) * ((m : R) + 2) / 2 := by
  have h := sum_partition_choose_formula (R := R) m 3
  have hcast : ((3 + m - 1).choose m : R) = ((m : R) + 1) * ((m : R) + 2) / 2 := by
    have hsub : 3 + m - 1 = m + 2 := by omega
    have hnat : 2 * (m + 2).choose m = (m + 1) * (m + 2) := by
      have hsymm : (m + 2).choose m = (m + 2).choose 2 := by
        simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (by omega : m ≤ m + 2)).symm
      rw [hsymm, Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
      have heven : 2 ∣ (m + 2) * (m + 1) := (Nat.even_mul_pred_self (m + 2)).two_dvd
      have hmul := Nat.mul_div_cancel' heven
      linarith
    have hR : (2 : R) * ((m + 2).choose m : R) = ((m : R) + 1) * ((m : R) + 2) := by
      exact_mod_cast hnat
    rw [hsub, eq_div_iff (two_ne_zero (α := R)), mul_comm]
    exact hR
  rw [hcast] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_ofNat, div_pow]
  ring

/-! ### Explicit partition sums and particular cases for `m = 1, 2, 3, 4` -/

/-- Explicit evaluation of the cycle-index partition sum at $m = 1$ for any sequence
$s : \mathbb{N} \to R$. -/
theorem partition_sum_one {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    (∑ p : Nat.Partition 1,
      ∏ i ∈ Finset.Icc 1 1,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * s i) ^ p.parts.count i) = s 1 := by
  have : Algebra ℚ R := (Rat.castHom R).toAlgebra
  rw [partition_seq_sum_eq_completeBellPoly (R := R) s 1, Combinatorics.completeBellPoly_one]
  norm_num

/-- Explicit evaluation of the cycle-index partition sum at $m = 2$ for any sequence
$s : \mathbb{N} \to R$. -/
theorem partition_sum_two {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    (∑ p : Nat.Partition 2,
      ∏ i ∈ Finset.Icc 1 2,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * s i) ^ p.parts.count i) =
      (1 / 2 : R) * s 1 ^ 2 + (1 / 2 : R) * s 2 := by
  have : Algebra ℚ R := (Rat.castHom R).toAlgebra
  rw [partition_seq_sum_eq_completeBellPoly (R := R) s 2, Combinatorics.completeBellPoly_two]
  norm_num
  ring

/-- Explicit evaluation of the cycle-index partition sum at $m = 3$ for any sequence
$s : \mathbb{N} \to R$. -/
theorem partition_sum_three {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    (∑ p : Nat.Partition 3,
      ∏ i ∈ Finset.Icc 1 3,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * s i) ^ p.parts.count i) =
      (1 / 6 : R) * s 1 ^ 3 + (1 / 2 : R) * s 1 * s 2 + (1 / 3 : R) * s 3 := by
  have : Algebra ℚ R := (Rat.castHom R).toAlgebra
  rw [partition_seq_sum_eq_completeBellPoly (R := R) s 3, Combinatorics.completeBellPoly_three]
  norm_num
  ring

/-- Explicit evaluation of the cycle-index partition sum at $m = 4$ for any sequence
$s : \mathbb{N} \to R$. -/
theorem partition_sum_four {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    (∑ p : Nat.Partition 4,
      ∏ i ∈ Finset.Icc 1 4,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * s i) ^ p.parts.count i) =
      (1 / 24 : R) * s 1 ^ 4 + (1 / 4 : R) * s 1 ^ 2 * s 2 +
        (1 / 3 : R) * s 1 * s 3 + (1 / 8 : R) * s 2 ^ 2 + (1 / 4 : R) * s 4 := by
  have : Algebra ℚ R := (Rat.castHom R).toAlgebra
  rw [partition_seq_sum_eq_completeBellPoly (R := R) s 4,
    Combinatorics.completeBellPoly_succ_eq_sum_choose]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, Combinatorics.completeBellPoly_zero,
    Combinatorics.completeBellPoly_one, Combinatorics.completeBellPoly_two,
    Combinatorics.completeBellPoly_three]
  norm_num
  ring

/-- Explicit reduction formula for the order-1 equal-sequence recurrent sum. -/
theorem sameRecurrentSum_one_reduction {R : Type*} [Field R] [CharZero R]
    (a : ℕ → R) (q n : ℕ) :
    sameRecurrentSum a 1 q n = ∑ N ∈ Finset.Icc q n, a N := by
  rw [reduction_theorem, partition_sum_one]
  simp

/-- Explicit reduction formula for the order-2 equal-sequence recurrent sum. -/
theorem sameRecurrentSum_two_reduction {R : Type*} [Field R] [CharZero R]
    (a : ℕ → R) (q n : ℕ) :
    sameRecurrentSum a 2 q n =
      (1 / 2 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 2 +
        (1 / 2 : R) * (∑ N ∈ Finset.Icc q n, a N ^ 2) := by
  rw [reduction_theorem, partition_sum_two]
  simp

/-- Explicit reduction formula for the order-3 equal-sequence recurrent sum. -/
theorem sameRecurrentSum_three_reduction {R : Type*} [Field R] [CharZero R]
    (a : ℕ → R) (q n : ℕ) :
    sameRecurrentSum a 3 q n =
      (1 / 6 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 3 +
        (1 / 2 : R) * (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, a N ^ 2) +
        (1 / 3 : R) * (∑ N ∈ Finset.Icc q n, a N ^ 3) := by
  rw [reduction_theorem, partition_sum_three]
  simp

/-- Explicit reduction formula for the order-4 equal-sequence recurrent sum. -/
theorem sameRecurrentSum_four_reduction {R : Type*} [Field R] [CharZero R]
    (a : ℕ → R) (q n : ℕ) :
    sameRecurrentSum a 4 q n =
      (1 / 24 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 4 +
        (1 / 4 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 2 * (∑ N ∈ Finset.Icc q n, a N ^ 2) +
        (1 / 3 : R) * (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, a N ^ 3) +
        (1 / 8 : R) * (∑ N ∈ Finset.Icc q n, a N ^ 2) ^ 2 +
        (1 / 4 : R) * (∑ N ∈ Finset.Icc q n, a N ^ 4) := by
  rw [reduction_theorem, partition_sum_four]
  simp

end Papers.arxiv_2101_09089

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00821.Partitions

import Mathlib.Algebra.BigOperators.Field

/-!
# Subpartition Binomial-Multiplicity Identities and Pochhammer Weight Sums

This module builds on `Papers.arxiv_2102_00821.Partitions` to prove subpartition
binomial-multiplicity reduction formulas for signed and unsigned partition weights, rising and
falling Pochhammer polynomial generating identities, natural-number binomial specializations, and
explicit non-vacuity and sharpness witnesses on partitions of `3`.

## Main declarations

- `prod_Icc_choose_count_parts_of_le`, `prod_choose_count_parts_eq_zero_of_not_forall_le`,
  `sum_filter_count_le_mul_prod_choose`: multiplicity-binomial truncation and support restriction
  lemmas.
- `sum_filter_count_le_altWeight_mul_choose`, `sum_altWeight_mul_choose`,
  `sum_prod_altWeight_mul_choose`, `sum_filter_prod_altWeight_mul_choose`,
  `sum_prod_altWeight_mul_choose_eq_prod_Icc_right`: subpartition binomial-multiplicity identities
  for signed partition weights.
- `sum_filter_count_le_unsignedWeight_mul_choose`, `sum_unsignedWeight_mul_choose`,
  `sum_prod_unsignedWeight_mul_choose`: subpartition binomial-multiplicity identities for unsigned
  partition weights.
- `sum_unsignedWeight_mul_pow`, `sum_unsignedWeight_mul_natCast_pow`,
  `sum_prod_unsignedWeight_mul_natCast_pow`, `sum_altWeight_mul_pow`, `sum_altWeight_mul_pow_eq`,
  `sum_altWeight_mul_natCast_pow`, `sum_altWeight_mul_natCast_pow_eq`,
  `neg_one_pow_mul_sum_prod_altWeight_mul_natCast_pow`, `sum_prod_altWeight_mul_natCast_pow`:
  rising and falling Pochhammer and binomial evaluations of polynomial-weighted partition sums.
- `partition_weight_witnesses_three`: explicit evaluation witnesses on all three partitions of `3`
  and sharpness of the `r ≤ m` hypothesis in `sum_altWeight_mul_choose`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`):

- ``: `prod_Icc_choose_count_parts_of_le`,
  `prod_choose_count_parts_eq_zero_of_not_forall_le`, `sum_filter_count_le_mul_prod_choose`,
  `sum_filter_count_le_altWeight_mul_choose`, `sum_altWeight_mul_choose`,
  `sum_prod_altWeight_mul_choose`, `sum_filter_prod_altWeight_mul_choose`,
  `sum_prod_altWeight_mul_choose_eq_prod_Icc_right`,
  `sum_filter_count_le_unsignedWeight_mul_choose`, `sum_unsignedWeight_mul_choose`,
  `sum_prod_unsignedWeight_mul_choose`, `partition_weight_witnesses_three`.
- `` and Section 6.2 prerequisites: `sum_unsignedWeight_mul_pow`,
  `sum_unsignedWeight_mul_natCast_pow`, `sum_prod_unsignedWeight_mul_natCast_pow`,
  `sum_altWeight_mul_pow`, `sum_altWeight_mul_pow_eq`, `sum_altWeight_mul_natCast_pow`,
  `sum_altWeight_mul_natCast_pow_eq`, `neg_one_pow_mul_sum_prod_altWeight_mul_natCast_pow`,
  `sum_prod_altWeight_mul_natCast_pow`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped Finset Nat Polynomial
open Polynomial

namespace Papers.arxiv_2102_00821

open Nat Nat.Partition

/-! ### Subpartition binomial-multiplicity identities -/

private def addPartition {r m : ℕ} (hrm : r ≤ m) (q : r.Partition)
    (s : (m - r).Partition) : m.Partition where
  parts := q.parts + s.parts
  parts_pos hi := (Multiset.mem_add.mp hi).elim q.parts_pos s.parts_pos
  parts_sum := by rw [Multiset.sum_add, q.parts_sum, s.parts_sum, Nat.add_sub_of_le hrm]

private def subPartition {r m : ℕ} (q : r.Partition) (p : m.Partition)
    (hle : q.parts ≤ p.parts) : (m - r).Partition where
  parts := p.parts - q.parts
  parts_pos hi := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self p.parts q.parts) hi)
  parts_sum := by
    have hsum : (p.parts - q.parts).sum + q.parts.sum = p.parts.sum := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel hle]
    rw [q.parts_sum, p.parts_sum] at hsum; omega

private theorem parts_le_iff_forall_Icc_count_le {r m : ℕ} (hrm : r ≤ m) (q : r.Partition)
    (p : m.Partition) :
    q.parts ≤ p.parts ↔ ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i := by
  rw [Multiset.le_iff_count]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · by_cases him : i ≤ m
    · exact h i (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi0, him⟩)
    · rw [count_parts_eq_zero_of_gt q (by omega)]; exact Nat.zero_le _

/-- Truncating the upper index of $\prod_{i=1}^{M} \binom{c_i(p)}{c_i(q)}$ to `r` for any
`q : r.Partition` with `r ≤ M` leaves the product unchanged because $c_i(q) = 0$ for $i > r$. -/
theorem prod_Icc_choose_count_parts_of_le {R : Type*} [CommSemiring R] {r m M : ℕ} (hrM : r ≤ M)
    (p : m.Partition) (q : r.Partition) :
    (∏ i ∈ Finset.Icc 1 M, ((p.parts.count i).choose (q.parts.count i) : R)) =
      ∏ i ∈ Finset.Icc 1 r, ((p.parts.count i).choose (q.parts.count i) : R) := by
  symm
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hrM) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot
  rw [count_parts_eq_zero_of_gt q (by omega), Nat.choose_zero_right, Nat.cast_one]

/-- When a partition `p` fails to dominate `q` in part multiplicities on `1..m`, the binomial
multiplicity product $\prod_{i=1}^{m} \binom{c_i(p)}{c_i(q)}$ vanishes. -/
theorem prod_choose_count_parts_eq_zero_of_not_forall_le {R : Type*} [CommSemiring R] {r m : ℕ}
    (p : m.Partition) (q : r.Partition)
    (hnot : ¬ ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i) :
    (∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : R)) = 0 := by
  push Not at hnot
  obtain ⟨i, hi, hlt⟩ := hnot
  exact Finset.prod_eq_zero hi (by rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero])

/-- Restricting any partition sum weighted by $\prod_{i=1}^{m} \binom{c_i(p)}{c_i(q)}$ to
partitions satisfying $c_i(q) \le c_i(p)$ for all $1 \le i \le m$ preserves the sum over any
subset `S`. -/
theorem sum_filter_count_le_mul_prod_choose {R : Type*} [CommSemiring R] {r m : ℕ}
    (S : Finset m.Partition) (q : r.Partition) (f : m.Partition → R) :
    (∑ p ∈ S with ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        f p * ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : R)) =
      ∑ p ∈ S,
        f p * ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : R) := by
  refine Finset.sum_subset (Finset.filter_subset _ S) fun p hpS hnot ↦ ?_
  have hnot_le : ¬ ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i :=
    fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hpS, hle⟩)
  rw [prod_choose_count_parts_eq_zero_of_not_forall_le p q hnot_le, mul_zero]

private theorem prod_choose_mul_weightDenom_addPartition {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) (s : (m - r).Partition) :
    (∏ i ∈ Finset.Icc 1 m,
        ((addPartition hrm q s).parts.count i).choose (q.parts.count i)) *
      (weightDenom q * weightDenom s) =
      weightDenom (addPartition hrm q s) := by
  rw [weightDenom_eq_prod_Icc_of_le hrm q, weightDenom_eq_prod_Icc_of_le (Nat.sub_le m r) s,
    weightDenom_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcnt : (addPartition hrm q s).parts.count i = q.parts.count i + s.parts.count i :=
    Multiset.count_add i q.parts s.parts
  rw [hcnt]
  set a := q.parts.count i
  set b := s.parts.count i
  have hch : (a + b).choose a * a ! * b ! = (a + b)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rwa [Nat.add_sub_cancel_left] at h
  calc (a + b).choose a * ((i ^ a * a !) * (i ^ b * b !))
      = (i ^ a * i ^ b) * ((a + b).choose a * a ! * b !) := by ring
    _ = i ^ (a + b) * (a + b)! := by rw [← pow_add, hch]

private theorem unsignedWeight_addPartition_mul_choose {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) (s : (m - r).Partition) :
    unsignedWeight (addPartition hrm q s) *
        (∏ i ∈ Finset.Icc 1 m,
          (((addPartition hrm q s).parts.count i).choose (q.parts.count i) : ℚ)) =
      unsignedWeight q * unsignedWeight s := by
  set p := addPartition hrm q s
  set C : ℕ := ∏ i ∈ Finset.Icc 1 m, (p.parts.count i).choose (q.parts.count i)
  have hmul_q :
      (C : ℚ) * ((weightDenom q : ℚ) * (weightDenom s : ℚ)) = (weightDenom p : ℚ) := by
    exact_mod_cast prod_choose_mul_weightDenom_addPartition hrm q s
  have hp0 : (weightDenom p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (weightDenom_ne_zero p)
  have hq0 : (weightDenom q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (weightDenom_ne_zero q)
  have hs0 : (weightDenom s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (weightDenom_ne_zero s)
  rw [← Nat.cast_prod, unsignedWeight_def, unsignedWeight_def, unsignedWeight_def]
  change (1 : ℚ) / (weightDenom p : ℚ) * (C : ℚ) =
    (1 : ℚ) / (weightDenom q : ℚ) * ((1 : ℚ) / (weightDenom s : ℚ))
  rw [one_div_mul_eq_div, one_div_mul_one_div,
    div_eq_div_iff hp0 (mul_ne_zero hq0 hs0), one_mul, hmul_q]

private theorem altWeight_addPartition_mul_choose {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) (s : (m - r).Partition) :
    altWeight (addPartition hrm q s) *
        (∏ i ∈ Finset.Icc 1 m,
          (((addPartition hrm q s).parts.count i).choose (q.parts.count i) : ℚ)) =
      altWeight q * altWeight s := by
  have hcard : (addPartition hrm q s).parts.card = q.parts.card + s.parts.card :=
    Multiset.card_add q.parts s.parts
  rw [altWeight_eq_neg_one_pow_mul_unsignedWeight, mul_assoc,
    unsignedWeight_addPartition_mul_choose hrm q s, hcard, pow_add,
    altWeight_eq_neg_one_pow_mul_unsignedWeight q,
    altWeight_eq_neg_one_pow_mul_unsignedWeight s]
  ring

private theorem sum_filter_count_le_eq_sum_sub {R : Type*} [AddCommMonoid R] {r m : ℕ}
    (hrm : r ≤ m) (q : r.Partition) (g : m.Partition → R) :
    (∑ p : m.Partition with ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i, g p) =
      ∑ s : (m - r).Partition, g (addPartition hrm q s) := by
  symm
  refine Finset.sum_bij (fun s _ ↦ addPartition hrm q s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (parts_le_iff_forall_Icc_count_le hrm q _).mp ?_⟩
    change q.parts ≤ q.parts + s.parts
    exact Multiset.le_add_right q.parts s.parts
  · intro s₁ _ s₂ _ heq
    have hparts : q.parts + s₁.parts = q.parts + s₂.parts :=
      congrArg Nat.Partition.parts heq
    exact Nat.Partition.ext (add_left_cancel hparts)
  · intro p hp
    have hle : q.parts ≤ p.parts :=
      (parts_le_iff_forall_Icc_count_le hrm q p).mpr (Finset.mem_filter.mp hp).2
    refine ⟨subPartition q p hle, Finset.mem_univ _, Nat.Partition.ext ?_⟩
    change q.parts + (p.parts - q.parts) = p.parts
    rw [add_comm, Multiset.sub_add_cancel hle]

/-- Filtered subpartition binomial-multiplicity identity for signed partition weights: for
`r ≤ m` and `q : r.Partition`, summing `altWeight p * ∏_{i=1}^{m} \binom{c_i(p)}{c_i(q)}`
over partitions `p : m.Partition` dominating `q` gives `(-1) ^ (m - r) * altWeight q` if
`m - r ≤ 1` and `0` otherwise. -/
theorem sum_filter_count_le_altWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        altWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      if m - r ≤ 1 then (-1 : ℚ) ^ (m - r) * altWeight q else 0 := by
  rw [sum_filter_count_le_eq_sum_sub hrm q]
  simp_rw [altWeight_addPartition_mul_choose hrm q, ← Finset.mul_sum, sum_altWeight (m - r)]
  split_ifs
  · exact mul_comm _ _
  · exact mul_zero _

/-- Subpartition binomial-multiplicity identity for signed partition weights: for `r ≤ m` and
`q : r.Partition`,
$\sum_{p \vdash m} \mathrm{altWeight}(p) \prod_{i=1}^{m} \binom{c_i(p)}{c_i(q)}$ equals
$(-1)^{m - r} \mathrm{altWeight}(q)$ if $m - r \le 1$ and $0$ otherwise. -/
theorem sum_altWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition,
        altWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      if m - r ≤ 1 then (-1 : ℚ) ^ (m - r) * altWeight q else 0 := by
  rw [← sum_filter_count_le_mul_prod_choose Finset.univ q,
    sum_filter_count_le_altWeight_mul_choose hrm q]

private theorem prod_altWeight_mul_choose_eq {r m : ℕ} (p : m.Partition) (q : r.Partition) :
    (∏ i ∈ Finset.Icc 1 m,
        ((-1 : ℚ) ^ p.parts.count i * ((p.parts.count i).choose (q.parts.count i) : ℚ)) /
          ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      altWeight p * ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ) := by
  rw [altWeight_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (div_mul_eq_mul_div _ _ _).symm

/-- Explicit product form of the subpartition binomial-multiplicity identity over `1..m`:
$\sum_{p \vdash m} \prod_{i=1}^{m}
\frac{(-1)^{c_i(p)} \binom{c_i(p)}{c_i(q)}}{i^{c_i(p)} c_i(p)!}$
equals $(-1)^{m - r} \prod_{i=1}^{m} \frac{(-1)^{c_i(q)}}{i^{c_i(q)} c_i(q)!}$ for
$m - r \le 1$ and $0$ otherwise. -/
theorem sum_prod_altWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : ℚ) ^ p.parts.count i * ((p.parts.count i).choose (q.parts.count i) : ℚ)) /
            ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      if m - r ≤ 1 then
        (-1 : ℚ) ^ (m - r) *
          ∏ i ∈ Finset.Icc 1 m,
            (-1 : ℚ) ^ q.parts.count i /
              ((i : ℚ) ^ q.parts.count i * ((q.parts.count i)! : ℚ))
      else 0 := by
  simp_rw [prod_altWeight_mul_choose_eq, ← altWeight_eq_prod_of_le hrm q]
  exact sum_altWeight_mul_choose hrm q

/-- Filtered explicit product form of the subpartition binomial-multiplicity identity over
`1..m`. -/
theorem sum_filter_prod_altWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : ℚ) ^ p.parts.count i * ((p.parts.count i).choose (q.parts.count i) : ℚ)) /
            ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      if m - r ≤ 1 then
        (-1 : ℚ) ^ (m - r) *
          ∏ i ∈ Finset.Icc 1 m,
            (-1 : ℚ) ^ q.parts.count i /
              ((i : ℚ) ^ q.parts.count i * ((q.parts.count i)! : ℚ))
      else 0 := by
  simp_rw [prod_altWeight_mul_choose_eq, ← altWeight_eq_prod_of_le hrm q]
  exact sum_filter_count_le_altWeight_mul_choose hrm q

/-- Truncated-RHS product form of the subpartition binomial-multiplicity identity, replacing
the right-hand product range `1..m` by `1..r` since every part of `q : r.Partition` is at most
`r`. -/
theorem sum_prod_altWeight_mul_choose_eq_prod_Icc_right {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : ℚ) ^ p.parts.count i * ((p.parts.count i).choose (q.parts.count i) : ℚ)) /
            ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      if m - r ≤ 1 then
        (-1 : ℚ) ^ (m - r) *
          ∏ i ∈ Finset.Icc 1 r,
            (-1 : ℚ) ^ q.parts.count i /
              ((i : ℚ) ^ q.parts.count i * ((q.parts.count i)! : ℚ))
      else 0 := by
  rw [sum_prod_altWeight_mul_choose hrm q, ← altWeight_eq_prod_of_le hrm q, altWeight_eq_prod q]

/-- Filtered subpartition binomial-multiplicity identity for unsigned partition weights: for
`r ≤ m` and `q : r.Partition`, summing `unsignedWeight p * ∏_{i=1}^{m} \binom{c_i(p)}{c_i(q)}`
over partitions `p : m.Partition` dominating `q` equals `unsignedWeight q`. -/
theorem sum_filter_count_le_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) :
    (∑ p : m.Partition with ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      unsignedWeight q := by
  rw [sum_filter_count_le_eq_sum_sub hrm q]
  simp_rw [unsignedWeight_addPartition_mul_choose hrm q, ← Finset.mul_sum,
    sum_unsignedWeight (m - r), mul_one]

/-- Subpartition binomial-multiplicity identity for unsigned partition weights: for `r ≤ m` and
`q : r.Partition`,
$\sum_{p \vdash m} \mathrm{unsignedWeight}(p) \prod_{i=1}^{m} \binom{c_i(p)}{c_i(q)} =
\mathrm{unsignedWeight}(q)$. -/
theorem sum_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition,
        unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      unsignedWeight q := by
  rw [← sum_filter_count_le_mul_prod_choose Finset.univ q,
    sum_filter_count_le_unsignedWeight_mul_choose hrm q]

/-- Explicit product form of the unsigned subpartition binomial-multiplicity identity over
`1..m`:
$\sum_{p \vdash m} \prod_{i=1}^{m} \frac{\binom{c_i(p)}{c_i(q)}}{i^{c_i(p)} c_i(p)!} =
\prod_{i=1}^{m} \frac{1}{i^{c_i(q)} c_i(q)!}$. -/
theorem sum_prod_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (q.parts.count i) : ℚ) /
            ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      ∏ i ∈ Finset.Icc 1 m,
        (1 : ℚ) / ((i : ℚ) ^ q.parts.count i * ((q.parts.count i)! : ℚ)) := by
  have hterm : ∀ p : m.Partition,
      (∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (q.parts.count i) : ℚ) /
            ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
        unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ) := by
    intro p
    rw [unsignedWeight_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm, ← unsignedWeight_eq_prod_of_le hrm q]
  exact sum_unsignedWeight_mul_choose hrm q

/-! ### Polynomial and Pochhammer partition weight sums -/

/-- Rising Pochhammer generating-polynomial identity for unsigned partition weights:
$\sum_{p \vdash m} \mathrm{unsignedWeight}(p)\, x^{|p|} = \frac{x^{\overline{m}}}{m!}$ for
all $x \in \mathbb{Q}$. -/
theorem sum_unsignedWeight_mul_pow (m : ℕ) (x : ℚ) :
    ∑ p : m.Partition, unsignedWeight p * x ^ p.parts.card =
      (ascPochhammer ℚ m).eval x / (m ! : ℚ) := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset m.Partition),
      p.parts.card ∈ Finset.range (m + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_parts_le p))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r ∈ Finset.range (m + 1),
      (∑ p : m.Partition with p.parts.card = r, unsignedWeight p * x ^ p.parts.card) =
        ((Nat.stirlingFirst m r : ℚ) * x ^ r) / (m ! : ℚ) := by
    intro r _
    have hcongr :
        (∑ p : m.Partition with p.parts.card = r, unsignedWeight p * x ^ p.parts.card) =
          ∑ p : m.Partition with p.parts.card = r, unsignedWeight p * x ^ r :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, ← Finset.sum_mul, sum_filter_card_parts_unsignedWeight, div_mul_eq_mul_div]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_div]
  congr 1
  have heval := congrArg (Polynomial.eval x) (ascPochhammer_eq_sum_C_stirlingFirst ℚ m)
  simpa [eval_finsetSum] using heval.symm

/-- Natural-number specialization of `sum_unsignedWeight_mul_pow`:
$\sum_{p \vdash m} \mathrm{unsignedWeight}(p)\, n^{|p|} = \binom{n + m - 1}{m}$ for all
$m, n \in \mathbb{N}$. -/
theorem sum_unsignedWeight_mul_natCast_pow (m n : ℕ) :
    ∑ p : m.Partition, unsignedWeight p * (n : ℚ) ^ p.parts.card =
      ((n + m - 1).choose m : ℚ) := by
  rw [sum_unsignedWeight_mul_pow, ascPochhammer_nat_eq_natCast_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- Product form of `sum_unsignedWeight_mul_natCast_pow`:
$\sum_{p \vdash m} \prod_{i=1}^{m} \frac{1}{c_i(p)!} \left(\frac{n}{i}\right)^{c_i(p)} =
\binom{n + m - 1}{m}$. -/
theorem sum_prod_unsignedWeight_mul_natCast_pow (m n : ℕ) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (1 : ℚ) / ((p.parts.count i)! : ℚ) * ((n : ℚ) / (i : ℚ)) ^ p.parts.count i) =
      ((n + m - 1).choose m : ℚ) := by
  simp_rw [prod_div_factorial_mul_div_pow_eq_unsignedWeight_mul_pow]
  exact sum_unsignedWeight_mul_natCast_pow m n

/-- Falling Pochhammer generating-polynomial identity for signed partition weights:
$(-1)^m \sum_{p \vdash m} \mathrm{altWeight}(p)\, x^{|p|} = \frac{(x)_m}{m!}$ for all
$x \in \mathbb{Q}$. -/
theorem sum_altWeight_mul_pow (m : ℕ) (x : ℚ) :
    (-1 : ℚ) ^ m * ∑ p : m.Partition, altWeight p * x ^ p.parts.card =
      (descPochhammer ℚ m).eval x / (m ! : ℚ) := by
  have hneg :
      (∑ p : m.Partition, altWeight p * x ^ p.parts.card) =
        ∑ p : m.Partition, unsignedWeight p * (-x) ^ p.parts.card := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [altWeight_eq_neg_one_pow_mul_unsignedWeight, neg_eq_neg_one_mul x, mul_pow]; ring
  rw [hneg, sum_unsignedWeight_mul_pow, ascPochhammer_eval_neg_eq_descPochhammer,
    ← mul_div_assoc, ← mul_assoc, ← mul_pow]; simp

/-- Unscaled falling Pochhammer identity for signed partition weights:
$\sum_{p \vdash m} \mathrm{altWeight}(p)\, x^{|p|} = (-1)^m \frac{(x)_m}{m!}$ for all
$x \in \mathbb{Q}$. -/
theorem sum_altWeight_mul_pow_eq (m : ℕ) (x : ℚ) :
    ∑ p : m.Partition, altWeight p * x ^ p.parts.card =
      (-1 : ℚ) ^ m * ((descPochhammer ℚ m).eval x / (m ! : ℚ)) := by
  rw [← sum_altWeight_mul_pow, ← mul_assoc, ← mul_pow]; simp

/-- Natural-number specialization of `sum_altWeight_mul_pow`:
$(-1)^m \sum_{p \vdash m} \mathrm{altWeight}(p)\, n^{|p|} = \binom{n}{m}$ for all
$m, n \in \mathbb{N}$. -/
theorem sum_altWeight_mul_natCast_pow (m n : ℕ) :
    (-1 : ℚ) ^ m * ∑ p : m.Partition, altWeight p * (n : ℚ) ^ p.parts.card =
      (n.choose m : ℚ) := by
  rw [sum_altWeight_mul_pow, ← Nat.cast_choose_eq_descPochhammer_div]

/-- Unscaled natural-number specialization:
$\sum_{p \vdash m} \mathrm{altWeight}(p)\, n^{|p|} = (-1)^m \binom{n}{m}$ for all
$m, n \in \mathbb{N}$. -/
theorem sum_altWeight_mul_natCast_pow_eq (m n : ℕ) :
    ∑ p : m.Partition, altWeight p * (n : ℚ) ^ p.parts.card =
      (-1 : ℚ) ^ m * (n.choose m : ℚ) := by
  rw [← sum_altWeight_mul_natCast_pow, ← mul_assoc, ← mul_pow]; simp

/-- Product form of `sum_altWeight_mul_natCast_pow`:
$(-1)^m \sum_{p \vdash m} \prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{c_i(p)!}
\left(\frac{n}{i}\right)^{c_i(p)} = \binom{n}{m}$. -/
theorem neg_one_pow_mul_sum_prod_altWeight_mul_natCast_pow (m n : ℕ) :
    (-1 : ℚ) ^ m *
        (∑ p : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            (-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ) *
              ((n : ℚ) / (i : ℚ)) ^ p.parts.count i) =
      (n.choose m : ℚ) := by
  simp_rw [prod_neg_one_pow_div_factorial_mul_div_pow_eq_altWeight_mul_pow]
  exact sum_altWeight_mul_natCast_pow m n

/-- Unscaled product form of `sum_altWeight_mul_natCast_pow_eq`:
$\sum_{p \vdash m} \prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{c_i(p)!}
\left(\frac{n}{i}\right)^{c_i(p)} = (-1)^m \binom{n}{m}$. -/
theorem sum_prod_altWeight_mul_natCast_pow (m n : ℕ) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ) *
            ((n : ℚ) / (i : ℚ)) ^ p.parts.count i) =
      (-1 : ℚ) ^ m * (n.choose m : ℚ) := by
  simp_rw [prod_neg_one_pow_div_factorial_mul_div_pow_eq_altWeight_mul_pow]
  exact sum_altWeight_mul_natCast_pow_eq m n

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity and sharpness witnesses on nontrivial partitions: evaluates `weightDenom`,
`unsignedWeight`, and `altWeight` across the three distinct partitions of `3` (`{3}`, `{2, 1}`,
`{1, 1, 1}`), and verifies that the hypothesis `r ≤ m` in `sum_altWeight_mul_choose` is sharp
when `r = 2 > 1 = m` (where truncated natural-number subtraction `1 - 2 = 0` would disagree
with the left-hand sum). -/
theorem partition_weight_witnesses_three :
    weightDenom (indiscrete 3) = 3 ∧
    weightDenom (TauCeti.Nat.Partition.singletonSecondRow 1) = 2 ∧
    weightDenom (TauCeti.Nat.Partition.ones 3) = 6 ∧
    altWeight (indiscrete 3) = -1 / 3 ∧
    altWeight (TauCeti.Nat.Partition.singletonSecondRow 1) = 1 / 2 ∧
    altWeight (TauCeti.Nat.Partition.ones 3) = -1 / 6 ∧
    (∑ p : (1 : ℕ).Partition,
        altWeight p *
          ∏ i ∈ Finset.Icc 1 1,
            ((p.parts.count i).choose ((indiscrete 2).parts.count i) : ℚ)) ≠
      (-1 : ℚ) ^ (1 - 2) * altWeight (indiscrete 2) := by
  have hw21 : weightDenom (TauCeti.Nat.Partition.singletonSecondRow 1) = 2 := by
    rw [weightDenom_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [TauCeti.Nat.Partition.singletonSecondRow_parts]
  have hcard21 : (TauCeti.Nat.Partition.singletonSecondRow 1).parts.card = 2 := by
    simp [TauCeti.Nat.Partition.singletonSecondRow_parts]
  refine ⟨by simp [weightDenom_indiscrete], hw21, weightDenom_ones 3, ?_, ?_, ?_, ?_⟩
  · rw [altWeight_def, weightDenom_indiscrete, indiscrete_parts (by decide)]; norm_num
  · rw [altWeight_def, hw21, hcard21]; norm_num
  · rw [altWeight_def, weightDenom_ones, TauCeti.Nat.Partition.ones_parts,
      show (3)! = 6 by decide]; norm_num
  · rw [Fintype.sum_unique, Finset.Icc_self, Finset.prod_singleton, altWeight_one,
      partition_one_parts, indiscrete_parts (by decide), altWeight_def, weightDenom_indiscrete]
    norm_num

end Papers.arxiv_2102_00821

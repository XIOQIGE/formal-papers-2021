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

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2102_00821.Defs
public import Papers.arxiv_2102_00821.Partitions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2102_00821.PartitionWeights
import Papers.arxiv_2102_00821.Reduction

/-!
# Recurrent Sums and Odd-Even Partition Identities

This module formalizes Section 6 of Roudy El Haddad, *Multiple Sums and Partition Identities*
(`arXiv:2102.00821v1`), all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Section 6.1 pairs the recurrent-sum and symmetric-multiple-sum partition reductions via parity
splitting on the number of parts $|p| = \sum_{i=1}^{m} c_i(p)$ (`Theorem 6.1`) and works out
explicit polynomial relations for $m = 2, 3, 4$. Section 6.2 applies parity splitting to the
unsigned and signed partition weight identities to evaluate even- and odd-partition weight sums
(`Theorem 6.2`), subpartition binomial-multiplicity sums (`Theorem 6.3`), and the corrected
binomial evaluations at $x = n$ (`Theorem 6.4`), together with concrete counterexamples for the
two typographical discrepancies in the source text.

## Main declarations

- **Parity-splitting helpers**: `even_card_parts_iff_even_sum_count`,
  `odd_card_parts_iff_odd_sum_count`, `sum_add_sum_neg_one_pow_card_mul`,
  `sum_sub_sum_neg_one_pow_card_mul`, `sum_even_card_parts_eq`, `sum_odd_card_parts_eq`.
- **Recurrent vs. symmetric multiple sums**: `recurrentSum_add_neg_one_pow_symmMultipleSum`,
  `recurrentSum_sub_neg_one_pow_symmMultipleSum`,
  `recurrentSum_add_neg_one_pow_symmMultipleSum_sum_count`,
  `recurrentSum_sub_neg_one_pow_symmMultipleSum_sum_count`.
- **Particular cases (`m = 2, 3, 4`)**: `recurrentSum_add_symmMultipleSum_two`,
  `recurrentSum_sub_symmMultipleSum_two`, `recurrentSum_add_symmMultipleSum_two_one`,
  `recurrentSum_sub_symmMultipleSum_two_one`, `example_6_1_two_literal_disproof`,
  `example_6_1_two_sub_literal_disproof`, `recurrentSum_add_symmMultipleSum_three`,
  `recurrentSum_sub_symmMultipleSum_three`, `recurrentSum_add_symmMultipleSum_three_one`,
  `recurrentSum_sub_symmMultipleSum_three_one`, `recurrentSum_add_symmMultipleSum_four`,
  `recurrentSum_sub_symmMultipleSum_four`, `recurrentSum_add_symmMultipleSum_four_one`,
  `recurrentSum_sub_symmMultipleSum_four_one`.
- **Odd-even partition identities**: `sum_even_unsignedWeight`, `sum_odd_unsignedWeight`,
  `sum_even_unsignedWeight_prod`, `sum_odd_unsignedWeight_prod`,
  `sum_even_unsignedWeight_mul_choose`, `sum_even_filter_count_le_unsignedWeight_mul_choose`,
  `sum_odd_unsignedWeight_mul_choose`, `sum_odd_filter_count_le_unsignedWeight_mul_choose`,
  `sum_even_prod_unsignedWeight_mul_choose`,
  `sum_even_filter_count_le_prod_unsignedWeight_mul_choose`,
  `sum_odd_prod_unsignedWeight_mul_choose`,
  `sum_odd_filter_count_le_prod_unsignedWeight_mul_choose`,
  `sum_even_prod_div_factorial_mul_natCast_div_pow`,
  `sum_odd_prod_div_factorial_mul_natCast_div_pow`, `theorem_6_4_literal_disproof`,
  `theorem_6_4_odd_literal_disproof`, `oddEven_rat_witnesses`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`):

- Section 6.1 (`Theorem 6.1`, `lines 1513–1547`): `recurrentSum_add_neg_one_pow_symmMultipleSum*`,
  `recurrentSum_sub_neg_one_pow_symmMultipleSum*`.
- Section 6.1 examples (`lines 1548–1591`):
  `recurrentSum_{add,sub}_symmMultipleSum_{two,three,four}*`,
  `example_6_1_two*_literal_disproof`.
- Section 6.2 (`Theorem 6.2`, `lines 1596–1644`): `sum_{even,odd}_unsignedWeight*`.
- Section 6.2 (`Theorem 6.3`, `lines 1646–1702`): `sum_{even,odd}_*unsignedWeight_mul_choose`.
- Section 6.2 (`Theorem 6.4`, `lines 1704–1736`):
  `sum_{even,odd}_prod_div_factorial_mul_natCast_div_pow`, `theorem_6_4*_literal_disproof`.

## Formalization Notes

- Section 6.1 (`m = 2` example, `lines 1550–1559`): both right-hand sums are written starting at
  `N = 1` instead of `N = q` (refuted at `q = 2, n = 3, a = 1` by
  `example_6_1_two_literal_disproof` and `example_6_1_two_sub_literal_disproof`).
- `Theorem 6.4` (`lines 1704–1714`): the statement writes `\binom{n - m + 1}{m}` instead of
  `\binom{n + m - 1}{m}` (the proof on `line 1730` uses the correct `\binom{n + m - 1}{m}`;
  refuted at `m = 2, n = 3` by `theorem_6_4_literal_disproof` and
  `theorem_6_4_odd_literal_disproof`).
-/

public section

namespace Papers.arxiv_2102_00821

open scoped Finset Nat
open Nat Nat.Partition

/-! ### Parity-splitting algebraic helpers -/

/-- A partition `p : m.Partition` has an even number of parts if and only if the sum of its
part multiplicities $\sum_{i=1}^{m} c_i(p)$ is even. -/
theorem even_card_parts_iff_even_sum_count {m : ℕ} (p : m.Partition) :
    Even p.parts.card ↔ Even (∑ i ∈ Finset.Icc 1 m, p.parts.count i) := by
  rw [sum_Icc_self_count_parts]

/-- A partition `p : m.Partition` has an odd number of parts if and only if the sum of its
part multiplicities $\sum_{i=1}^{m} c_i(p)$ is odd. -/
theorem odd_card_parts_iff_odd_sum_count {m : ℕ} (p : m.Partition) :
    Odd p.parts.card ↔ Odd (∑ i ∈ Finset.Icc 1 m, p.parts.count i) := by
  rw [sum_Icc_self_count_parts]

/-- Adding a partition sum and its part-count-alternating counterpart doubles the sum restricted
to partitions with an even number of parts. -/
theorem sum_add_sum_neg_one_pow_card_mul {R : Type*} [CommRing R] {m : ℕ}
    (f : m.Partition → R) :
    (∑ p : m.Partition, f p) + ∑ p : m.Partition, (-1 : R) ^ p.parts.card * f p =
      2 * ∑ p : m.Partition with Even p.parts.card, f p := by
  rw [← Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : m.Partition ↦ Even p.parts.card)]
  have heven :
      (∑ p : m.Partition with Even p.parts.card, (f p + (-1 : R) ^ p.parts.card * f p)) =
        2 * ∑ p : m.Partition with Even p.parts.card, f p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2.neg_one_pow, one_mul, two_mul]
  have hodd :
      (∑ p : m.Partition with ¬ Even p.parts.card, (f p + (-1 : R) ^ p.parts.card * f p)) =
        0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [(Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hp).2).neg_one_pow]
    ring
  rw [heven, hodd, add_zero]

/-- Subtracting the part-count-alternating sum from a partition sum doubles the sum restricted
to partitions with an odd number of parts. -/
theorem sum_sub_sum_neg_one_pow_card_mul {R : Type*} [CommRing R] {m : ℕ}
    (f : m.Partition → R) :
    (∑ p : m.Partition, f p) - ∑ p : m.Partition, (-1 : R) ^ p.parts.card * f p =
      2 * ∑ p : m.Partition with Odd p.parts.card, f p := by
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : m.Partition ↦ Odd p.parts.card)]
  have hodd :
      (∑ p : m.Partition with Odd p.parts.card, (f p - (-1 : R) ^ p.parts.card * f p)) =
        2 * ∑ p : m.Partition with Odd p.parts.card, f p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2.neg_one_pow]
    ring
  have heven :
      (∑ p : m.Partition with ¬ Odd p.parts.card, (f p - (-1 : R) ^ p.parts.card * f p)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [(Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hp).2).neg_one_pow, one_mul, sub_self]
  rw [hodd, heven, add_zero]

/-- Over a field of characteristic zero, the even-length part of a partition sum equals half the
sum of the unweighted and alternating partition sums. -/
theorem sum_even_card_parts_eq {R : Type*} [Field R] [CharZero R] {m : ℕ}
    (f : m.Partition → R) :
    ∑ p : m.Partition with Even p.parts.card, f p =
      (1 / 2 : R) *
        ((∑ p : m.Partition, f p) + ∑ p : m.Partition, (-1 : R) ^ p.parts.card * f p) := by
  rw [sum_add_sum_neg_one_pow_card_mul, ← mul_assoc,
    one_div_mul_cancel (by norm_num : (2 : R) ≠ 0), one_mul]

/-- Over a field of characteristic zero, the odd-length part of a partition sum equals half the
difference between the unweighted and alternating partition sums. -/
theorem sum_odd_card_parts_eq {R : Type*} [Field R] [CharZero R] {m : ℕ}
    (f : m.Partition → R) :
    ∑ p : m.Partition with Odd p.parts.card, f p =
      (1 / 2 : R) *
        ((∑ p : m.Partition, f p) - ∑ p : m.Partition, (-1 : R) ^ p.parts.card * f p) := by
  rw [sum_sub_sum_neg_one_pow_card_mul, ← mul_assoc,
    one_div_mul_cancel (by norm_num : (2 : R) ≠ 0), one_mul]

/-! ### Relations between recurrent sums and symmetric multiple sums -/

section RecurrentVsSymm

variable {R : Type*} [Field R] [CharZero R]

private theorem neg_one_pow_mul_symmMultipleSum_eq (m q n : ℕ) (a : ℕ → R) :
    (-1 : R) ^ m * symmMultipleSum m q n a =
      ∑ p : m.Partition, (-1 : R) ^ p.parts.card *
        ∏ i ∈ Finset.Icc 1 m,
          ((1 : R) / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  rw [symmMultipleSum_eq_sum_partitions, ← mul_assoc, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← sum_Icc_self_count_parts p, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_one_div ((-1 : R) ^ p.parts.count i), mul_assoc]

/-- Combining a recurrent sum and a sign-adjusted symmetric multiple sum isolates twice the sum
over partitions of `m` with an even number of parts. -/
theorem recurrentSum_add_neg_one_pow_symmMultipleSum (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a + (-1 : R) ^ m * symmMultipleSum m q n a =
      2 * ∑ p : m.Partition with Even p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          ((1 : R) / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  rw [recurrentSum_eq_sum_partitions, neg_one_pow_mul_symmMultipleSum_eq]
  exact sum_add_sum_neg_one_pow_card_mul _

/-- Subtracting a sign-adjusted symmetric multiple sum from a recurrent sum isolates twice the sum
over partitions of `m` with an odd number of parts. -/
theorem recurrentSum_sub_neg_one_pow_symmMultipleSum (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a - (-1 : R) ^ m * symmMultipleSum m q n a =
      2 * ∑ p : m.Partition with Odd p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          ((1 : R) / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  rw [recurrentSum_eq_sum_partitions, neg_one_pow_mul_symmMultipleSum_eq]
  exact sum_sub_sum_neg_one_pow_card_mul _

/-- Even-sum variant of `recurrentSum_add_neg_one_pow_symmMultipleSum` filtering by the total
part multiplicity $\sum_{i=1}^{m} c_i(p)$. -/
theorem recurrentSum_add_neg_one_pow_symmMultipleSum_sum_count (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a + (-1 : R) ^ m * symmMultipleSum m q n a =
      2 * ∑ p : m.Partition with Even (∑ i ∈ Finset.Icc 1 m, p.parts.count i),
        ∏ i ∈ Finset.Icc 1 m,
          ((1 : R) / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  simp_rw [← even_card_parts_iff_even_sum_count]
  exact recurrentSum_add_neg_one_pow_symmMultipleSum m q n a

/-- Odd-sum variant of `recurrentSum_sub_neg_one_pow_symmMultipleSum` filtering by the total
part multiplicity $\sum_{i=1}^{m} c_i(p)$. -/
theorem recurrentSum_sub_neg_one_pow_symmMultipleSum_sum_count (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a - (-1 : R) ^ m * symmMultipleSum m q n a =
      2 * ∑ p : m.Partition with Odd (∑ i ∈ Finset.Icc 1 m, p.parts.count i),
        ∏ i ∈ Finset.Icc 1 m,
          ((1 : R) / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  simp_rw [← odd_card_parts_iff_odd_sum_count]
  exact recurrentSum_sub_neg_one_pow_symmMultipleSum m q n a

end RecurrentVsSymm

/-! ### Particular cases for `m = 2, 3, 4` -/

private theorem partition_eq_of_count_eq {m : ℕ} {p q : m.Partition}
    (h : ∀ i ∈ Finset.Icc 1 m, p.parts.count i = q.parts.count i) : p = q := by
  refine Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_)
  by_cases hk : k + 1 ≤ m
  · exact h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  · rw [count_parts_eq_zero_of_gt p (by omega), count_parts_eq_zero_of_gt q (by omega)]

private theorem partition_eq_of_parts_le4 {m : ℕ} (hm : m ≤ 4) {p q : m.Partition}
    {l : Multiset ℕ} (hq : q.parts = l) (a b c d : ℕ)
    (hl1 : l.count 1 = a) (hl2 : l.count 2 = b) (hl3 : l.count 3 = c) (hl4 : l.count 4 = d)
    (h1 : p.parts.count 1 = a) (h2 : p.parts.count 2 = b)
    (h3 : p.parts.count 3 = c) (h4 : p.parts.count 4 = d) : p = q :=
  partition_eq_of_count_eq fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
      simp [hq, hl1, hl2, hl3, hl4, h1, h2, h3, h4]

private theorem partition_ne_of_count {m : ℕ} {p q : m.Partition} (k : ℕ)
    (h : p.parts.count k ≠ q.parts.count k) : p ≠ q :=
  fun hpq ↦ h (congrArg (fun r : m.Partition ↦ r.parts.count k) hpq)

private theorem partition_univ_two :
    (Finset.univ : Finset (2 : ℕ).Partition) = {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : p.parts.count 1 + 2 * p.parts.count 2 = 2 := by
    have h := sum_Icc_self_mul_count_parts p
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    omega
  have h3 := count_parts_eq_zero_of_gt p (by omega : 2 < 3)
  have h4 := count_parts_eq_zero_of_gt p (by omega : 2 < 4)
  rcases h2 : p.parts.count 2 with _ | _ | c2
  · right
    exact partition_eq_of_parts_le4 (by omega) (TauCeti.Nat.Partition.ones_parts 2)
      2 0 0 0 (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
  · left
    exact partition_eq_of_parts_le4 (by omega) (indiscrete_parts (by decide))
      0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
  · omega

private theorem partition_univ_three :
    (Finset.univ : Finset (3 : ℕ).Partition) =
      {indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : p.parts.count 1 + 2 * p.parts.count 2 + 3 * p.parts.count 3 = 3 := by
    have h := sum_Icc_self_mul_count_parts p
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h
    omega
  have h4 := count_parts_eq_zero_of_gt p (by omega : 3 < 4)
  rcases h3 : p.parts.count 3 with _ | _ | c3
  · rcases h2 : p.parts.count 2 with _ | _ | c2
    · right; right
      exact partition_eq_of_parts_le4 (by omega) (TauCeti.Nat.Partition.ones_parts 3)
        3 0 0 0 (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
    · right; left
      exact partition_eq_of_parts_le4 (by omega)
        (TauCeti.Nat.Partition.singletonSecondRow_parts 1) 1 1 0 0
        (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
    · omega
  · left
    exact partition_eq_of_parts_le4 (by omega) (indiscrete_parts (by decide))
      0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) h3 h4
  · omega

private def partitionTwoTwo : (4 : ℕ).Partition where
  parts := {2, 2}
  parts_pos hi := by simp at hi; omega
  parts_sum := by decide

private def partitionTwoOneOne : (4 : ℕ).Partition where
  parts := {2, 1, 1}
  parts_pos hi := by simp at hi; omega
  parts_sum := by decide

private theorem partition_univ_four :
    (Finset.univ : Finset (4 : ℕ).Partition) =
      {indiscrete 4, TauCeti.Nat.Partition.singletonSecondRow 2,
        partitionTwoTwo, partitionTwoOneOne, TauCeti.Nat.Partition.ones 4} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum :
      p.parts.count 1 + 2 * p.parts.count 2 + 3 * p.parts.count 3 + 4 * p.parts.count 4 = 4 := by
    have h := sum_Icc_self_mul_count_parts p
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    omega
  rcases h4 : p.parts.count 4 with _ | _ | c4
  · rcases h3 : p.parts.count 3 with _ | _ | c3
    · rcases h2 : p.parts.count 2 with _ | _ | _ | c2
      · right; right; right; right
        exact partition_eq_of_parts_le4 (by omega) (TauCeti.Nat.Partition.ones_parts 4)
          4 0 0 0 (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
      · right; right; right; left
        exact partition_eq_of_parts_le4 (by omega) rfl 2 1 0 0
          (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
      · right; right; left
        exact partition_eq_of_parts_le4 (by omega) rfl 0 2 0 0
          (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
      · omega
    · right; left
      exact partition_eq_of_parts_le4 (by omega)
        (TauCeti.Nat.Partition.singletonSecondRow_parts 2) 1 0 1 0
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) h3 h4
    · omega
  · left
    exact partition_eq_of_parts_le4 (by omega) (indiscrete_parts (by decide))
      0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) h4
  · omega

section Examples

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
private theorem insert_two_distinct (f : (2 : ℕ).Partition → R) :
    (∑ p ∈ ({indiscrete 2, TauCeti.Nat.Partition.ones 2} : Finset (2 : ℕ).Partition), f p) =
      f (indiscrete 2) + f (TauCeti.Nat.Partition.ones 2) := by
  have hne : indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 :=
    partition_ne_of_count 2 (by simp [TauCeti.Nat.Partition.ones_parts])
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]

omit [CharZero R] in
private theorem insert_three_distinct (f : (3 : ℕ).Partition → R) :
    (∑ p ∈ ({indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} : Finset (3 : ℕ).Partition), f p) =
      f (indiscrete 3) + f (TauCeti.Nat.Partition.singletonSecondRow 1) +
        f (TauCeti.Nat.Partition.ones 3) := by
  have h12 : indiscrete 3 ≠ TauCeti.Nat.Partition.singletonSecondRow 1 :=
    partition_ne_of_count 3 (by simp [TauCeti.Nat.Partition.singletonSecondRow_parts])
  have h13 : indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 :=
    partition_ne_of_count 3 (by simp [TauCeti.Nat.Partition.ones_parts])
  have h23 : TauCeti.Nat.Partition.singletonSecondRow 1 ≠ TauCeti.Nat.Partition.ones 3 :=
    partition_ne_of_count 2 (by simp [TauCeti.Nat.Partition.singletonSecondRow_parts,
      TauCeti.Nat.Partition.ones_parts])
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, add_assoc]

omit [CharZero R] in
private theorem insert_four_distinct (f : (4 : ℕ).Partition → R) :
    (∑ p ∈ ({indiscrete 4, TauCeti.Nat.Partition.singletonSecondRow 2,
        partitionTwoTwo, partitionTwoOneOne, TauCeti.Nat.Partition.ones 4} :
          Finset (4 : ℕ).Partition), f p) =
      f (indiscrete 4) + f (TauCeti.Nat.Partition.singletonSecondRow 2) +
        f partitionTwoTwo + f partitionTwoOneOne + f (TauCeti.Nat.Partition.ones 4) := by
  have h1 : ∀ r : (4 : ℕ).Partition, r.parts.count 4 = 0 → indiscrete 4 ≠ r := fun r hr ↦
    partition_ne_of_count 4 (by simp [hr])
  have h2 : ∀ r : (4 : ℕ).Partition, r.parts.count 3 = 0 →
      TauCeti.Nat.Partition.singletonSecondRow 2 ≠ r := fun r hr ↦
    partition_ne_of_count 3 (by simp [TauCeti.Nat.Partition.singletonSecondRow_parts, hr])
  have h3 : ∀ r : (4 : ℕ).Partition, r.parts.count 2 ≠ 2 → partitionTwoTwo ≠ r := fun r hr ↦
    partition_ne_of_count 2 (by
      rw [show partitionTwoTwo.parts.count 2 = 2 by decide]
      exact hr.symm)
  have h45 : partitionTwoOneOne ≠ TauCeti.Nat.Partition.ones 4 :=
    partition_ne_of_count 2 (by simp [partitionTwoOneOne, TauCeti.Nat.Partition.ones_parts])
  rw [Finset.sum_insert (by simp [
        h1 (TauCeti.Nat.Partition.singletonSecondRow 2)
          (by rw [TauCeti.Nat.Partition.singletonSecondRow_parts]; decide),
        h1 partitionTwoTwo (by decide), h1 partitionTwoOneOne (by decide),
        h1 (TauCeti.Nat.Partition.ones 4) (by rw [TauCeti.Nat.Partition.ones_parts]; decide)]),
    Finset.sum_insert (by simp [h2 partitionTwoTwo (by decide),
        h2 partitionTwoOneOne (by decide),
        h2 (TauCeti.Nat.Partition.ones 4) (by rw [TauCeti.Nat.Partition.ones_parts]; decide)]),
    Finset.sum_insert (by simp [h3 partitionTwoOneOne (by decide),
        h3 (TauCeti.Nat.Partition.ones 4) (by rw [TauCeti.Nat.Partition.ones_parts]; decide)]),
    Finset.sum_insert (by simp [h45]), Finset.sum_singleton]
  ring

/-- Particular case $m = 2$: sum of the recurrent sum and symmetric multiple sum over `[q, n]`
equals the square of the linear sum over `[q, n]`. -/
theorem recurrentSum_add_symmMultipleSum_two (q n : ℕ) (a : ℕ → R) :
    recurrentSum 2 q n a + symmMultipleSum 2 q n a = (∑ N ∈ Finset.Icc q n, a N) ^ 2 := by
  have h := recurrentSum_add_neg_one_pow_symmMultipleSum 2 q n a
  rw [show (-1 : R) ^ 2 = 1 by norm_num, one_mul, Finset.sum_filter, partition_univ_two,
    insert_two_distinct, show Finset.Icc 1 2 = {1, 2} by decide] at h
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, indiscrete_parts (by decide : (2 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.ones_parts] at h
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero, Nat.even_iff] at h
  rw [h]; ring

/-- Particular case $m = 2$: difference of the recurrent sum and symmetric multiple sum over
`[q, n]` equals the sum of squares over `[q, n]`. -/
theorem recurrentSum_sub_symmMultipleSum_two (q n : ℕ) (a : ℕ → R) :
    recurrentSum 2 q n a - symmMultipleSum 2 q n a = ∑ N ∈ Finset.Icc q n, a N ^ 2 := by
  have h := recurrentSum_sub_neg_one_pow_symmMultipleSum 2 q n a
  rw [show (-1 : R) ^ 2 = 1 by norm_num, one_mul, Finset.sum_filter, partition_univ_two,
    insert_two_distinct, show Finset.Icc 1 2 = {1, 2} by decide] at h
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, indiscrete_parts (by decide : (2 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.ones_parts] at h
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero, Nat.odd_iff] at h
  rw [h]; ring

/-- Specialization of `recurrentSum_add_symmMultipleSum_two` to `q = 1`. -/
theorem recurrentSum_add_symmMultipleSum_two_one (n : ℕ) (a : ℕ → R) :
    recurrentSum 2 1 n a + symmMultipleSum 2 1 n a = (∑ N ∈ Finset.Icc 1 n, a N) ^ 2 :=
  recurrentSum_add_symmMultipleSum_two 1 n a

/-- Specialization of `recurrentSum_sub_symmMultipleSum_two` to `q = 1`. -/
theorem recurrentSum_sub_symmMultipleSum_two_one (n : ℕ) (a : ℕ → R) :
    recurrentSum 2 1 n a - symmMultipleSum 2 1 n a = ∑ N ∈ Finset.Icc 1 n, a N ^ 2 :=
  recurrentSum_sub_symmMultipleSum_two 1 n a

/-- Particular case $m = 3$: sum of the recurrent sum and symmetric multiple sum over `[q, n]`
equals $\frac{1}{3} (\sum a_N)^3 + \frac{2}{3} \sum a_N^3$. -/
theorem recurrentSum_add_symmMultipleSum_three (q n : ℕ) (a : ℕ → R) :
    recurrentSum 3 q n a + symmMultipleSum 3 q n a =
      (1 / 3 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 3 +
        (2 / 3 : R) * ∑ N ∈ Finset.Icc q n, a N ^ 3 := by
  have h := recurrentSum_sub_neg_one_pow_symmMultipleSum 3 q n a
  rw [show (-1 : R) ^ 3 = -1 by norm_num, neg_one_mul, sub_neg_eq_add, Finset.sum_filter,
    partition_univ_three, insert_three_distinct, show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    indiscrete_parts (by decide : (3 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts] at h
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero, Nat.odd_iff] at h
  rw [h]; ring

/-- Particular case $m = 3$: difference of the recurrent sum and symmetric multiple sum over
`[q, n]` equals $(\sum a_N) (\sum a_N^2)$. -/
theorem recurrentSum_sub_symmMultipleSum_three (q n : ℕ) (a : ℕ → R) :
    recurrentSum 3 q n a - symmMultipleSum 3 q n a =
      (∑ N ∈ Finset.Icc q n, a N) * ∑ N ∈ Finset.Icc q n, a N ^ 2 := by
  have h := recurrentSum_add_neg_one_pow_symmMultipleSum 3 q n a
  rw [show (-1 : R) ^ 3 = -1 by norm_num, neg_one_mul, ← sub_eq_add_neg, Finset.sum_filter,
    partition_univ_three, insert_three_distinct, show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    indiscrete_parts (by decide : (3 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts] at h
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero, Nat.even_iff] at h
  rw [h]; ring

/-- Specialization of `recurrentSum_add_symmMultipleSum_three` to `q = 1`. -/
theorem recurrentSum_add_symmMultipleSum_three_one (n : ℕ) (a : ℕ → R) :
    recurrentSum 3 1 n a + symmMultipleSum 3 1 n a =
      (1 / 3 : R) * (∑ N ∈ Finset.Icc 1 n, a N) ^ 3 +
        (2 / 3 : R) * ∑ N ∈ Finset.Icc 1 n, a N ^ 3 :=
  recurrentSum_add_symmMultipleSum_three 1 n a

/-- Specialization of `recurrentSum_sub_symmMultipleSum_three` to `q = 1`. -/
theorem recurrentSum_sub_symmMultipleSum_three_one (n : ℕ) (a : ℕ → R) :
    recurrentSum 3 1 n a - symmMultipleSum 3 1 n a =
      (∑ N ∈ Finset.Icc 1 n, a N) * ∑ N ∈ Finset.Icc 1 n, a N ^ 2 :=
  recurrentSum_sub_symmMultipleSum_three 1 n a

/-- Particular case $m = 4$: sum of the recurrent sum and symmetric multiple sum over `[q, n]`
equals $\frac{1}{12}(\sum a_N)^4 + \frac{2}{3}(\sum a_N)(\sum a_N^3) +
\frac{1}{4}(\sum a_N^2)^2$. -/
theorem recurrentSum_add_symmMultipleSum_four (q n : ℕ) (a : ℕ → R) :
    recurrentSum 4 q n a + symmMultipleSum 4 q n a =
      (1 / 12 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 4 +
        (2 / 3 : R) * (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, a N ^ 3) +
        (1 / 4 : R) * (∑ N ∈ Finset.Icc q n, a N ^ 2) ^ 2 := by
  have h := recurrentSum_add_neg_one_pow_symmMultipleSum 4 q n a
  rw [show (-1 : R) ^ 4 = 1 by norm_num, one_mul, Finset.sum_filter, partition_univ_four,
    insert_four_distinct, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    indiscrete_parts (by decide : (4 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.singletonSecondRow_parts, partitionTwoTwo, partitionTwoOneOne,
    TauCeti.Nat.Partition.ones_parts] at h
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero, Nat.even_iff] at h
  rw [h]; ring

/-- Particular case $m = 4$: difference of the recurrent sum and symmetric multiple sum over
`[q, n]` equals $\frac{1}{2}(\sum a_N)^2 (\sum a_N^2) + \frac{1}{2}\sum a_N^4$. -/
theorem recurrentSum_sub_symmMultipleSum_four (q n : ℕ) (a : ℕ → R) :
    recurrentSum 4 q n a - symmMultipleSum 4 q n a =
      (1 / 2 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 2 * (∑ N ∈ Finset.Icc q n, a N ^ 2) +
        (1 / 2 : R) * ∑ N ∈ Finset.Icc q n, a N ^ 4 := by
  have h := recurrentSum_sub_neg_one_pow_symmMultipleSum 4 q n a
  rw [show (-1 : R) ^ 4 = 1 by norm_num, one_mul, Finset.sum_filter, partition_univ_four,
    insert_four_distinct, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    indiscrete_parts (by decide : (4 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.singletonSecondRow_parts, partitionTwoTwo, partitionTwoOneOne,
    TauCeti.Nat.Partition.ones_parts] at h
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero, Nat.odd_iff] at h
  rw [h]; ring

/-- Specialization of `recurrentSum_add_symmMultipleSum_four` to `q = 1`. -/
theorem recurrentSum_add_symmMultipleSum_four_one (n : ℕ) (a : ℕ → R) :
    recurrentSum 4 1 n a + symmMultipleSum 4 1 n a =
      (1 / 12 : R) * (∑ N ∈ Finset.Icc 1 n, a N) ^ 4 +
        (2 / 3 : R) * (∑ N ∈ Finset.Icc 1 n, a N) * (∑ N ∈ Finset.Icc 1 n, a N ^ 3) +
        (1 / 4 : R) * (∑ N ∈ Finset.Icc 1 n, a N ^ 2) ^ 2 :=
  recurrentSum_add_symmMultipleSum_four 1 n a

/-- Specialization of `recurrentSum_sub_symmMultipleSum_four` to `q = 1`. -/
theorem recurrentSum_sub_symmMultipleSum_four_one (n : ℕ) (a : ℕ → R) :
    recurrentSum 4 1 n a - symmMultipleSum 4 1 n a =
      (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, a N) ^ 2 * (∑ N ∈ Finset.Icc 1 n, a N ^ 2) +
        (1 / 2 : R) * ∑ N ∈ Finset.Icc 1 n, a N ^ 4 :=
  recurrentSum_sub_symmMultipleSum_four 1 n a

end Examples

/-- Counterexample refuting the literal lower-index range `N = 1` on the right-hand side of the
$m = 2$ sum identity when `q = 2, n = 3` (`n ≥ q + m - 1`) and `a ≡ 1` over `ℚ`. -/
theorem example_6_1_two_literal_disproof :
    let a : ℕ → ℚ := fun _ ↦ 1
    recurrentSum 2 2 3 a + symmMultipleSum 2 2 3 a ≠ (∑ N ∈ Finset.Icc 1 3, a N) ^ 2 := by
  intro a
  rw [recurrentSum_add_symmMultipleSum_two]
  norm_num [a]

/-- Counterexample refuting the literal lower-index range `N = 1` on the right-hand side of the
$m = 2$ difference identity when `q = 2, n = 3` (`n ≥ q + m - 1`) and `a ≡ 1` over `ℚ`. -/
theorem example_6_1_two_sub_literal_disproof :
    let a : ℕ → ℚ := fun _ ↦ 1
    recurrentSum 2 2 3 a - symmMultipleSum 2 2 3 a ≠ ∑ N ∈ Finset.Icc 1 3, a N ^ 2 := by
  intro a
  rw [recurrentSum_sub_symmMultipleSum_two]
  norm_num [a]

/-! ### Even and odd partition weight identities -/

private theorem sum_neg_one_pow_unsignedWeight (m : ℕ) :
    (∑ p : m.Partition, (-1 : ℚ) ^ p.parts.card * unsignedWeight p) =
      if m ≤ 1 then (-1 : ℚ) ^ m else 0 := by
  simp_rw [← altWeight_eq_neg_one_pow_mul_unsignedWeight]
  exact sum_altWeight m

/-- Even-partition unsigned weight sum over `ℚ`: equals `1` for `m = 0`, `0` for `m = 1`, and
`1 / 2` for `m ≥ 2`. -/
theorem sum_even_unsignedWeight (m : ℕ) :
    ∑ p : m.Partition with Even p.parts.card, unsignedWeight p =
      if m = 0 then 1 else if m = 1 then 0 else (1 / 2 : ℚ) := by
  rw [sum_even_card_parts_eq, sum_unsignedWeight, sum_neg_one_pow_unsignedWeight]
  rcases m with _ | _ | m <;> norm_num

/-- Odd-partition unsigned weight sum over `ℚ`: equals `0` for `m = 0`, `1` for `m = 1`, and
`1 / 2` for `m ≥ 2`. -/
theorem sum_odd_unsignedWeight (m : ℕ) :
    ∑ p : m.Partition with Odd p.parts.card, unsignedWeight p =
      if m = 0 then 0 else if m = 1 then 1 else (1 / 2 : ℚ) := by
  rw [sum_odd_card_parts_eq, sum_unsignedWeight, sum_neg_one_pow_unsignedWeight]
  rcases m with _ | _ | m <;> norm_num

private theorem cast_sum_unsignedWeight_prod {R : Type*} [Field R] [CharZero R] (m : ℕ)
    (S : Finset m.Partition) (c0 c1 c2 : ℚ)
    (hq : ∑ p ∈ S, unsignedWeight p = if m = 0 then c0 else if m = 1 then c1 else c2) :
    (∑ p ∈ S,
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m = 0 then Rat.castHom R c0
      else if m = 1 then Rat.castHom R c1
      else Rat.castHom R c2 := by
  have hprod :
      (∑ p ∈ S,
          ∏ i ∈ Finset.Icc 1 m,
            (1 : ℚ) / ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
        if m = 0 then c0 else if m = 1 then c1 else c2 := by
    simp_rw [← unsignedWeight_eq_prod]; exact hq
  have hc := congrArg (Rat.castHom R) hprod
  simp only [map_sum, map_prod, map_div₀, map_one, map_mul, map_pow, map_natCast,
    apply_ite (Rat.castHom R)] at hc
  exact hc

/-- Explicit product form over any field of characteristic zero for the even-partition unsigned
weight sum: equals `1` for `m = 0`, `0` for `m = 1`, and `1 / 2` for `m ≥ 2`. -/
theorem sum_even_unsignedWeight_prod {R : Type*} [Field R] [CharZero R] (m : ℕ) :
    (∑ p : m.Partition with Even p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m = 0 then 1 else if m = 1 then 0 else (1 / 2 : R) := by
  have hc := cast_sum_unsignedWeight_prod (R := R) m _ 1 0 (1 / 2) (sum_even_unsignedWeight m)
  simp only [map_one, map_zero, map_div₀, map_ofNat] at hc
  exact hc

/-- Explicit product form over any field of characteristic zero for the odd-partition unsigned
weight sum: equals `0` for `m = 0`, `1` for `m = 1`, and `1 / 2` for `m ≥ 2`. -/
theorem sum_odd_unsignedWeight_prod {R : Type*} [Field R] [CharZero R] (m : ℕ) :
    (∑ p : m.Partition with Odd p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m = 0 then 0 else if m = 1 then 1 else (1 / 2 : R) := by
  have hc := cast_sum_unsignedWeight_prod (R := R) m _ 0 1 (1 / 2) (sum_odd_unsignedWeight m)
  simp only [map_zero, map_one, map_div₀, map_ofNat] at hc
  exact hc

/-! ### Even and odd subpartition binomial-multiplicity identities -/

private theorem sum_neg_one_pow_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) :
    (∑ p : m.Partition, (-1 : ℚ) ^ p.parts.card *
        (unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ))) =
      if m - r ≤ 1 then (-1 : ℚ) ^ (m - r) * altWeight q else 0 := by
  have hrw : ∀ p : m.Partition,
      (-1 : ℚ) ^ p.parts.card *
        (unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
        altWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ) := fun p ↦ by
    rw [← mul_assoc, ← altWeight_eq_neg_one_pow_mul_unsignedWeight]
  simp_rw [hrw]
  exact sum_altWeight_mul_choose hrm q

/-- Even-partition subpartition binomial-multiplicity identity over `ℚ` in terms of
`unsignedWeight`. -/
theorem sum_even_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with Even p.parts.card,
        unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      if m - r = 0 then ((1 + (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else if m - r = 1 then ((1 - (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else (1 / 2 : ℚ) * unsignedWeight q := by
  rw [sum_even_card_parts_eq, sum_unsignedWeight_mul_choose hrm q,
    sum_neg_one_pow_unsignedWeight_mul_choose hrm q, altWeight_eq_neg_one_pow_mul_unsignedWeight]
  rcases hdiff : m - r with _ | _ | d <;> simp <;> ring

/-- Filtered even-partition subpartition binomial-multiplicity identity over `ℚ`, restricting to
partitions `p` dominating `q` in every multiplicity $1 \le i \le m$. -/
theorem sum_even_filter_count_le_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) :
    (∑ p : m.Partition with
        Even p.parts.card ∧ ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      if m - r = 0 then ((1 + (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else if m - r = 1 then ((1 - (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else (1 / 2 : ℚ) * unsignedWeight q := by
  rw [← sum_even_unsignedWeight_mul_choose hrm q, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : Even p.parts.card
  · by_cases hle : ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp, hle⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hle),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        prod_choose_count_parts_eq_zero_of_not_forall_le (R := ℚ) p q hle, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]

/-- Odd-partition subpartition binomial-multiplicity identity over `ℚ` in terms of
`unsignedWeight`. -/
theorem sum_odd_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with Odd p.parts.card,
        unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      if m - r = 0 then ((1 - (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else if m - r = 1 then ((1 + (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else (1 / 2 : ℚ) * unsignedWeight q := by
  rw [sum_odd_card_parts_eq, sum_unsignedWeight_mul_choose hrm q,
    sum_neg_one_pow_unsignedWeight_mul_choose hrm q, altWeight_eq_neg_one_pow_mul_unsignedWeight]
  rcases hdiff : m - r with _ | _ | d <;> simp <;> ring

/-- Filtered odd-partition subpartition binomial-multiplicity identity over `ℚ`, restricting to
partitions `p` dominating `q` in every multiplicity $1 \le i \le m$. -/
theorem sum_odd_filter_count_le_unsignedWeight_mul_choose {r m : ℕ} (hrm : r ≤ m)
    (q : r.Partition) :
    (∑ p : m.Partition with
        Odd p.parts.card ∧ ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        unsignedWeight p *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
      if m - r = 0 then ((1 - (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else if m - r = 1 then ((1 + (-1 : ℚ) ^ q.parts.card) / 2) * unsignedWeight q
      else (1 / 2 : ℚ) * unsignedWeight q := by
  rw [← sum_odd_unsignedWeight_mul_choose hrm q, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : Odd p.parts.card
  · by_cases hle : ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp, hle⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hle),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        prod_choose_count_parts_eq_zero_of_not_forall_le (R := ℚ) p q hle, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]

private theorem cast_sum_prod_mul_choose {R : Type*} [Field R] [CharZero R] {r m : ℕ}
    (hrm : r ≤ m) (S : Finset m.Partition) (q : r.Partition) (c0 c1 c2 : ℚ)
    (hq :
      (∑ p ∈ S,
          unsignedWeight p *
            ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : ℚ)) =
        if m - r = 0 then c0 * unsignedWeight q
        else if m - r = 1 then c1 * unsignedWeight q
        else c2 * unsignedWeight q) :
    (∑ p ∈ S,
        ∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (q.parts.count i) : R) /
            ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m - r = 0 then Rat.castHom R c0 *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else if m - r = 1 then Rat.castHom R c1 *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else Rat.castHom R c2 *
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R)) := by
  have hprod :
      (∑ p ∈ S,
          ∏ i ∈ Finset.Icc 1 m,
            ((p.parts.count i).choose (q.parts.count i) : ℚ) /
              ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
        if m - r = 0 then c0 *
          ∏ i ∈ Finset.Icc 1 m, (1 : ℚ) / ((i : ℚ) ^ q.parts.count i * ((q.parts.count i)! : ℚ))
        else if m - r = 1 then c1 *
          ∏ i ∈ Finset.Icc 1 m, (1 : ℚ) / ((i : ℚ) ^ q.parts.count i * ((q.parts.count i)! : ℚ))
        else c2 *
          ∏ i ∈ Finset.Icc 1 m,
            (1 : ℚ) / ((i : ℚ) ^ q.parts.count i * ((q.parts.count i)! : ℚ)) := by
    rw [← unsignedWeight_eq_prod_of_le hrm q, ← hq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [unsignedWeight_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hc := congrArg (Rat.castHom R) hprod
  simp only [map_sum, map_prod, map_div₀, map_mul, map_pow, map_one, map_natCast,
    apply_ite (Rat.castHom R)] at hc
  exact hc

/-- Explicit product form over any field of characteristic zero for the even-partition
subpartition binomial-multiplicity identity. -/
theorem sum_even_prod_unsignedWeight_mul_choose {R : Type*} [Field R] [CharZero R] {r m : ℕ}
    (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with Even p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (q.parts.count i) : R) /
            ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m - r = 0 then ((1 + (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else if m - r = 1 then ((1 - (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else (1 / 2 : R) *
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R)) := by
  have hc := cast_sum_prod_mul_choose (R := R) hrm _ q _ _ _
    (sum_even_unsignedWeight_mul_choose hrm q)
  simp only [map_div₀, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat] at hc
  exact hc

/-- Filtered explicit product form over any field of characteristic zero for the even-partition
subpartition binomial-multiplicity identity. -/
theorem sum_even_filter_count_le_prod_unsignedWeight_mul_choose {R : Type*} [Field R] [CharZero R]
    {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with
        Even p.parts.card ∧ ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        ∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (q.parts.count i) : R) /
            ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m - r = 0 then ((1 + (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else if m - r = 1 then ((1 - (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else (1 / 2 : R) *
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R)) := by
  have hc := cast_sum_prod_mul_choose (R := R) hrm _ q _ _ _
    (sum_even_filter_count_le_unsignedWeight_mul_choose hrm q)
  simp only [map_div₀, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat] at hc
  exact hc

/-- Explicit product form over any field of characteristic zero for the odd-partition
subpartition binomial-multiplicity identity. -/
theorem sum_odd_prod_unsignedWeight_mul_choose {R : Type*} [Field R] [CharZero R] {r m : ℕ}
    (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with Odd p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (q.parts.count i) : R) /
            ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m - r = 0 then ((1 - (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else if m - r = 1 then ((1 + (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else (1 / 2 : R) *
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R)) := by
  have hc := cast_sum_prod_mul_choose (R := R) hrm _ q _ _ _
    (sum_odd_unsignedWeight_mul_choose hrm q)
  simp only [map_div₀, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat] at hc
  exact hc

/-- Filtered explicit product form over any field of characteristic zero for the odd-partition
subpartition binomial-multiplicity identity. -/
theorem sum_odd_filter_count_le_prod_unsignedWeight_mul_choose {R : Type*} [Field R] [CharZero R]
    {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition with
        Odd p.parts.card ∧ ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i,
        ∏ i ∈ Finset.Icc 1 m,
          ((p.parts.count i).choose (q.parts.count i) : R) /
            ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      if m - r = 0 then ((1 - (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else if m - r = 1 then ((1 + (-1 : R) ^ q.parts.card) / 2) *
        ∏ i ∈ Finset.Icc 1 m, (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R))
      else (1 / 2 : R) *
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i)! : R)) := by
  have hc := cast_sum_prod_mul_choose (R := R) hrm _ q _ _ _
    (sum_odd_filter_count_le_unsignedWeight_mul_choose hrm q)
  simp only [map_div₀, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat] at hc
  exact hc

/-! ### Binomial evaluations for even and odd partitions and source erratum -/

private theorem sum_neg_one_pow_unsignedWeight_mul_natCast_pow (m n : ℕ) :
    (∑ p : m.Partition, (-1 : ℚ) ^ p.parts.card * (unsignedWeight p * (n : ℚ) ^ p.parts.card)) =
      (-1 : ℚ) ^ m * (n.choose m : ℚ) := by
  have hrw : ∀ p : m.Partition,
      (-1 : ℚ) ^ p.parts.card * (unsignedWeight p * (n : ℚ) ^ p.parts.card) =
        altWeight p * (n : ℚ) ^ p.parts.card := fun p ↦ by
    rw [← mul_assoc, ← altWeight_eq_neg_one_pow_mul_unsignedWeight]
  simp_rw [hrw]
  exact sum_altWeight_mul_natCast_pow_eq m n

/-- Sharp repaired even-partition binomial identity over any field of characteristic zero:
$\sum_{p \vdash m,\, |p|\,\mathrm{even}} \prod_{i=1}^{m} \frac{1}{c_i(p)!}
\left(\frac{n}{i}\right)^{c_i(p)} = \frac{1}{2}\left[\binom{n + m - 1}{m} +
(-1)^m \binom{n}{m}\right]$. -/
theorem sum_even_prod_div_factorial_mul_natCast_div_pow {R : Type*} [Field R] [CharZero R]
    (m n : ℕ) :
    (∑ p : m.Partition with Even p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((p.parts.count i)! : R) * ((n : R) / (i : R)) ^ p.parts.count i) =
      (1 / 2 : R) * (((n + m - 1).choose m : R) + (-1 : R) ^ m * (n.choose m : R)) := by
  have hq :
      (∑ p : m.Partition with Even p.parts.card,
          ∏ i ∈ Finset.Icc 1 m,
            (1 : ℚ) / ((p.parts.count i)! : ℚ) * ((n : ℚ) / (i : ℚ)) ^ p.parts.count i) =
        (1 / 2 : ℚ) * (((n + m - 1).choose m : ℚ) + (-1 : ℚ) ^ m * (n.choose m : ℚ)) := by
    simp_rw [prod_div_factorial_mul_div_pow_eq_unsignedWeight_mul_pow, sum_even_card_parts_eq,
      sum_unsignedWeight_mul_natCast_pow, sum_neg_one_pow_unsignedWeight_mul_natCast_pow]
  have hc := congrArg (Rat.castHom R) hq
  simp only [map_sum, map_prod, map_mul, map_div₀, map_add, map_pow, map_neg, map_one,
    map_natCast, map_ofNat] at hc
  exact hc

/-- Sharp repaired odd-partition binomial identity over any field of characteristic zero:
$\sum_{p \vdash m,\, |p|\,\mathrm{odd}} \prod_{i=1}^{m} \frac{1}{c_i(p)!}
\left(\frac{n}{i}\right)^{c_i(p)} = \frac{1}{2}\left[\binom{n + m - 1}{m} -
(-1)^m \binom{n}{m}\right]$. -/
theorem sum_odd_prod_div_factorial_mul_natCast_div_pow {R : Type*} [Field R] [CharZero R]
    (m n : ℕ) :
    (∑ p : m.Partition with Odd p.parts.card,
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((p.parts.count i)! : R) * ((n : R) / (i : R)) ^ p.parts.count i) =
      (1 / 2 : R) * (((n + m - 1).choose m : R) - (-1 : R) ^ m * (n.choose m : R)) := by
  have hq :
      (∑ p : m.Partition with Odd p.parts.card,
          ∏ i ∈ Finset.Icc 1 m,
            (1 : ℚ) / ((p.parts.count i)! : ℚ) * ((n : ℚ) / (i : ℚ)) ^ p.parts.count i) =
        (1 / 2 : ℚ) * (((n + m - 1).choose m : ℚ) - (-1 : ℚ) ^ m * (n.choose m : ℚ)) := by
    simp_rw [prod_div_factorial_mul_div_pow_eq_unsignedWeight_mul_pow, sum_odd_card_parts_eq,
      sum_unsignedWeight_mul_natCast_pow, sum_neg_one_pow_unsignedWeight_mul_natCast_pow]
  have hc := congrArg (Rat.castHom R) hq
  simp only [map_sum, map_prod, map_mul, map_div₀, map_sub, map_pow, map_neg, map_one,
    map_natCast, map_ofNat] at hc
  exact hc

/-- Counterexample refuting the literal $\binom{n - m + 1}{m}$ even-partition formula at
`m = 2, n = 3` (where the actual sum is `9 / 2` while the literal formula yields `2`). -/
theorem theorem_6_4_literal_disproof :
    ¬ (∀ m n : ℕ,
        (∑ p : m.Partition with Even p.parts.card,
          ∏ i ∈ Finset.Icc 1 m,
            (1 : ℚ) / ((p.parts.count i)! : ℚ) * ((n : ℚ) / (i : ℚ)) ^ p.parts.count i) =
        (1 / 2 : ℚ) * (((n - m + 1).choose m : ℚ) + (-1 : ℚ) ^ m * (n.choose m : ℚ))) := by
  intro h
  have h23 := h 2 3
  rw [sum_even_prod_div_factorial_mul_natCast_div_pow (R := ℚ) 2 3] at h23
  rw [show (3 + 2 - 1 : ℕ).choose 2 = 6 by decide, show (3 - 2 + 1 : ℕ).choose 2 = 1 by decide,
    show (3 : ℕ).choose 2 = 3 by decide] at h23
  norm_num at h23

/-- Counterexample refuting the literal $\binom{n - m + 1}{m}$ odd-partition formula at
`m = 2, n = 3` (where the actual sum is `3 / 2` while the literal formula yields `-1`). -/
theorem theorem_6_4_odd_literal_disproof :
    ¬ (∀ m n : ℕ,
        (∑ p : m.Partition with Odd p.parts.card,
          ∏ i ∈ Finset.Icc 1 m,
            (1 : ℚ) / ((p.parts.count i)! : ℚ) * ((n : ℚ) / (i : ℚ)) ^ p.parts.count i) =
        (1 / 2 : ℚ) * (((n - m + 1).choose m : ℚ) - (-1 : ℚ) ^ m * (n.choose m : ℚ))) := by
  intro h
  have h23 := h 2 3
  rw [sum_odd_prod_div_factorial_mul_natCast_div_pow (R := ℚ) 2 3] at h23
  rw [show (3 + 2 - 1 : ℕ).choose 2 = 6 by decide, show (3 - 2 + 1 : ℕ).choose 2 = 1 by decide,
    show (3 : ℕ).choose 2 = 3 by decide] at h23
  norm_num at h23

/-! ### Concrete non-vacuity witnesses over the rationals -/

/-- Joint rational witnesses evaluating the even- and odd-partition sums at `m = 2, n = 3`
(`9 / 2` and `3 / 2`, summing to `6 = choose 4 2`) and the subpartition binomial-multiplicity
identities at `m = 3, r = 1` (`1 / 2` and `1 / 2`). -/
theorem oddEven_rat_witnesses :
    (∑ p : (2 : ℕ).Partition with Even p.parts.card,
        ∏ i ∈ Finset.Icc 1 2,
          (1 : ℚ) / ((p.parts.count i)! : ℚ) * ((3 : ℚ) / (i : ℚ)) ^ p.parts.count i) = 9 / 2 ∧
      (∑ p : (2 : ℕ).Partition with Odd p.parts.card,
        ∏ i ∈ Finset.Icc 1 2,
          (1 : ℚ) / ((p.parts.count i)! : ℚ) * ((3 : ℚ) / (i : ℚ)) ^ p.parts.count i) = 3 / 2 ∧
      (9 / 2 : ℚ) + 3 / 2 = ((3 + 2 - 1).choose 2 : ℚ) ∧
      (∑ p : (3 : ℕ).Partition with Even p.parts.card,
        ∏ i ∈ Finset.Icc 1 3,
          ((p.parts.count i).choose ((indiscrete 1).parts.count i) : ℚ) /
            ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) = 1 / 2 ∧
      (∑ p : (3 : ℕ).Partition with Odd p.parts.card,
        ∏ i ∈ Finset.Icc 1 3,
          ((p.parts.count i).choose ((indiscrete 1).parts.count i) : ℚ) /
            ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := sum_even_prod_div_factorial_mul_natCast_div_pow (R := ℚ) 2 3
    simp only [Nat.cast_ofNat] at h
    rw [h, show (3 + 2 - 1 : ℕ).choose 2 = 6 by decide, show (3 : ℕ).choose 2 = 3 by decide]
    norm_num
  · have h := sum_odd_prod_div_factorial_mul_natCast_div_pow (R := ℚ) 2 3
    simp only [Nat.cast_ofNat] at h
    rw [h, show (3 + 2 - 1 : ℕ).choose 2 = 6 by decide, show (3 : ℕ).choose 2 = 3 by decide]
    norm_num
  · rw [show (3 + 2 - 1 : ℕ).choose 2 = 6 by decide]
    norm_num
  · rw [sum_even_prod_unsignedWeight_mul_choose (R := ℚ) (by decide : 1 ≤ 3) (indiscrete 1),
      ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp
  · rw [sum_odd_prod_unsignedWeight_mul_choose (R := ℚ) (by decide : 1 ≤ 3) (indiscrete 1),
      ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp

end Papers.arxiv_2102_00821

end

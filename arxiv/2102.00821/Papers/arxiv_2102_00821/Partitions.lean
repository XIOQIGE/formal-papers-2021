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
public import Mathlib.Algebra.Field.Rat
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Positivity

/-!
# Partition Multiplicity Weights and Alternating Partition Identities

This module develops multiplicity-factorial weights on integer partitions `p : m.Partition`
inside `Papers.arxiv_2102_00821` and proves the alternating Stirling row sum, multiplicity
bounds, product factorizations, Cauchy's cycle-type partition-weight formula, and the unsigned
and alternating partition weight sums over `ℚ`.

## Main declarations

- `sum_neg_one_pow_mul_stirlingFirst`: alternating row sum of unsigned Stirling numbers of the
  first kind $\sum_{k=0}^{m} (-1)^k \genfrac{[}{]}{0pt}{}{m}{k}$.
- `count_parts_eq_zero_of_gt`, `sum_Icc_mul_count_parts`, `sum_Icc_self_mul_count_parts`,
  `sum_Icc_count_parts`, `sum_Icc_self_count_parts`: part-multiplicity bounds and summation
  identities.
- `weightDenom`, `altWeight`, `unsignedWeight`: the multiplicity-factorial denominator
  $\prod_{i=1}^{m} i^{c_i(p)} c_i(p)!$ and the signed and unsigned rational partition weights,
  together with product factorizations `altWeight_eq_prod` and `unsignedWeight_eq_prod`.
- `sum_filter_card_parts_unsignedWeight`, `sum_unsignedWeight`: Cauchy's fixed-length
  partition-weight formula $\frac{1}{m!}\genfrac{[}{]}{0pt}{}{m}{r}$ and the unit total unsigned
  weight sum.
- `sum_altWeight`, `sum_prod_altWeight`, `sum_neg_one_pow_mul_prod_unsignedWeight`: alternating
  partition weight vanishing for $m \ge 2$ and evaluation $(-1)^m$ for $m \le 1$.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`):

- ``: `sum_Icc_mul_count_parts`, `sum_Icc_self_mul_count_parts`,
  `sum_Icc_count_parts`, `sum_Icc_self_count_parts`.
- ``: `sum_neg_one_pow_mul_stirlingFirst`.
- ``: `weightDenom`, `altWeight`, `unsignedWeight`, `altWeight_eq_prod`,
  `unsignedWeight_eq_prod`, `sum_filter_card_parts_unsignedWeight`, `sum_unsignedWeight`,
  `sum_altWeight`, `sum_prod_altWeight`, `sum_neg_one_pow_mul_prod_unsignedWeight`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped Finset Nat Polynomial
open Polynomial

namespace Papers.arxiv_2102_00821

open Nat Nat.Partition

/-! ### Alternating row sum of unsigned Stirling numbers of the first kind -/

/-- Alternating row-sum identity for unsigned Stirling numbers of the first kind:
$\sum_{k=0}^{m} (-1)^k \genfrac{[}{]}{0pt}{}{m}{k}$ equals $(-1)^m m!$ for $m \le 1$ and $0$
for $m \ge 2$. -/
theorem sum_neg_one_pow_mul_stirlingFirst (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.stirlingFirst m k : ℤ) =
      if m ≤ 1 then (-1 : ℤ) ^ m * (m ! : ℤ) else 0 := by
  have heval := congrArg (Polynomial.eval (-1 : ℤ)) (ascPochhammer_eq_sum_C_stirlingFirst ℤ m)
  rw [eval_finsetSum] at heval
  have hsum :
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.stirlingFirst m k : ℤ) =
        (ascPochhammer ℤ m).eval (-1 : ℤ) := by
    rw [heval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [hsum]
  rcases m with _ | _ | m
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr (by omega)]
    simpa only [Nat.cast_one] using
      ascPochhammer_eval_neg_natCast_of_lt (R := ℤ) (k := 1) (n := m + 2) (by omega)

/-! ### Multiplicity bounds and rational weights on integer partitions -/

/-- Every part strictly greater than `m` has multiplicity `0` in `p : m.Partition`. -/
theorem count_parts_eq_zero_of_gt {m i : ℕ} (p : m.Partition) (hi : m < i) :
    p.parts.count i = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ (p.le_of_mem_parts hmem).not_gt hi

private theorem parts_toFinset_subset_Icc {m M : ℕ} (hm : m ≤ M) (p : m.Partition) :
    p.parts.toFinset ⊆ Finset.Icc 1 M := fun i hi ↦ by
  have hmem : i ∈ p.parts := Multiset.mem_toFinset.mp hi
  exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, (p.le_of_mem_parts hmem).trans hm⟩

/-- Multiplicity-weighted part sum identity $\sum_{i=1}^{M} i \cdot c_i(p) = m$ for any upper
bound $M \ge m$. -/
theorem sum_Icc_mul_count_parts {m M : ℕ} (hm : m ≤ M) (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 M, i * p.parts.count i = m := by
  have hsub : (∑ i ∈ p.parts.toFinset, i * p.parts.count i) =
      ∑ i ∈ Finset.Icc 1 M, i * p.parts.count i := by
    refine Finset.sum_subset (parts_toFinset_subset_Icc hm p) fun i _ hnot ↦ ?_
    rw [Multiset.mem_toFinset] at hnot
    rw [Multiset.count_eq_zero.mpr hnot, mul_zero]
  rw [← hsub]
  refine Eq.trans ?_ p.parts_sum
  rw [Finset.sum_multiset_count]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Multiplicity-weighted part sum $\sum_{i=1}^{m} i \cdot c_i(p) = m$ for
`p : m.Partition`. -/
theorem sum_Icc_self_mul_count_parts {m : ℕ} (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i = m :=
  sum_Icc_mul_count_parts le_rfl p

/-- Total multiplicity sum $\sum_{i=1}^{M} c_i(p) = |p|$ for any upper bound $M \ge m$. -/
theorem sum_Icc_count_parts {m M : ℕ} (hm : m ≤ M) (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 M, p.parts.count i = p.parts.card := by
  rw [← Multiset.toFinset_sum_count_eq p.parts]
  symm
  refine Finset.sum_subset (parts_toFinset_subset_Icc hm p) fun i _ hnot ↦ ?_
  rw [Multiset.mem_toFinset] at hnot
  exact Multiset.count_eq_zero.mpr hnot

/-- Total multiplicity sum $\sum_{i=1}^{m} c_i(p) = |p|$ for `p : m.Partition`. -/
theorem sum_Icc_self_count_parts {m : ℕ} (p : m.Partition) :
    ∑ i ∈ Finset.Icc 1 m, p.parts.count i = p.parts.card :=
  sum_Icc_count_parts le_rfl p

/-- The multiplicity-factorial denominator $\prod_{i=1}^{m} i^{c_i(p)} c_i(p)!$ of an integer
partition `p : m.Partition`, equal to the centralizer index denominator of permutations of
cycle type `p`. -/
def weightDenom {m : ℕ} (p : m.Partition) : ℕ :=
  ∏ i ∈ Finset.Icc 1 m, i ^ p.parts.count i * (p.parts.count i)!

/-- Definitional unfolding of `weightDenom`. -/
theorem weightDenom_def {m : ℕ} (p : m.Partition) :
    weightDenom p = ∏ i ∈ Finset.Icc 1 m, i ^ p.parts.count i * (p.parts.count i)! := by
  rfl

/-- Extending the product range of `weightDenom` to `1..M` for any `M ≥ m` leaves the value
unchanged because parts above `m` have multiplicity `0`. -/
theorem weightDenom_eq_prod_Icc_of_le {m M : ℕ} (hm : m ≤ M) (p : m.Partition) :
    weightDenom p = ∏ i ∈ Finset.Icc 1 M, i ^ p.parts.count i * (p.parts.count i)! := by
  rw [weightDenom_def]
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hm) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot
  rw [count_parts_eq_zero_of_gt p (by omega), pow_zero, Nat.factorial_zero, mul_one]

/-- Every partition `p : m.Partition` has positive `weightDenom`. -/
theorem weightDenom_pos {m : ℕ} (p : m.Partition) : 0 < weightDenom p := by
  rw [weightDenom_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi_pos : 0 < i := (Finset.mem_Icc.mp hi).1
  exact mul_pos (pow_pos hi_pos _) (Nat.factorial_pos _)

/-- `weightDenom p` is nonzero for every `p : m.Partition`. -/
theorem weightDenom_ne_zero {m : ℕ} (p : m.Partition) : weightDenom p ≠ 0 :=
  (weightDenom_pos p).ne'

/-- On a partition of `0`, `weightDenom` equals `1`. -/
@[simp, grind =]
theorem weightDenom_zero (p : (0 : ℕ).Partition) : weightDenom p = 1 := by
  simp [weightDenom_def]

/-- On a partition of `1`, `weightDenom` equals `1`. -/
@[simp, grind =]
theorem weightDenom_one (p : (1 : ℕ).Partition) : weightDenom p = 1 := by
  rw [weightDenom_def, Finset.Icc_self, Finset.prod_singleton, partition_one_parts]
  simp

/-- On the single-part partition `indiscrete m`, `weightDenom` equals `1` if `m = 0` and `m`
otherwise. -/
theorem weightDenom_indiscrete (m : ℕ) :
    weightDenom (indiscrete m) = if m = 0 then 1 else m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne'), weightDenom_def, Finset.prod_eq_single m]
    · rw [indiscrete_parts hm.ne', Multiset.count_singleton_self, pow_one, Nat.factorial_one,
        mul_one]
    · intro i _ him
      rw [indiscrete_parts hm.ne', Multiset.count_singleton, ite_eq_right_iff.mpr (fun h ↦
        absurd h him), pow_zero, Nat.factorial_zero, mul_one]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hnot

/-- On the all-ones partition `TauCeti.Nat.Partition.ones m`, `weightDenom` equals `m!`. -/
@[simp, grind =]
theorem weightDenom_ones (m : ℕ) :
    weightDenom (TauCeti.Nat.Partition.ones m) = m ! := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [weightDenom_def, Finset.prod_eq_single 1]
    · simp
    · intro i _ hi1
      simp [TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate, hi1.symm]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) hnot

/-- The signed rational partition weight $(-1)^{|p|} / \mathrm{weightDenom}(p)$ of a partition
`p : m.Partition`. -/
def altWeight {m : ℕ} (p : m.Partition) : ℚ :=
  (-1 : ℚ) ^ p.parts.card / (weightDenom p : ℚ)

/-- Definitional unfolding of `altWeight`. -/
theorem altWeight_def {m : ℕ} (p : m.Partition) :
    altWeight p = (-1 : ℚ) ^ p.parts.card / (weightDenom p : ℚ) := by
  rfl

/-- The unsigned rational partition weight $1 / \mathrm{weightDenom}(p)$ of a partition
`p : m.Partition`. -/
def unsignedWeight {m : ℕ} (p : m.Partition) : ℚ :=
  (1 : ℚ) / (weightDenom p : ℚ)

/-- Definitional unfolding of `unsignedWeight`. -/
theorem unsignedWeight_def {m : ℕ} (p : m.Partition) :
    unsignedWeight p = (1 : ℚ) / (weightDenom p : ℚ) := by
  rfl

/-- `unsignedWeight p` is strictly positive for every partition `p : m.Partition`. -/
theorem unsignedWeight_pos {m : ℕ} (p : m.Partition) : 0 < unsignedWeight p := by
  rw [unsignedWeight_def]
  have hd : (0 : ℚ) < (weightDenom p : ℚ) := Nat.cast_pos.mpr (weightDenom_pos p)
  positivity

/-- `unsignedWeight p` is nonzero for every partition `p : m.Partition`. -/
theorem unsignedWeight_ne_zero {m : ℕ} (p : m.Partition) : unsignedWeight p ≠ 0 :=
  (unsignedWeight_pos p).ne'

/-- `altWeight p` is nonzero for every partition `p : m.Partition`. -/
theorem altWeight_ne_zero {m : ℕ} (p : m.Partition) : altWeight p ≠ 0 := by
  rw [altWeight_def]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (weightDenom_ne_zero p))

/-- Relation between signed and unsigned partition weights:
`altWeight p = (-1) ^ p.parts.card * unsignedWeight p`. -/
theorem altWeight_eq_neg_one_pow_mul_unsignedWeight {m : ℕ} (p : m.Partition) :
    altWeight p = (-1 : ℚ) ^ p.parts.card * unsignedWeight p := by
  rw [altWeight_def, unsignedWeight_def, mul_one_div]

/-- Inverse sign relation `unsignedWeight p = (-1) ^ p.parts.card * altWeight p`. -/
theorem unsignedWeight_eq_neg_one_pow_mul_altWeight {m : ℕ} (p : m.Partition) :
    unsignedWeight p = (-1 : ℚ) ^ p.parts.card * altWeight p := by
  rw [altWeight_eq_neg_one_pow_mul_unsignedWeight, ← mul_assoc, ← mul_pow]; simp

/-- On a partition of `0`, `unsignedWeight` equals `1`. -/
@[simp, grind =]
theorem unsignedWeight_zero (p : (0 : ℕ).Partition) : unsignedWeight p = 1 := by
  simp [unsignedWeight_def]

/-- On a partition of `0`, `altWeight` equals `1`. -/
@[simp, grind =]
theorem altWeight_zero (p : (0 : ℕ).Partition) : altWeight p = 1 := by
  simp [altWeight_def]

/-- On a partition of `1`, `unsignedWeight` equals `1`. -/
@[simp, grind =]
theorem unsignedWeight_one (p : (1 : ℕ).Partition) : unsignedWeight p = 1 := by
  simp [unsignedWeight_def]

/-- On a partition of `1`, `altWeight` equals `-1`. -/
@[simp, grind =]
theorem altWeight_one (p : (1 : ℕ).Partition) : altWeight p = -1 := by
  simp [altWeight_def, partition_one_parts]

/-- Product factorization of `unsignedWeight p` over `1..M` for any `M ≥ m`. -/
theorem unsignedWeight_eq_prod_of_le {m M : ℕ} (hm : m ≤ M) (p : m.Partition) :
    unsignedWeight p =
      ∏ i ∈ Finset.Icc 1 M,
        (1 : ℚ) / ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ)) := by
  rw [unsignedWeight_def, weightDenom_eq_prod_Icc_of_le hm p, Nat.cast_prod,
    Finset.prod_div_distrib, Finset.prod_const_one]; simp

/-- Product factorization of `unsignedWeight p`:
$\mathrm{unsignedWeight}(p) = \prod_{i=1}^{m} \frac{1}{i^{c_i(p)} c_i(p)!}$. -/
theorem unsignedWeight_eq_prod {m : ℕ} (p : m.Partition) :
    unsignedWeight p =
      ∏ i ∈ Finset.Icc 1 m,
        (1 : ℚ) / ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ)) :=
  unsignedWeight_eq_prod_of_le le_rfl p

/-- Product factorization of `altWeight p` over `1..M` for any `M ≥ m`. -/
theorem altWeight_eq_prod_of_le {m M : ℕ} (hm : m ≤ M) (p : m.Partition) :
    altWeight p =
      ∏ i ∈ Finset.Icc 1 M,
        (-1 : ℚ) ^ p.parts.count i /
          ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ)) := by
  rw [altWeight_def, ← sum_Icc_count_parts hm p, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, weightDenom_eq_prod_Icc_of_le hm p, Nat.cast_prod]; simp

/-- Product factorization of `altWeight p`:
$\mathrm{altWeight}(p) = \prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{i^{c_i(p)} c_i(p)!}$. -/
theorem altWeight_eq_prod {m : ℕ} (p : m.Partition) :
    altWeight p =
      ∏ i ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ p.parts.count i /
          ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ)) :=
  altWeight_eq_prod_of_le le_rfl p

/-- Multiplying `unsignedWeight p` by $\prod_{i=1}^{M} s_i^{c_i(p)}$ (for $M \ge m$) combines
into $\prod_{i=1}^{M} \frac{1}{c_i(p)!} (s_i / i)^{c_i(p)}$. -/
theorem unsignedWeight_mul_prod_pow_eq_prod_of_le {m M : ℕ} (hm : m ≤ M) (p : m.Partition)
    (s : ℕ → ℚ) :
    unsignedWeight p * (∏ i ∈ Finset.Icc 1 M, s i ^ p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 M,
        (1 : ℚ) / ((p.parts.count i)! : ℚ) * (s i / (i : ℚ)) ^ p.parts.count i := by
  rw [unsignedWeight_eq_prod_of_le hm p, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [div_pow]; ring

/-- Multiplying `unsignedWeight p` by $\prod_{i=1}^{m} s_i^{c_i(p)}$ combines into
$\prod_{i=1}^{m} \frac{1}{c_i(p)!} (s_i / i)^{c_i(p)}$. -/
theorem unsignedWeight_mul_prod_pow_eq_prod {m : ℕ} (p : m.Partition) (s : ℕ → ℚ) :
    unsignedWeight p * (∏ i ∈ Finset.Icc 1 m, s i ^ p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 m,
        (1 : ℚ) / ((p.parts.count i)! : ℚ) * (s i / (i : ℚ)) ^ p.parts.count i :=
  unsignedWeight_mul_prod_pow_eq_prod_of_le le_rfl p s

/-- Multiplying `altWeight p` by $\prod_{i=1}^{M} s_i^{c_i(p)}$ (for $M \ge m$) combines into
$\prod_{i=1}^{M} \frac{(-1)^{c_i(p)}}{c_i(p)!} (s_i / i)^{c_i(p)}$. -/
theorem altWeight_mul_prod_pow_eq_prod_of_le {m M : ℕ} (hm : m ≤ M) (p : m.Partition)
    (s : ℕ → ℚ) :
    altWeight p * (∏ i ∈ Finset.Icc 1 M, s i ^ p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 M,
        (-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ) *
          (s i / (i : ℚ)) ^ p.parts.count i := by
  rw [altWeight_eq_prod_of_le hm p, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [div_pow]; ring

/-- Multiplying `altWeight p` by $\prod_{i=1}^{m} s_i^{c_i(p)}$ combines into
$\prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{c_i(p)!} (s_i / i)^{c_i(p)}$. -/
theorem altWeight_mul_prod_pow_eq_prod {m : ℕ} (p : m.Partition) (s : ℕ → ℚ) :
    altWeight p * (∏ i ∈ Finset.Icc 1 m, s i ^ p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ) *
          (s i / (i : ℚ)) ^ p.parts.count i :=
  altWeight_mul_prod_pow_eq_prod_of_le le_rfl p s

/-- Constant-numerator specialization:
$\prod_{i=1}^{m} \frac{1}{c_i(p)!} (x / i)^{c_i(p)} = \mathrm{unsignedWeight}(p) \cdot x^{|p|}$.
-/
theorem prod_div_factorial_mul_div_pow_eq_unsignedWeight_mul_pow {m : ℕ} (p : m.Partition)
    (x : ℚ) :
    (∏ i ∈ Finset.Icc 1 m,
        (1 : ℚ) / ((p.parts.count i)! : ℚ) * (x / (i : ℚ)) ^ p.parts.count i) =
      unsignedWeight p * x ^ p.parts.card := by
  rw [← unsignedWeight_mul_prod_pow_eq_prod p (fun _ ↦ x), Finset.prod_pow_eq_pow_sum,
    sum_Icc_self_count_parts]

/-- Constant-numerator signed specialization:
$\prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{c_i(p)!} (x / i)^{c_i(p)} =
\mathrm{altWeight}(p) \cdot x^{|p|}$. -/
theorem prod_neg_one_pow_div_factorial_mul_div_pow_eq_altWeight_mul_pow {m : ℕ}
    (p : m.Partition) (x : ℚ) :
    (∏ i ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ) *
          (x / (i : ℚ)) ^ p.parts.count i) =
      altWeight p * x ^ p.parts.card := by
  rw [← altWeight_mul_prod_pow_eq_prod p (fun _ ↦ x), Finset.prod_pow_eq_pow_sum,
    sum_Icc_self_count_parts]

/-! ### Cauchy's cycle-type partition-weight formula and unit total weight -/

private def permPartition {m : ℕ} (g : Equiv.Perm (Fin m)) : m.Partition where
  parts := g.partition.parts
  parts_pos := g.partition.parts_pos
  parts_sum := g.partition.parts_sum.trans (Fintype.card_fin m)

private theorem parts_eq_filter_two_le_add_replicate {m : ℕ} (p : m.Partition) :
    p.parts =
      p.parts.filter (2 ≤ ·) + Multiset.replicate (m - (p.parts.filter (2 ≤ ·)).sum) 1 := by
  set c := p.parts.filter (2 ≤ ·)
  set q := p.parts.filter (fun a ↦ ¬ 2 ≤ a)
  have hsplit : c + q = p.parts := Multiset.filter_add_not (2 ≤ ·) p.parts
  have hq_rep : q = Multiset.replicate q.card 1 := by
    refine Multiset.eq_replicate_card.mpr fun a ha ↦ ?_
    obtain ⟨ha_mem, ha_lt⟩ := Multiset.mem_filter.mp ha
    have ha_pos := p.parts_pos ha_mem
    omega
  have hq_card : q.card = m - c.sum := by
    have hsum : c.sum + q.sum = m := by rw [← Multiset.sum_add, hsplit, p.parts_sum]
    have hq_sum : q.sum = q.card := by
      simpa only [Multiset.sum_replicate, smul_eq_mul, mul_one] using
        congrArg Multiset.sum hq_rep
    omega
  rw [← hsplit, hq_rep, hq_card]

private theorem permPartition_eq_iff_cycleType_eq {m : ℕ} (g : Equiv.Perm (Fin m))
    (p : m.Partition) :
    permPartition g = p ↔ g.cycleType = p.parts.filter (2 ≤ ·) := by
  constructor
  · intro h
    have hparts : g.partition.parts = p.parts := congrArg Nat.Partition.parts h
    rw [← Equiv.Perm.filter_parts_partition_eq_cycleType, hparts]
  · intro hc
    ext1; change g.partition.parts = p.parts
    rw [Equiv.Perm.parts_partition, Fintype.card_fin, ← Equiv.Perm.sum_cycleType, hc]
    exact (parts_eq_filter_two_le_add_replicate p).symm

private theorem cycleType_denom_eq_weightDenom {m : ℕ} (p : m.Partition) :
    (m - (p.parts.filter (2 ≤ ·)).sum)! * (p.parts.filter (2 ≤ ·)).prod *
        (∏ n ∈ (p.parts.filter (2 ≤ ·)).toFinset, ((p.parts.filter (2 ≤ ·)).count n)!) =
      weightDenom p := by
  set c := p.parts.filter (2 ≤ ·)
  have hc_sub : c.toFinset ⊆ Finset.Icc 2 m := fun i hi ↦ by
    obtain ⟨hi_mem, hi_ge⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hi)
    exact Finset.mem_Icc.mpr ⟨hi_ge, p.le_of_mem_parts hi_mem⟩
  have hc_count : ∀ i ∈ Finset.Icc 2 m, c.count i = p.parts.count i := fun i hi ↦
    Multiset.count_filter_of_pos (Finset.mem_Icc.mp hi).1
  have hc_count_one : p.parts.count 1 = m - c.sum := by
    have hp := congrArg (Multiset.count 1) (parts_eq_filter_two_le_add_replicate p)
    have hc1 : c.count 1 = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
      have := (Multiset.mem_filter.mp h).2; omega
    simpa [c, hc1] using hp
  have hc_prod : c.prod = ∏ i ∈ Finset.Icc 2 m, i ^ p.parts.count i := by
    rw [Finset.prod_multiset_count]
    refine (Finset.prod_subset hc_sub fun i _ hnot ↦ ?_).trans
      (Finset.prod_congr rfl fun i hi ↦ by rw [hc_count i hi])
    rw [Multiset.mem_toFinset] at hnot; rw [Multiset.count_eq_zero.mpr hnot, pow_zero]
  have hc_fac :
      (∏ n ∈ c.toFinset, (c.count n)!) = ∏ i ∈ Finset.Icc 2 m, (p.parts.count i)! := by
    refine (Finset.prod_subset hc_sub fun i _ hnot ↦ ?_).trans
      (Finset.prod_congr rfl fun i hi ↦ by rw [hc_count i hi])
    rw [Multiset.mem_toFinset] at hnot
    rw [Multiset.count_eq_zero.mpr hnot, Nat.factorial_zero]
  rw [← hc_count_one, hc_prod, hc_fac, mul_assoc, ← Finset.prod_mul_distrib, weightDenom_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
    rw [hIcc, Finset.prod_insert hnot1, one_pow, one_mul]

private theorem card_filter_permPartition_mul_weightDenom {m : ℕ} (p : m.Partition) :
    #{g : Equiv.Perm (Fin m) | permPartition g = p} * weightDenom p = m ! := by
  set c := p.parts.filter (2 ≤ ·)
  have hfilt :
      Finset.univ.filter (fun g : Equiv.Perm (Fin m) ↦ permPartition g = p) =
        Finset.univ.filter (fun g : Equiv.Perm (Fin m) ↦ g.cycleType = c) := by
    ext g; simp [c, permPartition_eq_iff_cycleType_eq]
  have hc_valid : c.sum ≤ Fintype.card (Fin m) ∧ ∀ a ∈ c, 2 ≤ a := by
    rw [Fintype.card_fin]; refine ⟨?_, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
    calc c.sum ≤ c.sum + (p.parts.filter (fun a ↦ ¬ 2 ≤ a)).sum := Nat.le_add_right _ _
      _ = m := by rw [← Multiset.sum_add, Multiset.filter_add_not, p.parts_sum]
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq (Fin m) c
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc_valid h), Fintype.card_fin] at hmul
  rw [hfilt, ← cycleType_denom_eq_weightDenom p, hmul]

private theorem unsignedWeight_eq_card_permPartition_div_factorial {m : ℕ} (p : m.Partition) :
    unsignedWeight p =
      (#{g : Equiv.Perm (Fin m) | permPartition g = p} : ℚ) / (m ! : ℚ) := by
  have hmul :
      (#{g : Equiv.Perm (Fin m) | permPartition g = p} : ℚ) * (weightDenom p : ℚ) =
        (m ! : ℚ) := by
    exact_mod_cast card_filter_permPartition_mul_weightDenom p
  have hd : (weightDenom p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (weightDenom_ne_zero p)
  have hf : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [unsignedWeight_def, div_eq_div_iff hd hf, one_mul, ← hmul, mul_comm]

/-- Cauchy's fixed-length partition-weight identity: the sum of `unsignedWeight p` over all
partitions `p : m.Partition` of length `r` equals $\frac{1}{m!} \genfrac{[}{]}{0pt}{}{m}{r}$. -/
theorem sum_filter_card_parts_unsignedWeight (m r : ℕ) :
    ∑ p : m.Partition with p.parts.card = r, unsignedWeight p =
      (Nat.stirlingFirst m r : ℚ) / (m ! : ℚ) := by
  simp_rw [unsignedWeight_eq_card_permPartition_div_factorial, ← Finset.sum_div]
  congr 1
  have hnat :
      (∑ p : m.Partition with p.parts.card = r,
          #{g : Equiv.Perm (Fin m) | permPartition g = p}) =
        Nat.stirlingFirst m r := by
    let S : Finset (Equiv.Perm (Fin m)) := {g | TauCeti.orbitCount g = r}
    let T : Finset m.Partition := {p | p.parts.card = r}
    have hmaps : ∀ g ∈ S, permPartition g ∈ T := fun g hg ↦ by
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      change g.partition.parts.card = r
      rwa [← Equiv.Perm.orbitCount_eq_card_parts_partition]
    have hfib : ∀ p ∈ T,
        #{g ∈ S | permPartition g = p} = #{g : Equiv.Perm (Fin m) | permPartition g = p} := by
      intro p hp
      congr 1
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hgp
      rw [Equiv.Perm.orbitCount_eq_card_parts_partition]
      have hcard : (permPartition g).parts.card = p.parts.card := by rw [hgp]
      exact hcard.trans (Finset.mem_filter.mp hp).2
    calc (∑ p ∈ T, #{g : Equiv.Perm (Fin m) | permPartition g = p})
        = ∑ p ∈ T, #{g ∈ S | permPartition g = p} :=
          Finset.sum_congr rfl fun p hp ↦ (hfib p hp).symm
      _ = #S := (Finset.card_eq_sum_card_fiberwise hmaps).symm
      _ = (Fintype.card (Fin m)).stirlingFirst r := Equiv.Perm.card_filter_orbitCount_eq r
      _ = m.stirlingFirst r := by rw [Fintype.card_fin]
  exact_mod_cast hnat

/-- Explicit product form of Cauchy's fixed-length partition-weight identity:
$\sum_{p \vdash m,\, |p| = r} \prod_{i=1}^{m} \frac{1}{i^{c_i(p)} c_i(p)!} =
\frac{1}{m!} \genfrac{[}{]}{0pt}{}{m}{r}$. -/
theorem sum_prod_filter_card_parts_unsignedWeight (m r : ℕ) :
    (∑ p : m.Partition with p.parts.card = r,
      ∏ i ∈ Finset.Icc 1 m,
        (1 : ℚ) / ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      (Nat.stirlingFirst m r : ℚ) / (m ! : ℚ) := by
  simp_rw [← unsignedWeight_eq_prod]
  exact sum_filter_card_parts_unsignedWeight m r

/-- Total unsigned partition weight identity: the unsigned rational weights of all partitions of
`m` sum to `1`. -/
theorem sum_unsignedWeight (m : ℕ) :
    ∑ p : m.Partition, unsignedWeight p = 1 := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset m.Partition),
      p.parts.card ∈ Finset.range (m + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_parts_le p))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  simp_rw [sum_filter_card_parts_unsignedWeight, ← Finset.sum_div]
  have hstirl : (∑ x ∈ Finset.range (m + 1), (Nat.stirlingFirst m x : ℚ)) = (m ! : ℚ) := by
    exact_mod_cast Nat.sum_stirlingFirst m
  rw [hstirl]; exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- Explicit product form of the total unsigned partition weight identity:
$\sum_{p \vdash m} \prod_{i=1}^{m} \frac{1}{i^{c_i(p)} c_i(p)!} = 1$. -/
theorem sum_prod_unsignedWeight (m : ℕ) :
    (∑ p : m.Partition,
      ∏ i ∈ Finset.Icc 1 m,
        (1 : ℚ) / ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) = 1 := by
  simp_rw [← unsignedWeight_eq_prod]; exact sum_unsignedWeight m

/-! ### Alternating partition weight sum -/

/-- Alternating partition weight identity: the sum of `altWeight p` over all partitions
`p : m.Partition` equals `(-1) ^ m` for `m ≤ 1` and `0` for `m ≥ 2`. -/
theorem sum_altWeight (m : ℕ) :
    ∑ p : m.Partition, altWeight p = if m ≤ 1 then (-1 : ℚ) ^ m else 0 := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset m.Partition),
      p.parts.card ∈ Finset.range (m + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_parts_le p))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r ∈ Finset.range (m + 1),
      (∑ p : m.Partition with p.parts.card = r, altWeight p) =
        ((-1 : ℚ) ^ r * (Nat.stirlingFirst m r : ℚ)) / (m ! : ℚ) := by
    intro r _
    have hcongr :
        (∑ p : m.Partition with p.parts.card = r, altWeight p) =
          ∑ p : m.Partition with p.parts.card = r, (-1 : ℚ) ^ r * unsignedWeight p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [altWeight_eq_neg_one_pow_mul_unsignedWeight, (Finset.mem_filter.mp hp).2]
    rw [hcongr, ← Finset.mul_sum, sum_filter_card_parts_unsignedWeight, mul_div_assoc]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_div]
  have hstirl_q :
      (∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * (Nat.stirlingFirst m r : ℚ)) =
        if m ≤ 1 then (-1 : ℚ) ^ m * (m ! : ℚ) else 0 := by
    have hz := congrArg (Int.cast (R := ℚ)) (sum_neg_one_pow_mul_stirlingFirst m)
    simpa [apply_ite (Int.cast (R := ℚ))] using hz
  rw [hstirl_q]
  have hf : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  split_ifs
  · exact mul_div_cancel_right₀ _ hf
  · exact zero_div _

/-- Product form of the alternating partition weight identity:
$\sum_{p \vdash m} \prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{i^{c_i(p)} c_i(p)!}$ equals $(-1)^m$
for $m \le 1$ and $0$ for $m \ge 2$. -/
theorem sum_prod_altWeight (m : ℕ) :
    (∑ p : m.Partition,
      ∏ i ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ p.parts.count i /
          ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      if m ≤ 1 then (-1 : ℚ) ^ m else 0 := by
  simp_rw [← altWeight_eq_prod]; exact sum_altWeight m

/-- Sign-factored product form of the alternating partition weight identity:
$\sum_{p \vdash m} (-1)^{\sum_{i=1}^{m} c_i(p)} \prod_{i=1}^{m} \frac{1}{i^{c_i(p)} c_i(p)!}$
equals $(-1)^m$ for $m \le 1$ and $0$ for $m \ge 2$. -/
theorem sum_neg_one_pow_mul_prod_unsignedWeight (m : ℕ) :
    (∑ p : m.Partition,
      (-1 : ℚ) ^ (∑ i ∈ Finset.Icc 1 m, p.parts.count i) *
        ∏ i ∈ Finset.Icc 1 m,
          (1 : ℚ) / ((i : ℚ) ^ p.parts.count i * ((p.parts.count i)! : ℚ))) =
      if m ≤ 1 then (-1 : ℚ) ^ m else 0 := by
  simp_rw [sum_Icc_self_count_parts, ← unsignedWeight_eq_prod,
    ← altWeight_eq_neg_one_pow_mul_unsignedWeight]; exact sum_altWeight m

end Papers.arxiv_2102_00821

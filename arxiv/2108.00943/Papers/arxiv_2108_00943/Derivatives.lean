module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Locus Dawsey, Tyler Russell, and
   Dannie Urban, "Derivatives and Integrals of Polynomials Associated with Integer Partitions",
   arXiv:2108.00943, https://arxiv.org/abs/2108.00943 (Journal of Integer Sequences, Vol. 25
   (2022), Article 22.5.1). Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2108_00943.Defs

import PaperLib.Combinatorics.Partition.Restricted

/-!
# Higher Derivatives of Partition Polynomials and Derivative Partition Sequences

This module formalizes the recursive derivative formula for partition polynomials, derivative
evaluations at `x = 1`, counterexamples and pigeonhole obstructions to distinguishing partitions via
derivative evaluations at `x = 1`, and the derivative partition sequence from Dawsey, Russell, and
Urban, "Derivatives and Integrals of Polynomials Associated with Integer Partitions"
(`arXiv:2108.00943`, Sections 1, 2, and 3).

## Main declarations

- **Recursive derivative formula (Section 2)**:
  `Papers.arxiv_2108_00943.toLaurent_iterate_derivative_X_pow`,
  `Papers.arxiv_2108_00943.toLaurent_iterate_derivative_partitionPoly`,
  `Papers.arxiv_2108_00943.X_pow_mul_iterate_derivative_partitionPoly`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_of_le`,
  `Papers.arxiv_2108_00943.iterate_derivative_partitionPoly_eq_zero_of_lt`,
  `Papers.arxiv_2108_00943.not_eval_iterate_derivative_partitionPoly_eq_at_zero`.
- **Evaluations at `x = 1`, moments, and examples (Section 3)**:
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_nonneg`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_two`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_three`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_four`,
  `Papers.arxiv_2108_00943.example_one_derivatives`.
- **Distinguishing partitions by derivatives at `x = 1` (Section 3)**:
  `Papers.arxiv_2108_00943.eval_partitionPoly_one_ne_of_card_ne`,
  `Papers.arxiv_2108_00943.eval_derivative_partitionPoly_one_ne_of_size_ne`,
  `Papers.arxiv_2108_00943.DerivativeDistinguishes`,
  `Papers.arxiv_2108_00943.not_derivativeDistinguishes`,
  `Papers.arxiv_2108_00943.exists_threshold_exists_ne_eval_iterate_derivative_two_eq_of_card`,
  `Papers.arxiv_2108_00943.exists_threshold_exists_ne_eval_iterate_derivative_two_eq`.
- **Derivative partition sequence (Section 3)**:
  `Papers.arxiv_2108_00943.derivParts`, `Papers.arxiv_2108_00943.derivParts_def`,
    `Papers.arxiv_2108_00943.derivPartitionSize`,
  `Papers.arxiv_2108_00943.derivPartitionSize_def`,
  `Papers.arxiv_2108_00943.derivPartition`, `Papers.arxiv_2108_00943.derivPartition_parts`,
    `Papers.arxiv_2108_00943.derivPartitionSize_zero`,
  `Papers.arxiv_2108_00943.derivPartition_zero`,
    `Papers.arxiv_2108_00943.derivPartitionSize_eq_zero_of_le`,
  `Papers.arxiv_2108_00943.derivPartition_eq_zero_of_le`,
  `Papers.arxiv_2108_00943.count_derivPartition`, `Papers.arxiv_2108_00943.card_derivPartition`,
    `Papers.arxiv_2108_00943.size_derivPartition`,
  `Papers.arxiv_2108_00943.size_derivPartition_pred_eq`,
  `Papers.arxiv_2108_00943.iterate_derivative_partitionPoly_eq_const_add`,
  `Papers.arxiv_2108_00943.example_two_derivPartition`.

## Source correspondence

Source file: `Partition_polynomials.tex`:

- Section 1, `` (`\eqref{derivativeformula}`, lines 87–95) and Section 2
  (``, lines 152–215):
  `Papers.arxiv_2108_00943.toLaurent_iterate_derivative_X_pow`,
  `Papers.arxiv_2108_00943.toLaurent_iterate_derivative_partitionPoly`,
  `Papers.arxiv_2108_00943.X_pow_mul_iterate_derivative_partitionPoly`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_of_le`,
  `Papers.arxiv_2108_00943.iterate_derivative_partitionPoly_eq_zero_of_lt`,
  `Papers.arxiv_2108_00943.not_eval_iterate_derivative_partitionPoly_eq_at_zero`.
- Section 3 (``, lines 219–228):
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_nonneg`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_two`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_three`,
  `Papers.arxiv_2108_00943.eval_iterate_derivative_partitionPoly_one_four`.
- Section 3, `` (lines 235–279): `Papers.arxiv_2108_00943.example_one_derivatives`.
- Section 3, line 281 and `` (lines 283–285):
  `Papers.arxiv_2108_00943.eval_partitionPoly_one_ne_of_card_ne`,
  `Papers.arxiv_2108_00943.eval_derivative_partitionPoly_one_ne_of_size_ne`,
  `Papers.arxiv_2108_00943.DerivativeDistinguishes`,
  `Papers.arxiv_2108_00943.not_derivativeDistinguishes`.
- Section 3, Proposition (lines 289–297):
  `Papers.arxiv_2108_00943.exists_threshold_exists_ne_eval_iterate_derivative_two_eq_of_card`,
  `Papers.arxiv_2108_00943.exists_threshold_exists_ne_eval_iterate_derivative_two_eq`.
- Section 3, `\eqref{sequence}`–`\eqref{relationship}` and Example (lines 299–327):
  `Papers.arxiv_2108_00943.derivParts`, `Papers.arxiv_2108_00943.derivPartitionSize`,
  `Papers.arxiv_2108_00943.derivPartition`, `Papers.arxiv_2108_00943.derivPartition_zero`,
    `Papers.arxiv_2108_00943.derivPartition_eq_zero_of_le`,
  `Papers.arxiv_2108_00943.count_derivPartition`,
  `Papers.arxiv_2108_00943.card_derivPartition`, `Papers.arxiv_2108_00943.size_derivPartition`,
  `Papers.arxiv_2108_00943.size_derivPartition_pred_eq`,
  `Papers.arxiv_2108_00943.iterate_derivative_partitionPoly_eq_const_add`,
  `Papers.arxiv_2108_00943.example_two_derivPartition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_00943

open Nat.Partition
open scoped Nat

/-! ### Section 2: Recursive Derivative Formula for Partition Polynomials -/

private theorem toLaurent_iterate_derivative_X_pow_eq_C_mul_T (R : Type*) [CommSemiring R]
    (i j : ℕ) :
    Polynomial.toLaurent (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R)) =
      LaurentPolynomial.C (i.descFactorial j : R) * LaurentPolynomial.T ((i : ℤ) - j) := by
  by_cases hji : j ≤ i
  · rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.toLaurent_C_mul_X_pow,
      Nat.cast_sub hji]
  · have hij : i < j := lt_of_not_ge hji
    have hdeg : (Polynomial.X ^ i : Polynomial R).natDegree < j :=
      (Polynomial.natDegree_X_pow_le i).trans_lt hij
    rw [Polynomial.iterate_derivative_eq_zero hdeg, map_zero,
      Nat.descFactorial_eq_zero_iff_lt.mpr hij, Nat.cast_zero, map_zero, zero_mul]

/-- Recursive Laurent-polynomial derivative identity for monomials $X^i$: over any commutative ring
`R`, for all `i d : ℕ`,
$$X^i \mapsto \text{toLaurent}((X^i)^{(d)}) = i^d T^{i - d}
  - \sum_{j=0}^{d-1} {d \brace j} T^{j - d}\, \text{toLaurent}((X^i)^{(j)}).$$ -/
theorem toLaurent_iterate_derivative_X_pow (R : Type*) [CommRing R] (i d : ℕ) :
    Polynomial.toLaurent (Polynomial.derivative^[d] (Polynomial.X ^ i : Polynomial R)) =
      LaurentPolynomial.C ((i ^ d : ℕ) : R) * LaurentPolynomial.T ((i : ℤ) - d) -
        ∑ j ∈ Finset.range d,
          LaurentPolynomial.C (Nat.stirlingSecond d j : R) * LaurentPolynomial.T ((j : ℤ) - d) *
            Polynomial.toLaurent (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R)) := by
  refine eq_sub_iff_add_eq.mpr ?_
  have hterm : ∀ j : ℕ,
      LaurentPolynomial.C (Nat.stirlingSecond d j : R) * LaurentPolynomial.T ((j : ℤ) - d) *
          Polynomial.toLaurent (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R)) =
        LaurentPolynomial.C ((Nat.stirlingSecond d j * i.descFactorial j : ℕ) : R) *
          LaurentPolynomial.T ((i : ℤ) - d) := by
    intro j
    rw [toLaurent_iterate_derivative_X_pow_eq_C_mul_T]
    have hsub : ((j : ℤ) - d) + ((i : ℤ) - j) = (i : ℤ) - d := by ring
    calc
      LaurentPolynomial.C (Nat.stirlingSecond d j : R) * LaurentPolynomial.T ((j : ℤ) - d) *
          (LaurentPolynomial.C (i.descFactorial j : R) * LaurentPolynomial.T ((i : ℤ) - j))
        = (LaurentPolynomial.C (Nat.stirlingSecond d j : R) *
              LaurentPolynomial.C (i.descFactorial j : R)) *
            (LaurentPolynomial.T ((j : ℤ) - d) * LaurentPolynomial.T ((i : ℤ) - j)) := by
          rw [mul_assoc, mul_assoc, ← mul_assoc (LaurentPolynomial.T ((j : ℤ) - d)),
            LaurentPolynomial.commute_T _ _, mul_assoc]
      _ = LaurentPolynomial.C ((Nat.stirlingSecond d j * i.descFactorial j : ℕ) : R) *
            LaurentPolynomial.T ((i : ℤ) - d) := by
          rw [← map_mul, ← Nat.cast_mul, ← LaurentPolynomial.T_add, hsub]
  have hhead :
      Polynomial.toLaurent (Polynomial.derivative^[d] (Polynomial.X ^ i : Polynomial R)) =
        LaurentPolynomial.C ((Nat.stirlingSecond d d * i.descFactorial d : ℕ) : R) *
          LaurentPolynomial.T ((i : ℤ) - d) := by
    rw [toLaurent_iterate_derivative_X_pow_eq_C_mul_T, Nat.stirlingSecond_self, one_mul]
  calc
    Polynomial.toLaurent (Polynomial.derivative^[d] (Polynomial.X ^ i : Polynomial R)) +
        ∑ j ∈ Finset.range d,
          LaurentPolynomial.C (Nat.stirlingSecond d j : R) * LaurentPolynomial.T ((j : ℤ) - d) *
            Polynomial.toLaurent (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R))
      = LaurentPolynomial.C ((Nat.stirlingSecond d d * i.descFactorial d : ℕ) : R) *
            LaurentPolynomial.T ((i : ℤ) - d) +
          ∑ j ∈ Finset.range d,
            LaurentPolynomial.C ((Nat.stirlingSecond d j * i.descFactorial j : ℕ) : R) *
              LaurentPolynomial.T ((i : ℤ) - d) := by
        rw [hhead, Finset.sum_congr rfl fun j _ ↦ hterm j]
    _ = ∑ j ∈ Finset.range (d + 1),
          LaurentPolynomial.C ((Nat.stirlingSecond d j * i.descFactorial j : ℕ) : R) *
            LaurentPolynomial.T ((i : ℤ) - d) := by
        rw [Finset.sum_range_succ, add_comm]
    _ = LaurentPolynomial.C ((∑ j ∈ Finset.range (d + 1),
          Nat.stirlingSecond d j * i.descFactorial j : ℕ) : R) *
          LaurentPolynomial.T ((i : ℤ) - d) := by
        rw [← Finset.sum_mul, ← map_sum, ← Nat.cast_sum]
    _ = LaurentPolynomial.C ((i ^ d : ℕ) : R) * LaurentPolynomial.T ((i : ℤ) - d) := by
        rw [← Nat.pow_eq_sum_stirlingSecond_mul_descFactorial i d]

/-- Recursive Laurent-polynomial derivative identity for partition polynomials: over any commutative
ring `R`, for every partition `p : Nat.Partition n` and `d : ℕ`,
$$f_\lambda^{(d)}(x) = \sum_{i=1}^{k} i^d m_i x^{i-d}
  - \sum_{j=0}^{d-1} {d \brace j} x^{j-d} f_\lambda^{(j)}(x)$$
in `LaurentPolynomial R` (holding for all `d : ℕ`, and in particular for `0 ≤ d ≤ p.largestPart`).
-/
theorem toLaurent_iterate_derivative_partitionPoly (R : Type*) [CommRing R]
    {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    Polynomial.toLaurent (Polynomial.derivative^[d] (partitionPoly R p)) =
      (∑ i ∈ Finset.Icc 1 p.largestPart,
        LaurentPolynomial.C (((i ^ d : ℕ) : R) * (p.parts.count i : R)) *
          LaurentPolynomial.T ((i : ℤ) - d)) -
      ∑ j ∈ Finset.range d,
        LaurentPolynomial.C (Nat.stirlingSecond d j : R) * LaurentPolynomial.T ((j : ℤ) - d) *
          Polynomial.toLaurent (Polynomial.derivative^[j] (partitionPoly R p)) := by
  have hderiv : ∀ m : ℕ,
      Polynomial.toLaurent (Polynomial.derivative^[m] (partitionPoly R p)) =
        ∑ i ∈ Finset.Icc 1 p.largestPart,
          LaurentPolynomial.C (p.parts.count i : R) *
            Polynomial.toLaurent
              (Polynomial.derivative^[m] (Polynomial.X ^ i : Polynomial R)) := by
    intro m
    rw [partitionPoly_eq_sum_Icc, Polynomial.iterate_derivative_sum]
    simp_rw [Polynomial.iterate_derivative_C_mul, map_sum, Polynomial.toLaurent_C_mul_eq]
  rw [hderiv d]
  simp_rw [toLaurent_iterate_derivative_X_pow R _ d, mul_sub, Finset.sum_sub_distrib, hderiv]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul, mul_comm (p.parts.count i : R)]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      LaurentPolynomial.C (p.parts.count i : R) *
          (LaurentPolynomial.C (Nat.stirlingSecond d j : R) * LaurentPolynomial.T ((j : ℤ) - d) *
            Polynomial.toLaurent
              (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R)))
        = (LaurentPolynomial.C (p.parts.count i : R) *
              LaurentPolynomial.C (Nat.stirlingSecond d j : R)) *
            LaurentPolynomial.T ((j : ℤ) - d) *
            Polynomial.toLaurent
              (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R)) := by
          simp only [mul_assoc]
      _ = LaurentPolynomial.C (Nat.stirlingSecond d j : R) *
            (LaurentPolynomial.C (p.parts.count i : R) * LaurentPolynomial.T ((j : ℤ) - d)) *
            Polynomial.toLaurent
              (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R)) := by
          rw [mul_comm (LaurentPolynomial.C (p.parts.count i : R))]
          simp only [mul_assoc]
      _ = LaurentPolynomial.C (Nat.stirlingSecond d j : R) *
            (LaurentPolynomial.T ((j : ℤ) - d) * LaurentPolynomial.C (p.parts.count i : R)) *
            Polynomial.toLaurent
              (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R)) := by
          rw [← LaurentPolynomial.commute_T _ _]
      _ = LaurentPolynomial.C (Nat.stirlingSecond d j : R) * LaurentPolynomial.T ((j : ℤ) - d) *
            (LaurentPolynomial.C (p.parts.count i : R) *
              Polynomial.toLaurent
                (Polynomial.derivative^[j] (Polynomial.X ^ i : Polynomial R))) := by
          simp only [mul_assoc]

/-- Cleared-denominator polynomial identity for iterated derivatives of `partitionPoly R p`:
over any commutative ring `R`, for every `p : Nat.Partition n` and `d : ℕ`,
$$X^d f_\lambda^{(d)}(X) = \sum_{i=1}^k i^d m_i X^i -
  \sum_{j=0}^{d-1} {d \brace j} X^j f_\lambda^{(j)}(X).$$ -/
theorem X_pow_mul_iterate_derivative_partitionPoly (R : Type*) [CommRing R]
    {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    Polynomial.X ^ d * Polynomial.derivative^[d] (partitionPoly R p) =
      (∑ i ∈ Finset.Icc 1 p.largestPart,
        Polynomial.C (((i ^ d : ℕ) : R) * (p.parts.count i : R)) * Polynomial.X ^ i) -
      ∑ j ∈ Finset.range d,
        Polynomial.C (Nat.stirlingSecond d j : R) * Polynomial.X ^ j *
          Polynomial.derivative^[j] (partitionPoly R p) := by
  apply Polynomial.toLaurent_injective
  have hmul := congrArg (LaurentPolynomial.T (d : ℤ) * ·)
    (toLaurent_iterate_derivative_partitionPoly R p d)
  have hlhs :
      Polynomial.toLaurent (Polynomial.X ^ d * Polynomial.derivative^[d] (partitionPoly R p)) =
        LaurentPolynomial.T (d : ℤ) *
          Polynomial.toLaurent (Polynomial.derivative^[d] (partitionPoly R p)) := by
    rw [map_mul, Polynomial.toLaurent_X_pow]
  have hT_add : ∀ k : ℕ,
      (LaurentPolynomial.T (d : ℤ) : LaurentPolynomial R) * LaurentPolynomial.T ((k : ℤ) - d) =
        LaurentPolynomial.T (k : ℤ) := by
    intro k
    rw [← LaurentPolynomial.T_add]
    congr 1
    ring
  rw [hlhs, hmul, mul_sub, Finset.mul_sum, Finset.mul_sum, map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.toLaurent_C_mul_X_pow, ← mul_assoc, LaurentPolynomial.commute_T _ _, mul_assoc,
      hT_add i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, ← mul_assoc,
      ← mul_assoc, LaurentPolynomial.commute_T _ _, mul_assoc]
    have hT' := hT_add j
    rw [← mul_assoc, mul_assoc (LaurentPolynomial.C (Nat.stirlingSecond d j : R)), hT']

/-- Pointwise evaluation of the recursive derivative formula over a field `F` at any nonzero
`x : F` (`hx : x ≠ 0`), valid for all `d : ℕ` (and in particular `0 ≤ d ≤ p.largestPart`). -/
theorem eval_iterate_derivative_partitionPoly (F : Type*) [Field F]
    {n : ℕ} (p : Nat.Partition n) (d : ℕ) {x : F} (hx : x ≠ 0) :
    (Polynomial.derivative^[d] (partitionPoly F p)).eval x =
      (∑ i ∈ Finset.Icc 1 p.largestPart,
        ((i ^ d : ℕ) : F) * (p.parts.count i : F) * x ^ ((i : ℤ) - d)) -
      ∑ j ∈ Finset.range d,
        (Nat.stirlingSecond d j : F) * x ^ ((j : ℤ) - d) *
          (Polynomial.derivative^[j] (partitionPoly F p)).eval x := by
  let u : Fˣ := Units.mk0 x hx
  let ev : LaurentPolynomial F →+* F := LaurentPolynomial.eval₂ (RingHom.id F) u
  have hev_toLaurent : ∀ q : Polynomial F, ev (Polynomial.toLaurent q) = q.eval x := by
    intro q
    change LaurentPolynomial.eval₂ (RingHom.id F) u (Polynomial.toLaurent q) = q.eval x
    rw [LaurentPolynomial.eval₂_toLaurent]
    rfl
  have hev_T : ∀ m : ℤ, ev (LaurentPolynomial.T m) = x ^ m := by
    intro m
    simp [ev, u]
  have hev_C : ∀ r : F, ev (LaurentPolynomial.C r) = r := fun r ↦ by simp [ev]
  have h := congrArg ev (toLaurent_iterate_derivative_partitionPoly F p d)
  rw [hev_toLaurent, map_sub, map_sum, map_sum] at h
  rw [h]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hev_C, hev_T]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, hev_C, hev_T, hev_toLaurent]

/-- Over a field `F`, evaluating `eval_iterate_derivative_partitionPoly` at `0 ≤ d ≤ p.largestPart`
splits the first sum into nonnegative exponents `d ≤ i` (written with `ℕ`-powers) and negative
exponents `i < d`, matching the inductive decomposition in Section 2. -/
theorem eval_iterate_derivative_partitionPoly_of_le (F : Type*) [Field F]
    {n : ℕ} (p : Nat.Partition n) {d : ℕ} (hd : d ≤ p.largestPart) {x : F} (hx : x ≠ 0) :
    (Polynomial.derivative^[d] (partitionPoly F p)).eval x =
      (∑ i ∈ Finset.Icc d p.largestPart,
        ((i ^ d : ℕ) : F) * (p.parts.count i : F) * x ^ (i - d)) +
      (∑ i ∈ Finset.Ico 1 d,
        ((i ^ d : ℕ) : F) * (p.parts.count i : F) * (x ^ (d - i))⁻¹) -
      ∑ j ∈ Finset.range d,
        (Nat.stirlingSecond d j : F) * (x ^ (d - j))⁻¹ *
          (Polynomial.derivative^[j] (partitionPoly F p)).eval x := by
  rw [eval_iterate_derivative_partitionPoly F p d hx]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp only [Nat.cast_zero, sub_zero, pow_zero, Nat.cast_one, one_mul, zpow_natCast,
      Finset.range_zero, Finset.sum_empty, Nat.sub_zero]
    have hIco : Finset.Ico 1 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have hIcc : Finset.Icc 0 p.largestPart = insert 0 (Finset.Icc 1 p.largestPart) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : p.parts.count 0 = 0 :=
      Multiset.count_eq_zero_of_notMem fun h ↦ (p.parts_pos h).ne' rfl
    rw [hIco, Finset.sum_empty, add_zero, hIcc, Finset.sum_insert (by simp), h0,
      Nat.cast_zero, zero_mul, zero_add]
  · have hpart : Finset.Icc 1 p.largestPart =
        Finset.Icc d p.largestPart ∪ Finset.Ico 1 d := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Icc d p.largestPart) (Finset.Ico 1 d) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1
      simp only [Finset.mem_Ico] at hi2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have h1 :
        ∑ i ∈ Finset.Icc d p.largestPart,
          ((i ^ d : ℕ) : F) * (p.parts.count i : F) * x ^ ((i : ℤ) - d) =
        ∑ i ∈ Finset.Icc d p.largestPart,
          ((i ^ d : ℕ) : F) * (p.parts.count i : F) * x ^ (i - d) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hdi : d ≤ i := (Finset.mem_Icc.mp hi).1
      rw [← Int.ofNat_sub hdi, zpow_natCast]
    have h2 :
        ∑ i ∈ Finset.Ico 1 d,
          ((i ^ d : ℕ) : F) * (p.parts.count i : F) * x ^ ((i : ℤ) - d) =
        ∑ i ∈ Finset.Ico 1 d,
          ((i ^ d : ℕ) : F) * (p.parts.count i : F) * (x ^ (d - i))⁻¹ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := (Finset.mem_Ico.mp hi).2.le
      rw [show (i : ℤ) - d = -((d - i : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have h3 :
        ∑ j ∈ Finset.range d,
          (Nat.stirlingSecond d j : F) * x ^ ((j : ℤ) - d) *
            (Polynomial.derivative^[j] (partitionPoly F p)).eval x =
        ∑ j ∈ Finset.range d,
          (Nat.stirlingSecond d j : F) * (x ^ (d - j))⁻¹ *
            (Polynomial.derivative^[j] (partitionPoly F p)).eval x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := (Finset.mem_range.mp hj).le
      rw [show (j : ℤ) - d = -((d - j : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [h1, h2, h3]

/-- Every derivative of order strictly greater than the largest part `p.largestPart` vanishes
identically. -/
theorem iterate_derivative_partitionPoly_eq_zero_of_lt (R : Type*) [Semiring R]
    {n : ℕ} (p : Nat.Partition n) {d : ℕ} (hd : p.largestPart < d) :
    Polynomial.derivative^[d] (partitionPoly R p) = 0 :=
  Polynomial.iterate_derivative_eq_zero ((natDegree_partitionPoly_le R p).trans_lt hd)

/-- Sharpness check for the `x ≠ 0` domain guard in `eval_iterate_derivative_partitionPoly`: for
$p = \langle 2^1 \rangle$ and $d = 2$ at $x = 0 \in \mathbb{Q}$, the left-hand side is `2` while
the un-cleared right-hand side with totalized `0 ^ (-1 : ℤ) = 0` evaluates to `4`. -/
theorem not_eval_iterate_derivative_partitionPoly_eq_at_zero :
    ∃ (n : ℕ) (p : Nat.Partition n) (d : ℕ),
      (Polynomial.derivative^[d] ((partitionPoly ℚ p))).eval 0 ≠
        (∑ i ∈ Finset.Icc 1 p.largestPart,
          ((i ^ d : ℕ) : ℚ) * (p.parts.count i : ℚ) * (0 : ℚ) ^ ((i : ℤ) - d)) -
        ∑ j ∈ Finset.range d,
          (Nat.stirlingSecond d j : ℚ) * (0 : ℚ) ^ ((j : ℤ) - d) *
            (Polynomial.derivative^[j] ((partitionPoly ℚ p))).eval 0 := by
  refine ⟨2, indiscrete 2, 2, ?_⟩
  have hpart : (partitionPoly ℚ (indiscrete 2)) = Polynomial.X ^ 2 := by
    simp [partitionPoly_def, indiscrete_parts]
  have hlg : (indiscrete 2).largestPart = 2 := largestPart_indiscrete 2
  have hlhs : (Polynomial.derivative^[2] ((partitionPoly ℚ (indiscrete 2)))).eval 0 = 2 := by
    rw [hpart, Polynomial.iterate_derivative_X_pow_eq_C_mul]
    norm_num [Nat.descFactorial]
  have hsum1 :
      (∑ i ∈ Finset.Icc 1 (indiscrete 2).largestPart,
        ((i ^ 2 : ℕ) : ℚ) * ((indiscrete 2).parts.count i : ℚ) * (0 : ℚ) ^ ((i : ℤ) - 2)) = 4 := by
    rw [hlg, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    simp [indiscrete_parts]
  have hsum2 :
      (∑ j ∈ Finset.range 2,
        (Nat.stirlingSecond 2 j : ℚ) * (0 : ℚ) ^ ((j : ℤ) - 2) *
          (Polynomial.derivative^[j] ((partitionPoly ℚ (indiscrete 2)))).eval 0) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [Nat.stirlingSecond]
  change (Polynomial.derivative^[2] ((partitionPoly ℚ (indiscrete 2)))).eval 0 ≠
    (∑ i ∈ Finset.Icc 1 (indiscrete 2).largestPart,
      ((i ^ 2 : ℕ) : ℚ) * ((indiscrete 2).parts.count i : ℚ) * (0 : ℚ) ^ ((i : ℤ) - 2)) -
    ∑ j ∈ Finset.range 2,
      (Nat.stirlingSecond 2 j : ℚ) * (0 : ℚ) ^ ((j : ℤ) - 2) *
        (Polynomial.derivative^[j] ((partitionPoly ℚ (indiscrete 2)))).eval 0
  rw [hlhs, hsum1, hsum2]
  norm_num

/-! ### Section 3: Derivative Evaluations at `x = 1` and Moments -/

/-- Every iterated derivative of a partition polynomial evaluates nonnegatively at `x = 1` over any
ordered commutative semiring. -/
theorem eval_iterate_derivative_partitionPoly_one_nonneg (R : Type*)
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    0 ≤ (Polynomial.derivative^[d] (partitionPoly R p)).eval 1 := by
  rw [partitionPoly_eq_sum_Icc, Polynomial.iterate_derivative_sum]
  simp_rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Recursive formula for `(Polynomial.derivative^[d] (partitionPoly R p)).eval 1` over any
commutative ring `R` in terms of `moment d p` and lower derivatives at `x = 1`. -/
theorem eval_iterate_derivative_partitionPoly_one (R : Type*) [CommRing R]
    {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    (Polynomial.derivative^[d] (partitionPoly R p)).eval 1 =
      (moment d p : R) -
        ∑ j ∈ Finset.range d,
          (Nat.stirlingSecond d j : R) *
            (Polynomial.derivative^[j] (partitionPoly R p)).eval 1 := by
  have h := congrArg (Polynomial.eval (1 : R)) (X_pow_mul_iterate_derivative_partitionPoly R p d)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_C, mul_one] at h
  rw [h, moment_eq_sum_Icc, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, mul_comm]

/-- Explicit formula for the second derivative of `partitionPoly R p` at `x = 1`:
$f_\lambda^{(2)}(1) = p_2(\lambda) - {2 \brace 1}|\lambda|$. -/
theorem eval_iterate_derivative_partitionPoly_one_two (R : Type*) [CommRing R]
    {n : ℕ} (p : Nat.Partition n) :
    (Polynomial.derivative^[2] (partitionPoly R p)).eval 1 =
      (moment 2 p : R) - (Nat.stirlingSecond 2 1 : R) * (n : R) := by
  rw [eval_iterate_derivative_partitionPoly_one, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [Nat.stirlingSecond_succ_zero, eval_derivative_partitionPoly_one]

/-- Explicit formula for the third derivative of `partitionPoly R p` at `x = 1`:
$f_\lambda^{(3)}(1) = p_3(\lambda) - {3 \brace 2} p_2(\lambda)
  - ({3 \brace 1} - {3 \brace 2} {2 \brace 1}) |\lambda|$. -/
theorem eval_iterate_derivative_partitionPoly_one_three (R : Type*) [CommRing R]
    {n : ℕ} (p : Nat.Partition n) :
    (Polynomial.derivative^[3] (partitionPoly R p)).eval 1 =
      (moment 3 p : R) - (Nat.stirlingSecond 3 2 : R) * (moment 2 p : R) -
        ((Nat.stirlingSecond 3 1 : R) -
          (Nat.stirlingSecond 3 2 : R) * (Nat.stirlingSecond 2 1 : R)) * (n : R) := by
  rw [eval_iterate_derivative_partitionPoly_one, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, zero_add,
    Function.iterate_one, eval_derivative_partitionPoly_one,
    eval_iterate_derivative_partitionPoly_one_two]
  ring

/-- Explicit formula for the fourth derivative of `partitionPoly R p` at `x = 1` in terms of
partition moments $p_4, p_3, p_2$ and size $|\lambda| = n$. -/
theorem eval_iterate_derivative_partitionPoly_one_four (R : Type*) [CommRing R]
    {n : ℕ} (p : Nat.Partition n) :
    (Polynomial.derivative^[4] (partitionPoly R p)).eval 1 =
      (moment 4 p : R) - (Nat.stirlingSecond 4 3 : R) * (moment 3 p : R) -
        ((Nat.stirlingSecond 4 2 : R) -
          (Nat.stirlingSecond 4 3 : R) * (Nat.stirlingSecond 3 2 : R)) * (moment 2 p : R) -
        ((Nat.stirlingSecond 4 1 : R) -
          (Nat.stirlingSecond 4 2 : R) * (Nat.stirlingSecond 2 1 : R) -
          (Nat.stirlingSecond 4 3 : R) * (Nat.stirlingSecond 3 1 : R) +
          (Nat.stirlingSecond 4 3 : R) * (Nat.stirlingSecond 3 2 : R) *
            (Nat.stirlingSecond 2 1 : R)) * (n : R) := by
  rw [eval_iterate_derivative_partitionPoly_one, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, zero_add,
    Function.iterate_one, eval_derivative_partitionPoly_one,
    eval_iterate_derivative_partitionPoly_one_two,
    eval_iterate_derivative_partitionPoly_one_three]
  ring

/-- Explicit verification of the partition polynomials, all derivatives up to the largest part, and
evaluations at `x = 1` for $\lambda_1 = \langle 1^1, 2^2, 5^1 \rangle$ and
$\lambda_2 = \langle 1^1, 2^1, 3^1, 4^1 \rangle$ of size `10` and length `4`. -/
theorem example_one_derivatives (R : Type*) [Semiring R] :
    ∃ p₁ p₂ : Nat.Partition 10,
      p₁.parts = {1, 2, 2, 5} ∧
      p₂.parts = {1, 2, 3, 4} ∧
      p₁.parts.card = 4 ∧
      p₂.parts.card = 4 ∧
      (partitionPoly R p₁) =
        (Polynomial.X : Polynomial R) ^ 5 + 2 * Polynomial.X ^ 2 + Polynomial.X ∧
      Polynomial.derivative^[1] ((partitionPoly R p₁)) =
        5 * (Polynomial.X : Polynomial R) ^ 4 + 4 * Polynomial.X + 1 ∧
      Polynomial.derivative^[2] ((partitionPoly R p₁)) =
        20 * (Polynomial.X : Polynomial R) ^ 3 + 4 ∧
      Polynomial.derivative^[3] ((partitionPoly R p₁)) =
        60 * (Polynomial.X : Polynomial R) ^ 2 ∧
      Polynomial.derivative^[4] ((partitionPoly R p₁)) =
        120 * (Polynomial.X : Polynomial R) ∧
      Polynomial.derivative^[5] ((partitionPoly R p₁)) = 120 ∧
      ((partitionPoly R p₁)).eval 1 = 4 ∧
      (Polynomial.derivative^[1] ((partitionPoly R p₁))).eval 1 = 10 ∧
      (Polynomial.derivative^[2] ((partitionPoly R p₁))).eval 1 = 24 ∧
      (Polynomial.derivative^[3] ((partitionPoly R p₁))).eval 1 = 60 ∧
      (Polynomial.derivative^[4] ((partitionPoly R p₁))).eval 1 = 120 ∧
      (Polynomial.derivative^[5] ((partitionPoly R p₁))).eval 1 = 120 ∧
      (partitionPoly R p₂) =
        (Polynomial.X : Polynomial R) ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X ∧
      Polynomial.derivative^[1] ((partitionPoly R p₂)) =
        4 * (Polynomial.X : Polynomial R) ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 ∧
      Polynomial.derivative^[2] ((partitionPoly R p₂)) =
        12 * (Polynomial.X : Polynomial R) ^ 2 + 6 * Polynomial.X + 2 ∧
      Polynomial.derivative^[3] ((partitionPoly R p₂)) =
        24 * (Polynomial.X : Polynomial R) + 6 ∧
      Polynomial.derivative^[4] ((partitionPoly R p₂)) = 24 ∧
      ((partitionPoly R p₂)).eval 1 = 4 ∧
      (Polynomial.derivative^[1] ((partitionPoly R p₂))).eval 1 = 10 ∧
      (Polynomial.derivative^[2] ((partitionPoly R p₂))).eval 1 = 20 ∧
      (Polynomial.derivative^[3] ((partitionPoly R p₂))).eval 1 = 30 ∧
      (Polynomial.derivative^[4] ((partitionPoly R p₂))).eval 1 = 24 := by
  let p₁ : Nat.Partition 10 := ⟨({1, 2, 2, 5} : Multiset ℕ), fun hi ↦ by
    rcases show _ = 1 ∨ _ = 2 ∨ _ = 5 by simpa using hi with rfl | rfl | rfl <;> omega,
    by decide⟩
  let p₂ : Nat.Partition 10 := ⟨({1, 2, 3, 4} : Multiset ℕ), fun hi ↦ by
    rcases show _ = 1 ∨ _ = 2 ∨ _ = 3 ∨ _ = 4 by simpa using hi with
      rfl | rfl | rfl | rfl <;> omega,
    by decide⟩
  have hp₁ : (partitionPoly R p₁) =
      (Polynomial.X : Polynomial R) ^ 5 + 2 * Polynomial.X ^ 2 + Polynomial.X := by
    rw [partitionPoly_def]
    simp only [p₁, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, pow_one]
    have hdup : (Polynomial.X : Polynomial R) ^ 2 + Polynomial.X ^ 2 = 2 * Polynomial.X ^ 2 :=
      (two_mul _).symm
    rw [← add_assoc (Polynomial.X ^ 2) (Polynomial.X ^ 2) (Polynomial.X ^ 5), hdup]
    abel
  have hp₂ : (partitionPoly R p₂) =
      (Polynomial.X : Polynomial R) ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X := by
    rw [partitionPoly_def]
    simp only [p₂, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, pow_one]
    abel
  have h1d1 : Polynomial.derivative^[1] ((partitionPoly R p₁)) =
      5 * (Polynomial.X : Polynomial R) ^ 4 + 4 * Polynomial.X + 1 := by
    rw [hp₁, Function.iterate_one, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_X_sq, Polynomial.derivative_X]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Polynomial.C_ofNat]
    noncomm_ring
  have h1d2 : Polynomial.derivative^[2] ((partitionPoly R p₁)) =
      20 * (Polynomial.X : Polynomial R) ^ 3 + 4 := by
    rw [Function.iterate_succ_apply', h1d1, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_one, add_zero, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul,
      zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Polynomial.C_ofNat]
    noncomm_ring
  have h1d3 : Polynomial.derivative^[3] ((partitionPoly R p₁)) =
      60 * (Polynomial.X : Polynomial R) ^ 2 := by
    rw [Function.iterate_succ_apply', h1d2, Polynomial.derivative_add, Polynomial.derivative_ofNat,
      add_zero, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Polynomial.C_ofNat]
    noncomm_ring
  have h1d4 : Polynomial.derivative^[4] ((partitionPoly R p₁)) =
      120 * (Polynomial.X : Polynomial R) := by
    rw [Function.iterate_succ_apply', h1d3, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_X_sq]
    simp only [Polynomial.C_ofNat, ← mul_assoc]
    norm_num
  have h1d5 : Polynomial.derivative^[5] ((partitionPoly R p₁)) = (120 : Polynomial R) := by
    rw [Function.iterate_succ_apply', h1d4, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one]
  have h2d1 : Polynomial.derivative^[1] ((partitionPoly R p₂)) =
      4 * (Polynomial.X : Polynomial R) ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
    rw [hp₂, Function.iterate_one, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_sq, Polynomial.derivative_X]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Polynomial.C_ofNat]
  have h2d2 : Polynomial.derivative^[2] ((partitionPoly R p₂)) =
      12 * (Polynomial.X : Polynomial R) ^ 2 + 6 * Polynomial.X + 2 := by
    rw [Function.iterate_succ_apply', h2d1, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_add, Polynomial.derivative_one, add_zero, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_sq, Polynomial.derivative_X]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Polynomial.C_ofNat, ← mul_assoc]
    norm_num
  have h2d3 : Polynomial.derivative^[3] ((partitionPoly R p₂)) =
      24 * (Polynomial.X : Polynomial R) + 6 := by
    rw [Function.iterate_succ_apply', h2d2, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_ofNat, add_zero, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul,
      zero_add, Polynomial.derivative_X_sq, Polynomial.derivative_X, mul_one]
    simp only [Polynomial.C_ofNat, ← mul_assoc]
    norm_num
  have h2d4 : Polynomial.derivative^[4] ((partitionPoly R p₂)) = (24 : Polynomial R) := by
    rw [Function.iterate_succ_apply', h2d3, Polynomial.derivative_add, Polynomial.derivative_ofNat,
      add_zero, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one]
  refine ⟨p₁, p₂, rfl, rfl, by decide, by decide, hp₁, h1d1, h1d2, h1d3, h1d4, h1d5,
    ?_, ?_, ?_, ?_, ?_, ?_, hp₂, h2d1, h2d2, h2d3, h2d4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp₁]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_X_pow]; norm_num
  · rw [h1d1]; simp; norm_num
  · rw [h1d2]; simp; norm_num
  · rw [h1d3]; simp
  · rw [h1d4]; simp
  · rw [h1d5]; simp
  · rw [hp₂]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_X_pow]; norm_num
  · rw [h2d1]; simp; norm_num
  · rw [h2d2]; simp; norm_num
  · rw [h2d3]; simp; norm_num
  · rw [h2d4]; simp

/-! ### Section 3: Distinguishing Partitions by Derivative Evaluations at `x = 1` -/

/-- Evaluating `partitionPoly R` at `1` distinguishes any two partitions of different lengths over a
semiring of characteristic zero. -/
theorem eval_partitionPoly_one_ne_of_card_ne (R : Type*) [Semiring R] [CharZero R]
    {m n : ℕ} {p₁ : Nat.Partition m} {p₂ : Nat.Partition n}
    (h : p₁.parts.card ≠ p₂.parts.card) :
    ((partitionPoly R p₁)).eval 1 ≠ ((partitionPoly R p₂)).eval 1 := by
  simpa [eval_partitionPoly_one] using h

/-- Evaluating the first derivative of `partitionPoly R` at `1` distinguishes any two partitions
of different sizes over a semiring of characteristic zero. -/
theorem eval_derivative_partitionPoly_one_ne_of_size_ne (R : Type*) [Semiring R] [CharZero R]
    {m n : ℕ} (p₁ : Nat.Partition m) (p₂ : Nat.Partition n) (h : m ≠ n) :
    (Polynomial.derivative ((partitionPoly R p₁))).eval 1 ≠
      (Polynomial.derivative ((partitionPoly R p₂))).eval 1 := by
  simpa [eval_derivative_partitionPoly_one] using h

/-- Question on whether some positive-order derivative `d ≤ min p₁.largestPart p₂.largestPart`
evaluated at `1` separates every pair of unequal partitions. -/
def DerivativeDistinguishes : Prop :=
  ∀ {m n : ℕ} (p₁ : Nat.Partition m) (p₂ : Nat.Partition n),
    p₁.parts ≠ p₂.parts →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ min p₁.largestPart p₂.largestPart ∧
      (Polynomial.derivative^[d] ((partitionPoly ℕ p₁))).eval 1 ≠
        (Polynomial.derivative^[d] ((partitionPoly ℕ p₂))).eval 1

/-- Negative resolution of `DerivativeDistinguishes`: the partitions $\langle 1^2 \rangle$ and
$\langle 2^1 \rangle$ of size `2` are unequal, satisfy $\min(\mathrm{lg}) = 1$, and agree at
$d = 1$ since $f^{(1)}(1) = 2$ for both. -/
theorem not_derivativeDistinguishes : ¬DerivativeDistinguishes := by
  intro h
  obtain ⟨d, hd1, hd_le, hne⟩ := h (TauCeti.Nat.Partition.ones 2) (indiscrete 2) (by
    rw [TauCeti.Nat.Partition.ones_parts, indiscrete_parts (by omega)]
    decide)
  have hlg1 : (TauCeti.Nat.Partition.ones 2).largestPart = 1 :=
    largestPart_ones (by omega)
  have hlg2 : (indiscrete 2).largestPart = 2 := largestPart_indiscrete 2
  have hd_eq : d = 1 := by
    rw [hlg1, hlg2] at hd_le
    omega
  subst hd_eq
  apply hne
  simp [eval_derivative_partitionPoly_one]

private theorem eval_iterate_derivative_two_partitionPoly_le_sq {n : ℕ} (p : Nat.Partition n) :
    (Polynomial.derivative^[2] ((partitionPoly ℕ p))).eval 1 ≤ n ^ 2 := by
  rw [partitionPoly_def]
  have hmap_sum :
      (Polynomial.derivative^[2] ((p.parts.map fun i ↦ (Polynomial.X : Polynomial ℕ) ^ i).sum)).eval
          1 =
        (p.parts.map fun i ↦ i.descFactorial 2).sum := by
    induction p.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Function.iterate_succ_apply',
        Function.iterate_succ_apply', Function.iterate_zero_apply, Polynomial.derivative_add,
        Polynomial.derivative_add, Polynomial.eval_add]
      change (Polynomial.derivative^[2] ((Polynomial.X : Polynomial ℕ) ^ a)).eval 1 +
          (Polynomial.derivative^[2] ((s.map fun i ↦ (Polynomial.X : Polynomial ℕ) ^ i).sum)).eval
            1 = _
      rw [ih, Multiset.map_cons, Multiset.sum_cons]
      congr 1
      rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X_pow, one_pow, mul_one, Nat.cast_id]
  rw [hmap_sum]
  have hle_sum : ∀ s : Multiset ℕ, (∀ i ∈ s, i ≤ n) →
      (s.map fun i ↦ i.descFactorial 2).sum ≤ (s.map fun i ↦ i * n).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t iht =>
      have ha : a ≤ n := hs a (Multiset.mem_cons_self a t)
      have ht : ∀ i ∈ t, i ≤ n := fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hdesc : a.descFactorial 2 ≤ a * n := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm (a - 1) a]
        exact (Nat.mul_le_mul_left a (Nat.sub_le a 1)).trans (Nat.mul_le_mul_left a ha)
      exact Nat.add_le_add hdesc (iht ht)
  calc
    (p.parts.map fun i ↦ i.descFactorial 2).sum
      ≤ (p.parts.map fun i ↦ i * n).sum := hle_sum p.parts (fun i hi ↦ p.le_of_mem_parts hi)
    _ = n * p.parts.sum := by
        induction p.parts using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, ih]
          ring
    _ = n ^ 2 := by rw [p.parts_sum, sq]

/-- For every fixed length `s ≥ 5`, there is a threshold `N` such that for all `n ≥ N` there exist
two unequal partitions of `n` of length `s` with equal second-derivative evaluations at `x = 1`. -/
theorem exists_threshold_exists_ne_eval_iterate_derivative_two_eq_of_card {s : ℕ} (hs : 5 ≤ s) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p₁ p₂ : Nat.Partition n,
      p₁ ≠ p₂ ∧ p₁.parts.card = s ∧ p₂.parts.card = s ∧
        (Polynomial.derivative^[2] ((partitionPoly ℕ p₁))).eval 1 =
          (Polynomial.derivative^[2] ((partitionPoly ℕ p₂))).eval 1 := by
  let C : ℕ := s ! * (s - 1)!
  refine ⟨2 * s + 8 * C + 2, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hs1 : 1 ≤ s := by omega
  have hn2 : 2 ≤ n := by omega
  have h2s : 2 * s ≤ n := by omega
  have hns_bound : 8 * C + 2 ≤ n - s := by omega
  have hns_pos : 1 ≤ n - s := by omega
  have hC_pos : 0 < C := Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos (s - 1))
  have h2ns : n ≤ 2 * (n - s) := by omega
  have h4sq : n ^ 2 ≤ 4 * (n - s) ^ 2 := by
    calc
      n ^ 2 ≤ (2 * (n - s)) ^ 2 := Nat.pow_le_pow_left h2ns 2
      _ = 4 * (n - s) ^ 2 := by ring
  have hns_sq : 8 * C + 2 ≤ (n - s) ^ 2 := by
    calc
      8 * C + 2 ≤ (n - s) * 1 := by omega
      _ ≤ (n - s) * (n - s) := Nat.mul_le_mul_left (n - s) hns_pos
      _ = (n - s) ^ 2 := (sq _).symm
  have hpow4_ineq : C * (n ^ 2 + 1) < (n - s) ^ 4 := by
    have h4 : 4 * (C * (n ^ 2 + 1)) < 4 * (n - s) ^ 4 := by
      have hstep : 4 * (n - s) ^ 4 = (4 * (n - s) ^ 2) * (n - s) ^ 2 := by ring
      have hmul : n ^ 2 * (8 * C + 2) ≤ (4 * (n - s) ^ 2) * (n - s) ^ 2 :=
        Nat.mul_le_mul h4sq hns_sq
      have hn_sq4 : 4 ≤ n ^ 2 := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
      have h4Cn : 4 * C ≤ 4 * C * n ^ 2 := by
        calc
          4 * C = 4 * C * 1 := (mul_one _).symm
          _ ≤ 4 * C * n ^ 2 := Nat.mul_le_mul_left (4 * C) (by omega)
      calc
        4 * (C * (n ^ 2 + 1)) = 4 * C * n ^ 2 + 4 * C := by ring
        _ ≤ 4 * C * n ^ 2 + 4 * C * n ^ 2 := Nat.add_le_add_left h4Cn _
        _ = 8 * C * n ^ 2 := by ring
        _ < 8 * C * n ^ 2 + 2 * n ^ 2 := by omega
        _ = n ^ 2 * (8 * C + 2) := by ring
        _ ≤ (4 * (n - s) ^ 2) * (n - s) ^ 2 := hmul
        _ = 4 * (n - s) ^ 4 := hstep.symm
    omega
  have hdesc_ge : (n - s) ^ 4 ≤ (n - 1).descFactorial (s - 1) := by
    have hpow_le : ∀ k m : ℕ, (m + 1 - k) ^ k ≤ m.descFactorial k := fun k m ↦
      Nat.pow_sub_le_descFactorial m k
    have hbase : n - s ≤ n - 1 + 1 - (s - 1) := by omega
    calc
      (n - s) ^ 4 ≤ (n - s) ^ (s - 1) := Nat.pow_le_pow_right hns_pos (by omega)
      _ ≤ (n - 1 + 1 - (s - 1)) ^ (s - 1) := Nat.pow_le_pow_left hbase (s - 1)
      _ ≤ (n - 1).descFactorial (s - 1) := hpow_le (s - 1) (n - 1)
  have hchoose_mul :
      (n - 1).descFactorial (s - 1) ≤ C * exactPartsCount s n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm ((s - 1)!)]
    have hbound := choose_le_factorial_mul_exactPartsCount hs1 hn1
    calc
      (n - 1).choose (s - 1) * (s - 1)!
        ≤ (s ! * exactPartsCount s n) * (s - 1)! := Nat.mul_le_mul_right _ hbound
      _ = C * exactPartsCount s n := by dsimp [C]; ring
  have hlt_card : n ^ 2 + 1 < exactPartsCount s n := by
    have hC_lt : C * (n ^ 2 + 1) < C * exactPartsCount s n :=
      lt_of_lt_of_le hpow4_ineq (hdesc_ge.trans hchoose_mul)
    exact Nat.lt_of_mul_lt_mul_left hC_lt
  let S : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ p.parts.card = s
  have hScard : (Finset.range (n ^ 2 + 1)).card < S.card := by
    rw [Finset.card_range]
    simpa [S, exactPartsCount_def] using hlt_card
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := S) (t := Finset.range (n ^ 2 + 1))
      hScard
      (fun p _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (eval_iterate_derivative_two_partitionPoly_le_sq p)))
  exact ⟨p₁, p₂, hne, (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2, heq⟩

/-- There exists `N : ℕ` such that for every `n ≥ N`, there are two unequal partitions of `n` of
the same length whose partition polynomials have equal second derivatives at `x = 1`. -/
theorem exists_threshold_exists_ne_eval_iterate_derivative_two_eq :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p₁ p₂ : Nat.Partition n,
      p₁ ≠ p₂ ∧ p₁.parts.card = p₂.parts.card ∧
        (Polynomial.derivative^[2] ((partitionPoly ℕ p₁))).eval 1 =
          (Polynomial.derivative^[2] ((partitionPoly ℕ p₂))).eval 1 := by
  obtain ⟨N, hN⟩ :=
    exists_threshold_exists_ne_eval_iterate_derivative_two_eq_of_card (s := 5) le_rfl
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨p₁, p₂, hne, hc₁, hc₂, heq⟩ := hN n hn
  exact ⟨p₁, p₂, hne, hc₁.trans hc₂.symm, heq⟩

/-! ### Section 3: Derivative Partition Sequence -/

/-- The multiset of positive parts of the `d`-th derivative partition $\lambda^{(d)}$ obtained by
differentiating $f_\lambda$ `d` times and discarding constant terms (parts of size `0`). -/
def derivParts {n : ℕ} (p : Nat.Partition n) (d : ℕ) : Multiset ℕ :=
  p.parts.bind fun i ↦ if d < i then Multiset.replicate (i.descFactorial d) (i - d) else 0

/-- Definitional unfolding of `Papers.arxiv_2108_00943.derivParts`. -/
theorem derivParts_def {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    derivParts p d =
      p.parts.bind fun i ↦ if d < i then Multiset.replicate (i.descFactorial d) (i - d) else 0 :=
  rfl

/-- The size $|\lambda^{(d)}|$ of the `d`-th derivative partition of `p`. -/
def derivPartitionSize {n : ℕ} (p : Nat.Partition n) (d : ℕ) : ℕ :=
  (derivParts p d).sum

/-- Definitional unfolding of `Papers.arxiv_2108_00943.derivPartitionSize`. -/
theorem derivPartitionSize_def {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    derivPartitionSize p d = (derivParts p d).sum :=
  rfl

/-- The `d`-th derivative partition $\lambda^{(d)}$ of `p`, whose partition polynomial agrees with
$f_\lambda^{(d)}(x)$ modulo the constant term $d!\,m_d$. -/
def derivPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    Nat.Partition (derivPartitionSize p d) where
  parts := derivParts p d
  parts_pos hi := by
    rw [derivParts_def, Multiset.mem_bind] at hi
    obtain ⟨a, _, ha⟩ := hi
    split_ifs at ha with hda
    · rw [Multiset.mem_replicate] at ha
      omega
    · simp at ha
  parts_sum := rfl

/-- The parts multiset of `derivPartition p d` equals `derivParts p d`. -/
@[simp, grind =]
theorem derivPartition_parts {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    (derivPartition p d).parts = derivParts p d :=
  rfl

/-- At `d = 0`, the parts multiset of `derivPartition p 0` equals `p.parts`. -/
theorem derivPartition_zero {n : ℕ} (p : Nat.Partition n) :
    (derivPartition p 0).parts = p.parts := by
  rw [derivPartition_parts, derivParts_def]
  have hmem : ∀ i ∈ p.parts, 0 < i := fun _ hi ↦ p.parts_pos hi
  revert hmem
  induction p.parts using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro hmem
    have ha : 0 < a := hmem a (Multiset.mem_cons_self a s)
    have hs : ∀ i ∈ s, 0 < i := fun i hi ↦ hmem i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.cons_bind, ite_eq_left (by omega), Nat.descFactorial_zero, Nat.sub_zero,
      Multiset.replicate_one, Multiset.singleton_add, ih hs]

/-- At `d = 0`, `derivPartitionSize p 0` equals the original size `n`. -/
@[simp]
theorem derivPartitionSize_zero {n : ℕ} (p : Nat.Partition n) :
    derivPartitionSize p 0 = n := by
  rw [derivPartitionSize_def, ← derivPartition_parts, derivPartition_zero, p.parts_sum]

/-- For `p.largestPart ≤ d`, the `d`-th derivative partition has no parts (`parts = 0`). -/
theorem derivPartition_eq_zero_of_le {n : ℕ} (p : Nat.Partition n) {d : ℕ}
    (hd : p.largestPart ≤ d) : (derivPartition p d).parts = 0 := by
  rw [derivPartition_parts, derivParts_def]
  refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
  rw [Multiset.mem_bind] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  have had : ¬ d < a := not_lt.mpr ((p.le_largestPart_of_mem ha).trans hd)
  simp [had] at hxa

/-- For `p.largestPart ≤ d`, the `d`-th derivative partition has size `0`. -/
theorem derivPartitionSize_eq_zero_of_le {n : ℕ} (p : Nat.Partition n) {d : ℕ}
    (hd : p.largestPart ≤ d) : derivPartitionSize p d = 0 := by
  rw [derivPartitionSize_def, ← derivPartition_parts, derivPartition_eq_zero_of_le p hd,
    Multiset.sum_zero]

/-- Multiplicity formula for parts of size `j ≥ 1` in `derivPartition p d`:
$m_j(\lambda^{(d)}) = \frac{(j + d)!}{j!} m_{j + d}(\lambda)$. -/
theorem count_derivPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (derivPartition p d).parts.count j =
      (j + d)! / j ! * p.parts.count (j + d) := by
  rw [derivPartition_parts, derivParts_def, Multiset.count_bind]
  have hcount : ∀ a : ℕ,
      (if d < a then Multiset.replicate (a.descFactorial d) (a - d) else 0).count j =
        if a = j + d then (j + d)! / j ! else 0 := by
    intro a
    split_ifs with hda heq heq
    · subst heq
      rw [Multiset.count_replicate, ite_eq_left (by omega), Nat.descFactorial_eq_div (by omega),
        show j + d - d = j by omega]
    · rw [Multiset.count_replicate, ite_eq_right (by omega)]
    · exfalso; omega
    · simp
  simp_rw [hcount]
  have hsum :
      (p.parts.map fun a ↦ if a = j + d then (j + d)! / j ! else 0).sum =
        (j + d)! / j ! * p.parts.count (j + d) := by
    clear hcount
    induction p.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
      split_ifs with ha heq heq
      · ring
      · exfalso; exact heq ha.symm
      · exfalso; exact ha heq.symm
      · simp
  exact hsum

/-- Length formula for the `d`-th derivative partition:
$\ell(\lambda^{(d)}) = \sum_{i=d+1}^{k} \frac{i!}{(i - d)!} m_i$. -/
theorem card_derivPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    (derivPartition p d).parts.card =
      ∑ i ∈ Finset.Icc (d + 1) p.largestPart, (i ! / (i - d)!) * p.parts.count i := by
  rw [derivPartition_parts, derivParts_def, Multiset.card_bind]
  have hcard :
      (p.parts.map (Multiset.card ∘ fun i ↦
          if d < i then Multiset.replicate (i.descFactorial d) (i - d) else 0))
        = p.parts.map fun i ↦ if d < i then i ! / (i - d)! else 0 := by
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with hdi
    · rw [Multiset.card_replicate, Nat.descFactorial_eq_div hdi.le]
    · rfl
  rw [hcard, Finset.sum_multiset_map_count]
  calc
    ∑ i ∈ p.parts.toFinset,
        p.parts.count i • (if d < i then i ! / (i - d)! else 0)
      = ∑ i ∈ Finset.Icc 1 p.largestPart,
          p.parts.count i • (if d < i then i ! / (i - d)! else 0) := by
        refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
        · have himem := Multiset.mem_toFinset.mp hi
          exact Finset.mem_Icc.mpr ⟨p.parts_pos himem, p.le_largestPart_of_mem himem⟩
        · rw [Multiset.mem_toFinset] at hi
          rw [Multiset.count_eq_zero_of_notMem hi, zero_smul]
    _ = ∑ i ∈ Finset.Icc 1 p.largestPart,
          if d + 1 ≤ i then (i ! / (i - d)!) * p.parts.count i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hdi : d < i
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), smul_eq_mul, mul_comm]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero]
    _ = ∑ i ∈ Finset.Icc (d + 1) p.largestPart, (i ! / (i - d)!) * p.parts.count i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega

/-- Size formula for the `d`-th derivative partition:
$|\lambda^{(d)}| = \sum_{i=d+1}^{k} \frac{i!}{(i - d - 1)!} m_i$. -/
theorem size_derivPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    derivPartitionSize p d =
      ∑ i ∈ Finset.Icc (d + 1) p.largestPart, (i ! / (i - d - 1)!) * p.parts.count i := by
  rw [derivPartitionSize_def, derivParts_def, Multiset.sum_bind]
  have hsum :
      (p.parts.map fun i ↦
          (if d < i then Multiset.replicate (i.descFactorial d) (i - d) else 0).sum)
        = p.parts.map fun i ↦ if d < i then i ! / (i - d - 1)! else 0 := by
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    split_ifs with hdi
    · rw [Multiset.sum_replicate, smul_eq_mul, mul_comm, ← Nat.descFactorial_succ,
        Nat.descFactorial_eq_div hdi, show i - (d + 1) = i - d - 1 by omega]
    · rfl
  change (p.parts.map fun i ↦
      (if d < i then Multiset.replicate (i.descFactorial d) (i - d) else 0).sum).sum = _
  rw [hsum, Finset.sum_multiset_map_count]
  calc
    ∑ i ∈ p.parts.toFinset,
        p.parts.count i • (if d < i then i ! / (i - d - 1)! else 0)
      = ∑ i ∈ Finset.Icc 1 p.largestPart,
          p.parts.count i • (if d < i then i ! / (i - d - 1)! else 0) := by
        refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
        · have himem := Multiset.mem_toFinset.mp hi
          exact Finset.mem_Icc.mpr ⟨p.parts_pos himem, p.le_largestPart_of_mem himem⟩
        · rw [Multiset.mem_toFinset] at hi
          rw [Multiset.count_eq_zero_of_notMem hi, zero_smul]
    _ = ∑ i ∈ Finset.Icc 1 p.largestPart,
          if d + 1 ≤ i then (i ! / (i - d - 1)!) * p.parts.count i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hdi : d < i
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), smul_eq_mul, mul_comm]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero]
    _ = ∑ i ∈ Finset.Icc (d + 1) p.largestPart, (i ! / (i - d - 1)!) * p.parts.count i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega

/-- Size-length recurrence along the derivative partition sequence: for all `1 ≤ d`,
$|\lambda^{(d-1)}| = \ell(\lambda^{(d)}) + d!\, m_d$. -/
theorem size_derivPartition_pred_eq {n : ℕ} (p : Nat.Partition n) {d : ℕ} (hd : 1 ≤ d) :
    derivPartitionSize p (d - 1) =
      (derivPartition p d).parts.card + d ! * p.parts.count d := by
  rw [size_derivPartition, card_derivPartition]
  have hshift : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [hshift]
  have hsub : ∀ i ∈ Finset.Icc (d + 1) p.largestPart, i - (d - 1) - 1 = i - d := fun i _ ↦ by omega
  by_cases hdk : d ≤ p.largestPart
  · have hsplit :
        ∑ i ∈ Finset.Icc d p.largestPart, (i ! / (i - (d - 1) - 1)!) * p.parts.count i =
          (d ! / (d - (d - 1) - 1)!) * p.parts.count d +
            ∑ i ∈ Finset.Icc (d + 1) p.largestPart,
              (i ! / (i - (d - 1) - 1)!) * p.parts.count i := by
      have hIcc : Finset.Icc d p.largestPart = insert d (Finset.Icc (d + 1) p.largestPart) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
    rw [hsplit]
    have hfirst : d ! / (d - (d - 1) - 1)! = d ! := by
      rw [show d - (d - 1) - 1 = 0 by omega, Nat.factorial_zero, Nat.div_one]
    rw [hfirst, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hsub i hi]
  · have hcount : p.parts.count d = 0 :=
      Multiset.count_eq_zero_of_notMem fun hmem ↦ hdk (p.le_largestPart_of_mem hmem)
    have h1 : Finset.Icc d p.largestPart = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc (d + 1) p.largestPart = ∅ := Finset.Icc_eq_empty (by omega)
    simp [h1, h2, hcount]

/-- Relation between the `d`-th derivative of `partitionPoly R p` and the partition polynomial of
`derivPartition p d`:
$$f_\lambda^{(d)}(x) = d!\, m_d + f_{\lambda^{(d)}}(x).$$ -/
theorem iterate_derivative_partitionPoly_eq_const_add (R : Type*) [CommSemiring R]
    {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    Polynomial.derivative^[d] (partitionPoly R p) =
      Polynomial.C ((d ! * p.parts.count d : ℕ) : R) + partitionPoly R (derivPartition p d) := by
  have hmain : ∀ s : Multiset ℕ,
      Polynomial.derivative^[d] ((s.map fun i ↦ (Polynomial.X : Polynomial R) ^ i).sum) =
        Polynomial.C ((d ! * s.count d : ℕ) : R) +
          ((s.bind fun i ↦
              if d < i then Multiset.replicate (i.descFactorial d) (i - d) else 0).map
            fun i ↦ (Polynomial.X : Polynomial R) ^ i).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hsplit :
          Polynomial.derivative^[d]
              ((Multiset.map (fun i ↦ (Polynomial.X : Polynomial R) ^ i) (a ::ₘ s)).sum) =
            Polynomial.derivative^[d] ((Polynomial.X : Polynomial R) ^ a) +
              Polynomial.derivative^[d]
                ((Multiset.map (fun i ↦ (Polynomial.X : Polynomial R) ^ i) s).sum) := by
        simp only [Multiset.map_cons, Multiset.sum_cons, iterate_map_add]
      rw [hsplit, ih, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add]
      rcases lt_trichotomy d a with hda | rfl | had
      · have ha_ne : a ≠ d := hda.ne'
        have hterm :
            Polynomial.derivative^[d] ((Polynomial.X : Polynomial R) ^ a) =
              (Multiset.map (fun i ↦ (Polynomial.X : Polynomial R) ^ i)
                (Multiset.replicate (a.descFactorial d) (a - d))).sum := by
          rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Multiset.map_replicate,
            Multiset.sum_replicate, nsmul_eq_mul, Polynomial.C_eq_natCast]
        rw [ite_eq_left (by omega), hterm, Multiset.count_cons_of_ne ha_ne.symm]
        ring
      · have hterm :
            Polynomial.derivative^[d] ((Polynomial.X : Polynomial R) ^ d) =
              Polynomial.C (d ! : R) := by
          rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
            Nat.descFactorial_self]
        rw [ite_eq_right (by omega), Multiset.map_zero, Multiset.sum_zero, zero_add, hterm,
          Multiset.count_cons_self, mul_add, mul_one, Nat.cast_add, map_add]
        ring
      · have ha_ne : a ≠ d := had.ne
        have hdeg : (Polynomial.X ^ a : Polynomial R).natDegree < d :=
          (Polynomial.natDegree_X_pow_le a).trans_lt had
        rw [Polynomial.iterate_derivative_eq_zero hdeg, zero_add, ite_eq_right (by omega),
          Multiset.map_zero, Multiset.sum_zero, zero_add, Multiset.count_cons_of_ne ha_ne.symm]
  simpa [partitionPoly_def, derivPartition_parts, derivParts_def] using hmain p.parts

/-- Explicit verification of the derivative partition sequence $\lambda^{(0)}, \lambda^{(1)},
\lambda^{(2)}, \lambda^{(3)}$, lengths, and sizes for
$\lambda = \langle 1^1, 2^0, 3^3, 4^1 \rangle$. -/
theorem example_two_derivPartition :
    ∃ p : Nat.Partition 14,
      p.parts = {1, 3, 3, 3, 4} ∧
      (derivPartition p 0).parts = {1, 3, 3, 3, 4} ∧
      (derivPartition p 1).parts = Multiset.replicate 9 2 + Multiset.replicate 4 3 ∧
      (derivPartition p 2).parts = Multiset.replicate 18 1 + Multiset.replicate 12 2 ∧
      (derivPartition p 3).parts = Multiset.replicate 24 1 ∧
      (derivPartition p 0).parts.card = 5 ∧
      derivPartitionSize p 3 = 24 ∧
      derivPartitionSize p 3 = 4 ! * p.parts.count 4 ∧
      derivPartitionSize p 0 = (derivPartition p 1).parts.card + 1 ! * p.parts.count 1 ∧
      derivPartitionSize p 0 = 14 ∧
      derivPartitionSize p 1 = (derivPartition p 2).parts.card + 2 ! * p.parts.count 2 ∧
      derivPartitionSize p 1 = 30 ∧
      derivPartitionSize p 2 = (derivPartition p 3).parts.card + 3 ! * p.parts.count 3 ∧
      derivPartitionSize p 2 = 42 := by
  let p : Nat.Partition 14 := ⟨({1, 3, 3, 3, 4} : Multiset ℕ), fun hi ↦ by
    rcases show _ = 1 ∨ _ = 3 ∨ _ = 4 by simpa using hi with rfl | rfl | rfl <;> omega,
    by decide⟩
  have h1 : (derivPartition p 1).parts = Multiset.replicate 9 2 + Multiset.replicate 4 3 := by
    rw [derivPartition_parts, derivParts_def]
    decide
  have h2 : (derivPartition p 2).parts = Multiset.replicate 18 1 + Multiset.replicate 12 2 := by
    rw [derivPartition_parts, derivParts_def]
    decide
  have h3 : (derivPartition p 3).parts = Multiset.replicate 24 1 := by
    rw [derivPartition_parts, derivParts_def]
    decide
  refine ⟨p, rfl, derivPartition_zero p, h1, h2, h3, ?_, ?_, ?_,
    size_derivPartition_pred_eq p (d := 1) le_rfl, derivPartitionSize_zero p,
    size_derivPartition_pred_eq p (d := 2) (by omega), ?_,
    size_derivPartition_pred_eq p (d := 3) (by omega), ?_⟩
  · rw [derivPartition_zero p]; decide
  · rw [derivPartitionSize_def, ← derivPartition_parts, h3]; decide
  · rw [derivPartitionSize_def, ← derivPartition_parts, h3]; decide
  · rw [derivPartitionSize_def, ← derivPartition_parts, h1]; decide
  · rw [derivPartitionSize_def, ← derivPartition_parts, h2]; decide

end Papers.arxiv_2108_00943

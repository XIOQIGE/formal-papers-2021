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

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Data.Nat.Prime.Nth

/-!
# Partition Polynomials, Normalized Partition Polynomials, Moments, and Supernorm

Core definitions and algebraic/topological preliminaries from Dawsey, Russell, and Urban,
"Derivatives and Integrals of Polynomials Associated with Integer Partitions" (`arXiv:2108.00943`,
Sections 1, 3, and 4), constructed directly on Mathlib's `Nat.Partition`, `Polynomial`, and
`Set.Icc (0 : ℝ) 1`.

## Main declarations

- **Partition sum**: `Papers.arxiv_2108_00943.oplus`, `Papers.arxiv_2108_00943.oplus_def`,
    `Papers.arxiv_2108_00943.oplus_parts`, `Papers.arxiv_2108_00943.card_oplus`,
  `Papers.arxiv_2108_00943.count_oplus`,
  `Papers.arxiv_2108_00943.largestPart_oplus`, `Papers.arxiv_2108_00943.card_parts_pos`,
  `Papers.arxiv_2108_00943.card_parts_eq_zero_iff`.
- **Non-trivial partitions**: `Papers.arxiv_2108_00943.IsNonTrivial`,
  `Papers.arxiv_2108_00943.isNonTrivial_def`,
    `Papers.arxiv_2108_00943.isNonTrivial_iff`,
  `Papers.arxiv_2108_00943.isNonTrivial_iff_one_lt_largestPart`,
    `Papers.arxiv_2108_00943.isNonTrivial_iff_count_one_lt_card`,
  `Papers.arxiv_2108_00943.isNonTrivial_oplus_left`,
    `Papers.arxiv_2108_00943.isNonTrivial_oplus_right`,
  `Papers.arxiv_2108_00943.isNonTrivial_oplus_iff`,
    `Papers.arxiv_2108_00943.not_isNonTrivial_zero`,
  `Papers.arxiv_2108_00943.not_isNonTrivial_ones`.
- **Supernorm and norm**: `Papers.arxiv_2108_00943.supernorm`,
  `Papers.arxiv_2108_00943.supernorm_def`,
  `Papers.arxiv_2108_00943.supernorm_zero`, `Papers.arxiv_2108_00943.supernorm_pos`,
  `Papers.arxiv_2108_00943.supernorm_oplus`, `Papers.arxiv_2108_00943.supernorm_eq_prod_Icc`,
  `Papers.arxiv_2108_00943.prod_parts_eq_prod_Icc`.
- **Partition polynomials**: `Papers.arxiv_2108_00943.partitionPoly`,
  `Papers.arxiv_2108_00943.partitionPoly_def`,
  `Papers.arxiv_2108_00943.partitionPoly_zero`, `Papers.arxiv_2108_00943.partitionPoly_map`,
    `Papers.arxiv_2108_00943.partitionPoly_oplus`,
  `Papers.arxiv_2108_00943.partitionPoly_eq_sum_Icc`,
    `Papers.arxiv_2108_00943.partitionPoly_eq_sum_Icc_size`,
  `Papers.arxiv_2108_00943.coeff_partitionPoly_zero`,
    `Papers.arxiv_2108_00943.coeff_partitionPoly_succ`,
  `Papers.arxiv_2108_00943.coeff_partitionPoly_of_pos`,
    `Papers.arxiv_2108_00943.eval_partitionPoly`,
  `Papers.arxiv_2108_00943.eval_partitionPoly_zero`,
    `Papers.arxiv_2108_00943.eval_partitionPoly_one`,
  `Papers.arxiv_2108_00943.eval_derivative_partitionPoly_one`,
  `Papers.arxiv_2108_00943.natDegree_partitionPoly_le`,
  `Papers.arxiv_2108_00943.natDegree_partitionPoly_eq_largestPart`,
    `Papers.arxiv_2108_00943.partitionPoly_ne_zero`,
  `Papers.arxiv_2108_00943.partitionPoly_eq_zero_iff`.
- **Normalized partition polynomials**: `Papers.arxiv_2108_00943.normPartitionPoly`,
    `Papers.arxiv_2108_00943.normPartitionPolyFun`,
  `Papers.arxiv_2108_00943.normPartitionPoly_def`,
    `Papers.arxiv_2108_00943.normPartitionPolyFun_def`,
  `Papers.arxiv_2108_00943.normPartitionPolyFun_apply`,
    `Papers.arxiv_2108_00943.normPartitionPoly_zero`,
  `Papers.arxiv_2108_00943.normPartitionPoly_eval`,
    `Papers.arxiv_2108_00943.normPartitionPoly_eq_sum_Icc`,
  `Papers.arxiv_2108_00943.normPartitionPoly_eq_div_sum_Icc`,
    `Papers.arxiv_2108_00943.eval_normPartitionPoly_zero`,
  `Papers.arxiv_2108_00943.eval_normPartitionPoly_one`,
  `Papers.arxiv_2108_00943.continuous_normPartitionPoly_eval`,
  `Papers.arxiv_2108_00943.continuous_normPartitionPolyFun`,
    `Papers.arxiv_2108_00943.normPartitionPoly_oplus`,
  `Papers.arxiv_2108_00943.normPartitionPoly_oplus_weighted`.
- **Partition moments and witness**: `Papers.arxiv_2108_00943.moment`,
  `Papers.arxiv_2108_00943.moment_def`,
  `Papers.arxiv_2108_00943.moment_zero_partition`, `Papers.arxiv_2108_00943.moment_zero_order`,
  `Papers.arxiv_2108_00943.moment_one_order`, `Papers.arxiv_2108_00943.moment_eq_sum_Icc`,
  `Papers.arxiv_2108_00943.moment_oplus`, `Papers.arxiv_2108_00943.partitionPoly_witness`.

## Source correspondence

Source file: `Partition_polynomials.tex`:

- Section 1, line 80: `Papers.arxiv_2108_00943.supernorm`,
  `Papers.arxiv_2108_00943.prod_parts_eq_prod_Icc`
  (norm $N(\lambda)$ and supernorm $\widehat{N}(\lambda)$).
- Section 1, `` (lines 81–83) and line 85: `Papers.arxiv_2108_00943.partitionPoly`,
    `Papers.arxiv_2108_00943.eval_partitionPoly_one`,
  `Papers.arxiv_2108_00943.eval_derivative_partitionPoly_one`.
- Section 1, `` (lines 97–100) and Section 4, line 334:
  `Papers.arxiv_2108_00943.normPartitionPoly`, `Papers.arxiv_2108_00943.normPartitionPolyFun`.
- Section 3, line 228: `Papers.arxiv_2108_00943.moment`.
- Section 3, `` (lines 235–256): `Papers.arxiv_2108_00943.partitionPoly_witness`.
- Section 4, line 393: `Papers.arxiv_2108_00943.IsNonTrivial`.
- Section 4, ``, line 398: `Papers.arxiv_2108_00943.oplus`.
- Section 4, line 402: `Papers.arxiv_2108_00943.normPartitionPoly_oplus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_00943

open Nat.Partition

/-! ### Partition Sum and Non-Trivial Partitions -/

/-- The sum `oplus p q` of two integer partitions `p : Nat.Partition m` and
`q : Nat.Partition n`, formed by combining the multisets of parts of `p` and `q` into a
partition of `m + n`. -/
def oplus {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) : Nat.Partition (m + n) where
  parts := p.parts + q.parts
  parts_pos hi := (Multiset.mem_add.mp hi).elim p.parts_pos q.parts_pos
  parts_sum := by rw [Multiset.sum_add, p.parts_sum, q.parts_sum]

/-- Definitional unfolding of `Papers.arxiv_2108_00943.oplus`. -/
theorem oplus_def {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    oplus p q =
      ⟨p.parts + q.parts, fun hi ↦ (Multiset.mem_add.mp hi).elim p.parts_pos q.parts_pos,
        by rw [Multiset.sum_add, p.parts_sum, q.parts_sum]⟩ :=
  rfl

/-- The parts multiset of `oplus p q` is the multiset sum `p.parts + q.parts`. -/
@[simp, grind =]
theorem oplus_parts {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    (oplus p q).parts = p.parts + q.parts :=
  rfl

/-- The length (number of parts) of `oplus p q` is the sum of the lengths of `p` and `q`. -/
@[grind =]
theorem card_oplus {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    (oplus p q).parts.card = p.parts.card + q.parts.card := by
  simp

/-- The multiplicity of `i` in `oplus p q` is the sum of its multiplicities in `p` and `q`. -/
@[grind =]
theorem count_oplus {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) (i : ℕ) :
    (oplus p q).parts.count i = p.parts.count i + q.parts.count i := by
  simp

/-- The largest part of `oplus p q` equals `max p.largestPart q.largestPart`. -/
@[simp]
theorem largestPart_oplus {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    (oplus p q).largestPart = max p.largestPart q.largestPart := by
  rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [largestPart_zero]
  · have hparts : (oplus p q).parts = q.parts := by simp
    have hq : q.largestPart ∈ (oplus p q).parts := hparts ▸ q.largestPart_mem_parts hn
    simp only [largestPart_zero, zero_max]
    rw [largestPart_eq_iff (q.largestPart_pos hn)]
    refine ⟨hq, fun a ha ↦ ?_⟩
    rw [hparts] at ha
    exact q.le_largestPart_of_mem ha
  · have hparts : (oplus p q).parts = p.parts := by simp
    have hp : p.largestPart ∈ (oplus p q).parts := hparts ▸ p.largestPart_mem_parts hm
    simp only [largestPart_zero, max_zero]
    rw [largestPart_eq_iff (p.largestPart_pos hm)]
    refine ⟨hp, fun a ha ↦ ?_⟩
    rw [hparts] at ha
    exact p.le_largestPart_of_mem ha
  · have hpos : 0 < max p.largestPart q.largestPart :=
      lt_max_of_lt_left (p.largestPart_pos hm)
    rw [largestPart_eq_iff hpos]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rcases le_total p.largestPart q.largestPart with hle | hle
      · rw [max_eq_right hle, oplus_parts, Multiset.mem_add]
        exact Or.inr (q.largestPart_mem_parts hn)
      · rw [max_eq_left hle, oplus_parts, Multiset.mem_add]
        exact Or.inl (p.largestPart_mem_parts hm)
    · rw [oplus_parts, Multiset.mem_add] at ha
      rcases ha with ha | ha
      · exact (p.le_largestPart_of_mem ha).trans (le_max_left _ _)
      · exact (q.le_largestPart_of_mem ha).trans (le_max_right _ _)

/-- Every partition of a positive integer `n` has at least one part. -/
theorem card_parts_pos {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) : 0 < p.parts.card := by
  by_contra h0
  have hcard : p.parts.card = 0 := by omega
  have hzero : p.parts = 0 := Multiset.card_eq_zero.mp hcard
  have hsum := p.parts_sum
  rw [hzero, Multiset.sum_zero] at hsum
  omega

/-- A partition has zero parts if and only if it partitions `0`. -/
theorem card_parts_eq_zero_iff {n : ℕ} (p : Nat.Partition n) : p.parts.card = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (card_parts_pos (Nat.pos_of_ne_zero hn) p).ne' h
  · rintro rfl
    simp

/-- A partition `p` is **non-trivial** if it contains a part strictly greater than `1`. -/
def IsNonTrivial {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ i ∈ p.parts, 1 < i

/-- Definitional unfolding of `Papers.arxiv_2108_00943.IsNonTrivial`. -/
theorem isNonTrivial_def {n : ℕ} (p : Nat.Partition n) :
    IsNonTrivial p = (∃ i ∈ p.parts, 1 < i) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2108_00943.IsNonTrivial`. -/
@[grind =]
theorem isNonTrivial_iff {n : ℕ} (p : Nat.Partition n) :
    IsNonTrivial p ↔ ∃ i ∈ p.parts, 1 < i :=
  Iff.rfl

/-- A partition is non-trivial if and only if its largest part is strictly greater than `1`. -/
theorem isNonTrivial_iff_one_lt_largestPart {n : ℕ} (p : Nat.Partition n) :
    IsNonTrivial p ↔ 1 < p.largestPart := by
  rw [isNonTrivial_iff]
  constructor
  · rintro ⟨i, hi, hi1⟩
    exact hi1.trans_le (p.le_largestPart_of_mem hi)
  · intro hlt
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      rw [largestPart_zero] at hlt
      omega
    exact ⟨p.largestPart, p.largestPart_mem_parts hn, hlt⟩

/-- A partition is non-trivial if and only if the multiplicity of `1` is strictly less than the
total number of parts. -/
theorem isNonTrivial_iff_count_one_lt_card {n : ℕ} (p : Nat.Partition n) :
    IsNonTrivial p ↔ p.parts.count 1 < p.parts.card := by
  rw [isNonTrivial_iff]
  have hle : p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
  constructor
  · rintro ⟨i, hi, hi1⟩
    have hsplit : p.parts.card =
        (p.parts.filter (· = 1)).card + (p.parts.filter (· ≠ 1)).card := by
      simpa using congrArg Multiset.card (Multiset.filter_add_not (· = 1) p.parts).symm
    have hfilt1 : (p.parts.filter (· = 1)).card = p.parts.count 1 := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 1
      ext a
      simp [eq_comm]
    have hfilt2 : 0 < (p.parts.filter (· ≠ 1)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨i, Multiset.mem_filter.mpr ⟨hi, by omega⟩⟩
    omega
  · intro hlt
    by_contra hno
    push Not at hno
    have hfilt : p.parts.filter (· = 1) = p.parts := by
      rw [Multiset.filter_eq_self]
      intro a ha
      have ha_pos := p.parts_pos ha
      have ha_le := hno a ha
      omega
    have hcard : p.parts.count 1 = p.parts.card := by
      rw [Multiset.count_eq_card_filter_eq]
      convert congrArg Multiset.card hfilt using 2
      ext a
      simp [eq_comm]
    omega

/-- If `p` is non-trivial, then `oplus p q` is non-trivial. -/
theorem isNonTrivial_oplus_left {m n : ℕ} {p : Nat.Partition m} {q : Nat.Partition n}
    (hp : IsNonTrivial p) : IsNonTrivial (oplus p q) := by
  obtain ⟨i, hi, hi1⟩ := (isNonTrivial_iff p).mp hp
  exact (isNonTrivial_iff _).mpr ⟨i, by simp [hi], hi1⟩

/-- If `q` is non-trivial, then `oplus p q` is non-trivial. -/
theorem isNonTrivial_oplus_right {m n : ℕ} {p : Nat.Partition m} {q : Nat.Partition n}
    (hq : IsNonTrivial q) : IsNonTrivial (oplus p q) := by
  obtain ⟨i, hi, hi1⟩ := (isNonTrivial_iff q).mp hq
  exact (isNonTrivial_iff _).mpr ⟨i, by simp [hi], hi1⟩

/-- A partition sum `oplus p q` is non-trivial if and only if at least one of `p` or `q` is
non-trivial. -/
@[simp, grind =]
theorem isNonTrivial_oplus_iff {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    IsNonTrivial (oplus p q) ↔ IsNonTrivial p ∨ IsNonTrivial q := by
  constructor
  · intro h
    obtain ⟨i, hi, hi1⟩ := (isNonTrivial_iff _).mp h
    rw [oplus_parts, Multiset.mem_add] at hi
    exact hi.elim (fun hp ↦ Or.inl ⟨i, hp, hi1⟩) (fun hq ↦ Or.inr ⟨i, hq, hi1⟩)
  · rintro (hp | hq)
    · exact isNonTrivial_oplus_left hp
    · exact isNonTrivial_oplus_right hq

/-- The empty partition of `0` is not non-trivial. -/
@[simp]
theorem not_isNonTrivial_zero (p : Nat.Partition 0) : ¬IsNonTrivial p := by
  simp [isNonTrivial_iff]

/-- The all-ones partition `(1ⁿ)` is not non-trivial. -/
@[simp]
theorem not_isNonTrivial_ones (n : ℕ) : ¬IsNonTrivial (TauCeti.Nat.Partition.ones n) := by
  rw [isNonTrivial_iff]
  push Not
  intro i hi
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate] at hi
  omega

/-! ### Helper Summation / Product Over `Finset.Icc 1 k` -/

@[to_additive]
private theorem prod_map_parts_eq_prod_Icc {M : Type*} [CommMonoid M]
    {n : ℕ} (p : Nat.Partition n) (g : ℕ → M) {k : ℕ} (hk : p.largestPart ≤ k) :
    (p.parts.map g).prod = ∏ i ∈ Finset.Icc 1 k, g i ^ p.parts.count i := by
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · have himem := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos himem, (p.le_largestPart_of_mem himem).trans hk⟩
  · rw [Multiset.mem_toFinset] at hi
    rw [Multiset.count_eq_zero_of_notMem hi, pow_zero]

/-! ### Supernorm and Norm of a Partition -/

/-- The **supernorm** $\widehat{N}(\lambda) = \prod_{i=1}^k p_i^{m_i}$ of a partition `p`, where
$p_i$ denotes the $i$-th prime (`Nat.nth Nat.Prime (i - 1)`) and $m_i$ is the multiplicity of `i`
in `p`. -/
noncomputable def supernorm {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (p.parts.map fun i ↦ Nat.nth Nat.Prime (i - 1)).prod

/-- Definitional unfolding of `Papers.arxiv_2108_00943.supernorm`. -/
theorem supernorm_def {n : ℕ} (p : Nat.Partition n) :
    supernorm p = (p.parts.map fun i ↦ Nat.nth Nat.Prime (i - 1)).prod :=
  rfl

/-- The supernorm of the empty partition of `0` is `1`. -/
@[simp]
theorem supernorm_zero (p : Nat.Partition 0) : supernorm p = 1 := by
  simp [supernorm_def]

/-- The supernorm of every partition is strictly positive. -/
theorem supernorm_pos {n : ℕ} (p : Nat.Partition n) : 0 < supernorm p := by
  rw [supernorm_def]
  exact Multiset.one_le_prod_of_one_le fun q hq ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hq
    exact Nat.succ_le_of_lt (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i - 1)).pos

/-- The supernorm is multiplicative under partition sum:
`supernorm (oplus p q) = supernorm p * supernorm q`. -/
@[simp]
theorem supernorm_oplus {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    supernorm (oplus p q) = supernorm p * supernorm q := by
  simp [supernorm_def]

/-- Product-over-parts-sizes formula for the supernorm:
`supernorm p = ∏ i ∈ Finset.Icc 1 p.largestPart, (Nat.nth Nat.Prime (i - 1)) ^ p.parts.count i`. -/
theorem supernorm_eq_prod_Icc {n : ℕ} (p : Nat.Partition n) :
    supernorm p =
      ∏ i ∈ Finset.Icc 1 p.largestPart, Nat.nth Nat.Prime (i - 1) ^ p.parts.count i :=
  prod_map_parts_eq_prod_Icc p (fun i ↦ Nat.nth Nat.Prime (i - 1)) le_rfl

/-- Product-over-part-sizes formula for the partition norm $N(\lambda) = \prod_{i=1}^k i^{m_i}$. -/
theorem prod_parts_eq_prod_Icc {n : ℕ} (p : Nat.Partition n) :
    p.parts.prod = ∏ i ∈ Finset.Icc 1 p.largestPart, i ^ p.parts.count i := by
  simpa using prod_map_parts_eq_prod_Icc p id le_rfl

/-! ### Partition Polynomials -/

/-- The **partition polynomial** $f_\lambda(x) = \sum_{i \in \lambda} x^i \in R[X]$ associated to
an integer partition `p` over a semiring `R`. -/
noncomputable def partitionPoly (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    Polynomial R :=
  (p.parts.map fun i ↦ (Polynomial.X : Polynomial R) ^ i).sum

/-- Definitional unfolding of `Papers.arxiv_2108_00943.partitionPoly`. -/
theorem partitionPoly_def (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    partitionPoly R p = (p.parts.map fun i ↦ (Polynomial.X : Polynomial R) ^ i).sum :=
  rfl

/-- The partition polynomial of the empty partition of `0` is `0`. -/
@[simp]
theorem partitionPoly_zero (R : Type*) [Semiring R] (p : Nat.Partition 0) :
    partitionPoly R p = 0 := by
  simp [partitionPoly_def]

/-- Mapping coefficients along a semiring homomorphism `f : R →+* S` commutes with forming
`partitionPoly`. -/
@[simp]
theorem partitionPoly_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {n : ℕ} (p : Nat.Partition n) :
    (partitionPoly R p).map f = partitionPoly S p := by
  change (Polynomial.mapRingHom f) (partitionPoly R p) = partitionPoly S p
  rw [partitionPoly_def, partitionPoly_def, map_multiset_sum]
  simp [Multiset.map_map]

/-- Partition polynomials are additive under partition sum:
`partitionPoly R (oplus p q) = partitionPoly R p + partitionPoly R q`. -/
@[simp]
theorem partitionPoly_oplus (R : Type*) [Semiring R] {m n : ℕ}
    (p : Nat.Partition m) (q : Nat.Partition n) :
    partitionPoly R (oplus p q) = partitionPoly R p + partitionPoly R q := by
  simp [partitionPoly_def]

/-- Frequency-notation expansion of the partition polynomial up to `p.largestPart`:
$f_\lambda(x) = \sum_{i=1}^{k} m_i x^i$. -/
theorem partitionPoly_eq_sum_Icc (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    partitionPoly R p =
      ∑ i ∈ Finset.Icc 1 p.largestPart, Polynomial.C (p.parts.count i : R) * Polynomial.X ^ i := by
  rw [partitionPoly_def, sum_map_parts_eq_sum_Icc p (fun i ↦ (Polynomial.X : Polynomial R) ^ i)
    le_rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul, Polynomial.C_eq_natCast]

/-- Frequency-notation expansion of the partition polynomial up to the partition size `n`:
$f_\lambda(x) = \sum_{i=1}^{n} m_i x^i$. -/
theorem partitionPoly_eq_sum_Icc_size (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    partitionPoly R p =
      ∑ i ∈ Finset.Icc 1 n, Polynomial.C (p.parts.count i : R) * Polynomial.X ^ i := by
  rw [partitionPoly_def, sum_map_parts_eq_sum_Icc p (fun i ↦ (Polynomial.X : Polynomial R) ^ i)
    p.largestPart_le]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul, Polynomial.C_eq_natCast]

/-- The constant term of every partition polynomial is `0`. -/
@[simp, grind =]
theorem coeff_partitionPoly_zero (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    (partitionPoly R p).coeff 0 = 0 := by
  rw [partitionPoly_eq_sum_Icc, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ i by omega]

/-- The coefficient of $X^{i+1}$ in `partitionPoly R p` is the multiplicity of `i + 1` in `p`. -/
@[simp, grind =]
theorem coeff_partitionPoly_succ (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n)
    (i : ℕ) : (partitionPoly R p).coeff (i + 1) = (p.parts.count (i + 1) : R) := by
  rw [partitionPoly_eq_sum_Icc, Polynomial.finsetSum_coeff]
  by_cases hi : i + 1 ≤ p.largestPart
  · rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro j _ hj
      simp [Polynomial.coeff_X_pow, hj.symm]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hi⟩)
  · have hcount : p.parts.count (i + 1) = 0 :=
      Multiset.count_eq_zero_of_notMem fun hmem ↦ hi (p.le_largestPart_of_mem hmem)
    rw [hcount, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ p.largestPart := (Finset.mem_Icc.mp hj).2
    simp [Polynomial.coeff_X_pow, show i + 1 ≠ j by omega]

/-- For every positive `i`, the `i`-th coefficient of `partitionPoly R p` equals the multiplicity
of `i` in `p`. -/
theorem coeff_partitionPoly_of_pos (R : Type*) [Semiring R] {n i : ℕ} (hi : 0 < i)
    (p : Nat.Partition n) : (partitionPoly R p).coeff i = (p.parts.count i : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact coeff_partitionPoly_succ R p k

/-- Evaluation formula for `partitionPoly R p` at `x : R` in frequency notation. -/
theorem eval_partitionPoly (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) (x : R) :
    (partitionPoly R p).eval x =
      ∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : R) * x ^ i := by
  rw [partitionPoly_eq_sum_Icc, Polynomial.eval_finsetSum]
  simp

/-- Every partition polynomial evaluates to `0` at `0`. -/
@[simp]
theorem eval_partitionPoly_zero (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    (partitionPoly R p).eval 0 = 0 := by
  rw [eval_partitionPoly]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by
    have := (Finset.mem_Icc.mp hi).1
    omega
  simp [zero_pow hi0]

/-- Evaluating the partition polynomial at `1` gives the length (number of parts) of `p`. -/
@[simp]
theorem eval_partitionPoly_one (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    (partitionPoly R p).eval 1 = (p.parts.card : R) := by
  rw [partitionPoly_def]
  induction p.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Polynomial.eval_add, Polynomial.eval_X_pow, ih, add_comm]

/-- Evaluating the first derivative of the partition polynomial at `1` gives the size `n` of `p`. -/
@[simp]
theorem eval_derivative_partitionPoly_one (R : Type*) [Semiring R] {n : ℕ}
    (p : Nat.Partition n) : (Polynomial.derivative (partitionPoly R p)).eval 1 = (n : R) := by
  have hsum : (Polynomial.derivative (partitionPoly R p)).eval 1 =
      (p.parts.map (Nat.cast : ℕ → R)).sum := by
    rw [partitionPoly_def]
    induction p.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, map_add, Polynomial.eval_add,
        Polynomial.derivative_X_pow, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
        one_pow, mul_one, ih]
  rw [hsum, ← Nat.cast_multiset_sum, p.parts_sum]

/-- The `natDegree` of `partitionPoly R p` is at most the largest part `p.largestPart`. -/
theorem natDegree_partitionPoly_le (R : Type*) [Semiring R] {n : ℕ} (p : Nat.Partition n) :
    (partitionPoly R p).natDegree ≤ p.largestPart := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  have hi_pos : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hi
  rw [coeff_partitionPoly_of_pos R hi_pos]
  have hcount : p.parts.count i = 0 :=
    Multiset.count_eq_zero_of_notMem fun hmem ↦ (p.le_largestPart_of_mem hmem).not_gt hi
  simp [hcount]

/-- Over a semiring of characteristic zero, the `natDegree` of `partitionPoly R p` equals
`p.largestPart`. -/
theorem natDegree_partitionPoly_eq_largestPart (R : Type*) [Semiring R] [CharZero R]
    {n : ℕ} (p : Nat.Partition n) : (partitionPoly R p).natDegree = p.largestPart := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_antisymm (natDegree_partitionPoly_le R p) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_partitionPoly_of_pos R (p.largestPart_pos hn), Nat.cast_ne_zero]
    exact Multiset.count_ne_zero.mpr (p.largestPart_mem_parts hn)

/-- Over a semiring of characteristic zero, the partition polynomial of a partition of a positive
integer `n` is nonzero. -/
theorem partitionPoly_ne_zero (R : Type*) [Semiring R] [CharZero R] {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) : partitionPoly R p ≠ 0 := by
  intro h0
  have hdeg := natDegree_partitionPoly_eq_largestPart R p
  rw [h0, Polynomial.natDegree_zero] at hdeg
  exact (p.largestPart_pos hn).ne hdeg

/-- Over a semiring of characteristic zero, `partitionPoly R p = 0` if and only if `n = 0`. -/
@[simp]
theorem partitionPoly_eq_zero_iff (R : Type*) [Semiring R] [CharZero R] {n : ℕ}
    (p : Nat.Partition n) : partitionPoly R p = 0 ↔ n = 0 := by
  constructor
  · intro h0
    by_contra hn
    exact partitionPoly_ne_zero R (Nat.pos_of_ne_zero hn) p h0
  · rintro rfl
    exact partitionPoly_zero R p

/-! ### Normalized Partition Polynomials -/

/-- The **normalized partition polynomial** $\hat{f}_\lambda = \frac{1}{\ell(\lambda)} f_\lambda
\in \mathbb{R}[X]$ of a partition `p`. (For the empty partition of `0`, `(0 : ℝ)⁻¹ = 0` yields `0`;
positive-size theorems carry an explicit `0 < n` guard.) -/
noncomputable def normPartitionPoly {n : ℕ} (p : Nat.Partition n) : Polynomial ℝ :=
  Polynomial.C ((p.parts.card : ℝ)⁻¹) * (partitionPoly ℝ p)

/-- Definitional unfolding of `Papers.arxiv_2108_00943.normPartitionPoly`. -/
theorem normPartitionPoly_def {n : ℕ} (p : Nat.Partition n) :
    normPartitionPoly p = Polynomial.C ((p.parts.card : ℝ)⁻¹) * (partitionPoly ℝ p) :=
  rfl

/-- The normalized partition polynomial restricted as a function `[0, 1] → ℝ`. -/
noncomputable def normPartitionPolyFun {n : ℕ} (p : Nat.Partition n) : Set.Icc (0 : ℝ) 1 → ℝ :=
  fun x ↦ (normPartitionPoly p).eval x.1

/-- Definitional unfolding of `Papers.arxiv_2108_00943.normPartitionPolyFun`. -/
theorem normPartitionPolyFun_def {n : ℕ} (p : Nat.Partition n) :
    normPartitionPolyFun p = fun x ↦ (normPartitionPoly p).eval x.1 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_00943.normPartitionPolyFun`. -/
@[simp]
theorem normPartitionPolyFun_apply {n : ℕ} (p : Nat.Partition n) (x : Set.Icc (0 : ℝ) 1) :
    normPartitionPolyFun p x = (normPartitionPoly p).eval x.1 :=
  rfl

/-- The normalized partition polynomial of the empty partition of `0` is `0`. -/
@[simp]
theorem normPartitionPoly_zero (p : Nat.Partition 0) : normPartitionPoly p = 0 := by
  simp [normPartitionPoly_def]

/-- Evaluation of `normPartitionPoly p` in terms of `(partitionPoly ℝ` p). -/
theorem normPartitionPoly_eval {n : ℕ} (p : Nat.Partition n) (x : ℝ) :
    (normPartitionPoly p).eval x = ((partitionPoly ℝ p)).eval x / (p.parts.card : ℝ) := by
  rw [normPartitionPoly_def, Polynomial.eval_mul, Polynomial.eval_C, div_eq_inv_mul]

/-- Frequency-notation expansion of the normalized partition polynomial up to `p.largestPart`. -/
theorem normPartitionPoly_eq_sum_Icc {n : ℕ} (p : Nat.Partition n) :
    normPartitionPoly p =
      Polynomial.C ((p.parts.card : ℝ)⁻¹) *
        ∑ i ∈ Finset.Icc 1 p.largestPart,
          Polynomial.C (p.parts.count i : ℝ) * Polynomial.X ^ i := by
  rw [normPartitionPoly_def, partitionPoly_eq_sum_Icc]

/-- Evaluation of `normPartitionPoly p` in frequency notation:
$\hat{f}_\lambda(x) = \frac{1}{\ell(\lambda)} \sum_{i=1}^k m_i x^i$. -/
theorem normPartitionPoly_eq_div_sum_Icc {n : ℕ} (p : Nat.Partition n) (x : ℝ) :
    (normPartitionPoly p).eval x =
      (∑ i ∈ Finset.Icc 1 p.largestPart, (p.parts.count i : ℝ) * x ^ i) / (p.parts.card : ℝ) := by
  rw [normPartitionPoly_eval, eval_partitionPoly]

/-- Every normalized partition polynomial evaluates to `0` at `0`. -/
@[simp]
theorem eval_normPartitionPoly_zero {n : ℕ} (p : Nat.Partition n) :
    (normPartitionPoly p).eval 0 = 0 := by
  simp [normPartitionPoly_eval]

/-- For every partition `p` of a positive integer `n`, `(normPartitionPoly p).eval 1 = 1`. -/
theorem eval_normPartitionPoly_one {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (normPartitionPoly p).eval 1 = 1 := by
  rw [normPartitionPoly_eval, eval_partitionPoly_one]
  have hcard : (p.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_parts_pos hn p).ne'
  exact div_self hcard

/-- Evaluation of `normPartitionPoly p` is continuous on `ℝ`. -/
theorem continuous_normPartitionPoly_eval {n : ℕ} (p : Nat.Partition n) :
    Continuous (fun x ↦ (normPartitionPoly p).eval x) :=
  (normPartitionPoly p).continuous

/-- The restricted map `normPartitionPolyFun p : Set.Icc (0 : ℝ) 1 → ℝ` is continuous. -/
theorem continuous_normPartitionPolyFun {n : ℕ} (p : Nat.Partition n) :
    Continuous (normPartitionPolyFun p) :=
  (continuous_normPartitionPoly_eval p).comp continuous_subtype_val

/-- Formula for the normalized partition polynomial of a sum `oplus p q`:
$\hat{f}_{\lambda \oplus \gamma} =
\frac{1}{\ell(\lambda) + \ell(\gamma)} (f_\lambda + f_\gamma)$. -/
theorem normPartitionPoly_oplus {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    normPartitionPoly (oplus p q) =
      Polynomial.C (((p.parts.card : ℝ) + q.parts.card)⁻¹) *
        ((partitionPoly ℝ p) + (partitionPoly ℝ q)) := by
  rw [normPartitionPoly_def, card_oplus, Nat.cast_add, partitionPoly_oplus]

/-- Convex-combination decomposition of `normPartitionPoly (oplus p q)` in terms of
`normPartitionPoly p` and `normPartitionPoly q` for positive-size partitions `p` and `q`. -/
theorem normPartitionPoly_oplus_weighted {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : Nat.Partition m) (q : Nat.Partition n) :
    normPartitionPoly (oplus p q) =
      Polynomial.C ((p.parts.card : ℝ) / ((p.parts.card : ℝ) + q.parts.card)) *
          normPartitionPoly p +
        Polynomial.C ((q.parts.card : ℝ) / ((p.parts.card : ℝ) + q.parts.card)) *
          normPartitionPoly q := by
  have hp : (p.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_parts_pos hm p).ne'
  have hq : (q.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_parts_pos hn q).ne'
  rw [normPartitionPoly_oplus p q, normPartitionPoly_def, normPartitionPoly_def,
    ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have h1 : (p.parts.card : ℝ) / ((p.parts.card : ℝ) + q.parts.card) * (p.parts.card : ℝ)⁻¹ =
      ((p.parts.card : ℝ) + q.parts.card)⁻¹ := by
    field_simp
  have h2 : (q.parts.card : ℝ) / ((p.parts.card : ℝ) + q.parts.card) * (q.parts.card : ℝ)⁻¹ =
      ((p.parts.card : ℝ) + q.parts.card)⁻¹ := by
    field_simp
  rw [h1, h2, mul_add]

/-! ### Moments of Partitions -/

/-- The `d`-th **moment** $p_d(\lambda) = \sum_{i \ge 1} i^d m_i$ of a partition `p`. -/
def moment (d : ℕ) {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (p.parts.map (· ^ d)).sum

/-- Definitional unfolding of `Papers.arxiv_2108_00943.moment`. -/
theorem moment_def (d : ℕ) {n : ℕ} (p : Nat.Partition n) :
    moment d p = (p.parts.map (· ^ d)).sum :=
  rfl

/-- Every moment of the empty partition of `0` is `0`. -/
@[simp, grind =]
theorem moment_zero_partition (d : ℕ) (p : Nat.Partition 0) : moment d p = 0 := by
  simp [moment_def]

/-- The `0`-th moment of `p` equals its length `p.parts.card`. -/
@[simp, grind =]
theorem moment_zero_order {n : ℕ} (p : Nat.Partition n) : moment 0 p = p.parts.card := by
  simp [moment_def]

/-- The `1`-st moment of `p` equals its size `n`. -/
@[simp, grind =]
theorem moment_one_order {n : ℕ} (p : Nat.Partition n) : moment 1 p = n := by
  simp [moment_def, p.parts_sum]

/-- Frequency-notation sum formula for the `d`-th moment:
$p_d(\lambda) = \sum_{i=1}^k m_i i^d$. -/
theorem moment_eq_sum_Icc (d : ℕ) {n : ℕ} (p : Nat.Partition n) :
    moment d p = ∑ i ∈ Finset.Icc 1 p.largestPart, p.parts.count i * i ^ d := by
  rw [moment_def, sum_map_parts_eq_sum_Icc p (· ^ d) le_rfl]
  simp [smul_eq_mul]

/-- Moments are additive under partition sum:
`moment d (oplus p q) = moment d p + moment d q`. -/
@[simp]
theorem moment_oplus (d : ℕ) {m n : ℕ} (p : Nat.Partition m) (q : Nat.Partition n) :
    moment d (oplus p q) = moment d p + moment d q := by
  simp [moment_def]

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness on the partition $\lambda_1 = \langle 1^1, 2^2, 5^1 \rangle$ of `10`,
verifying non-triviality, length `4`, largest part `5`, partition-polynomial evaluations
$f_{\lambda_1}(1) = 4$ and $f'_{\lambda_1}(1) = 10$, normalized evaluation
$\hat{f}_{\lambda_1}(1) = 1$, second moment $p_2(\lambda_1) = 34$, and supernorm
$\widehat{N}(\lambda_1) = 198$. -/
theorem partitionPoly_witness :
    ∃ p : Nat.Partition 10,
      IsNonTrivial p ∧
      p.parts.card = 4 ∧
      p.largestPart = 5 ∧
      ((partitionPoly ℝ p)).eval 1 = 4 ∧
      (Polynomial.derivative ((partitionPoly ℝ p))).eval 1 = 10 ∧
      (normPartitionPoly p).eval 1 = 1 ∧
      moment 2 p = 34 ∧
      supernorm p = 198 := by
  refine ⟨⟨({1, 2, 2, 5} : Multiset ℕ), ?_, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases show i = 1 ∨ i = 2 ∨ i = 5 by simpa using hi with rfl | rfl | rfl <;> omega
  · exact ⟨5, by simp, by omega⟩
  · decide
  · rw [largestPart_eq_iff (by omega)]
    refine ⟨by simp, fun a ha ↦ ?_⟩
    rcases show a = 1 ∨ a = 2 ∨ a = 5 by simpa using ha with rfl | rfl | rfl <;> omega
  · rw [eval_partitionPoly_one]
    norm_num
  · rw [eval_derivative_partitionPoly_one]
    norm_num
  · rw [eval_normPartitionPoly_one (by omega)]
  · rw [moment_def]
    decide
  · rw [supernorm_def]
    simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_four_eq_eleven]

end Papers.arxiv_2108_00943

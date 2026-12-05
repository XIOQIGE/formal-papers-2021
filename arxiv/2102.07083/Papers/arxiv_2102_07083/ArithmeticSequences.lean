module

/- Source paper attribution (adapted work):
   Title: "Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell Constant"
   Author: Zachary Hoelscher
   Source: arXiv:2102.07083 (arXiv:2102.07083v1, https://arxiv.org/abs/2102.07083);
   The PUMP Journal of Undergraduate Research, 4 (2021), 108-116.
   Copyright (c) 2021 Zachary Hoelscher. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source paper; attribution does not imply endorsement by the original author. -/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2102_07083.SemicompleteAPI

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Classification of Semicomplete Arithmetic Sequences (`arXiv:2102.07083v1`)

This module formalizes the complete classification of semicomplete arithmetic sequences from
Sections 1 and 2 of Zachary Hoelscher, *Semicomplete Arithmetic Sequences, Division of Hypercubes,
and the Pell Constant* (`arXiv:2102.07083v1`).

An arithmetic sequence of integers or natural numbers is semicomplete if and only if it is one of
three sequences:
1. the positive odd integers `{1, 3, 5, 7, 9, ...}` (`i ↦ 2 * i + 1`),
2. the shifted consecutive integers `{2, 3, 4, 5, 6, ...}` (`i ↦ i + 2`), or
3. the consecutive positive integers `{1, 2, 3, 4, 5, ...}` (`i ↦ i + 1`).

Along the way, we formalize the exact prefix subset-sum intervals for `{2, 3, 4, ...}` and
`{1, 3, 5, ...}`, their 1-indexed odd-sum and rational fraction-series identities, the
non-integrality argument showing that `{2, 3, 4, ...}` avoids its missing prefix sum at multiples
of `j`, and the separation showing that `{1, 2, 3, ...}` is strongly complete whereas
`{2, 3, 4, ...}` and `{1, 3, 5, ...}` are semicomplete without being strongly complete.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_07083`:

- `IsArithmeticIntSeq`, `isArithmeticIntSeq_def`, `isArithmeticIntSeq_iff`,
  `isArithmeticIntSeq_iff_exists_add_mul`, `IsArithmeticSeq`, `isArithmeticSeq_def`,
  `isArithmeticSeq_iff`, `isArithmeticSeq_iff_exists_add_mul`,
  `isArithmeticIntSeq_natCast_iff`: constant-difference and affine `a + i * d` characterizations
  of arithmetic sequences over `ℤ` and `ℕ`, together with their cast equivalence.
- `isStronglyCompleteSeq_succ`, `isSemicompleteSeq_succ`: strong completeness and
  semicompleteness of the consecutive positive integers `{1, 2, 3, 4, 5, ...}`.
- `prefixSubsetSums_add_two`, `fractionSeriesSum_add_two`, `add_two_sum_sub_one_div_eq`,
  `not_exists_intCast_add_two_sum_sub_one_div`, `isSemicompleteSeq_add_two`,
  `not_isStronglyCompleteSeq_add_two`: exact prefix subset sums, fraction-series identities,
  semicompleteness, and failure of strong completeness for `{2, 3, 4, 5, 6, ...}`.
- `sum_Icc_two_mul_sub_one`, `sum_Icc_two_mul_sub_one_div`, `fractionSeriesSum_odd`,
  `prefixSubsetSums_odd`, `isSemicompleteSeq_odd`, `not_isStronglyCompleteSeq_odd`: 1-indexed
  odd-integer sum and rational fraction-series identities, exact prefix subset sums,
  semicompleteness, and failure of strong completeness for `{1, 3, 5, 7, 9, ...}`.
- `isSemicompleteSeq_add_mul_iff`, `isSemicompleteSeq_and_isArithmeticSeq_iff`,
  `isSemicompleteIntSeq_and_isArithmeticIntSeq_iff`: full elimination of all other initial-term
  and common-difference pairs `(a, d)` and classification of semicomplete arithmetic sequences over
  both `ℕ` and `ℤ`.

## Source correspondence

- `main.tex`, Section 1 (`Introduction`):
  - Lines 174–183, Eq. (1.0.2) (odd-integer square identity `∑_{n=1}^j (2n - 1) = j ^ 2`,
    odd-numerator fraction series, semicompleteness of odd positive integers, and failure of
    completeness at `2`): `sum_Icc_two_mul_sub_one`, `sum_Icc_two_mul_sub_one_div`,
    `fractionSeriesSum_odd`, `prefixSubsetSums_odd`, `isSemicompleteSeq_odd`,
    `not_isStronglyCompleteSeq_odd`.
  - Lines 185–188, Theorem 1.0.1 (``): `isSemicompleteSeq_and_isArithmeticSeq_iff`,
    `isSemicompleteIntSeq_and_isArithmeticIntSeq_iff`.
  - Line 202 (`{2, 3, 4, 5, 6, ...}` is semicomplete but not complete):
    `isSemicompleteSeq_add_two`, `not_isStronglyCompleteSeq_add_two`.
- `main.tex`, Section 2 (`Proof for Theorem 1.0.1`, ``):
  - Lines 231–251, Eqs. (2.0.1)–(2.0.3) (`j = 3` arithmetic series, consecutive positive integers,
    and `a = 1` / `b = 0` elimination): `isStronglyCompleteSeq_succ`,
    `isSemicompleteSeq_succ`, `isSemicompleteSeq_add_mul_iff`.
  - Lines 252–260, Eqs. (2.0.4)–(2.0.5) (semicompleteness of `{2, 3, 4, 5, ...}` via omitted sums
    `1` and `(∑_{i=0}^{j-1} (i + 2)) - 1`): `prefixSubsetSums_add_two`,
    `fractionSeriesSum_add_two`, `add_two_sum_sub_one_div_eq`,
    `not_exists_intCast_add_two_sum_sub_one_div`, `isSemicompleteSeq_add_two`.
  - Lines 262–263 (elimination of remaining `(a, d)` cases at `j = 3` and `j = 4`):
    `isSemicompleteSeq_add_mul_iff`, `isSemicompleteSeq_and_isArithmeticSeq_iff`,
    `isSemicompleteIntSeq_and_isArithmeticIntSeq_iff`.
-/

public section

namespace Papers.arxiv_2102_07083

open PaperLib

/-! ### 1. Arithmetic Sequences over `ℤ` and `ℕ` -/

/-- An integer sequence `u : ℕ → ℤ` is an *arithmetic sequence* if consecutive terms have a
constant difference `d : ℤ`. -/
def IsArithmeticIntSeq (u : ℕ → ℤ) : Prop :=
  ∃ d : ℤ, ∀ i : ℕ, u (i + 1) - u i = d

/-- Definitional equality for `IsArithmeticIntSeq`. -/
theorem isArithmeticIntSeq_def (u : ℕ → ℤ) :
    IsArithmeticIntSeq u = (∃ d : ℤ, ∀ i : ℕ, u (i + 1) - u i = d) := by
  rfl

/-- Constant-difference characterization of `IsArithmeticIntSeq`. -/
@[simp, grind =]
theorem isArithmeticIntSeq_iff {u : ℕ → ℤ} :
    IsArithmeticIntSeq u ↔ ∃ d : ℤ, ∀ i : ℕ, u (i + 1) - u i = d := by
  rfl

/-- Closed-form characterization of integer arithmetic sequences as `u i = a + i * d`. -/
theorem isArithmeticIntSeq_iff_exists_add_mul {u : ℕ → ℤ} :
    IsArithmeticIntSeq u ↔ ∃ a d : ℤ, ∀ i : ℕ, u i = a + (i : ℤ) * d := by
  rw [isArithmeticIntSeq_iff]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨u 0, d, fun i ↦ ?_⟩
    induction i with
    | zero => simp
    | succ i ih =>
      have hstep := hd i
      push_cast
      linarith
  · rintro ⟨a, d, hu⟩
    refine ⟨d, fun i ↦ ?_⟩
    rw [hu (i + 1), hu i]
    push_cast
    ring

/-- A natural-number sequence `u : ℕ → ℕ` is an *arithmetic sequence* if there exists a common
difference `d : ℕ` such that `u (i + 1) = u i + d` for every `i : ℕ`. -/
def IsArithmeticSeq (u : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∀ i : ℕ, u (i + 1) = u i + d

/-- Definitional equality for `IsArithmeticSeq`. -/
theorem isArithmeticSeq_def (u : ℕ → ℕ) :
    IsArithmeticSeq u = (∃ d : ℕ, ∀ i : ℕ, u (i + 1) = u i + d) := by
  rfl

/-- Constant-step characterization of `IsArithmeticSeq`. -/
@[simp, grind =]
theorem isArithmeticSeq_iff {u : ℕ → ℕ} :
    IsArithmeticSeq u ↔ ∃ d : ℕ, ∀ i : ℕ, u (i + 1) = u i + d := by
  rfl

/-- Closed-form characterization of natural-number arithmetic sequences as `u i = a + i * d`. -/
theorem isArithmeticSeq_iff_exists_add_mul {u : ℕ → ℕ} :
    IsArithmeticSeq u ↔ ∃ a d : ℕ, ∀ i : ℕ, u i = a + i * d := by
  rw [isArithmeticSeq_iff]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨u 0, d, fun i ↦ ?_⟩
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hd i, ih]
      ring
  · rintro ⟨a, d, hu⟩
    refine ⟨d, fun i ↦ ?_⟩
    rw [hu (i + 1), hu i]
    ring

/-- Casting a natural-number sequence `u : ℕ → ℕ` to `ℤ` yields an integer arithmetic sequence if
and only if `u` is a natural-number arithmetic sequence (a negative step `d < 0` would eventually
drive `u 0 + i * d` negative). -/
theorem isArithmeticIntSeq_natCast_iff {u : ℕ → ℕ} :
    IsArithmeticIntSeq (fun i ↦ (u i : ℤ)) ↔ IsArithmeticSeq u := by
  constructor
  · intro h
    obtain ⟨a, d, hu⟩ := isArithmeticIntSeq_iff_exists_add_mul.mp h
    have ha : a = (u 0 : ℤ) := by
      have h0 := hu 0
      simpa using h0.symm
    have hd_nonneg : 0 ≤ d := by
      by_contra hd_neg
      have hd_le : d ≤ -1 := by omega
      have hmul : ((u 0 + 1 : ℕ) : ℤ) * d ≤ ((u 0 + 1 : ℕ) : ℤ) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hd_le (by positivity)
      have hval := hu (u 0 + 1)
      have hnonneg : (0 : ℤ) ≤ (u (u 0 + 1) : ℤ) := Int.natCast_nonneg _
      push_cast at hmul hval
      omega
    refine isArithmeticSeq_iff.mpr ⟨d.toNat, fun i ↦ ?_⟩
    have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd_nonneg
    have hstep : (u (i + 1) : ℤ) = (u i : ℤ) + (d.toNat : ℤ) := by
      rw [hu (i + 1), hu i, hd_eq]
      push_cast
      ring
    exact_mod_cast hstep
  · rintro ⟨d, hd⟩
    refine isArithmeticIntSeq_iff.mpr ⟨(d : ℤ), fun i ↦ ?_⟩
    rw [hd i]
    push_cast
    ring

/-! ### 2. Prefix Subset-Sum Helpers and the Three Semicomplete Arithmetic Sequences -/

private lemma mem_prefixSubsetSums_zero_iff {u : ℕ → ℕ} {m : ℕ} :
    m ∈ Nat.prefixSubsetSums u 0 ↔ m = 0 := by
  rw [Nat.mem_prefixSubsetSums_iff]
  constructor
  · rintro ⟨F, hF, rfl⟩
    have hF0 : F = ∅ := Finset.subset_empty.mp (by simpa using hF)
    rw [hF0, Finset.sum_empty]
  · rintro rfl
    exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩

private lemma mem_prefixSubsetSums_succ_iff {u : ℕ → ℕ} {j m : ℕ} :
    m ∈ Nat.prefixSubsetSums u (j + 1) ↔
      m ∈ Nat.prefixSubsetSums u j ∨ ∃ m' ∈ Nat.prefixSubsetSums u j, m' + u j = m := by
  constructor
  · intro hm
    obtain ⟨F, hF, rfl⟩ := Nat.mem_prefixSubsetSums_iff.mp hm
    by_cases hj : j ∈ F
    · right
      refine ⟨∑ i ∈ F.erase j, u i, Nat.mem_prefixSubsetSums_iff.mpr ⟨F.erase j, ?_, rfl⟩,
        Finset.sum_erase_add F u hj⟩
      intro i hi
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have hlt : i < j + 1 := Finset.mem_range.mp (hF (Finset.mem_of_mem_erase hi))
      exact Finset.mem_range.mpr (by omega)
    · left
      refine Nat.mem_prefixSubsetSums_iff.mpr ⟨F, fun i hi ↦ ?_, rfl⟩
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      have hlt : i < j + 1 := Finset.mem_range.mp (hF hi)
      exact Finset.mem_range.mpr (by omega)
  · rintro (hm | ⟨m', hm', rfl⟩)
    · exact Nat.prefixSubsetSums_mono (Nat.le_succ j) hm
    · obtain ⟨F, hF, rfl⟩ := Nat.mem_prefixSubsetSums_iff.mp hm'
      have hj : j ∉ F := fun h ↦ (Finset.mem_range.mp (hF h)).ne rfl
      refine Nat.mem_prefixSubsetSums_iff.mpr ⟨insert j F, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiF
        · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
        · exact Finset.range_mono (Nat.le_succ j) (hF hiF)
      · rw [Finset.sum_insert hj, Nat.add_comm]

private lemma mem_prefixSubsetSums_one_iff {u : ℕ → ℕ} {m : ℕ} :
    m ∈ Nat.prefixSubsetSums u 1 ↔ m = 0 ∨ m = u 0 := by
  simp only [mem_prefixSubsetSums_succ_iff, mem_prefixSubsetSums_zero_iff, exists_eq_left,
    zero_add]
  tauto

private lemma mem_prefixSubsetSums_two_iff {u : ℕ → ℕ} {m : ℕ} :
    m ∈ Nat.prefixSubsetSums u 2 ↔ m = 0 ∨ m = u 0 ∨ m = u 1 ∨ m = u 0 + u 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_prefixSubsetSums_succ_iff]
  simp only [mem_prefixSubsetSums_one_iff]
  constructor
  · rintro ((rfl | rfl) | ⟨m', rfl | rfl, rfl⟩) <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨0, Or.inl rfl, by omega⟩
    · exact Or.inr ⟨u 0, Or.inr rfl, rfl⟩

private lemma mem_prefixSubsetSums_three_iff {u : ℕ → ℕ} {m : ℕ} :
    m ∈ Nat.prefixSubsetSums u 3 ↔
      m = 0 ∨ m = u 0 ∨ m = u 1 ∨ m = u 0 + u 1 ∨
        m = u 2 ∨ m = u 0 + u 2 ∨ m = u 1 + u 2 ∨ m = u 0 + u 1 + u 2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, mem_prefixSubsetSums_succ_iff]
  simp only [mem_prefixSubsetSums_two_iff]
  constructor
  · rintro ((rfl | rfl | rfl | rfl) | ⟨m', rfl | rfl | rfl | rfl, rfl⟩) <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr ⟨0, Or.inl rfl, by omega⟩
    · exact Or.inr ⟨u 0, Or.inr (Or.inl rfl), rfl⟩
    · exact Or.inr ⟨u 1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact Or.inr ⟨u 0 + u 1, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

/-- The sequence of consecutive positive integers `{1, 2, 3, 4, 5, ...}` (`i ↦ i + 1`) is strongly
complete. -/
theorem isStronglyCompleteSeq_succ : Nat.IsStronglyCompleteSeq (fun i ↦ i + 1) :=
  Nat.isStronglyCompleteSeq_of_le_two_mul rfl (fun _ _ h ↦ Nat.add_le_add_right h 1)
    (fun _ ↦ by omega)

/-- The sequence of consecutive positive integers `{1, 2, 3, 4, 5, ...}` (`i ↦ i + 1`) is
semicomplete. -/
theorem isSemicompleteSeq_succ : IsSemicompleteSeq (fun i ↦ i + 1) :=
  IsStronglyCompleteSeq.isSemicompleteSeq isStronglyCompleteSeq_succ
    (fun _ _ h ↦ Nat.add_lt_add_right h 1) (fun _ ↦ by omega)

private lemma two_mul_sum_range_add_two (j : ℕ) :
    2 * ∑ i ∈ Finset.range j, (i + 2) = j * (j + 3) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private lemma sum_range_add_two (j : ℕ) :
    ∑ i ∈ Finset.range j, (i + 2) = j * (j + 3) / 2 := by
  have h := two_mul_sum_range_add_two j
  omega

/-- For `j ≥ 2`, the prefix subset sums of `{2, 3, 4, 5, ...}` (`i ↦ i + 2`) on `{0, ..., j - 1}`
consist of every natural number up to `j * (j + 3) / 2` except `1` and `j * (j + 3) / 2 - 1`. -/
theorem prefixSubsetSums_add_two {j : ℕ} (hj : 2 ≤ j) :
    Nat.prefixSubsetSums (fun i ↦ i + 2) j =
      Set.Iic (j * (j + 3) / 2) \ {1, j * (j + 3) / 2 - 1} := by
  induction j, hj using Nat.le_induction with
  | base =>
    ext m
    rw [mem_prefixSubsetSums_two_iff]
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    omega
  | succ j hj ih =>
    have hstep : (j + 1) * (j + 1 + 3) / 2 = j * (j + 3) / 2 + (j + 2) := by
      rw [← sum_range_add_two (j + 1), ← sum_range_add_two j, Finset.sum_range_succ]
    have hbound :
        (j = 2 ∧ j * (j + 3) / 2 = 5) ∨ (3 ≤ j ∧ j + 5 ≤ j * (j + 3) / 2) := by
      rcases eq_or_lt_of_le hj with rfl | hj3
      · left
        exact ⟨rfl, by decide⟩
      · right
        have h2 := two_mul_sum_range_add_two j
        have hsum := sum_range_add_two j
        have hmul : 3 * (j + 3) ≤ j * (j + 3) := Nat.mul_le_mul_right (j + 3) hj3
        omega
    ext m
    simp only [mem_prefixSubsetSums_succ_iff, ih, Set.mem_sdiff, Set.mem_Iic, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨m', ⟨h1, h2, h3⟩, rfl⟩) <;> omega
    · rintro ⟨h1, h2, h3⟩
      by_cases hm : m ≤ j * (j + 3) / 2 ∧ m ≠ j * (j + 3) / 2 - 1
      · exact Or.inl ⟨hm.1, h2, hm.2⟩
      · exact Or.inr ⟨m - (j + 2), by omega, by omega⟩

/-- For `j > 0`, the rational fraction-series sum of `{2, 3, 4, 5, ...}` (`i ↦ i + 2`) of length
`j` equals `(j + 3) / 2`. -/
theorem fractionSeriesSum_add_two {j : ℕ} (hj : 0 < j) :
    fractionSeriesSum (fun i ↦ i + 2) j = ((j : ℚ) + 3) / 2 := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hsum : (2 : ℚ) * ∑ i ∈ Finset.range j, ((i + 2 : ℕ) : ℚ) = (j : ℚ) * ((j : ℚ) + 3) := by
    exact_mod_cast two_mul_sum_range_add_two j
  rw [fractionSeriesSum_eq_sum_div]
  field_simp [hj0]
  linarith

/-- For `j > 0`, dividing the omitted prefix sum `(∑_{i=0}^{j-1} (i + 2)) - 1` by `j` yields
`j / 2 - 1 / j + 3 / 2`. -/
theorem add_two_sum_sub_one_div_eq {j : ℕ} (hj : 0 < j) :
    ((∑ i ∈ Finset.range j, ((i + 2 : ℕ) : ℚ)) - 1) / (j : ℚ) =
      (j : ℚ) / 2 - 1 / (j : ℚ) + 3 / 2 := by
  rw [sub_div, ← fractionSeriesSum_eq_sum_div, fractionSeriesSum_add_two hj]
  ring

/-- For `j > 2`, the rational number `((∑_{i=0}^{j-1} (i + 2)) - 1) / j` is never an integer. -/
theorem not_exists_intCast_add_two_sum_sub_one_div {j : ℕ} (hj : 2 < j) :
    ¬ ∃ m : ℤ, ((∑ i ∈ Finset.range j, ((i + 2 : ℕ) : ℚ)) - 1) / (j : ℚ) = (m : ℚ) := by
  rintro ⟨m, hm⟩
  rw [add_two_sum_sub_one_div_eq (by omega)] at hm
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : (((j : ℤ) + 3 - 2 * m : ℤ) : ℚ) * (j : ℚ) = 2 := by
    push_cast
    field_simp [hj0] at hm ⊢
    linarith
  have hz : ((j : ℤ) + 3 - 2 * m) * (j : ℤ) = 2 := by
    exact_mod_cast hq
  set r : ℤ := (j : ℤ) + 3 - 2 * m
  rcases le_or_gt r 0 with hr | hr
  · have hle : r * (j : ℤ) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hr (by omega)
    omega
  · have hge : 1 * (j : ℤ) ≤ r * (j : ℤ) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- The shifted consecutive integer sequence `{2, 3, 4, 5, 6, ...}` (`i ↦ i + 2`) is semicomplete.
-/
theorem isSemicompleteSeq_add_two : IsSemicompleteSeq (fun i ↦ i + 2) := by
  rw [isSemicompleteSeq_iff_prefixSubsetSums]
  refine ⟨fun _ _ h ↦ Nat.add_lt_add_right h 2, fun _ ↦ by omega, fun j hj k hk0 hk ↦ ?_⟩
  rw [prefixSubsetSums_add_two (by omega)]
  simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsum := sum_range_add_two j
  have hkj_le : k * j ≤ j * (j + 3) / 2 := by
    calc
      k * j ≤ (∑ i ∈ Finset.range j, (i + 2)) / j * j := Nat.mul_le_mul_right j hk.le
      _ ≤ ∑ i ∈ Finset.range j, (i + 2) := Nat.div_mul_le_self _ j
      _ = j * (j + 3) / 2 := hsum
  have hkj_ne_one : k * j ≠ 1 := by
    have h3 : 1 * 3 ≤ k * j := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨hkj_le, not_or.mpr ⟨hkj_ne_one, fun hkj_eq ↦ ?_⟩⟩
  apply not_exists_intCast_add_two_sum_sub_one_div hj
  refine ⟨(k : ℤ), ?_⟩
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hge1 : 1 ≤ ∑ i ∈ Finset.range j, (i + 2) := by
    have h2 := two_mul_sum_range_add_two j
    have hmul : 3 * 6 ≤ j * (j + 3) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hnat : ∑ i ∈ Finset.range j, (i + 2) - 1 = k * j := by omega
  have hrat : (∑ i ∈ Finset.range j, ((i + 2 : ℕ) : ℚ)) - 1 = (k : ℚ) * (j : ℚ) := by
    have hcast : ((∑ i ∈ Finset.range j, (i + 2) - 1 : ℕ) : ℚ) = ((k * j : ℕ) : ℚ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_sub hge1, Nat.cast_sum, Nat.cast_one, Nat.cast_mul] at hcast
    exact hcast
  rw [hrat, mul_div_cancel_right₀ _ hj0, Int.cast_natCast]

/-- The shifted consecutive integer sequence `{2, 3, 4, 5, 6, ...}` (`i ↦ i + 2`) is not strongly
complete, since `1` cannot be represented as a subset sum. -/
theorem not_isStronglyCompleteSeq_add_two : ¬ Nat.IsStronglyCompleteSeq (fun i ↦ i + 2) := by
  intro h
  exact Nat.not_mem_subsetSums_of_gt_sum_range (a := fun i ↦ i + 2) (j := 0)
    (fun _ _ hle ↦ Nat.add_le_add_right hle 2) (by simp) (Nat.isStronglyCompleteSeq_iff.mp h _)

private lemma sum_range_odd (j : ℕ) : ∑ i ∈ Finset.range j, (2 * i + 1) = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Sum of the first `j` positive odd integers indexed over `1, ..., j`:
`∑ n ∈ Finset.Icc 1 j, (2 * n - 1) = j ^ 2`. -/
theorem sum_Icc_two_mul_sub_one (j : ℕ) : ∑ n ∈ Finset.Icc 1 j, (2 * n - 1) = j ^ 2 := by
  rw [← sum_range_odd]
  refine (Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    omega

/-- For `j > 0`, dividing the 1-indexed odd-integer sum by `j` yields
`∑ n ∈ Finset.Icc 1 j, (2 * n - 1) / j = j`. -/
theorem sum_Icc_two_mul_sub_one_div {j : ℕ} (hj : 0 < j) :
    ∑ n ∈ Finset.Icc 1 j, ((2 * n - 1 : ℕ) : ℚ) / (j : ℚ) = j := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [show (∑ n ∈ Finset.Icc 1 j, ((2 * n - 1 : ℕ) : ℚ) / (j : ℚ)) =
      (∑ n ∈ Finset.Icc 1 j, ((2 * n - 1 : ℕ) : ℚ)) / (j : ℚ) by
    simp only [div_eq_mul_inv, Finset.sum_mul]]
  rw [← Nat.cast_sum, sum_Icc_two_mul_sub_one, Nat.cast_pow, sq, mul_div_cancel_right₀ _ hj0]

/-- For `j > 0`, the rational fraction-series sum of the positive odd integers `{1, 3, 5, 7, ...}`
(`i ↦ 2 * i + 1`) of length `j` equals `j`. -/
theorem fractionSeriesSum_odd {j : ℕ} (hj : 0 < j) :
    fractionSeriesSum (fun i ↦ 2 * i + 1) j = j := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [fractionSeriesSum_eq_sum_div, ← Nat.cast_sum, sum_range_odd, Nat.cast_pow, sq,
    mul_div_cancel_right₀ _ hj0]

/-- For `j > 2`, the prefix subset sums of `{1, 3, 5, 7, ...}` (`i ↦ 2 * i + 1`) on
`{0, ..., j - 1}` consist of every natural number up to `j ^ 2` except `2` and `j ^ 2 - 2`. -/
theorem prefixSubsetSums_odd {j : ℕ} (hj : 2 < j) :
    Nat.prefixSubsetSums (fun i ↦ 2 * i + 1) j = Set.Iic (j ^ 2) \ {2, j ^ 2 - 2} := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h3 : (3 : ℕ) ^ 2 = 9 := rfl
    ext m
    rw [mem_prefixSubsetSums_three_iff, h3]
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    omega
  | succ j hj ih =>
    have hstep : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
    have hbound : (j = 3 ∧ j ^ 2 = 9) ∨ (4 ≤ j ∧ 2 * j + 8 ≤ j ^ 2) := by
      rcases eq_or_lt_of_le hj with rfl | hj4
      · left
        exact ⟨rfl, by decide⟩
      · right
        have hmul : 4 * j ≤ j * j := Nat.mul_le_mul_right j hj4
        have hsq : j * j = j ^ 2 := (sq j).symm
        omega
    ext m
    simp only [mem_prefixSubsetSums_succ_iff, ih, Set.mem_sdiff, Set.mem_Iic, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨m', ⟨h1, h2, h3⟩, rfl⟩) <;> omega
    · rintro ⟨h1, h2, h3⟩
      by_cases hm : m ≤ j ^ 2 ∧ m ≠ j ^ 2 - 2
      · exact Or.inl ⟨hm.1, h2, hm.2⟩
      · exact Or.inr ⟨m - (2 * j + 1), by omega, by omega⟩

/-- The sequence of positive odd integers `{1, 3, 5, 7, 9, ...}` (`i ↦ 2 * i + 1`) is
semicomplete. -/
theorem isSemicompleteSeq_odd : IsSemicompleteSeq (fun i ↦ 2 * i + 1) := by
  rw [isSemicompleteSeq_iff_prefixSubsetSums]
  refine ⟨fun _ _ h ↦ by dsimp only; omega, fun _ ↦ by omega, fun j hj k hk0 hk ↦ ?_⟩
  rw [sum_range_odd, sq, Nat.mul_div_cancel _ (by omega)] at hk
  rw [prefixSubsetSums_odd hj]
  simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hkj_upper : k * j ≤ (j - 1) * j := Nat.mul_le_mul_right j (by omega)
  have hsub : (j - 1) * j + j = j ^ 2 := by
    calc
      (j - 1) * j + j = (j - 1 + 1) * j := by ring
      _ = j * j := by rw [Nat.sub_add_cancel (by omega)]
      _ = j ^ 2 := (sq j).symm
  have hkj_lower : 1 * 3 ≤ k * j := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The sequence of positive odd integers `{1, 3, 5, 7, 9, ...}` (`i ↦ 2 * i + 1`) is not strongly
complete, since `2` cannot be represented as a sum of distinct positive odd integers. -/
theorem not_isStronglyCompleteSeq_odd : ¬ Nat.IsStronglyCompleteSeq (fun i ↦ 2 * i + 1) := by
  intro h
  exact Nat.not_mem_subsetSums_of_gt_sum_range (a := fun i ↦ 2 * i + 1) (j := 1)
    (fun _ _ hle ↦ by dsimp only; omega) (by simp) (Nat.isStronglyCompleteSeq_iff.mp h _)

/-! ### 3. Elimination of Other `(a, d)` Pairs and Classification Theorem -/

private lemma sum_range_three_add_mul_div (a d : ℕ) :
    (∑ i ∈ Finset.range 3, (a + i * d)) / 3 = a + d := by
  have hsum : ∑ i ∈ Finset.range 3, (a + i * d) = 3 * (a + d) := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum, Nat.mul_div_right _ (by omega)]

private lemma not_isSemicompleteSeq_add_mul_of_three {a d k : ℕ} (hk0 : 0 < k) (hk : k < a + d)
    (hnot : k * 3 ∉ Nat.prefixSubsetSums (fun i ↦ a + i * d) 3) :
    ¬ IsSemicompleteSeq (fun i ↦ a + i * d) := by
  refine not_isSemicompleteSeq_of_notMem_prefixSubsetSums (j := 3) (k := k) (by omega) hk0 ?_ hnot
  rwa [sum_range_three_add_mul_div]

private lemma not_isSemicompleteSeq_three_add_three_mul :
    ¬ IsSemicompleteSeq (fun i ↦ 3 + i * 3) := by
  refine not_isSemicompleteSeq_of_notMem_prefixSubsetSums (j := 4) (k := 1) (by omega) (by omega)
    (by decide) ?_
  rw [Nat.mem_prefixSubsetSums_iff]
  rintro ⟨F, _, hF⟩
  have hdiv : ∑ i ∈ F, (3 + i * 3) = 3 * ∑ i ∈ F, (1 + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  omega

/-- Parameter classification of semicomplete affine sequences `i ↦ a + i * d` over `ℕ`: the sequence
is semicomplete if and only if `(a, d)` is `(1, 2)`, `(2, 1)`, or `(1, 1)`. -/
theorem isSemicompleteSeq_add_mul_iff {a d : ℕ} :
    IsSemicompleteSeq (fun i ↦ a + i * d) ↔
      (a = 1 ∧ d = 2) ∨ (a = 2 ∧ d = 1) ∨ (a = 1 ∧ d = 1) := by
  constructor
  · intro h
    rcases eq_or_ne a 0 with rfl | ha0
    · exfalso
      have hpos := h.pos 0
      omega
    rcases eq_or_ne d 0 with rfl | hd0
    · exfalso
      exact not_isSemicompleteSeq_const a (h.congr fun i ↦ by simp)
    by_cases hvalid : (a = 1 ∧ d = 2) ∨ (a = 2 ∧ d = 1) ∨ (a = 1 ∧ d = 1)
    · exact hvalid
    exfalso
    rcases eq_or_ne a 3 with rfl | ha3
    · rcases eq_or_ne d 3 with rfl | hd3
      · exact not_isSemicompleteSeq_three_add_three_mul h
      · refine not_isSemicompleteSeq_add_mul_of_three (a := 3) (d := d) (k := 2)
          (by omega) (by omega) ?_ h
        rw [mem_prefixSubsetSums_three_iff]
        omega
    · refine not_isSemicompleteSeq_add_mul_of_three (a := a) (d := d) (k := 1)
        (by omega) (by omega) ?_ h
      rw [mem_prefixSubsetSums_three_iff]
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isSemicompleteSeq_odd.congr fun i ↦ by ring
    · exact isSemicompleteSeq_add_two.congr fun i ↦ by ring
    · exact isSemicompleteSeq_succ.congr fun i ↦ by ring

/-- Classification of semicomplete arithmetic sequences of natural numbers: a sequence `u : ℕ → ℕ`
is both semicomplete and arithmetic if and only if it is `{1, 3, 5, 7, 9, ...}`,
`{2, 3, 4, 5, 6, ...}`, or `{1, 2, 3, 4, 5, ...}`. -/
theorem isSemicompleteSeq_and_isArithmeticSeq_iff {u : ℕ → ℕ} :
    (IsSemicompleteSeq u ∧ IsArithmeticSeq u) ↔
      u = (fun i ↦ 2 * i + 1) ∨ u = (fun i ↦ i + 2) ∨ u = (fun i ↦ i + 1) := by
  constructor
  · rintro ⟨hsemi, harith⟩
    obtain ⟨a, d, hu⟩ := isArithmeticSeq_iff_exists_add_mul.mp harith
    have hsemi' : IsSemicompleteSeq (fun i ↦ a + i * d) := hsemi.congr hu
    rcases isSemicompleteSeq_add_mul_iff.mp hsemi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (funext fun i ↦ by rw [hu i]; ring)
    · exact Or.inr (Or.inl (funext fun i ↦ by rw [hu i]; ring))
    · exact Or.inr (Or.inr (funext fun i ↦ by rw [hu i]; ring))
  · rintro (rfl | rfl | rfl)
    · exact ⟨isSemicompleteSeq_odd, isArithmeticSeq_iff.mpr ⟨2, fun i ↦ by ring⟩⟩
    · exact ⟨isSemicompleteSeq_add_two, isArithmeticSeq_iff.mpr ⟨1, fun i ↦ by ring⟩⟩
    · exact ⟨isSemicompleteSeq_succ, isArithmeticSeq_iff.mpr ⟨1, fun i ↦ by ring⟩⟩

/-- Classification of semicomplete arithmetic sequences of integers: a sequence `u : ℕ → ℤ` is both
semicomplete and arithmetic if and only if it is `{1, 3, 5, 7, 9, ...}`, `{2, 3, 4, 5, 6, ...}`, or
`{1, 2, 3, 4, 5, ...}`. -/
theorem isSemicompleteIntSeq_and_isArithmeticIntSeq_iff {u : ℕ → ℤ} :
    (IsSemicompleteIntSeq u ∧ IsArithmeticIntSeq u) ↔
      u = (fun i : ℕ ↦ 2 * (i : ℤ) + 1) ∨
        u = (fun i : ℕ ↦ (i : ℤ) + 2) ∨
        u = (fun i : ℕ ↦ (i : ℤ) + 1) := by
  constructor
  · rintro ⟨hsemi, harith⟩
    let v : ℕ → ℕ := fun i ↦ (u i).toNat
    have hu_eq : u = fun i ↦ (v i : ℤ) := funext hsemi.eq_natCast_toNat
    have hv_semi : IsSemicompleteSeq v := hsemi.toNat_isSemicompleteSeq
    have hv_arith : IsArithmeticSeq v :=
      isArithmeticIntSeq_natCast_iff.mp (hu_eq ▸ harith)
    rcases isSemicompleteSeq_and_isArithmeticSeq_iff.mp ⟨hv_semi, hv_arith⟩ with
      hv | hv | hv
    · refine Or.inl (funext fun i ↦ ?_)
      rw [congrFun hu_eq i, congrFun hv i]
      push_cast
      rfl
    · refine Or.inr (Or.inl (funext fun i ↦ ?_))
      rw [congrFun hu_eq i, congrFun hv i]
      push_cast
      rfl
    · refine Or.inr (Or.inr (funext fun i ↦ ?_))
      rw [congrFun hu_eq i, congrFun hv i]
      push_cast
      rfl
  · rintro (rfl | rfl | rfl)
    · have hcast : (fun i : ℕ ↦ 2 * (i : ℤ) + 1) = fun i : ℕ ↦ ((2 * i + 1 : ℕ) : ℤ) :=
        funext fun i ↦ by push_cast; rfl
      refine ⟨hcast ▸ isSemicompleteIntSeq_natCast_iff.mpr isSemicompleteSeq_odd,
        isArithmeticIntSeq_iff.mpr ⟨2, fun i ↦ by push_cast; ring⟩⟩
    · have hcast : (fun i : ℕ ↦ (i : ℤ) + 2) = fun i : ℕ ↦ ((i + 2 : ℕ) : ℤ) :=
        funext fun i ↦ by push_cast; rfl
      refine ⟨hcast ▸ isSemicompleteIntSeq_natCast_iff.mpr isSemicompleteSeq_add_two,
        isArithmeticIntSeq_iff.mpr ⟨1, fun i ↦ by push_cast; ring⟩⟩
    · have hcast : (fun i : ℕ ↦ (i : ℤ) + 1) = fun i : ℕ ↦ ((i + 1 : ℕ) : ℤ) :=
        funext fun i ↦ by push_cast; rfl
      refine ⟨hcast ▸ isSemicompleteIntSeq_natCast_iff.mpr isSemicompleteSeq_succ,
        isArithmeticIntSeq_iff.mpr ⟨1, fun i ↦ by push_cast; ring⟩⟩

end Papers.arxiv_2102_07083

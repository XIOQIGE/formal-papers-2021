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

public import Papers.arxiv_2102_07083.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# API for Semicomplete Sequences (`arXiv:2102.07083v1`)

Equivalent characterizations, clearing-denominators prefix-subset-sum bridges, floor lower bounds,
Brown strong-completeness bridge, and positive/negative witnesses for semicomplete sequences from
Section 1 of Zachary Hoelscher, *Semicomplete Arithmetic Sequences, Division of Hypercubes, and
the Pell Constant* (`arXiv:2102.07083v1`).

## Main declarations

- Image-subset characterizations: `isSemicompleteIntSeq_iff_finset_image`,
  `isSemicompleteSeq_iff_finset_image`.
- Clearing-denominators prefix-subset-sum characterizations:
  `isSemicompleteSeq_iff_prefixSubsetSums`, `isSemicompleteSeq_iff_prefixSubsetSums_all`,
  `IsSemicompleteSeq.mem_prefixSubsetSums`, `not_isSemicompleteSeq_of_notMem_prefixSubsetSums`.
- Non-vacuity floor lower bounds: `two_le_sum_range_div_of_strictMono_pos`,
  `two_le_floor_fractionSeriesSum_of_strictMono_pos`,
  `two_le_floor_intFractionSeriesSum_of_strictMono_pos`.
- Brown strong-completeness bridge: `isStronglyCompleteSeq_iff_forall_pos`,
  `IsStronglyCompleteSeq.isSemicompleteSeq`.
- Witnesses: `isSemicompleteSeq_two_pow`, `not_isSemicompleteSeq_const`,
  `not_isSemicompleteSeq_two_mul_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2102_07083

open PaperLib

/-! ### 1. Equivalent Image-Subset Formulations -/

private theorem exists_subset_range_sum_iff_exists_subset_image_sum {α : Type*} [DecidableEq α]
    {u : ℕ → α} (hinj : Function.Injective u) (f : α → ℚ) (j : ℕ) (q : ℚ) :
    (∃ F ⊆ Finset.range j, ∑ i ∈ F, f (u i) = q) ↔
      ∃ S ⊆ (Finset.range j).image u, ∑ a ∈ S, f a = q := by
  constructor
  · rintro ⟨F, hF, hsum⟩
    refine ⟨F.image u, Finset.image_subset_image hF, ?_⟩
    rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
    exact hsum
  · rintro ⟨S, hS, hsum⟩
    refine ⟨(Finset.range j).filter (fun i ↦ u i ∈ S), Finset.filter_subset _ _, ?_⟩
    have himg : ((Finset.range j).filter (fun i ↦ u i ∈ S)).image u = S := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hi⟩, rfl⟩
        exact hi
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS ha)
        exact ⟨i, ⟨hi, ha⟩, rfl⟩
    rw [← Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy), himg]
    exact hsum

/-- An integer sequence `u : ℕ → ℤ` is semicomplete if and only if it is strictly increasing,
positive, and every integer `0 < k < ⌊intFractionSeriesSum u j⌋` (`j > 2`) is a sum of fractions
`a / j` over a subset `S ⊆ {u 0, ..., u (j - 1)}` of distinct coefficients. -/
theorem isSemicompleteIntSeq_iff_finset_image {u : ℕ → ℤ} :
    IsSemicompleteIntSeq u ↔
      StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → (k : ℤ) < ⌊intFractionSeriesSum u j⌋ →
          ∃ S ⊆ (Finset.range j).image u, ∑ a ∈ S, (a : ℚ) / (j : ℚ) = (k : ℚ) := by
  rw [isSemicompleteIntSeq_iff]
  refine and_congr_right fun hmono ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun k ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact exists_subset_range_sum_iff_exists_subset_image_sum hmono.injective
    (fun a : ℤ ↦ (a : ℚ) / (j : ℚ)) j (k : ℚ)

/-- A natural-number sequence `u : ℕ → ℕ` is semicomplete if and only if it is strictly increasing,
positive, and every integer `0 < k < ⌊fractionSeriesSum u j⌋₊` (`j > 2`) is a sum of fractions
`a / j` over a subset `S ⊆ {u 0, ..., u (j - 1)}` of distinct coefficients. -/
theorem isSemicompleteSeq_iff_finset_image {u : ℕ → ℕ} :
    IsSemicompleteSeq u ↔
      StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → k < ⌊fractionSeriesSum u j⌋₊ →
          ∃ S ⊆ (Finset.range j).image u, ∑ a ∈ S, (a : ℚ) / (j : ℚ) = (k : ℚ) := by
  rw [isSemicompleteSeq_iff]
  refine and_congr_right fun hmono ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun k ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact exists_subset_range_sum_iff_exists_subset_image_sum hmono.injective
    (fun a : ℕ ↦ (a : ℚ) / (j : ℚ)) j (k : ℚ)

/-! ### 2. Clearing-Denominators Prefix-Subset-Sum Characterizations -/

private theorem sum_div_eq_natCast_iff {u : ℕ → ℕ} {F : Finset ℕ} {j k : ℕ} (hj : 0 < j) :
    ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ) ↔ ∑ i ∈ F, u i = k * j := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [show (∑ i ∈ F, (u i : ℚ) / (j : ℚ)) = (∑ i ∈ F, (u i : ℚ)) / (j : ℚ) by
      simp only [div_eq_mul_inv, Finset.sum_mul],
    div_eq_iff hj0, ← Nat.cast_sum, ← Nat.cast_mul, Nat.cast_inj]

/-- Clearing denominators characterizes `IsSemicompleteSeq u` via prefix subset sums: for every
`j > 2` and `0 < k < (∑ i ∈ Finset.range j, u i) / j`, the multiple `k * j` lies in
`Nat.prefixSubsetSums u j`. -/
theorem isSemicompleteSeq_iff_prefixSubsetSums {u : ℕ → ℕ} :
    IsSemicompleteSeq u ↔
      StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → k < (∑ i ∈ Finset.range j, u i) / j →
          k * j ∈ Nat.prefixSubsetSums u j := by
  rw [isSemicompleteSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦
    forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [floor_fractionSeriesSum_eq_div, Nat.mem_prefixSubsetSums_iff]
  refine imp_congr_right fun _ ↦ exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  exact sum_div_eq_natCast_iff (by omega)

/-- Variant of `isSemicompleteSeq_iff_prefixSubsetSums` quantifying over all `k : ℕ` (including
`k = 0`, which is automatically realized by the empty subset sum). -/
theorem isSemicompleteSeq_iff_prefixSubsetSums_all {u : ℕ → ℕ} :
    IsSemicompleteSeq u ↔
      StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, k < (∑ i ∈ Finset.range j, u i) / j →
          k * j ∈ Nat.prefixSubsetSums u j := by
  rw [isSemicompleteSeq_iff_prefixSubsetSums]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using Nat.zero_mem_prefixSubsetSums u j
    · exact h k hk0 hk
  · intro h k _ hk
    exact h k hk

/-- Extracting a prefix-subset-sum membership witness from a semicomplete sequence. -/
theorem IsSemicompleteSeq.mem_prefixSubsetSums {u : ℕ → ℕ} (h : IsSemicompleteSeq u) {j : ℕ}
    (hj : 2 < j) {k : ℕ} (hk0 : 0 < k) (hk : k < (∑ i ∈ Finset.range j, u i) / j) :
    k * j ∈ Nat.prefixSubsetSums u j :=
  (isSemicompleteSeq_iff_prefixSubsetSums.mp h).2.2 j hj k hk0 hk

/-- Refuting semicompleteness from a single missing multiple `k * j ∉ Nat.prefixSubsetSums u j`. -/
theorem not_isSemicompleteSeq_of_notMem_prefixSubsetSums {u : ℕ → ℕ} {j k : ℕ} (hj : 2 < j)
    (hk0 : 0 < k) (hk : k < (∑ i ∈ Finset.range j, u i) / j)
    (hnot : k * j ∉ Nat.prefixSubsetSums u j) : ¬ IsSemicompleteSeq u :=
  fun h ↦ hnot (h.mem_prefixSubsetSums hj hk0 hk)

/-! ### 3. Non-Vacuity Floor Lower Bounds -/

private theorem succ_le_of_strictMono_pos {u : ℕ → ℕ} (hmono : StrictMono u)
    (hpos : ∀ i : ℕ, 0 < u i) (i : ℕ) : i + 1 ≤ u i := by
  induction i with
  | zero => exact hpos 0
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono (Nat.lt_succ_self n)))

private theorem two_mul_sum_range_succ (j : ℕ) :
    2 * ∑ i ∈ Finset.range j, (i + 1) = j * (j + 1) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- For any strictly increasing positive sequence `u : ℕ → ℕ` and any `j > 2`, the integer floor
`(∑ i ∈ Finset.range j, u i) / j` is at least `2`. -/
theorem two_le_sum_range_div_of_strictMono_pos {u : ℕ → ℕ} (hmono : StrictMono u)
    (hpos : ∀ i : ℕ, 0 < u i) {j : ℕ} (hj : 2 < j) :
    2 ≤ (∑ i ∈ Finset.range j, u i) / j := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hsum_le : ∑ i ∈ Finset.range j, (i + 1) ≤ ∑ i ∈ Finset.range j, u i :=
    Finset.sum_le_sum fun i _ ↦ succ_le_of_strictMono_pos hmono hpos i
  have h2 := two_mul_sum_range_succ j
  have hmul : 4 * j ≤ j * (j + 1) := by
    rw [mul_comm 4 j]
    exact Nat.mul_le_mul_left j (by omega)
  omega

/-- For any strictly increasing positive sequence `u : ℕ → ℕ` and any `j > 2`, the natural floor
`⌊fractionSeriesSum u j⌋₊` is at least `2`, ensuring the target range `0 < k < ⌊G⌋₊` is nonempty. -/
theorem two_le_floor_fractionSeriesSum_of_strictMono_pos {u : ℕ → ℕ} (hmono : StrictMono u)
    (hpos : ∀ i : ℕ, 0 < u i) {j : ℕ} (hj : 2 < j) :
    2 ≤ ⌊fractionSeriesSum u j⌋₊ := by
  rw [floor_fractionSeriesSum_eq_div]
  exact two_le_sum_range_div_of_strictMono_pos hmono hpos hj

/-- For any strictly increasing positive integer sequence `u : ℕ → ℤ` and any `j > 2`, the integer
floor `⌊intFractionSeriesSum u j⌋` is at least `2`. -/
theorem two_le_floor_intFractionSeriesSum_of_strictMono_pos {u : ℕ → ℤ} (hmono : StrictMono u)
    (hpos : ∀ i : ℕ, 0 < u i) {j : ℕ} (hj : 2 < j) :
    (2 : ℤ) ≤ ⌊intFractionSeriesSum u j⌋ := by
  let v : ℕ → ℕ := fun i ↦ (u i).toNat
  have hv_cast : ∀ i, u i = (v i : ℤ) := fun i ↦ (Int.toNat_of_nonneg (hpos i).le).symm
  have hv_mono : StrictMono v := fun a b hab ↦ by
    have hlt := hmono hab
    rw [hv_cast a, hv_cast b, Int.ofNat_lt] at hlt
    exact hlt
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    have h := hpos i
    rw [hv_cast i, Int.natCast_pos] at h
    exact h
  have hsum : intFractionSeriesSum u j = fractionSeriesSum v j := by
    rw [intFractionSeriesSum_congr fun i _ ↦ hv_cast i, intFractionSeriesSum_natCast]
  rw [hsum, ← Int.natCast_floor_eq_floor (fractionSeriesSum_nonneg v j)]
  exact Int.ofNat_le.mpr (two_le_floor_fractionSeriesSum_of_strictMono_pos hv_mono hv_pos hj)

/-! ### 4. Bridge From Brown Strong Completeness -/

/-- A sequence `u : ℕ → ℕ` is strongly complete (every natural number is a finite subset sum) if
and only if every positive natural number is a finite subset sum of `u`. -/
theorem isStronglyCompleteSeq_iff_forall_pos {u : ℕ → ℕ} :
    Nat.IsStronglyCompleteSeq u ↔ ∀ n : ℕ, 0 < n → n ∈ Nat.subsetSums u := by
  rw [Nat.isStronglyCompleteSeq_iff]
  constructor
  · intro h n _
    exact h n
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_mem_subsetSums u
    · exact h n hn

/-- Every strictly increasing, positive, strongly complete sequence is semicomplete. -/
theorem IsStronglyCompleteSeq.isSemicompleteSeq {u : ℕ → ℕ} (h : Nat.IsStronglyCompleteSeq u)
    (hmono : StrictMono u) (hpos : ∀ i : ℕ, 0 < u i) : IsSemicompleteSeq u := by
  rw [isSemicompleteSeq_iff_prefixSubsetSums]
  refine ⟨hmono, hpos, fun j _ k _ hk ↦ ?_⟩
  have hbrown := (Nat.isStronglyCompleteSeq_iff_brown_of_exists_pos hmono.monotone ⟨0, hpos 0⟩).mp h
  have hsub := Nat.Iic_sum_range_subset_prefixSubsetSums (a := u) (N := j) fun i _ ↦ hbrown i
  exact hsub (Set.mem_Iic.mpr (le_trans (Nat.mul_le_mul_right j hk.le) (Nat.div_mul_le_self _ j)))

/-! ### 5. Positive and Negative Witnesses -/

/-- Positive non-vacuity witness: the powers of two `i ↦ 2 ^ i` form a semicomplete sequence. -/
theorem isSemicompleteSeq_two_pow : IsSemicompleteSeq (fun i : ℕ ↦ 2 ^ i) :=
  IsStronglyCompleteSeq.isSemicompleteSeq Nat.isStronglyCompleteSeq_two_pow
    (fun _ _ h ↦ Nat.pow_lt_pow_right (by omega) h) (fun i ↦ Nat.two_pow_pos i)

/-- Negative witness: no constant sequence `i ↦ c` is semicomplete. -/
theorem not_isSemicompleteSeq_const (c : ℕ) : ¬ IsSemicompleteSeq (fun _ ↦ c) :=
  fun h ↦ Nat.lt_irrefl c (h.strictMono (Nat.zero_lt_one))

/-- Negative witness: the positive even integers `i ↦ 2 * (i + 1)` are not semicomplete. -/
theorem not_isSemicompleteSeq_two_mul_succ : ¬ IsSemicompleteSeq (fun i ↦ 2 * (i + 1)) := by
  refine not_isSemicompleteSeq_of_notMem_prefixSubsetSums (j := 3) (k := 1)
    (by omega) (by omega) (by decide) ?_
  rw [Nat.mem_prefixSubsetSums_iff]
  rintro ⟨F, _, hF⟩
  have heven : ∑ i ∈ F, 2 * (i + 1) = 2 * ∑ i ∈ F, (i + 1) := by
    rw [Finset.mul_sum]
  omega

end Papers.arxiv_2102_07083

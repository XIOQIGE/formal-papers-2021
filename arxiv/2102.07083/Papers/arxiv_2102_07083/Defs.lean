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

public import PaperLib.NumberTheory.Additive.CompleteSequence.Basic
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Semicomplete Sequences and Fraction-Series Sums (`arXiv:2102.07083v1`)

Foundational definitions and basic API for fraction-series sums `G = ∑_{i = 0}^{j - 1} u_i / j`
and semicomplete integer (`ℤ`) and natural-number (`ℕ`) sequences from Section 1 of Zachary
Hoelscher, *Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell Constant*
(`arXiv:2102.07083v1`).

## Main declarations

- Integer sequences: `intFractionSeriesSum`, `intFractionSeriesSum_def`,
  `intFractionSeriesSum_zero`, `intFractionSeriesSum_eq_sum_div`, `intFractionSeriesSum_congr`,
  `floor_intFractionSeriesSum_eq_ediv`, `IsSemicompleteIntSeq`, `isSemicompleteIntSeq_def`,
  `isSemicompleteIntSeq_iff`, `IsSemicompleteIntSeq.strictMono`, `IsSemicompleteIntSeq.pos`,
  `IsSemicompleteIntSeq.exists_finset_sum_eq`, `IsSemicompleteIntSeq.congr`,
  `IsSemicompleteIntSeq.eq_natCast_toNat`.
- Natural-number sequences: `fractionSeriesSum`, `fractionSeriesSum_def`,
  `fractionSeriesSum_zero`, `fractionSeriesSum_eq_sum_div`, `fractionSeriesSum_congr`,
  `fractionSeriesSum_nonneg`, `floor_fractionSeriesSum_eq_div`, `IsSemicompleteSeq`,
  `isSemicompleteSeq_def`, `isSemicompleteSeq_iff`, `IsSemicompleteSeq.strictMono`,
  `IsSemicompleteSeq.pos`, `IsSemicompleteSeq.exists_finset_sum_eq`, `IsSemicompleteSeq.congr`.
- `ℤ`/`ℕ` bridges: `intFractionSeriesSum_natCast`, `isSemicompleteIntSeq_natCast_iff`,
  `IsSemicompleteIntSeq.toNat_isSemicompleteSeq`.
-/

public section

namespace Papers.arxiv_2102_07083

/-! ### 1. Integer Fraction-Series Sums and Semicomplete Sequences -/

/-- Rational sum `∑_{i = 0}^{j - 1} u_i / j` for an integer sequence `u : ℕ → ℤ`. -/
def intFractionSeriesSum (u : ℕ → ℤ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, (u i : ℚ) / (j : ℚ)

/-- Definitional equality for `intFractionSeriesSum`. -/
theorem intFractionSeriesSum_def (u : ℕ → ℤ) (j : ℕ) :
    intFractionSeriesSum u j = ∑ i ∈ Finset.range j, (u i : ℚ) / (j : ℚ) := by
  rfl

/-- Evaluating `intFractionSeriesSum` at prefix length `0` yields `0`. -/
@[simp, grind =]
theorem intFractionSeriesSum_zero (u : ℕ → ℤ) : intFractionSeriesSum u 0 = 0 := by
  simp [intFractionSeriesSum_def]

/-- Factoring the common denominator `j` out of `intFractionSeriesSum`. -/
theorem intFractionSeriesSum_eq_sum_div (u : ℕ → ℤ) (j : ℕ) :
    intFractionSeriesSum u j = (∑ i ∈ Finset.range j, (u i : ℚ)) / (j : ℚ) := by
  simp only [intFractionSeriesSum_def, div_eq_mul_inv, Finset.sum_mul]

/-- Pointwise equality on `{0, ..., j - 1}` preserves `intFractionSeriesSum`. -/
theorem intFractionSeriesSum_congr {u v : ℕ → ℤ} {j : ℕ} (h : ∀ i < j, u i = v i) :
    intFractionSeriesSum u j = intFractionSeriesSum v j :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- The integer floor of `intFractionSeriesSum u j` equals `(∑ i ∈ Finset.range j, u i) / j`. -/
theorem floor_intFractionSeriesSum_eq_ediv (u : ℕ → ℤ) (j : ℕ) :
    ⌊intFractionSeriesSum u j⌋ = (∑ i ∈ Finset.range j, u i) / (j : ℤ) := by
  rw [intFractionSeriesSum_eq_sum_div, ← Int.cast_sum, Rat.floor_intCast_div_natCast]

/-- An integer sequence `u : ℕ → ℤ` is *semicomplete* if it is strictly increasing, positive,
and every integer `0 < k < ⌊intFractionSeriesSum u j⌋` (for `j > 2`) is a sum of distinct
fractions `u_i / j` (`i < j`). -/
def IsSemicompleteIntSeq (u : ℕ → ℤ) : Prop :=
  StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
    ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → (k : ℤ) < ⌊intFractionSeriesSum u j⌋ →
      ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ)

/-- Definitional equality for `IsSemicompleteIntSeq`. -/
theorem isSemicompleteIntSeq_def (u : ℕ → ℤ) :
    IsSemicompleteIntSeq u =
      (StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → (k : ℤ) < ⌊intFractionSeriesSum u j⌋ →
          ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ)) := by
  rfl

/-- Explicit characterization of `IsSemicompleteIntSeq`. -/
@[simp, grind =]
theorem isSemicompleteIntSeq_iff {u : ℕ → ℤ} :
    IsSemicompleteIntSeq u ↔
      StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → (k : ℤ) < ⌊intFractionSeriesSum u j⌋ →
          ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ) := by
  rfl

/-- Every semicomplete integer sequence is strictly increasing. -/
theorem IsSemicompleteIntSeq.strictMono {u : ℕ → ℤ} (h : IsSemicompleteIntSeq u) : StrictMono u :=
  h.1

/-- Every term of a semicomplete integer sequence is positive. -/
theorem IsSemicompleteIntSeq.pos {u : ℕ → ℤ} (h : IsSemicompleteIntSeq u) (i : ℕ) : 0 < u i :=
  h.2.1 i

/-- Extracting the fraction-partition witness from a semicomplete integer sequence. -/
theorem IsSemicompleteIntSeq.exists_finset_sum_eq {u : ℕ → ℤ} (h : IsSemicompleteIntSeq u) {j : ℕ}
    (hj : 2 < j) {k : ℕ} (hk0 : 0 < k) (hk : (k : ℤ) < ⌊intFractionSeriesSum u j⌋) :
    ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ) :=
  h.2.2 j hj k hk0 hk

/-- Semicompleteness of integer sequences is preserved under pointwise equality. -/
theorem IsSemicompleteIntSeq.congr {u v : ℕ → ℤ} (hu : IsSemicompleteIntSeq u)
    (h : ∀ i, u i = v i) : IsSemicompleteIntSeq v :=
  (funext h) ▸ hu

/-- Every term `u i` of a semicomplete integer sequence equals `(u i).toNat` cast to `ℤ`. -/
theorem IsSemicompleteIntSeq.eq_natCast_toNat {u : ℕ → ℤ} (h : IsSemicompleteIntSeq u) (i : ℕ) :
    u i = ((u i).toNat : ℤ) :=
  (Int.toNat_of_nonneg (h.pos i).le).symm

/-! ### 2. Natural-Number Fraction-Series Sums and Semicomplete Sequences -/

/-- Rational sum `∑_{i = 0}^{j - 1} u_i / j` for a natural-number sequence `u : ℕ → ℕ`. -/
def fractionSeriesSum (u : ℕ → ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, (u i : ℚ) / (j : ℚ)

/-- Definitional equality for `fractionSeriesSum`. -/
theorem fractionSeriesSum_def (u : ℕ → ℕ) (j : ℕ) :
    fractionSeriesSum u j = ∑ i ∈ Finset.range j, (u i : ℚ) / (j : ℚ) := by
  rfl

/-- Evaluating `fractionSeriesSum` at prefix length `0` yields `0`. -/
@[simp, grind =]
theorem fractionSeriesSum_zero (u : ℕ → ℕ) : fractionSeriesSum u 0 = 0 := by
  simp [fractionSeriesSum_def]

/-- Factoring the common denominator `j` out of `fractionSeriesSum`. -/
theorem fractionSeriesSum_eq_sum_div (u : ℕ → ℕ) (j : ℕ) :
    fractionSeriesSum u j = (∑ i ∈ Finset.range j, (u i : ℚ)) / (j : ℚ) := by
  simp only [fractionSeriesSum_def, div_eq_mul_inv, Finset.sum_mul]

/-- Pointwise equality on `{0, ..., j - 1}` preserves `fractionSeriesSum`. -/
theorem fractionSeriesSum_congr {u v : ℕ → ℕ} {j : ℕ} (h : ∀ i < j, u i = v i) :
    fractionSeriesSum u j = fractionSeriesSum v j :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- For any `u : ℕ → ℕ` and `j : ℕ`, `fractionSeriesSum u j` is nonnegative. -/
theorem fractionSeriesSum_nonneg (u : ℕ → ℕ) (j : ℕ) : 0 ≤ fractionSeriesSum u j :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The natural floor of `fractionSeriesSum u j` equals `(∑ i ∈ Finset.range j, u i) / j`. -/
theorem floor_fractionSeriesSum_eq_div (u : ℕ → ℕ) (j : ℕ) :
    ⌊fractionSeriesSum u j⌋₊ = (∑ i ∈ Finset.range j, u i) / j := by
  rw [fractionSeriesSum_eq_sum_div, ← Nat.cast_sum, Rat.natFloor_natCast_div_natCast]

/-- A sequence `u : ℕ → ℕ` is *semicomplete* if it is strictly increasing, positive, and every
integer `0 < k < ⌊fractionSeriesSum u j⌋₊` (for `j > 2`) is a sum of distinct fractions
`u_i / j` (`i < j`). -/
def IsSemicompleteSeq (u : ℕ → ℕ) : Prop :=
  StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
    ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → k < ⌊fractionSeriesSum u j⌋₊ →
      ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ)

/-- Definitional equality for `IsSemicompleteSeq`. -/
theorem isSemicompleteSeq_def (u : ℕ → ℕ) :
    IsSemicompleteSeq u =
      (StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → k < ⌊fractionSeriesSum u j⌋₊ →
          ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ)) := by
  rfl

/-- Explicit characterization of `IsSemicompleteSeq`. -/
@[simp, grind =]
theorem isSemicompleteSeq_iff {u : ℕ → ℕ} :
    IsSemicompleteSeq u ↔
      StrictMono u ∧ (∀ i : ℕ, 0 < u i) ∧
        ∀ j : ℕ, 2 < j → ∀ k : ℕ, 0 < k → k < ⌊fractionSeriesSum u j⌋₊ →
          ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ) := by
  rfl

/-- Every semicomplete natural-number sequence is strictly increasing. -/
theorem IsSemicompleteSeq.strictMono {u : ℕ → ℕ} (h : IsSemicompleteSeq u) : StrictMono u :=
  h.1

/-- Every term of a semicomplete natural-number sequence is positive. -/
theorem IsSemicompleteSeq.pos {u : ℕ → ℕ} (h : IsSemicompleteSeq u) (i : ℕ) : 0 < u i :=
  h.2.1 i

/-- Extracting the fraction-partition witness from a semicomplete natural-number sequence. -/
theorem IsSemicompleteSeq.exists_finset_sum_eq {u : ℕ → ℕ} (h : IsSemicompleteSeq u) {j : ℕ}
    (hj : 2 < j) {k : ℕ} (hk0 : 0 < k) (hk : k < ⌊fractionSeriesSum u j⌋₊) :
    ∃ F ⊆ Finset.range j, ∑ i ∈ F, (u i : ℚ) / (j : ℚ) = (k : ℚ) :=
  h.2.2 j hj k hk0 hk

/-- Semicompleteness of natural-number sequences is preserved under pointwise equality. -/
theorem IsSemicompleteSeq.congr {u v : ℕ → ℕ} (hu : IsSemicompleteSeq u) (h : ∀ i, u i = v i) :
    IsSemicompleteSeq v :=
  (funext h) ▸ hu

/-! ### 3. Bridges Between Integer and Natural-Number Semicomplete Sequences -/

/-- Casting a natural-number sequence `u : ℕ → ℕ` to `ℤ` preserves `intFractionSeriesSum`. -/
@[simp]
theorem intFractionSeriesSum_natCast (u : ℕ → ℕ) (j : ℕ) :
    intFractionSeriesSum (fun i ↦ (u i : ℤ)) j = fractionSeriesSum u j := by
  simp [intFractionSeriesSum_def, fractionSeriesSum_def]

/-- Casting a natural-number sequence `u : ℕ → ℕ` to `ℤ` preserves semicompleteness. -/
theorem isSemicompleteIntSeq_natCast_iff {u : ℕ → ℕ} :
    IsSemicompleteIntSeq (fun i ↦ (u i : ℤ)) ↔ IsSemicompleteSeq u := by
  rw [isSemicompleteIntSeq_iff, isSemicompleteSeq_iff]
  have hmono_iff : StrictMono (fun i ↦ (u i : ℤ)) ↔ StrictMono u :=
    ⟨fun h _ _ hab ↦ Int.ofNat_lt.mp (h hab), fun h _ _ hab ↦ Int.ofNat_lt.mpr (h hab)⟩
  have hpos_iff : (∀ i : ℕ, 0 < (u i : ℤ)) ↔ ∀ i : ℕ, 0 < u i :=
    forall_congr' fun _ ↦ Int.natCast_pos
  refine and_congr hmono_iff (and_congr hpos_iff ?_)
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  have hfloor : (k : ℤ) < ⌊intFractionSeriesSum (fun i ↦ (u i : ℤ)) j⌋ ↔
      k < ⌊fractionSeriesSum u j⌋₊ := by
    rw [intFractionSeriesSum_natCast,
      ← Int.natCast_floor_eq_floor (fractionSeriesSum_nonneg u j), Int.ofNat_lt]
  refine imp_congr hfloor (exists_congr fun F ↦ and_congr_right fun _ ↦ ?_)
  simp only [Int.cast_natCast]

/-- Lifting a semicomplete integer sequence `u : ℕ → ℤ` via `Int.toNat` to `ℕ → ℕ`. -/
theorem IsSemicompleteIntSeq.toNat_isSemicompleteSeq {u : ℕ → ℤ} (h : IsSemicompleteIntSeq u) :
    IsSemicompleteSeq (fun i ↦ (u i).toNat) :=
  isSemicompleteIntSeq_natCast_iff.mp (h.congr h.eq_natCast_toNat)

end Papers.arxiv_2102_07083

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Cao, Felix Christian Clemen, Sean
   English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, Weian Yin, "Chasing the Threshold Bias of
   the 3-AP Game", arXiv:2109.03083, https://arxiv.org/abs/2109.03083. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2109_03083.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maker's Greedy-Reflection Strategy and Threshold Bias Lower Bound

Complete formalization under standard Lean axioms of Maker's two-stage greedy and reflection
strategy and double-counting lower bound on the threshold bias of the `3`-AP Maker–Breaker game on
`[n]` from Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, Leeann
Xoubi, and Weian Yin, *Chasing the Threshold Bias of the 3-AP Game* (`arXiv:2109.03083`).

## Main declarations

- **Four-interval board partition**:
  `Papers.arxiv_2109_03083.lowerJ1`, `Papers.arxiv_2109_03083.lowerJ2`,
  `Papers.arxiv_2109_03083.lowerJ3`, `Papers.arxiv_2109_03083.lowerJ4`,
  `Papers.arxiv_2109_03083.lowerJ_union_eq_board`,
  `Papers.arxiv_2109_03083.card_breaker_lowerJ_partition`.
- **Reflection potential-threat sets**:
  `Papers.arxiv_2109_03083.reflectionThreats`,
  `Papers.arxiv_2109_03083.reflectionThreats_subset_board`,
  `Papers.arxiv_2109_03083.notMem_reflectionThreats_self`,
  `Papers.arxiv_2109_03083.card_reflectionThreats`,
  `Papers.arxiv_2109_03083.exists_arithProg_of_mem_reflectionThreats`.
- **Double counting inequalities**:
  `Papers.arxiv_2109_03083.sum_card_reflectionThreats_inter_ge`,
  `Papers.arxiv_2109_03083.sum_card_reflectionThreats_inter_le`,
  `Papers.arxiv_2109_03083.card_lowerJ3_sdiff_mul_le_card_mul`,
  `Papers.arxiv_2109_03083.exists_reflectionThreat_move_in_lowerJ3`.
- **Maker's strategy and threshold bias lower bounds**:
  `Papers.arxiv_2109_03083.biasedMakerWins_threeAP_of_doubleCounting`,
  `Papers.arxiv_2109_03083.makerWins_threeAP_of_doubleCounting`,
  `Papers.arxiv_2109_03083.makerWins_threeAP_board_twelve`,
  `Papers.arxiv_2109_03083.makerWins_threeAP_of_lowerBound`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_ge_sqrt_sub_two`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_ge_sqrt_sub`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_lower_asymptotic`.

## Source correspondence

- `main.tex`, Section 2 (`\label{lower}`, lines 108–162), including
  the four-interval partition `J₁ ∪ J₂ ∪ J₃ ∪ J₄` (lines 123–127), reflection threat sets `A_i`
  (lines 129–136), double-counting displays `\label{doublecounting1}` (line 139),
  `\label{doublecounting2}` (line 144), and `\label{countin3}` (line 149), and the lower bound of
  Theorem 1.1 (`\label{ourresult}`, line 96).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_03083

open Asymptotics Combinatorics Filter

/-! ### 1. Four-Interval Partition of `board n` -/

/-- The first interval `J₁ = [1, ⌈n / 3⌉] ∩ ℕ` in the four-part decomposition of `[n]`. -/
def lowerJ1 (n : ℕ) : Finset ℕ := Finset.Icc 1 ((n + 2) / 3)

/-- Definitional unfolding of `lowerJ1`. -/
theorem lowerJ1_def (n : ℕ) : lowerJ1 n = Finset.Icc 1 ((n + 2) / 3) := by rfl

@[simp]
theorem mem_lowerJ1_iff {n x : ℕ} : x ∈ lowerJ1 n ↔ 1 ≤ x ∧ x ≤ (n + 2) / 3 := by
  rw [lowerJ1_def, Finset.mem_Icc]

@[simp]
theorem card_lowerJ1 (n : ℕ) : (lowerJ1 n).card = (n + 2) / 3 := by
  rw [lowerJ1_def, Nat.card_Icc]; omega

/-- `lowerJ1 n` is always contained in `board n`. -/
theorem lowerJ1_subset_board (n : ℕ) : lowerJ1 n ⊆ board n := fun _ hx ↦ by
  rw [mem_lowerJ1_iff] at hx; rw [mem_board_iff]; omega

/-- The second interval `J₂ = (⌈n / 3⌉, ℓ] ∩ ℕ` covering Maker's initial greedy picks up to `ℓ`. -/
def lowerJ2 (n ℓ : ℕ) : Finset ℕ := Finset.Icc ((n + 2) / 3 + 1) ℓ

/-- Definitional unfolding of `lowerJ2`. -/
theorem lowerJ2_def (n ℓ : ℕ) : lowerJ2 n ℓ = Finset.Icc ((n + 2) / 3 + 1) ℓ := by rfl

@[simp]
theorem mem_lowerJ2_iff {n ℓ x : ℕ} : x ∈ lowerJ2 n ℓ ↔ (n + 2) / 3 + 1 ≤ x ∧ x ≤ ℓ := by
  rw [lowerJ2_def, Finset.mem_Icc]

@[simp]
theorem card_lowerJ2 (n ℓ : ℕ) : (lowerJ2 n ℓ).card = ℓ - (n + 2) / 3 := by
  rw [lowerJ2_def, Nat.card_Icc]; omega

/-- Whenever `ℓ ≤ n`, `lowerJ2 n ℓ` is contained in `board n`. -/
theorem lowerJ2_subset_board {n ℓ : ℕ} (hℓ : ℓ ≤ n) : lowerJ2 n ℓ ⊆ board n := fun _ hx ↦ by
  rw [mem_lowerJ2_iff] at hx; rw [mem_board_iff]; omega

/-- The third interval `J₃ = (ℓ, ⌊2n / 3⌋] ∩ ℕ` from which Maker chooses the reflection pivot. -/
def lowerJ3 (n ℓ : ℕ) : Finset ℕ := Finset.Icc (ℓ + 1) (2 * n / 3)

/-- Definitional unfolding of `lowerJ3`. -/
theorem lowerJ3_def (n ℓ : ℕ) : lowerJ3 n ℓ = Finset.Icc (ℓ + 1) (2 * n / 3) := by rfl

@[simp]
theorem mem_lowerJ3_iff {n ℓ x : ℕ} : x ∈ lowerJ3 n ℓ ↔ ℓ + 1 ≤ x ∧ x ≤ 2 * n / 3 := by
  rw [lowerJ3_def, Finset.mem_Icc]

@[simp]
theorem card_lowerJ3 (n ℓ : ℕ) : (lowerJ3 n ℓ).card = 2 * n / 3 - ℓ := by
  rw [lowerJ3_def, Nat.card_Icc]; omega

/-- `lowerJ3 n ℓ` is always contained in `board n`. -/
theorem lowerJ3_subset_board (n ℓ : ℕ) : lowerJ3 n ℓ ⊆ board n := fun _ hx ↦ by
  rw [mem_lowerJ3_iff] at hx; rw [mem_board_iff]; omega

/-- The fourth interval `J₄ = (⌊2n / 3⌋, n] ∩ ℕ` in the four-part decomposition of `[n]`. -/
def lowerJ4 (n : ℕ) : Finset ℕ := Finset.Icc (2 * n / 3 + 1) n

/-- Definitional unfolding of `lowerJ4`. -/
theorem lowerJ4_def (n : ℕ) : lowerJ4 n = Finset.Icc (2 * n / 3 + 1) n := by rfl

@[simp]
theorem mem_lowerJ4_iff {n x : ℕ} : x ∈ lowerJ4 n ↔ 2 * n / 3 + 1 ≤ x ∧ x ≤ n := by
  rw [lowerJ4_def, Finset.mem_Icc]

@[simp]
theorem card_lowerJ4 (n : ℕ) : (lowerJ4 n).card = n - 2 * n / 3 := by
  rw [lowerJ4_def, Nat.card_Icc]; omega

/-- `lowerJ4 n` is always contained in `board n`. -/
theorem lowerJ4_subset_board (n : ℕ) : lowerJ4 n ⊆ board n := fun _ hx ↦ by
  rw [mem_lowerJ4_iff] at hx; rw [mem_board_iff]; omega

/-- `lowerJ1 n` and `lowerJ2 n ℓ` are disjoint. -/
theorem disjoint_lowerJ1_lowerJ2 (n ℓ : ℕ) : Disjoint (lowerJ1 n) (lowerJ2 n ℓ) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    rw [mem_lowerJ1_iff] at hx₁; rw [mem_lowerJ2_iff] at hx₂; omega

/-- When `(n + 2) / 3 ≤ ℓ`, `lowerJ1 n` and `lowerJ3 n ℓ` are disjoint. -/
theorem disjoint_lowerJ1_lowerJ3 {n ℓ : ℕ} (hℓ₁ : (n + 2) / 3 ≤ ℓ) :
    Disjoint (lowerJ1 n) (lowerJ3 n ℓ) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₃ ↦ by
    rw [mem_lowerJ1_iff] at hx₁; rw [mem_lowerJ3_iff] at hx₃; omega

/-- When `(n + 2) / 3 ≤ ℓ` and `ℓ ≤ 2 * n / 3`, `lowerJ1 n` and `lowerJ4 n` are disjoint. -/
theorem disjoint_lowerJ1_lowerJ4 {n ℓ : ℕ} (hℓ₁ : (n + 2) / 3 ≤ ℓ) (hℓ₂ : ℓ ≤ 2 * n / 3) :
    Disjoint (lowerJ1 n) (lowerJ4 n) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₄ ↦ by
    rw [mem_lowerJ1_iff] at hx₁; rw [mem_lowerJ4_iff] at hx₄; omega

/-- `lowerJ2 n ℓ` and `lowerJ3 n ℓ` are disjoint. -/
theorem disjoint_lowerJ2_lowerJ3 (n ℓ : ℕ) : Disjoint (lowerJ2 n ℓ) (lowerJ3 n ℓ) :=
  Finset.disjoint_left.mpr fun _ hx₂ hx₃ ↦ by
    rw [mem_lowerJ2_iff] at hx₂; rw [mem_lowerJ3_iff] at hx₃; omega

/-- When `ℓ ≤ 2 * n / 3`, `lowerJ2 n ℓ` and `lowerJ4 n` are disjoint. -/
theorem disjoint_lowerJ2_lowerJ4 {n ℓ : ℕ} (hℓ₂ : ℓ ≤ 2 * n / 3) :
    Disjoint (lowerJ2 n ℓ) (lowerJ4 n) :=
  Finset.disjoint_left.mpr fun _ hx₂ hx₄ ↦ by
    rw [mem_lowerJ2_iff] at hx₂; rw [mem_lowerJ4_iff] at hx₄; omega

/-- `lowerJ3 n ℓ` and `lowerJ4 n` are disjoint. -/
theorem disjoint_lowerJ3_lowerJ4 (n ℓ : ℕ) : Disjoint (lowerJ3 n ℓ) (lowerJ4 n) :=
  Finset.disjoint_left.mpr fun _ hx₃ hx₄ ↦ by
    rw [mem_lowerJ3_iff] at hx₃; rw [mem_lowerJ4_iff] at hx₄; omega

/-- Whenever `ℓ ≤ 2 * n / 3`, the four intervals `lowerJ1 n`, `lowerJ2 n ℓ`, `lowerJ3 n ℓ`, and
`lowerJ4 n` cover `board n`. -/
theorem lowerJ_union_eq_board {n ℓ : ℕ} (hℓ₂ : ℓ ≤ 2 * n / 3) :
    lowerJ1 n ∪ lowerJ2 n ℓ ∪ lowerJ3 n ℓ ∪ lowerJ4 n = board n := by
  ext x
  simp only [Finset.mem_union, mem_lowerJ1_iff, mem_lowerJ2_iff, mem_lowerJ3_iff, mem_lowerJ4_iff,
    mem_board_iff]
  omega

/-- Partition of a board subset `B ⊆ board n` across the four pairwise-disjoint intervals `J₁`,
`J₂`, `J₃`, and `J₄` when `(n + 2) / 3 ≤ ℓ` and `ℓ ≤ 2 * n / 3`. -/
theorem card_breaker_lowerJ_partition {n ℓ : ℕ} {B : Finset ℕ} (hB : B ⊆ board n)
    (hℓ₁ : (n + 2) / 3 ≤ ℓ) (hℓ₂ : ℓ ≤ 2 * n / 3) :
    (lowerJ1 n ∩ B).card + (lowerJ2 n ℓ ∩ B).card + (lowerJ3 n ℓ ∩ B).card +
      (lowerJ4 n ∩ B).card = B.card := by
  have hEq : (lowerJ1 n ∩ B) ∪ (lowerJ2 n ℓ ∩ B) ∪ (lowerJ3 n ℓ ∩ B) ∪ (lowerJ4 n ∩ B) = B := by
    simp only [← Finset.union_inter_distrib_right, lowerJ_union_eq_board hℓ₂]
    exact Finset.inter_eq_right.mpr hB
  have hD₁₂ : Disjoint (lowerJ1 n ∩ B) (lowerJ2 n ℓ ∩ B) :=
    (disjoint_lowerJ1_lowerJ2 n ℓ).mono Finset.inter_subset_left Finset.inter_subset_left
  have hD₁₂₃ : Disjoint ((lowerJ1 n ∩ B) ∪ (lowerJ2 n ℓ ∩ B)) (lowerJ3 n ℓ ∩ B) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_lowerJ1_lowerJ3 hℓ₁).mono Finset.inter_subset_left Finset.inter_subset_left,
       (disjoint_lowerJ2_lowerJ3 n ℓ).mono Finset.inter_subset_left Finset.inter_subset_left⟩
  have hD₁₂₃₄ :
      Disjoint ((lowerJ1 n ∩ B) ∪ (lowerJ2 n ℓ ∩ B) ∪ (lowerJ3 n ℓ ∩ B)) (lowerJ4 n ∩ B) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨(disjoint_lowerJ1_lowerJ4 hℓ₁ hℓ₂).mono Finset.inter_subset_left Finset.inter_subset_left,
         (disjoint_lowerJ2_lowerJ4 hℓ₂).mono Finset.inter_subset_left Finset.inter_subset_left⟩,
       (disjoint_lowerJ3_lowerJ4 n ℓ).mono Finset.inter_subset_left Finset.inter_subset_left⟩
  calc (lowerJ1 n ∩ B).card + (lowerJ2 n ℓ ∩ B).card + (lowerJ3 n ℓ ∩ B).card +
        (lowerJ4 n ∩ B).card
      = ((lowerJ1 n ∩ B) ∪ (lowerJ2 n ℓ ∩ B) ∪ (lowerJ3 n ℓ ∩ B) ∪ (lowerJ4 n ∩ B)).card := by
        rw [Finset.card_union_of_disjoint hD₁₂₃₄, Finset.card_union_of_disjoint hD₁₂₃,
          Finset.card_union_of_disjoint hD₁₂]
    _ = B.card := congrArg Finset.card hEq

/-! ### 2. Reflection Potential-Threat Sets -/

/-- The set `A_i = {2y - i, 2i - y | y ∈ M}` of left and right reflections of `M` across `i`. -/
def reflectionThreats (M : Finset ℕ) (i : ℕ) : Finset ℕ :=
  M.image (fun y ↦ 2 * y - i) ∪ M.image (fun y ↦ 2 * i - y)

/-- Definitional unfolding of `reflectionThreats`. -/
theorem reflectionThreats_def (M : Finset ℕ) (i : ℕ) :
    reflectionThreats M i = M.image (fun y ↦ 2 * y - i) ∪ M.image (fun y ↦ 2 * i - y) := by rfl

@[simp]
theorem mem_reflectionThreats_iff {M : Finset ℕ} {i w : ℕ} :
    w ∈ reflectionThreats M i ↔ (∃ y ∈ M, 2 * y - i = w) ∨ ∃ y ∈ M, 2 * i - y = w := by
  rw [reflectionThreats_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]

private lemma reflection_bounds_of_mem {n ℓ y i : ℕ} (hy : y ∈ lowerJ2 n ℓ)
    (hi : i ∈ lowerJ3 n ℓ) :
    1 ≤ 2 * y - i ∧ 2 * y - i < i ∧ i < 2 * i - y ∧ 2 * i - y ≤ n := by
  rw [mem_lowerJ2_iff] at hy; rw [mem_lowerJ3_iff] at hi; omega

/-- For `M ⊆ lowerJ2 n ℓ` and `i ∈ lowerJ3 n ℓ`, every left and right reflection in
`reflectionThreats M i` lies in `board n`. -/
theorem reflectionThreats_subset_board {n ℓ : ℕ} {M : Finset ℕ} {i : ℕ}
    (hM : M ⊆ lowerJ2 n ℓ) (hi : i ∈ lowerJ3 n ℓ) :
    reflectionThreats M i ⊆ board n := fun w hw ↦ by
  rw [mem_board_iff]
  have hiB := mem_board_iff.mp (lowerJ3_subset_board n ℓ hi)
  rcases mem_reflectionThreats_iff.mp hw with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    have := reflection_bounds_of_mem (hM hy) hi <;> omega

/-- For `M ⊆ lowerJ2 n ℓ` and `i ∈ lowerJ3 n ℓ`, `i` itself does not belong to
`reflectionThreats M i`. -/
theorem notMem_reflectionThreats_self {n ℓ : ℕ} {M : Finset ℕ} {i : ℕ}
    (hM : M ⊆ lowerJ2 n ℓ) (hi : i ∈ lowerJ3 n ℓ) :
    i ∉ reflectionThreats M i := fun hMem ↦ by
  rcases mem_reflectionThreats_iff.mp hMem with ⟨y, hy, hEq⟩ | ⟨y, hy, hEq⟩ <;>
    have := reflection_bounds_of_mem (hM hy) hi <;> omega

/-- For `M ⊆ lowerJ2 n ℓ` and `i ∈ lowerJ3 n ℓ`, the left reflections `2y - i` lie strictly below
`i`, the right reflections `2i - y` lie strictly above `i`, and both reflection maps are injective
on `M`, giving `(reflectionThreats M i).card = 2 * M.card`. -/
theorem card_reflectionThreats {n ℓ : ℕ} {M : Finset ℕ} {i : ℕ}
    (hM : M ⊆ lowerJ2 n ℓ) (hi : i ∈ lowerJ3 n ℓ) :
    (reflectionThreats M i).card = 2 * M.card := by
  rw [reflectionThreats_def]
  have hDisj : Disjoint (M.image fun y ↦ 2 * y - i) (M.image fun y ↦ 2 * i - y) :=
    Finset.disjoint_left.mpr fun _ hxL hxR ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hxL
      obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_image.mp hxR
      have := reflection_bounds_of_mem (hM hy₁) hi
      have := reflection_bounds_of_mem (hM hy₂) hi; omega
  have hInjL : (M : Set ℕ).InjOn (fun y ↦ 2 * y - i) := fun y₁ hy₁ y₂ hy₂ hEq ↦ by
    dsimp only at hEq
    have := reflection_bounds_of_mem (hM hy₁) hi
    have := reflection_bounds_of_mem (hM hy₂) hi; omega
  have hInjR : (M : Set ℕ).InjOn (fun y ↦ 2 * i - y) := fun y₁ hy₁ y₂ hy₂ hEq ↦ by
    dsimp only at hEq
    have := reflection_bounds_of_mem (hM hy₁) hi
    have := reflection_bounds_of_mem (hM hy₂) hi; omega
  rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInjL,
    Finset.card_image_of_injOn hInjR, two_mul]

/-- Every `w ∈ reflectionThreats M i` (`M ⊆ lowerJ2 n ℓ`, `i ∈ lowerJ3 n ℓ`) forms a `3`-term
arithmetic progression `{w, y, i}` in `board n` with some `y ∈ M`. -/
theorem exists_arithProg_of_mem_reflectionThreats {n ℓ : ℕ} {M : Finset ℕ} {i w : ℕ}
    (hM : M ⊆ lowerJ2 n ℓ) (hi : i ∈ lowerJ3 n ℓ) (hw : w ∈ reflectionThreats M i) :
    ∃ y ∈ M, ({w, y, i} : Finset ℕ) ∈ Finset.arithProgs n 3 := by
  have hiJ := mem_lowerJ3_iff.mp hi
  rcases mem_reflectionThreats_iff.mp hw with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hyJ := mem_lowerJ2_iff.mp (hM hy)
    have hb := reflection_bounds_of_mem (hM hy) hi
    have hMem := triple_mem_arithProgs_three (n := n) (a := 2 * y - i) (d := i - y)
      hb.1 (by omega) (by omega)
    refine ⟨y, hy, ?_⟩
    have h1 : 2 * y - i + (i - y) = y := by omega
    have h2 : 2 * y - i + 2 * (i - y) = i := by omega
    rwa [h1, h2] at hMem
  · have hyJ := mem_lowerJ2_iff.mp (hM hy)
    have hb := reflection_bounds_of_mem (hM hy) hi
    have hMem := triple_mem_arithProgs_three (n := n) (a := y) (d := i - y)
      (by omega) (by omega) (by omega)
    have hSet : ({2 * i - y, y, i} : Finset ℕ) = {y, y + (i - y), y + 2 * (i - y)} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact ⟨y, hy, hSet.symm ▸ hMem⟩

/-- If `reflectionThreats M i` intersects `M` (`M ⊆ lowerJ2 n ℓ`, `i ∈ lowerJ3 n ℓ`), then
claiming `i` immediately completes a `3`-AP inside `M ∪ {i}`. -/
theorem union_singleton_mem_makerFamily_of_reflectionThreats_inter_nonempty {n ℓ : ℕ}
    {M : Finset ℕ} {i : ℕ} (hM : M ⊆ lowerJ2 n ℓ) (hi : i ∈ lowerJ3 n ℓ)
    (hInter : (reflectionThreats M i ∩ M).Nonempty) :
    M ∪ {i} ∈ (threeAPHypergraph n).makerFamily := by
  obtain ⟨w, hwMem⟩ := hInter
  obtain ⟨hwRef, hwM⟩ := Finset.mem_inter.mp hwMem
  obtain ⟨y, hyM, hProg⟩ := exists_arithProg_of_mem_reflectionThreats hM hi hwRef
  refine mem_makerFamily_threeAPHypergraph_iff.mpr ⟨{w, y, i}, hProg, fun z hz ↦ ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact Finset.mem_union_left _ hwM
  · exact (Finset.mem_insert.mp hz').elim (fun h ↦ h ▸ Finset.mem_union_left _ hyM)
      (Finset.mem_union_right _)

/-- When `reflectionThreats M i` is disjoint from `M` (`M ⊆ lowerJ2 n ℓ`, `i ∈ lowerJ3 n ℓ`),
every point of `reflectionThreats M i \ B` becomes an active `3`-AP threat in
`threeAPThreats n (M ∪ {i}) B`. -/
theorem reflectionThreats_sdiff_subset_threeAPThreats {n ℓ : ℕ} {M B : Finset ℕ} {i : ℕ}
    (hM : M ⊆ lowerJ2 n ℓ) (hi : i ∈ lowerJ3 n ℓ) (hDisj : Disjoint (reflectionThreats M i) M) :
    reflectionThreats M i \ B ⊆ threeAPThreats n (M ∪ {i}) B := fun w hw ↦ by
  obtain ⟨hwRef, hwNotB⟩ := Finset.mem_sdiff.mp hw
  have hwNotM : w ∉ M := Finset.disjoint_left.mp hDisj hwRef
  have hwNei : w ≠ i := fun hEq ↦ notMem_reflectionThreats_self hM hi (hEq ▸ hwRef)
  obtain ⟨y, hyM, hProg⟩ := exists_arithProg_of_mem_reflectionThreats hM hi hwRef
  refine mem_threeAPThreats_iff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨reflectionThreats_subset_board hM hi hwRef, fun hU ↦ ?_⟩,
      {w, y, i}, hProg, Finset.mem_insert_self _ _, fun z hz ↦ ?_⟩
  · rcases Finset.mem_union.mp hU with hMi | hB
    · exact (Finset.mem_union.mp hMi).elim hwNotM fun hi' ↦ hwNei (Finset.mem_singleton.mp hi')
    · exact hwNotB hB
  · obtain ⟨hzMem, hzNew⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_insert.mp hzMem with rfl | hz'
    · exact (Finset.notMem_singleton.mp hzNew rfl).elim
    · exact (Finset.mem_insert.mp hz').elim (fun h ↦ h ▸ Finset.mem_union_left _ hyM)
        (Finset.mem_union_right _)

/-- If `i ∈ lowerJ3 n ℓ \ B` satisfies `q < (reflectionThreats M i \ B).card` for
`M ⊆ lowerJ2 n ℓ`, then from `(M, B)` Maker wins in at most `2` rounds by playing `{i}`. -/
theorem biasedMakerWins_two_of_card_reflectionThreats_sdiff_gt {n ℓ q : ℕ} {M B : Finset ℕ}
    {i : ℕ} (hM : M ⊆ lowerJ2 n ℓ) (hi : i ∈ lowerJ3 n ℓ \ B)
    (hGt : q < (reflectionThreats M i \ B).card) :
    BiasedMakerWins 1 q (board n) (threeAPHypergraph n).makerFamily 2 M B := by
  obtain ⟨hiJ, hiNotB⟩ := Finset.mem_sdiff.mp hi
  have hiNotM : i ∉ M := fun hiM ↦
    Finset.disjoint_left.mp (disjoint_lowerJ2_lowerJ3 n ℓ) (hM hiM) hiJ
  have hiU : i ∈ board n \ (M ∪ B) := Finset.mem_sdiff.mpr
    ⟨lowerJ3_subset_board n ℓ hiJ, fun hU ↦ (Finset.mem_union.mp hU).elim hiNotM hiNotB⟩
  have hCard : ({i} : Finset ℕ).card = min 1 (board n \ (M ∪ B)).card := by
    rw [Finset.card_singleton]; exact (min_eq_left (Finset.card_pos.mpr ⟨i, hiU⟩)).symm
  refine BiasedMakerWins.step {i} (Finset.singleton_subset_iff.mpr hiU) hCard ⟨i, hiU⟩ ?_
  by_cases hInter : (reflectionThreats M i ∩ M).Nonempty
  · exact BiasedMakerWinsAfterBreaker.done
      (union_singleton_mem_makerFamily_of_reflectionThreats_inter_nonempty hM hiJ hInter)
  · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hInter
    exact biasedMakerWinsAfterBreaker_of_card_threeAPThreats_gt
      (hGt.trans_le (Finset.card_le_card
        (reflectionThreats_sdiff_subset_threeAPThreats (B := B) hM hiJ hInter)))

/-! ### 3. Double Counting Inequalities -/

/-- Lower bound on `∑ i ∈ lowerJ3 n ℓ \ B, (reflectionThreats M i ∩ B).card` when every pivot
`i ∈ lowerJ3 n ℓ \ B` leaves at most `q` unblocked reflection points outside `B`. -/
theorem sum_card_reflectionThreats_inter_ge {n ℓ q : ℕ} {M B : Finset ℕ}
    (hM : M ⊆ lowerJ2 n ℓ)
    (hLe : ∀ i ∈ lowerJ3 n ℓ \ B, (reflectionThreats M i \ B).card ≤ q) :
    (lowerJ3 n ℓ \ B).card * (2 * M.card - q) ≤
      ∑ i ∈ lowerJ3 n ℓ \ B, (reflectionThreats M i ∩ B).card := by
  rw [← Finset.sum_const_nat (fun _ _ ↦ rfl)]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have := Finset.card_sdiff_add_card_inter (reflectionThreats M i) B
  have := card_reflectionThreats hM (Finset.mem_sdiff.mp hi).1
  have := hLe i hi
  omega

/-- Double-counting upper bound on `∑ i ∈ lowerJ3 n ℓ \ B, (reflectionThreats M i ∩ B).card`:
each `b ∈ B` and `y ∈ M` determines at most one `i ∈ lowerJ3 n ℓ` with `b ∈ {2y - i, 2i - y}`,
since `b = 2y - i` forces `b < y` and `i = 2y - b`, while `b = 2i - y` forces `y < b` and
`i = (b + y) / 2`. -/
theorem sum_card_reflectionThreats_inter_le {n ℓ : ℕ} {M : Finset ℕ}
    (hM : M ⊆ lowerJ2 n ℓ) (B : Finset ℕ) :
    ∑ i ∈ lowerJ3 n ℓ \ B, (reflectionThreats M i ∩ B).card ≤ B.card * M.card := by
  have hSwap : ∑ i ∈ lowerJ3 n ℓ \ B, (reflectionThreats M i ∩ B).card =
      ∑ b ∈ B, ((lowerJ3 n ℓ \ B).filter fun i ↦ b ∈ reflectionThreats M i).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext b; simp [and_comm]) fun _ _ ↦ rfl
  rw [hSwap, ← Finset.sum_const_nat (fun _ _ ↦ rfl)]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  let g : ℕ → ℕ := fun y ↦ if b < y then 2 * y - b else (b + y) / 2
  have hSub : ((lowerJ3 n ℓ \ B).filter fun i ↦ b ∈ reflectionThreats M i) ⊆ M.image g := by
    intro i hi
    obtain ⟨hiDiff, hbRef⟩ := Finset.mem_filter.mp hi
    have hiJ : i ∈ lowerJ3 n ℓ := (Finset.mem_sdiff.mp hiDiff).1
    have hiJ' := mem_lowerJ3_iff.mp hiJ
    rcases mem_reflectionThreats_iff.mp hbRef with ⟨y, hyM, hEq⟩ | ⟨y, hyM, hEq⟩ <;>
      refine Finset.mem_image.mpr ⟨y, hyM, ?_⟩ <;>
      have := mem_lowerJ2_iff.mp (hM hyM) <;>
      have := reflection_bounds_of_mem (hM hyM) hiJ <;>
      dsimp only [g] <;> split_ifs <;> omega
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

/-- Combined double-counting inequality: if `(reflectionThreats M i \ B).card ≤ q` for every
`i ∈ lowerJ3 n ℓ \ B`, then `(lowerJ3 n ℓ \ B).card * (2 * M.card - q) ≤ B.card * M.card`. -/
theorem card_lowerJ3_sdiff_mul_le_card_mul {n ℓ q : ℕ} {M B : Finset ℕ}
    (hM : M ⊆ lowerJ2 n ℓ)
    (hLe : ∀ i ∈ lowerJ3 n ℓ \ B, (reflectionThreats M i \ B).card ≤ q) :
    (lowerJ3 n ℓ \ B).card * (2 * M.card - q) ≤ B.card * M.card :=
  (sum_card_reflectionThreats_inter_ge hM hLe).trans (sum_card_reflectionThreats_inter_le hM B)

/-- Contrapositive pivot-existence lemma: whenever
`B.card * M.card < (lowerJ3 n ℓ \ B).card * (2 * M.card - q)`, there exists an unclaimed pivot
`i ∈ lowerJ3 n ℓ \ B` with `q < (reflectionThreats M i \ B).card`. -/
theorem exists_reflectionThreat_move_in_lowerJ3 {n ℓ q : ℕ} {M B : Finset ℕ}
    (hM : M ⊆ lowerJ2 n ℓ)
    (hLt : B.card * M.card < (lowerJ3 n ℓ \ B).card * (2 * M.card - q)) :
    ∃ i ∈ lowerJ3 n ℓ \ B, q < (reflectionThreats M i \ B).card := by
  by_contra! hAllLe
  exact (card_lowerJ3_sdiff_mul_le_card_mul hM hAllLe).not_gt hLt

/-! ### 4. Maker's Two-Stage Strategy and Threshold Bias Lower Bounds -/

/-- State invariant during Maker's initial greedy phase of picking the minimum unclaimed integer
in `((n + 2) / 3, 2 * n / 3]`. -/
private def greedyStageInv (n q t : ℕ) (D S : Finset ℕ) : Prop :=
  D ⊆ Finset.Icc ((n + 2) / 3 + 1) (2 * n / 3) ∧
    S ⊆ board n ∧
    Disjoint D S ∧
    D.card = t ∧
    S.card ≤ q * t ∧
    ∀ x ∈ D, ∀ z : ℕ, (n + 2) / 3 + 1 ≤ z → z < x → z ∈ D ∪ S

private lemma greedyStageInv_zero (n q : ℕ) : greedyStageInv n q 0 ∅ ∅ := by
  refine ⟨Finset.empty_subset _, Finset.empty_subset _, disjoint_bot_left, Finset.card_empty,
    by simp, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

private lemma greedyStageInv_step {n q r t : ℕ} (hq : 1 ≤ q) (ht : t < r)
    (hSpace : (n + 2) / 3 + (q + 1) * r ≤ 2 * n / 3) {D S : Finset ℕ}
    (hInv : greedyStageInv n q t D S) :
    ∃ m ∈ board n \ (D ∪ S), (board n \ (D ∪ {m} ∪ S)).Nonempty ∧
      ∀ Q ⊆ board n \ (D ∪ {m} ∪ S), Q.card = min q (board n \ (D ∪ {m} ∪ S)).card →
        greedyStageInv n q (t + 1) (D ∪ {m}) (S ∪ Q) := by
  rcases hInv with ⟨hDmid, hSboard, hDisjDS, hDcard, hScard, hGap⟩
  let mid : Finset ℕ := Finset.Icc ((n + 2) / 3 + 1) (2 * n / 3)
  have hMidCard : mid.card = 2 * n / 3 - (n + 2) / 3 := by rw [Nat.card_Icc]; omega
  have hDSCard : (D ∪ S).card ≤ (q + 1) * t := by
    have := Finset.card_union_le D S; have : t + q * t = (q + 1) * t := by ring
    omega
  have hMidNe : (mid \ (D ∪ S)).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter mid (D ∪ S)
    have : (mid ∩ (D ∪ S)).card ≤ (D ∪ S).card := Finset.card_le_card Finset.inter_subset_right
    have : (q + 1) * t < (q + 1) * r := Nat.mul_lt_mul_of_pos_left ht (by omega)
    omega
  let m : ℕ := (mid \ (D ∪ S)).min' hMidNe
  obtain ⟨hmMid, hmNotDS⟩ := Finset.mem_sdiff.mp (Finset.min'_mem _ hMidNe)
  have hmMidBounds := Finset.mem_Icc.mp hmMid
  have hmU : m ∈ board n \ (D ∪ S) :=
    Finset.mem_sdiff.mpr ⟨mem_board_iff.mpr ⟨by omega, by omega⟩, hmNotDS⟩
  have hmNotD : m ∉ D := fun h ↦ hmNotDS (Finset.mem_union_left _ h)
  have hmNotS : m ∉ S := fun h ↦ hmNotDS (Finset.mem_union_right _ h)
  have hAfterNe : (board n \ (D ∪ {m} ∪ S)).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter (board n) (D ∪ {m} ∪ S)
    have : (board n ∩ (D ∪ {m} ∪ S)).card ≤ (D ∪ {m} ∪ S).card :=
      Finset.card_le_card Finset.inter_subset_right
    have : (D ∪ {m} ∪ S).card ≤ (D ∪ {m}).card + S.card := Finset.card_union_le _ _
    have : (D ∪ {m}).card ≤ D.card + ({m} : Finset ℕ).card := Finset.card_union_le D {m}
    have : ({m} : Finset ℕ).card = 1 := Finset.card_singleton m
    have : (q + 1) * (t + 1) = t + 1 + q * t + q := by ring
    have : (q + 1) * (t + 1) ≤ (q + 1) * r := Nat.mul_le_mul_left _ (by omega)
    have := card_board n; omega
  refine ⟨m, hmU, hAfterNe, fun Q hQsub hQcard ↦ ?_⟩
  have hQle : Q.card ≤ q := hQcard ▸ min_le_left _ _
  refine ⟨Finset.union_subset hDmid (Finset.singleton_subset_iff.mpr hmMid),
    Finset.union_subset hSboard (hQsub.trans Finset.sdiff_subset), ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun x hxDm hxSQ ↦ ?_
    rcases Finset.mem_union.mp hxSQ with hxS | hxQ
    · exact (Finset.mem_union.mp hxDm).elim (fun hxD ↦ Finset.disjoint_left.mp hDisjDS hxD hxS)
        fun hxm ↦ hmNotS ((Finset.mem_singleton.mp hxm) ▸ hxS)
    · exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hxDm)
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hmNotD),
      Finset.card_singleton, hDcard]
  · have := Finset.card_union_le S Q; have : q * t + q = q * (t + 1) := by ring
    omega
  · intro x hxDm z hzLow hzLt
    have hSubU : D ∪ S ⊆ (D ∪ {m}) ∪ (S ∪ Q) := fun u hu ↦
      (Finset.mem_union.mp hu).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h))
        fun h ↦ Finset.mem_union_right _ (Finset.mem_union_left _ h)
    rcases Finset.mem_union.mp hxDm with hxD | hxm
    · exact hSubU (hGap x hxD z hzLow hzLt)
    · rw [Finset.mem_singleton.mp hxm] at hzLt
      by_contra hzNot
      have hzMid : z ∈ mid := Finset.mem_Icc.mpr ⟨hzLow, by omega⟩
      have := Finset.min'_le _ z (Finset.mem_sdiff.mpr ⟨hzMid, fun h ↦ hzNot (hSubU h)⟩)
      omega

private lemma greedyStageInv_terminal_bounds {n q r : ℕ} {M B : Finset ℕ} (hr : 1 ≤ r)
    (hInv : greedyStageInv n q r M B) :
    ∃ ℓ : ℕ, (n + 2) / 3 < ℓ ∧ ℓ ≤ 2 * n / 3 ∧ M ⊆ lowerJ2 n ℓ ∧ lowerJ2 n ℓ ⊆ M ∪ B ∧
      ℓ - (n + 2) / 3 = r + (lowerJ2 n ℓ ∩ B).card ∧
      2 * n / 3 - (n + 2) / 3 - r - q * r ≤ (lowerJ3 n ℓ \ B).card := by
  rcases hInv with ⟨hMmid, _, hDisjMB, hMcard, hBcard, hGap⟩
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  let ℓ : ℕ := M.max' hMne
  have hℓMem : ℓ ∈ M := Finset.max'_mem M hMne
  have hℓMid := Finset.mem_Icc.mp (hMmid hℓMem)
  have hMsubJ2 : M ⊆ lowerJ2 n ℓ := fun y hy ↦
    mem_lowerJ2_iff.mpr ⟨(Finset.mem_Icc.mp (hMmid hy)).1, Finset.le_max' M y hy⟩
  have hJ2subMB : lowerJ2 n ℓ ⊆ M ∪ B := fun z hz ↦ by
    obtain ⟨hzLow, hzHi⟩ := mem_lowerJ2_iff.mp hz
    exact (eq_or_lt_of_le hzHi).elim (fun h ↦ h ▸ Finset.mem_union_left _ hℓMem)
      (hGap ℓ hℓMem z hzLow)
  have hJ2Eq : lowerJ2 n ℓ = M ∪ (lowerJ2 n ℓ ∩ B) := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hz ↦ (Finset.mem_union.mp (hJ2subMB hz)).elim Or.inl fun hzB ↦ Or.inr ⟨hz, hzB⟩,
      fun h ↦ h.elim (fun hzM ↦ hMsubJ2 hzM) And.left⟩
  have hCardJ2 : ℓ - (n + 2) / 3 = r + (lowerJ2 n ℓ ∩ B).card := by
    rw [← card_lowerJ2 n ℓ, congrArg Finset.card hJ2Eq,
      Finset.card_union_of_disjoint (hDisjMB.mono_right Finset.inter_subset_right), hMcard]
  have hDisjJ2J3B : Disjoint (lowerJ2 n ℓ ∩ B) (lowerJ3 n ℓ ∩ B) :=
    (disjoint_lowerJ2_lowerJ3 n ℓ).mono Finset.inter_subset_left Finset.inter_subset_left
  have hSumB23 : (lowerJ2 n ℓ ∩ B).card + (lowerJ3 n ℓ ∩ B).card ≤ q * r := by
    rw [← Finset.card_union_of_disjoint hDisjJ2J3B]
    exact (Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans hBcard
  have := Finset.card_sdiff_add_card_inter (lowerJ3 n ℓ) B
  have := card_lowerJ3 n ℓ
  exact ⟨ℓ, by omega, hℓMid.2, hMsubJ2, hJ2subMB, hCardJ2, by omega⟩

/-- Discrete double-counting Maker-win theorem with explicit round budget `r + 2`: if `1 ≤ q` and
`q * r ^ 2 < (2 * r - q) * (2 * n / 3 - (n + 2) / 3 - r - q * r)`, then Maker wins the
`(1, q)`-biased `3`-AP game on `[n]` in at most `r + 2` rounds. -/
theorem biasedMakerWins_threeAP_of_doubleCounting {n q r : ℕ} (hq : 1 ≤ q)
    (hArith : q * r ^ 2 < (2 * r - q) * (2 * n / 3 - (n + 2) / 3 - r - q * r)) :
    BiasedMakerWins 1 q (board n) (threeAPHypergraph n).makerFamily (r + 2) ∅ ∅ := by
  have hPos : 0 < (2 * r - q) * (2 * n / 3 - (n + 2) / 3 - r - q * r) := by omega
  have hFactor₁ : 0 < 2 * r - q := Nat.pos_of_mul_pos_right hPos
  have hFactor₂ : 0 < 2 * n / 3 - (n + 2) / 3 - r - q * r := Nat.pos_of_mul_pos_left hPos
  have hr : 1 ≤ r := by omega
  have hSpace : (n + 2) / 3 + (q + 1) * r ≤ 2 * n / 3 := by
    have : (q + 1) * r = r + q * r := by ring
    omega
  suffices hBack : ∀ k : ℕ, k ≤ r → ∀ D S : Finset ℕ, greedyStageInv n q (r - k) D S →
      BiasedMakerWins 1 q (board n) (threeAPHypergraph n).makerFamily (k + 2) D S by
    simpa using hBack r le_rfl ∅ ∅ (by simpa using greedyStageInv_zero n q)
  intro k
  induction k with
  | zero =>
    intro _ M B hInv
    rw [Nat.sub_zero] at hInv
    obtain ⟨ℓ, _, _, hMsubJ2, _, _, hJ3SdiffGe⟩ := greedyStageInv_terminal_bounds hr hInv
    have hMcard : M.card = r := hInv.2.2.2.1
    have hLt : B.card * M.card < (lowerJ3 n ℓ \ B).card * (2 * M.card - q) := by
      calc B.card * M.card = B.card * r := by rw [hMcard]
        _ ≤ (q * r) * r := Nat.mul_le_mul_right r hInv.2.2.2.2.1
        _ = q * r ^ 2 := by ring
        _ < (2 * r - q) * (2 * n / 3 - (n + 2) / 3 - r - q * r) := hArith
        _ ≤ (2 * r - q) * (lowerJ3 n ℓ \ B).card := Nat.mul_le_mul_left _ hJ3SdiffGe
        _ = (lowerJ3 n ℓ \ B).card * (2 * M.card - q) := by rw [hMcard, mul_comm]
    obtain ⟨i, hi, hGt⟩ := exists_reflectionThreat_move_in_lowerJ3 hMsubJ2 hLt
    exact biasedMakerWins_two_of_card_reflectionThreats_sdiff_gt hMsubJ2 hi hGt
  | succ k ih =>
    intro hk D S hInv
    obtain ⟨m, hmU, hAfterNe, hNextInv⟩ := greedyStageInv_step hq (by omega) hSpace hInv
    have hCard1 : ({m} : Finset ℕ).card = min 1 (board n \ (D ∪ S)).card := by
      rw [Finset.card_singleton]; exact (min_eq_left (Finset.card_pos.mpr ⟨m, hmU⟩)).symm
    refine BiasedMakerWins.step {m} (Finset.singleton_subset_iff.mpr hmU) hCard1 ⟨m, hmU⟩ ?_
    refine BiasedMakerWinsAfterBreaker.step hAfterNe fun Q hQsub hQcard ↦ ?_
    have hStepEq : r - (k + 1) + 1 = r - k := by omega
    exact ih (by omega) (D ∪ {m}) (S ∪ Q) (hStepEq ▸ hNextInv Q hQsub hQcard)

/-- Discrete double-counting Maker-win criterion for the `(1, q)`-biased `3`-AP game on `[n]`. -/
theorem makerWins_threeAP_of_doubleCounting {n q r : ℕ} (hq : 1 ≤ q)
    (hArith : q * r ^ 2 < (2 * r - q) * (2 * n / 3 - (n + 2) / 3 - r - q * r)) :
    MakerWinsBiased 1 q (board n) (threeAPHypergraph n).makerFamily :=
  ⟨r + 2, biasedMakerWins_threeAP_of_doubleCounting hq hArith⟩

/-- Concrete finite witness on `board 12`: Maker wins the `(1, 1)`-biased `3`-AP game on `[12]`
via the greedy-reflection double-counting strategy (`r = 1`). -/
theorem makerWins_threeAP_board_twelve :
    MakerWinsBiased 1 1 (board 12) (threeAPHypergraph 12).makerFamily :=
  makerWins_threeAP_of_doubleCounting (r := 1) le_rfl (by decide)

private lemma doubleCounting_bound_of_real_le {n q : ℕ} (hq : 1 ≤ q)
    (hn : lowerBoundConst * (q : ℝ) ^ 2 + 14 * (q : ℝ) + 13 ≤ (n : ℝ)) :
    q * ⌈lowerBoundParam * (q : ℝ)⌉₊ ^ 2 <
      (2 * ⌈lowerBoundParam * (q : ℝ)⌉₊ - q) *
        (2 * n / 3 - (n + 2) / 3 - ⌈lowerBoundParam * (q : ℝ)⌉₊ -
          q * ⌈lowerBoundParam * (q : ℝ)⌉₊) := by
  let r : ℕ := ⌈lowerBoundParam * (q : ℝ)⌉₊
  let x : ℝ := lowerBoundParam
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hxHalf : (1 / 2 : ℝ) < x := lowerBoundParam_gt_half
  have h2xPos : 0 < 2 * x - 1 := by linarith
  have hxPos : 0 < x := by linarith
  have hrGe : x * (q : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hrLt : (r : ℝ) < x * (q : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hDenGe : (2 * x - 1) * (q : ℝ) ≤ 2 * (r : ℝ) - (q : ℝ) := by linarith
  have hDenPos : 0 < 2 * (r : ℝ) - (q : ℝ) := by
    have : 0 < (2 * x - 1) * (q : ℝ) := by positivity
    linarith
  have hqLt2r : q < 2 * r := by
    have : (q : ℝ) < (2 * r : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hFracLt :
      3 * (q : ℝ) * (r : ℝ) ^ 2 / (2 * (r : ℝ) - (q : ℝ)) <
        3 * (x * (q : ℝ) + 1) ^ 2 / (2 * x - 1) := by
    have hrNonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hNumLt : 3 * (q : ℝ) * (r : ℝ) ^ 2 < 3 * (q : ℝ) * (x * (q : ℝ) + 1) ^ 2 := by
      have : (r : ℝ) ^ 2 < (x * (q : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    have hDivLe := div_le_div_of_nonneg_left (a := 3 * (q : ℝ) * (r : ℝ) ^ 2)
      (by positivity) (by positivity) hDenGe
    have hDivLt := div_lt_div_of_pos_right hNumLt (c := (2 * x - 1) * (q : ℝ)) (by positivity)
    have hCancel : 3 * (q : ℝ) * (x * (q : ℝ) + 1) ^ 2 / ((2 * x - 1) * (q : ℝ)) =
        3 * (x * (q : ℝ) + 1) ^ 2 / (2 * x - 1) := by
      have hqNe : (q : ℝ) ≠ 0 := by positivity
      field_simp [hqNe]
    linarith
  have hSq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hNe3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hLinCoeff : 3 * x + 3 + 6 * x / (2 * x - 1) < 14 := by
    have hSqrt : Real.sqrt 3 < (13 / 7 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 7)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hEq : 3 * x + 3 + 6 * x / (2 * x - 1) = (15 / 2 : ℝ) + (7 / 2 : ℝ) * Real.sqrt 3 := by
      rw [two_mul_lowerBoundParam_sub_one]
      change 3 * lowerBoundParam + 3 + 6 * lowerBoundParam / (1 / Real.sqrt 3) = _
      rw [lowerBoundParam_def]; field_simp [hNe3]; nlinarith [hSq3]
    linarith
  have hConstCoeff : 7 + 3 / (2 * x - 1) < 13 := by
    have hSqrt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [two_mul_lowerBoundParam_sub_one]; field_simp [hNe3]; linarith
  have hTotalLtN : 3 * (r : ℝ) + 3 * (q : ℝ) * (r : ℝ) +
      3 * (q : ℝ) * (r : ℝ) ^ 2 / (2 * (r : ℝ) - (q : ℝ)) + 4 < (n : ℝ) := by
    have hExpand : 3 * (x * (q : ℝ) + 1) + 3 * (q : ℝ) * (x * (q : ℝ) + 1) +
        3 * (x * (q : ℝ) + 1) ^ 2 / (2 * x - 1) + 4 =
      (3 * x + 3 * x ^ 2 / (2 * x - 1)) * (q : ℝ) ^ 2 +
        (3 * x + 3 + 6 * x / (2 * x - 1)) * (q : ℝ) + (7 + 3 / (2 * x - 1)) := by
      have hNe : 2 * x - 1 ≠ 0 := h2xPos.ne'
      field_simp [hNe]; ring
    rw [lowerBoundConst_eq_opt] at hExpand
    have hQR : 3 * (q : ℝ) * (r : ℝ) < 3 * (q : ℝ) * (x * (q : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hrLt (by positivity)
    have hMulLin : (3 * x + 3 + 6 * x / (2 * x - 1)) * (q : ℝ) < 14 * (q : ℝ) :=
      mul_lt_mul_of_pos_right hLinCoeff (by positivity)
    linarith
  have hDivModReal : ((n : ℝ) - 4) / 3 ≤ ((2 * n / 3 : ℕ) : ℝ) - (((n + 2) / 3 : ℕ) : ℝ) := by
    have hNat : n + 3 * ((n + 2) / 3) ≤ 3 * (2 * n / 3) + 4 := by omega
    have hCast : (n : ℝ) + 3 * (((n + 2) / 3 : ℕ) : ℝ) ≤ 3 * ((2 * n / 3 : ℕ) : ℝ) + 4 := by
      exact_mod_cast hNat
    linarith
  have hSpaceNat : (n + 2) / 3 + r + q * r < 2 * n / 3 := by
    have : 0 ≤ 3 * (q : ℝ) * (r : ℝ) ^ 2 / (2 * (r : ℝ) - (q : ℝ)) := by positivity
    have hReal : (((n + 2) / 3 + r + q * r : ℕ) : ℝ) < ((2 * n / 3 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hReal
  have hMulLtReal : (q : ℝ) * (r : ℝ) ^ 2 < (2 * (r : ℝ) - (q : ℝ)) *
      (((2 * n / 3 : ℕ) : ℝ) - (((n + 2) / 3 : ℕ) : ℝ) - (r : ℝ) - (q : ℝ) * (r : ℝ)) := by
    have hCancel := mul_div_cancel₀ (3 * (q : ℝ) * (r : ℝ) ^ 2) hDenPos.ne'
    have hLower : 3 * (q : ℝ) * (r : ℝ) ^ 2 / (2 * (r : ℝ) - (q : ℝ)) <
        3 * (((2 * n / 3 : ℕ) : ℝ) - (((n + 2) / 3 : ℕ) : ℝ) - (r : ℝ) - (q : ℝ) * (r : ℝ)) := by
      linarith
    have := mul_lt_mul_of_pos_left hLower hDenPos
    linarith
  have hCastGoal : ((q * r ^ 2 : ℕ) : ℝ) <
      (((2 * r - q) * (2 * n / 3 - (n + 2) / 3 - r - q * r) : ℕ) : ℝ) := by
    have hle₁ : (n + 2) / 3 ≤ 2 * n / 3 := by omega
    have hle₂ : r ≤ 2 * n / 3 - (n + 2) / 3 := by omega
    have hle₃ : q * r ≤ 2 * n / 3 - (n + 2) / 3 - r := by omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hqLt2r.le, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub hle₃, Nat.cast_sub hle₂, Nat.cast_sub hle₁, Nat.cast_mul]
    exact hMulLtReal
  exact_mod_cast hCastGoal

/-- Explicit finite-`n` Maker-win lower-bound theorem: whenever `1 ≤ q` and
`lowerBoundConst * q^2 + 14 * q + 13 ≤ n`, Maker has a winning strategy in the `(1, q)`-biased
`3`-AP game on `[n]`. -/
theorem makerWins_threeAP_of_lowerBound {n q : ℕ} (hq : 1 ≤ q)
    (hn : lowerBoundConst * (q : ℝ) ^ 2 + 14 * (q : ℝ) + 13 ≤ (n : ℝ)) :
    MakerWinsBiased 1 q (board n) (threeAPHypergraph n).makerFamily :=
  makerWins_threeAP_of_doubleCounting hq (doubleCounting_bound_of_real_le hq hn)

/-- Explicit non-asymptotic lower bound on the `3`-AP threshold bias: for every `n : ℕ`,
`√(n / (3 + (3 / 2) * √3)) - 2 ≤ threeAPThresholdBias n`. -/
theorem threeAPThresholdBias_ge_sqrt_sub_two (n : ℕ) :
    Real.sqrt ((n : ℝ) / lowerBoundConst) - 2 ≤ (threeAPThresholdBias n : ℝ) := by
  let q : ℕ := threeAPThresholdBias n
  have hNotMaker : ¬ MakerWinsBiased 1 q (board n) (threeAPHypergraph n).makerFamily :=
    breakerWinsBiased_iff_not_makerWinsBiased.mp (breakerWins_threeAPThresholdBias n)
  have hnLt : (n : ℝ) < lowerBoundConst * (q : ℝ) ^ 2 + 14 * (q : ℝ) + 13 := by
    by_contra! hGe
    exact hNotMaker (makerWins_threeAP_of_lowerBound (one_le_threeAPThresholdBias n) hGe)
  have hConstGe : (11 / 2 : ℝ) < lowerBoundConst := by
    rw [lowerBoundConst_def]
    have : (5 / 3 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hqNonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hDivLe : (n : ℝ) / lowerBoundConst ≤ ((q : ℝ) + 2) ^ 2 :=
    (div_le_iff₀ lowerBoundConst_pos).mpr (by nlinarith)
  have hSqrtLe : Real.sqrt ((n : ℝ) / lowerBoundConst) ≤ (q : ℝ) + 2 :=
    (Real.sqrt_le_sqrt hDivLe).trans_eq (Real.sqrt_sq (by positivity))
  linarith

/-- Existential `O(1)`-additive lower bound on the `3`-AP threshold bias: there exists `C ≥ 0`
such that `√(n / lowerBoundConst) - C ≤ threeAPThresholdBias n` for every `n : ℕ`. -/
theorem threeAPThresholdBias_ge_sqrt_sub :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, Real.sqrt ((n : ℝ) / lowerBoundConst) - C ≤ (threeAPThresholdBias n : ℝ) :=
  ⟨2, by norm_num, threeAPThresholdBias_ge_sqrt_sub_two⟩

/-- Asymptotic lower bound on the `3`-AP threshold bias: there exists a sequence `o : ℕ → ℝ` with
`o =o[atTop] 1` such that `(1 + o n) * √(n / (3 + (3 / 2) * √3)) ≤ threeAPThresholdBias n` for
every `n : ℕ`. -/
theorem threeAPThresholdBias_lower_asymptotic :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ n : ℕ,
        (1 + o n) * Real.sqrt ((n : ℝ) / lowerBoundConst) ≤ (threeAPThresholdBias n : ℝ) := by
  refine ⟨fun n ↦ -2 / Real.sqrt ((n : ℝ) / lowerBoundConst), ?_, fun n ↦ ?_⟩
  · rw [Pi.one_def, isLittleO_one_iff]
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.atTop_div_const lowerBoundConst_pos tendsto_natCast_atTop_atTop))
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hNe : Real.sqrt ((n : ℝ) / lowerBoundConst) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos hnPos lowerBoundConst_pos)).ne'
      have hEq : (1 + -2 / Real.sqrt ((n : ℝ) / lowerBoundConst)) *
          Real.sqrt ((n : ℝ) / lowerBoundConst) =
          Real.sqrt ((n : ℝ) / lowerBoundConst) - 2 := by field_simp [hNe]; ring
      rw [hEq]
      exact threeAPThresholdBias_ge_sqrt_sub_two n

end Papers.arxiv_2109_03083

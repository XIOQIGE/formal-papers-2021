/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Sho Suda, Akane Urano,
   "Mutually orthogonal Sudoku Latin squares and their graphs", arXiv:2111.04992,
   https://arxiv.org/abs/2111.04992, DOI: https://doi.org/10.1007/s00373-023-02718-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04992.CycleSwitchingSpectrum

import Mathlib.Tactic.FinCases

/-!
# Examples 5.3, 5.4, and 5.5 for Cycle Switching on Sudoku Latin Squares

This module formalizes the three worked examples at the end of Section 5 (`main.tex:861-970`)
of `arXiv:2111.04992` (S. Kubota, S. Suda, and A. Urano, *Mutually orthogonal Sudoku Latin
squares and their graphs*):

1. **Example 5.3 (`main.tex:861-884`, order `4` of type `(2, 2)`)**:
   `ex52L1`, `ex52L2`, `spectrumMultiset_moslsGraph_ex52L1`, and
   `spectrumMultiset_moslsGraph_ex52L2`.
2. **Example 5.4 (`main.tex:886-912`, order `6` of type `(2, 3)`)**:
   `ex53L1`, `ex53L2`, `spectrumMultiset_moslsGraph_ex53L2`, and
   `spectrumMultiset_moslsGraph_ex53L2_ne_printed`.
3. **Example 5.5 (`main.tex:914-970`, order `9` of type `(3, 3)`)**:
   `ex54L2`, `spectrumMultiset_moslsGraph_ex54L1`, and
   `spectrumMultiset_moslsGraph_ex54L2`.

## Main declarations

- `ex52L1`, `ex52L2`, `isSudoku_and_bp_ex52L1`,
  `spectrumMultiset_moslsGraph_ex52L1`, `spectrumMultiset_moslsGraph_ex52L2`: Example 5.3.
- `ex53L1`, `ex53L2`, `ex53L2_eq_blockRowTranspositionSwitch`,
  `spectrumMultiset_moslsGraph_ex53L2`, `spectrumMultiset_moslsGraph_ex53L2_ne_printed`:
  Example 5.4 and the printed multiset discrepancy witness.
- `ex54L2`, `spectrumMultiset_moslsGraph_ex54L1`, `spectrumMultiset_moslsGraph_ex54L2`:
  Example 5.5.

## Source correspondence

Corresponds to `main.tex`, Section 5, Examples 5.3–5.5
(`main.tex:861-970`, numbered after Remark 5.1 and Theorem 5.2).

## Formalization notes

In Example 5.4 (`main.tex:910`, order `6` of type `(2, 3)`), the printed spectrum of `A_{L_2}`
reads `{[17]^1, [-5]^2, [-4]^5, [-2]^9, [-1]^2, [1]^4, [2]^5, [4]^1, [5]^3, ...}`, decrementing
the multiplicities of `-4` and `2` instead of `-5` and `1` when subtracting
`X = {-2, -5, 4, 1}` from `Spec(A_{L_1})`. The true spectrum
`{[17]^1, [-5]^1, [-4]^6, [-2]^9, [-1]^2, [1]^3, [2]^6, [4]^1, [5]^3, ...}` is proved in
`spectrumMultiset_moslsGraph_ex53L2`, and the discrepancy at `-5` is established in
`spectrumMultiset_moslsGraph_ex53L2_ne_printed`.
-/

@[expose] public section

namespace Papers.arxiv_2111_04992

open SimpleGraph _root_.Matrix LatinSquare

private lemma multiset_count_cons_real (x a : ℝ) (s : Multiset ℝ) :
    Multiset.count x (a ::ₘ s) = (if a = x then 1 else 0) + Multiset.count x s := by
  by_cases h : a = x
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

private lemma multiset_count_singleton_real (x a : ℝ) :
    Multiset.count x ({a} : Multiset ℝ) = if a = x then 1 else 0 := by
  by_cases h : a = x
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ### Example 5.3 (`main.tex:861-884`, order `4` of type `(2, 2)`) -/

section Example52

/-- Order-`4` Sudoku Latin square `L₁` of Example 5.3 (`main.tex:864-869`, `0`-indexed). -/
def ex52L1 : LatinSquare (Fin (2 * 2)) := remarkCycleSwitchL1

/-- Order-`4` Sudoku Latin square `L₂` of Example 5.3 (`main.tex:869-874`, `0`-indexed). -/
def ex52L2 : LatinSquare (Fin (2 * 2)) where
  toFun := ![![0, 1, 2, 3], ![2, 3, 1, 0], ![1, 0, 3, 2], ![3, 2, 0, 1]]
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- `ex52L1` is a block-permutational Sudoku Latin square of type `(2, 2)`. -/
theorem isSudoku_and_bp_ex52L1 :
    IsSudoku ex52L1 (q := 2) (r := 2) ∧ IsBlockPermutational ex52L1 (q := 2) (r := 2) := by
  refine ⟨isSudoku_remarkCycleSwitchL1, ?_⟩
  rw [isBlockPermutational_iff_exists_perm]
  intro i₁ i₂ j₁ j₂
  let s := Equiv.swap (0 : Fin 2) 1
  have h0 : ∀ (i j : Fin 2), ∃ (σ τ : Equiv.Perm (Fin 2)),
      ∀ k l, sudokuBlock ex52L1 (q := 2) (r := 2) i j k l =
        sudokuBlock ex52L1 (q := 2) (r := 2) 0 0 (σ k) (τ l) := by
    let P : Fin 2 → Fin 2 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) :=
      ![![(1, 1), (s, 1)], ![(1, s), (s, s)]]
    intro i j; refine ⟨(P i j).1, (P i j).2, fun k l ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  obtain ⟨σ₁, τ₁, h₁⟩ := h0 i₁ j₁; obtain ⟨σ₂, τ₂, h₂⟩ := h0 i₂ j₂
  refine ⟨σ₂⁻¹ * σ₁, τ₂⁻¹ * τ₁, fun k l ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, h₁, h₂, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Spectrum of `A_{L_1}` in Example 5.3 (`main.tex:879`):
`Spec(A_{L_1}) = {[10]^1, [-4]^2, [-2]^4, [2]^3, [0]^6}`. -/
theorem spectrumMultiset_moslsGraph_ex52L1 :
    (moslsGraph (fun _ : Fin 1 ↦ ex52L1) Finset.univ).spectrumMultiset =
      Multiset.replicate 1 10 + Multiset.replicate 2 (-4) +
        Multiset.replicate 4 (-2) + Multiset.replicate 3 2 + Multiset.replicate 6 0 := by
  let L : Fin 1 → LatinSquare (Fin (2 * 2)) := fun _ ↦ ex52L1
  have hL : AreMutuallyOrthogonal L := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  change (moslsGraph L Finset.univ).spectrumMultiset = _
  rw [spectrumMultiset_moslsGraph_of_isBlockPermutational (q := 2) (r := 2) (by omega) (by omega)
    hL (fun _ ↦ isSudoku_and_bp_ex52L1.1) (fun _ ↦ isSudoku_and_bp_ex52L1.2), Fintype.card_fin]
  ext x; simp only [Multiset.count_add, Multiset.count_replicate]; norm_num
  rcases eq_or_ne x 10 with rfl | h10; · norm_num
  rcases eq_or_ne x (-4) with rfl | hm4; · norm_num
  rcases eq_or_ne x (-2) with rfl | hm2; · norm_num
  rcases eq_or_ne x 2 with rfl | h2; · norm_num
  rcases eq_or_ne x 0 with rfl | h0; · norm_num
  simp [h10.symm, hm4.symm, hm2.symm, h2.symm, h0.symm]

/-- Spectrum of `A_{L_2}` in Example 5.3 (`main.tex:880`):
`Spec(A_{L_2}) = {[10]^1, [-4]^1, [-1 - √5]^2, [-2]^3, [2]^2, [-1 + √5]^2, [0]^5}`. -/
theorem spectrumMultiset_moslsGraph_ex52L2 :
    (moslsGraph (fun _ : Fin 1 ↦ ex52L2) Finset.univ).spectrumMultiset =
      Multiset.replicate 1 10 + Multiset.replicate 1 (-4) +
        Multiset.replicate 2 (-1 - Real.sqrt 5) + Multiset.replicate 3 (-2) +
        Multiset.replicate 2 2 + Multiset.replicate 2 (-1 + Real.sqrt 5) +
        Multiset.replicate 5 0 := by
  let L₁T := sudokuTranspose ex52L1
  have hSudT : IsSudoku L₁T (q := 2) (r := 2) :=
    IsSudoku.transpose isSudoku_and_bp_ex52L1.1
  have hBPT : IsBlockPermutational L₁T (q := 2) (r := 2) :=
    IsBlockPermutational.transpose isSudoku_and_bp_ex52L1.2
  have hcolT : SameFirstBlockCol L₁T 0 1 := ⟨0, 0, 1, by decide, by decide⟩
  let L₂T := blockRowTranspositionSwitch L₁T hSudT hBPT 0 1 hcolT
  let σR : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let ρ := sudokuBlockRowPerm (q := 2) (r := 2) σR (fun _ ↦ 1)
  let γ := sudokuBlockColPerm (q := 2) (r := 2) 1 (fun _ ↦ Equiv.swap 0 1)
  have htrans :
      (fun _ : Fin 1 ↦ (sudokuTranspose ex52L2).isotopicMap ρ γ (Equiv.refl _)) =
      (fun _ : Fin 1 ↦ L₂T) := by
    funext m; fin_cases m
    ext i j
    simp only [L₂T, blockRowTranspositionSwitch_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hiso : moslsGraph (fun _ : Fin 1 ↦ ex52L2) Finset.univ ≃g
      moslsGraph (fun _ : Fin 1 ↦ L₂T) Finset.univ := by
    refine (moslsGraphSudokuTransposeIso (fun _ : Fin 1 ↦ ex52L2) Finset.univ).trans ?_
    have hbp := moslsGraphBlockPermIso (fun _ : Fin 1 ↦ sudokuTranspose ex52L2) Finset.univ
      σR (fun _ ↦ 1) 1 (fun _ ↦ Equiv.swap 0 1)
    rwa [htrans] at hbp
  have hspecL₁T : (moslsGraph (fun _ : Fin 1 ↦ L₁T) Finset.univ).spectrumMultiset =
      (moslsGraph (fun _ : Fin 1 ↦ ex52L1) Finset.univ).spectrumMultiset :=
    (moslsGraphSudokuTransposeIso (fun _ : Fin 1 ↦ ex52L1) Finset.univ).symm.spectrumMultiset_eq
  rw [hiso.spectrumMultiset_eq]
  have hmain := spectrumMultiset_moslsGraph_blockRowTranspositionSwitch
    (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) hSudT hBPT (by decide : (0 : Fin (2 * 2)) ≠ 1) hcolT
  dsimp only at hmain
  rw [hspecL₁T, spectrumMultiset_moslsGraph_ex52L1] at hmain
  have hsqrt20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hnew : cycleSwitchNewEigenvalues 2 2 =
      {-1 + Real.sqrt 5, -1 - Real.sqrt 5, -1 + Real.sqrt 5, -1 - Real.sqrt 5} := by
    rw [cycleSwitchNewEigenvalues_def]
    simp only [Nat.cast_ofNat]
    have h0 : ((2 : ℝ) ^ 2 + 1) * (2 : ℝ) ^ 2 +
        2 * 2 * (2 - 2) * Real.sqrt (2 ^ 2 + 4 * 2 - 4) = 20 := by ring
    have h1 : ((2 : ℝ) ^ 2 + 1) * (2 : ℝ) ^ 2 -
        2 * 2 * (2 - 2) * Real.sqrt (2 ^ 2 + 4 * 2 - 4) = 20 := by ring
    rw [h0, h1, hsqrt20]
    simp only [Multiset.insert_eq_cons]
    refine congrArg₂ (· ::ₘ ·) (by ring) (congrArg₂ (· ::ₘ ·) (by ring)
      (congrArg₂ (· ::ₘ ·) (by ring) (congrArg₂ (· ::ₘ ·) (by ring) rfl)))
  rw [hnew] at hmain
  set s := (moslsGraph (fun _ : Fin 1 ↦ L₂T) Finset.univ).spectrumMultiset
  norm_num at hmain
  have h10_ne : (10 : ℝ) ≠ -1 + Real.sqrt 5 ∧ (10 : ℝ) ≠ -1 - Real.sqrt 5 := by
    have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    constructor <;> linarith
  have hm4_ne : (-4 : ℝ) ≠ -1 + Real.sqrt 5 ∧ (-4 : ℝ) ≠ -1 - Real.sqrt 5 := by
    have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    constructor <;> linarith
  have hm2_ne : (-2 : ℝ) ≠ -1 + Real.sqrt 5 ∧ (-2 : ℝ) ≠ -1 - Real.sqrt 5 := by
    have : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    constructor <;> linarith
  have h2_ne : (2 : ℝ) ≠ -1 + Real.sqrt 5 ∧ (2 : ℝ) ≠ -1 - Real.sqrt 5 := by
    have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    constructor <;> linarith
  have h0_ne : (0 : ℝ) ≠ -1 + Real.sqrt 5 ∧ (0 : ℝ) ≠ -1 - Real.sqrt 5 := by
    have : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    constructor <;> linarith
  have hp_ne_m : -1 + Real.sqrt 5 ≠ -1 - Real.sqrt 5 := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  ext x
  have hcx := congrArg (Multiset.count x) hmain
  simp only [Multiset.count_add, multiset_count_cons_real,
    multiset_count_singleton_real, Multiset.count_replicate] at hcx ⊢
  rcases eq_or_ne x 10 with rfl | h10
  · simp only [show (-4 : ℝ) ≠ 10 by norm_num, show (-2 : ℝ) ≠ 10 by norm_num,
      show (2 : ℝ) ≠ 10 by norm_num, show (0 : ℝ) ≠ 10 by norm_num,
      h10_ne.1.symm, h10_ne.2.symm, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-4) with rfl | hm4
  · simp only [show (10 : ℝ) ≠ -4 by norm_num, show (-2 : ℝ) ≠ -4 by norm_num,
      show (2 : ℝ) ≠ -4 by norm_num, show (0 : ℝ) ≠ -4 by norm_num,
      hm4_ne.1.symm, hm4_ne.2.symm, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-2) with rfl | hm2
  · simp only [show (10 : ℝ) ≠ -2 by norm_num, show (-4 : ℝ) ≠ -2 by norm_num,
      show (2 : ℝ) ≠ -2 by norm_num, show (0 : ℝ) ≠ -2 by norm_num,
      hm2_ne.1.symm, hm2_ne.2.symm, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 2 with rfl | h2
  · simp only [show (10 : ℝ) ≠ 2 by norm_num, show (-4 : ℝ) ≠ 2 by norm_num,
      show (-2 : ℝ) ≠ 2 by norm_num, show (0 : ℝ) ≠ 2 by norm_num,
      h2_ne.1.symm, h2_ne.2.symm, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 0 with rfl | h0
  · simp only [show (10 : ℝ) ≠ 0 by norm_num, show (-4 : ℝ) ≠ 0 by norm_num,
      show (-2 : ℝ) ≠ 0 by norm_num, show (2 : ℝ) ≠ 0 by norm_num,
      h0_ne.1.symm, h0_ne.2.symm, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-1 + Real.sqrt 5) with rfl | hp
  · simp only [h10_ne.1, hm4_ne.1, hm2_ne.1, h2_ne.1, h0_ne.1, hp_ne_m.symm, ↓reduceIte] at hcx ⊢
    omega
  rcases eq_or_ne x (-1 - Real.sqrt 5) with rfl | hm
  · simp only [h10_ne.2, hm4_ne.2, hm2_ne.2, h2_ne.2, h0_ne.2, hp_ne_m, ↓reduceIte] at hcx ⊢
    omega
  simp only [h10.symm, hm4.symm, hm2.symm, h2.symm, h0.symm, hp.symm, hm.symm, ↓reduceIte] at hcx ⊢
  omega

end Example52

/-! ### Example 5.4 (`main.tex:886-912`, order `6` of type `(2, 3)`) -/

section Example53

/-- Order-`6` Sudoku Latin square `L₁` of Example 5.4 (`main.tex:888-896`, `0`-indexed). -/
def ex53L1 : LatinSquare (Fin (2 * 3)) := orderSixSudoku

/-- Order-`6` Sudoku Latin square `L₂` of Example 5.4 (`main.tex:896-905`, `0`-indexed). -/
def ex53L2 : LatinSquare (Fin (2 * 3)) where
  toFun :=
    ![![3, 1, 2, 0, 4, 5], ![0, 4, 5, 3, 1, 2], ![1, 2, 0, 4, 5, 3],
      ![4, 5, 3, 1, 2, 0], ![2, 0, 1, 5, 3, 4], ![5, 3, 4, 2, 0, 1]]
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- `ex53L2` equals `blockRowTranspositionSwitch ex53L1 ... 0 3`. -/
theorem ex53L2_eq_blockRowTranspositionSwitch :
    ex53L2 = blockRowTranspositionSwitch ex53L1 isSudoku_orderSixSudoku
      isBlockPermutational_orderSixSudoku 0 3 ⟨0, 0, 1, by decide, by decide⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact spectrum of `A_{L_2}` in Example 5.4 (`main.tex:910`, corrected multiplicities):
`{[17]^1, [-5]^1, [-4]^6, [-2]^9, [-1]^2, [1]^3, [2]^6, [4]^1, [5]^3}` plus
`cycleSwitchNewEigenvalues 2 3`. -/
theorem spectrumMultiset_moslsGraph_ex53L2 :
    (moslsGraph (fun _ : Fin 1 ↦ ex53L2) Finset.univ).spectrumMultiset =
      Multiset.replicate 1 17 + Multiset.replicate 1 (-5) + Multiset.replicate 6 (-4) +
        Multiset.replicate 9 (-2) + Multiset.replicate 2 (-1) + Multiset.replicate 3 1 +
        Multiset.replicate 6 2 + Multiset.replicate 1 4 + Multiset.replicate 3 5 +
        cycleSwitchNewEigenvalues 2 3 := by
  rw [ex53L2_eq_blockRowTranspositionSwitch]
  change (moslsGraph (fun _ : Fin 1 ↦ blockRowTranspositionSwitch orderSixSudoku
    isSudoku_orderSixSudoku isBlockPermutational_orderSixSudoku 0 3 ⟨0, 0, 1, by decide, by decide⟩)
    Finset.univ).spectrumMultiset = _
  have hmain := spectrumMultiset_moslsGraph_blockRowTranspositionSwitch
    (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) isSudoku_orderSixSudoku
    isBlockPermutational_orderSixSudoku (by decide : (0 : Fin (2 * 3)) ≠ 3)
    ⟨0, 0, 1, by decide, by decide⟩
  dsimp only at hmain
  rw [spectrumMultiset_moslsGraph_orderSix] at hmain
  set s := (moslsGraph (fun _ : Fin 1 ↦ blockRowTranspositionSwitch orderSixSudoku
    isSudoku_orderSixSudoku isBlockPermutational_orderSixSudoku 0 3 ⟨0, 0, 1, by decide, by decide⟩)
    Finset.univ).spectrumMultiset
  set c := cycleSwitchNewEigenvalues 2 3
  norm_num at hmain
  ext x
  have hcx := congrArg (Multiset.count x) hmain
  simp only [Multiset.count_add, multiset_count_cons_real,
    multiset_count_singleton_real, Multiset.count_replicate] at hcx ⊢
  rcases eq_or_ne x 17 with rfl | h17
  · simp only [show (-5 : ℝ) ≠ 17 by norm_num, show (-4 : ℝ) ≠ 17 by norm_num,
      show (-2 : ℝ) ≠ 17 by norm_num, show (-1 : ℝ) ≠ 17 by norm_num,
      show (1 : ℝ) ≠ 17 by norm_num, show (2 : ℝ) ≠ 17 by norm_num,
      show (4 : ℝ) ≠ 17 by norm_num, show (5 : ℝ) ≠ 17 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-5) with rfl | hm5
  · simp only [show (17 : ℝ) ≠ -5 by norm_num, show (-4 : ℝ) ≠ -5 by norm_num,
      show (-2 : ℝ) ≠ -5 by norm_num, show (-1 : ℝ) ≠ -5 by norm_num,
      show (1 : ℝ) ≠ -5 by norm_num, show (2 : ℝ) ≠ -5 by norm_num,
      show (4 : ℝ) ≠ -5 by norm_num, show (5 : ℝ) ≠ -5 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-4) with rfl | hm4
  · simp only [show (17 : ℝ) ≠ -4 by norm_num, show (-5 : ℝ) ≠ -4 by norm_num,
      show (-2 : ℝ) ≠ -4 by norm_num, show (-1 : ℝ) ≠ -4 by norm_num,
      show (1 : ℝ) ≠ -4 by norm_num, show (2 : ℝ) ≠ -4 by norm_num,
      show (4 : ℝ) ≠ -4 by norm_num, show (5 : ℝ) ≠ -4 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-2) with rfl | hm2
  · simp only [show (17 : ℝ) ≠ -2 by norm_num, show (-5 : ℝ) ≠ -2 by norm_num,
      show (-4 : ℝ) ≠ -2 by norm_num, show (-1 : ℝ) ≠ -2 by norm_num,
      show (1 : ℝ) ≠ -2 by norm_num, show (2 : ℝ) ≠ -2 by norm_num,
      show (4 : ℝ) ≠ -2 by norm_num, show (5 : ℝ) ≠ -2 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-1) with rfl | hm1
  · simp only [show (17 : ℝ) ≠ -1 by norm_num, show (-5 : ℝ) ≠ -1 by norm_num,
      show (-4 : ℝ) ≠ -1 by norm_num, show (-2 : ℝ) ≠ -1 by norm_num,
      show (1 : ℝ) ≠ -1 by norm_num, show (2 : ℝ) ≠ -1 by norm_num,
      show (4 : ℝ) ≠ -1 by norm_num, show (5 : ℝ) ≠ -1 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 1 with rfl | h1
  · simp only [show (17 : ℝ) ≠ 1 by norm_num, show (-5 : ℝ) ≠ 1 by norm_num,
      show (-4 : ℝ) ≠ 1 by norm_num, show (-2 : ℝ) ≠ 1 by norm_num,
      show (-1 : ℝ) ≠ 1 by norm_num, show (2 : ℝ) ≠ 1 by norm_num,
      show (4 : ℝ) ≠ 1 by norm_num, show (5 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 2 with rfl | h2
  · simp only [show (17 : ℝ) ≠ 2 by norm_num, show (-5 : ℝ) ≠ 2 by norm_num,
      show (-4 : ℝ) ≠ 2 by norm_num, show (-2 : ℝ) ≠ 2 by norm_num,
      show (-1 : ℝ) ≠ 2 by norm_num, show (1 : ℝ) ≠ 2 by norm_num,
      show (4 : ℝ) ≠ 2 by norm_num, show (5 : ℝ) ≠ 2 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 4 with rfl | h4
  · simp only [show (17 : ℝ) ≠ 4 by norm_num, show (-5 : ℝ) ≠ 4 by norm_num,
      show (-4 : ℝ) ≠ 4 by norm_num, show (-2 : ℝ) ≠ 4 by norm_num,
      show (-1 : ℝ) ≠ 4 by norm_num, show (1 : ℝ) ≠ 4 by norm_num,
      show (2 : ℝ) ≠ 4 by norm_num, show (5 : ℝ) ≠ 4 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 5 with rfl | h5
  · simp only [show (17 : ℝ) ≠ 5 by norm_num, show (-5 : ℝ) ≠ 5 by norm_num,
      show (-4 : ℝ) ≠ 5 by norm_num, show (-2 : ℝ) ≠ 5 by norm_num,
      show (-1 : ℝ) ≠ 5 by norm_num, show (1 : ℝ) ≠ 5 by norm_num,
      show (2 : ℝ) ≠ 5 by norm_num, show (4 : ℝ) ≠ 5 by norm_num, ↓reduceIte] at hcx ⊢; omega
  simp only [h17.symm, hm5.symm, hm4.symm, hm2.symm, hm1.symm, h1.symm, h2.symm, h4.symm, h5.symm,
    ↓reduceIte] at hcx ⊢
  omega

/-- Discrepancy witness for Example 5.4 (`main.tex:910`): the printed multiset has `[-5]^2`
(count `2` at `-5`), whereas the true spectrum of `A_{L_2}` has `[-5]^1` (count `1` at `-5`). -/
theorem spectrumMultiset_moslsGraph_ex53L2_ne_printed :
    (moslsGraph (fun _ : Fin 1 ↦ ex53L2) Finset.univ).spectrumMultiset ≠
      Multiset.replicate 1 17 + Multiset.replicate 2 (-5) + Multiset.replicate 5 (-4) +
        Multiset.replicate 9 (-2) + Multiset.replicate 2 (-1) + Multiset.replicate 4 1 +
        Multiset.replicate 5 2 + Multiset.replicate 1 4 + Multiset.replicate 3 5 +
        cycleSwitchNewEigenvalues 2 3 := by
  intro heq
  have h1 := congrArg (Multiset.count (-5 : ℝ)) spectrumMultiset_moslsGraph_ex53L2
  have h2 := congrArg (Multiset.count (-5 : ℝ)) heq
  simp only [Multiset.count_add, Multiset.count_replicate] at h1 h2
  norm_num at h1 h2
  omega

end Example53

/-! ### Example 5.5 (`main.tex:914-970`, order `9` of type `(3, 3)`) -/

section Example54

/-- Order-`9` Sudoku Latin square `L₂` of Example 5.5 (`main.tex:930-942`, `0`-indexed). -/
def ex54L2 : LatinSquare (Fin (3 * 3)) where
  toFun :=
    ![![4, 5, 3, 7, 8, 6, 0, 2, 1],
      ![8, 6, 7, 2, 0, 1, 5, 3, 4],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8],
      ![2, 0, 1, 5, 3, 4, 8, 6, 7],
      ![3, 4, 5, 6, 7, 8, 1, 0, 2],
      ![7, 8, 6, 1, 2, 0, 4, 5, 3],
      ![6, 7, 8, 0, 1, 2, 3, 4, 5],
      ![1, 2, 0, 4, 5, 3, 7, 8, 6],
      ![5, 3, 4, 8, 6, 7, 2, 1, 0]]
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Spectrum of `A_{L_1}` (`orderNineSudoku`) in Example 5.5 (`main.tex:947-955`):
`Spec(A_{L_1}) = {[28]^1, [10]^4, [7]^4, [-5]^{20}, [4]^{16}, [-2]^{32}, [1]^4}`. -/
theorem spectrumMultiset_moslsGraph_ex54L1 :
    (moslsGraph (fun _ : Fin 1 ↦ (orderNineSudoku : LatinSquare (Fin (3 * 3))))
      Finset.univ).spectrumMultiset =
      Multiset.replicate 1 28 + Multiset.replicate 4 10 + Multiset.replicate 4 7 +
        Multiset.replicate 20 (-5) + Multiset.replicate 16 4 + Multiset.replicate 32 (-2) +
        Multiset.replicate 4 1 := by
  let L : Fin 1 → LatinSquare (Fin (3 * 3)) := fun _ ↦ orderNineSudoku
  have hL : AreMutuallyOrthogonal L := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  change (moslsGraph L Finset.univ).spectrumMultiset = _
  rw [spectrumMultiset_moslsGraph_of_isBlockPermutational (q := 3) (r := 3) (by omega) (by omega)
    hL (fun _ ↦ isSudoku_orderNineSudoku) (fun _ ↦ isBlockPermutational_orderNineSudoku),
    Fintype.card_fin]
  ext x; simp only [Multiset.count_add, Multiset.count_replicate]; norm_num
  rcases eq_or_ne x 28 with rfl | h28; · norm_num
  rcases eq_or_ne x 10 with rfl | h10; · norm_num
  rcases eq_or_ne x 7 with rfl | h7; · norm_num
  rcases eq_or_ne x (-5) with rfl | hm5; · norm_num
  rcases eq_or_ne x 4 with rfl | h4; · norm_num
  rcases eq_or_ne x (-2) with rfl | hm2; · norm_num
  rcases eq_or_ne x 1 with rfl | h1; · norm_num
  simp [h28.symm, h10.symm, h7.symm, hm5.symm, h4.symm, hm2.symm, h1.symm]

/-- Spectrum of `A_{L_2}` in Example 5.5 (`main.tex:956-969`):
`{[28]^1, [10]^4, [7]^3, [-5]^{19}, [4]^{15}, [-2]^{31}, [1]^4} + cycleSwitchNewEigenvalues 3 3`. -/
theorem spectrumMultiset_moslsGraph_ex54L2 :
    (moslsGraph (fun _ : Fin 1 ↦ ex54L2) Finset.univ).spectrumMultiset =
      Multiset.replicate 1 28 + Multiset.replicate 4 10 + Multiset.replicate 3 7 +
        Multiset.replicate 19 (-5) + Multiset.replicate 15 4 + Multiset.replicate 31 (-2) +
        Multiset.replicate 4 1 + cycleSwitchNewEigenvalues 3 3 := by
  let L₁ : LatinSquare (Fin (3 * 3)) := orderNineSudoku
  let σR : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let ρ := sudokuBlockRowPerm (q := 3) (r := 3) σR (fun _ ↦ 1)
  let γ := sudokuBlockColPerm (q := 3) (r := 3) 1 (fun _ ↦ 1)
  let T₁ : LatinSquare (Fin (3 * 3)) :=
    (sudokuTranspose L₁).isotopicMap ρ γ (Equiv.refl _)
  have hSudL₁ : IsSudoku L₁ (q := 3) (r := 3) := isSudoku_orderNineSudoku
  have hBPL₁ : IsBlockPermutational L₁ (q := 3) (r := 3) := isBlockPermutational_orderNineSudoku
  have hSudT₁ : IsSudoku T₁ (q := 3) (r := 3) := by
    rw [isSudoku_iff_injective]; intro i j; fin_cases i <;> fin_cases j <;> decide
  have hBPT₁ : IsBlockPermutational T₁ (q := 3) (r := 3) := by
    rw [isBlockPermutational_iff_exists_perm]
    intro i₁ i₂ j₁ j₂
    obtain ⟨τ, σ, h⟩ :=
      (isBlockPermutational_iff_exists_perm L₁ (q := 3) (r := 3)).mp hBPL₁ j₁ j₂ (σR i₁) (σR i₂)
    refine ⟨σ, τ, fun k l ↦ ?_⟩
    have hblk : ∀ (i j : Fin 3) (a b : Fin 3),
        sudokuBlock T₁ (q := 3) (r := 3) i j a b =
          sudokuBlock L₁ (q := 3) (r := 3) j (σR i) b a := by
      intro i j a b
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl
    rw [hblk, hblk]
    exact h l k
  have hcolT₁ : SameFirstBlockCol T₁ 0 1 := ⟨0, 2, 0, by decide, by decide⟩
  let T₂ := blockRowTranspositionSwitch T₁ hSudT₁ hBPT₁ 0 1 hcolT₁
  have hperm_eq :
      (fun _ : Fin 1 ↦
        (sudokuTranspose ex54L2).isotopicMap ρ γ (Equiv.refl _)) =
      (fun _ : Fin 1 ↦ T₂) := by
    funext m; fin_cases m
    ext i j
    simp only [T₂, blockRowTranspositionSwitch_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hiso₂ : moslsGraph (fun _ : Fin 1 ↦ ex54L2) Finset.univ ≃g
      moslsGraph (fun _ : Fin 1 ↦ T₂) Finset.univ := by
    have ht := moslsGraphSudokuTransposeIso (fun _ : Fin 1 ↦ ex54L2) Finset.univ
    have hbp := moslsGraphBlockPermIso (fun _ : Fin 1 ↦ sudokuTranspose ex54L2) Finset.univ
      σR (fun _ ↦ 1) 1 (fun _ ↦ 1)
    rw [hperm_eq] at hbp
    exact ht.trans hbp
  have hiso₁ : moslsGraph (fun _ : Fin 1 ↦ T₁) Finset.univ ≃g
      moslsGraph (fun _ : Fin 1 ↦ L₁) Finset.univ := by
    have hbp := moslsGraphBlockPermIso (fun _ : Fin 1 ↦ sudokuTranspose L₁) Finset.univ
      σR (fun _ ↦ 1) 1 (fun _ ↦ 1)
    have ht := moslsGraphSudokuTransposeIso (fun _ : Fin 1 ↦ L₁) Finset.univ
    exact hbp.symm.trans ht.symm
  rw [hiso₂.spectrumMultiset_eq]
  have hmain := spectrumMultiset_moslsGraph_blockRowTranspositionSwitch
    (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) hSudT₁ hBPT₁ (by decide : (0 : Fin (3 * 3)) ≠ 1) hcolT₁
  dsimp only at hmain
  rw [hiso₁.spectrumMultiset_eq, spectrumMultiset_moslsGraph_ex54L1] at hmain
  set s := (moslsGraph (fun _ : Fin 1 ↦ T₂) Finset.univ).spectrumMultiset
  set c := cycleSwitchNewEigenvalues 3 3
  norm_num at hmain
  ext x
  have hcx := congrArg (Multiset.count x) hmain
  simp only [Multiset.count_add, multiset_count_cons_real,
    multiset_count_singleton_real, Multiset.count_replicate] at hcx ⊢
  rcases eq_or_ne x 28 with rfl | h28
  · simp only [show (10 : ℝ) ≠ 28 by norm_num, show (7 : ℝ) ≠ 28 by norm_num,
      show (-5 : ℝ) ≠ 28 by norm_num, show (4 : ℝ) ≠ 28 by norm_num,
      show (-2 : ℝ) ≠ 28 by norm_num, show (1 : ℝ) ≠ 28 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 10 with rfl | h10
  · simp only [show (28 : ℝ) ≠ 10 by norm_num, show (7 : ℝ) ≠ 10 by norm_num,
      show (-5 : ℝ) ≠ 10 by norm_num, show (4 : ℝ) ≠ 10 by norm_num,
      show (-2 : ℝ) ≠ 10 by norm_num, show (1 : ℝ) ≠ 10 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 7 with rfl | h7
  · simp only [show (28 : ℝ) ≠ 7 by norm_num, show (10 : ℝ) ≠ 7 by norm_num,
      show (-5 : ℝ) ≠ 7 by norm_num, show (4 : ℝ) ≠ 7 by norm_num,
      show (-2 : ℝ) ≠ 7 by norm_num, show (1 : ℝ) ≠ 7 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-5) with rfl | hm5
  · simp only [show (28 : ℝ) ≠ -5 by norm_num, show (10 : ℝ) ≠ -5 by norm_num,
      show (7 : ℝ) ≠ -5 by norm_num, show (4 : ℝ) ≠ -5 by norm_num,
      show (-2 : ℝ) ≠ -5 by norm_num, show (1 : ℝ) ≠ -5 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 4 with rfl | h4
  · simp only [show (28 : ℝ) ≠ 4 by norm_num, show (10 : ℝ) ≠ 4 by norm_num,
      show (7 : ℝ) ≠ 4 by norm_num, show (-5 : ℝ) ≠ 4 by norm_num,
      show (-2 : ℝ) ≠ 4 by norm_num, show (1 : ℝ) ≠ 4 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x (-2) with rfl | hm2
  · simp only [show (28 : ℝ) ≠ -2 by norm_num, show (10 : ℝ) ≠ -2 by norm_num,
      show (7 : ℝ) ≠ -2 by norm_num, show (-5 : ℝ) ≠ -2 by norm_num,
      show (4 : ℝ) ≠ -2 by norm_num, show (1 : ℝ) ≠ -2 by norm_num, ↓reduceIte] at hcx ⊢; omega
  rcases eq_or_ne x 1 with rfl | h1
  · simp only [show (28 : ℝ) ≠ 1 by norm_num, show (10 : ℝ) ≠ 1 by norm_num,
      show (7 : ℝ) ≠ 1 by norm_num, show (-5 : ℝ) ≠ 1 by norm_num,
      show (4 : ℝ) ≠ 1 by norm_num, show (-2 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hcx ⊢; omega
  simp only [h28.symm, h10.symm, h7.symm, hm5.symm, h4.symm, hm2.symm, h1.symm, ↓reduceIte] at hcx ⊢
  omega

end Example54

end Papers.arxiv_2111_04992

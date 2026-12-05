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

public import Papers.arxiv_2111_04992.MOSLSSpectrum

import Mathlib.Tactic.FinCases

/-!
# Cycle Switching for Sudoku Latin Squares and Rank-2 Adjacency Perturbation

This module formalizes the combinatorial cycle-switching constructions and the rank-2 adjacency
perturbation from Section 5 (`\section{Cycle switching for a Sudoku Latin square}`) of
`arXiv:2111.04992` (S. Kubota, S. Suda, and A. Urano, *Mutually orthogonal Sudoku Latin squares
and their graphs*):

1. **General row cycle switching on Latin squares (`main.tex:646-657`)**: `rowCyclePerm`,
   `rowCycleColSet`, `cycleSwitchRowFn`, and `cycleSwitchLatinSquare`, proving that swapping two
   distinct rows `r ≠ s` on any column set `C` invariant under `rowCyclePerm L r s` yields a Latin
   square.
2. **Non-preservation of the Sudoku property in general (`main.tex:660-677`)**:
   `remarkCycleSwitchL1`, `remarkCycleSwitchL2`, `remarkCycleSwitchL2_eq_cycleSwitchLatinSquare`,
   `isSudoku_remarkCycleSwitchL1`, and `not_isSudoku_remarkCycleSwitchL2`.
3. **Block-row transposition switching (`main.tex:679-684`)**: `blockRowTranspositionSwitch`
   and `isSudoku_blockRowTranspositionSwitch`,
   showing that applying a transposition `(k₁, k₂)` of distinct entries in a column of `B_{0, 0}`
   across the first row-block preserves the Sudoku property.
4. **Rank-2 adjacency difference and spectral-projection inner products (`main.tex:703-832`)**:
   `cycleSwitchVecU` (`u`), `cycleSwitchVecV` (`v`),
   `molsAdjMatrixFinset_blockRowTranspositionSwitch_sub`
   (`A_{L'} - A_L = vecMulVec u v + vecMulVec v u`), norms and orthogonality of `u, v`, and
   exact inner products with the spectral projections `F₁..F₄` of `moslsB q r`.

## Main declarations

- `rowCyclePerm`, `rowCycleColSet`, `cycleSwitchRowFn`, `cycleSwitchLatinSquare`:
  general two-row cycle switching of a Latin square (`main.tex:646-657`).
- `remarkCycleSwitchL1`, `remarkCycleSwitchL2`, `remarkCycleSwitchL2_eq_cycleSwitchLatinSquare`,
  `isSudoku_remarkCycleSwitchL1`, `not_isSudoku_remarkCycleSwitchL2`:
  order-`4` cycle-switching counterexample to Sudoku preservation (`main.tex:660-677`).
- `blockRowTranspositionSwitch`, `isSudoku_blockRowTranspositionSwitch`:
  Sudoku-preserving transposition switch on the first row-block (`main.tex:679-684`).
- `cycleSwitchVecU`, `cycleSwitchVecV`, `molsAdjMatrixFinset_blockRowTranspositionSwitch_sub`,
  `dotProduct_cycleSwitchVecU`, `dotProduct_cycleSwitchVecV`,
  `dotProduct_cycleSwitchVecU_cycleSwitchVecV`, `molsProj1_mulVec_cycleSwitchVecU`,
  `molsProj1_mulVec_cycleSwitchVecV`, `moslsBProj_mulVec_cycleSwitchVecU_zero`,
  `moslsBProj_mulVec_cycleSwitchVecU_two`, `moslsBProj_mulVec_cycleSwitchVecV_zero`,
  `moslsBProj_mulVec_cycleSwitchVecV_two`, `dotProduct_moslsBProj_cycleSwitchVec`:
  rank-2 perturbation decomposition `A_{L'} - A_L = uvᵀ + vuᵀ` and projection evaluations.

## Source correspondence

Corresponds to `main.tex`, Section 5:
- Row cycle switching of a Latin square (`main.tex:646-657`): `rowCyclePerm`, `rowCycleColSet`,
  `cycleSwitchRowFn`, `cycleSwitchLatinSquare`.
- Remark on order-`4` cycle switching (`main.tex:660-677`): `remarkCycleSwitchL1`,
  `remarkCycleSwitchL2`, `isSudoku_remarkCycleSwitchL1`, `not_isSudoku_remarkCycleSwitchL2`.
- Transposition switch on the first row-block (`main.tex:679-684`):
  `blockRowTranspositionSwitch`, `isSudoku_blockRowTranspositionSwitch`.
- Rank-2 difference `Y = A_{L'} - A_L = UVᵀ` and `F_j` inner products (`main.tex:703-832`):
  `cycleSwitchVecU`, `cycleSwitchVecV`, `molsAdjMatrixFinset_blockRowTranspositionSwitch_sub`,
  `dotProduct_moslsBProj_cycleSwitchVec`.

## Formalization notes

In `main.tex:719`, the proof text prints `v^\top v = 0` after `v^\top v = 2q` as a typographical
slip for `u^\top v = 0`, formalized as `dotProduct_cycleSwitchVecU_cycleSwitchVecV`.
-/

@[expose] public section

open scoped Kronecker _root_.Matrix

namespace Papers.arxiv_2111_04992

open SimpleGraph _root_.Matrix LatinSquare

/-! ### 1. General Row Cycle Switching on Latin Squares (`main.tex:646-657`) -/

section GeneralCycleSwitching

variable {α : Type*}

/-- Column-matching permutation `j ↦ (row r)⁻¹ (L s j)` induced by two rows `r, s` of a Latin
square `L`, satisfying `L r (rowCyclePerm L r s j) = L s j`. -/
noncomputable def rowCyclePerm (L : LatinSquare α) (r s : α) : Equiv.Perm α :=
  (Equiv.ofBijective (L s) (L.row_bijective s)).trans
    (Equiv.ofBijective (L r) (L.row_bijective r)).symm

/-- Defining property `L r (rowCyclePerm L r s j) = L s j`. -/
@[simp]
theorem apply_rowCyclePerm (L : LatinSquare α) (r s j : α) :
    L r (rowCyclePerm L r s j) = L s j :=
  (Equiv.ofBijective (L r) (L.row_bijective r)).apply_symm_apply (L s j)

/-- Column orbit `{j | ∃ k : ℤ, (rowCyclePerm L r s ^ k) j₀ = j}` of a single cycle of
`rowCyclePerm L r s` starting at column `j₀`. -/
def rowCycleColSet (L : LatinSquare α) (r s j₀ : α) : Set α :=
  {j | ∃ k : ℤ, (rowCyclePerm L r s ^ k) j₀ = j}

/-- A single-cycle column set `rowCycleColSet L r s j₀` is invariant under `rowCyclePerm L r s`. -/
theorem mem_rowCycleColSet_iff_perm (L : LatinSquare α) (r s j₀ j : α) :
    j ∈ rowCycleColSet L r s j₀ ↔ rowCyclePerm L r s j ∈ rowCycleColSet L r s j₀ := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k + 1, ?_⟩
    rw [add_comm, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg, zpow_one,
      Equiv.Perm.mul_apply, hk]
    simp

/-- Underlying entry function obtained by swapping rows `r` and `s` on columns `j ∈ C`. -/
def cycleSwitchRowFn [DecidableEq α] (L : LatinSquare α) (r s : α) (C : Set α)
    [DecidablePred (· ∈ C)] (i j : α) : α :=
  if i = r ∧ j ∈ C then L s j
  else if i = s ∧ j ∈ C then L r j
  else L i j

/-- Definitional expansion of `cycleSwitchRowFn`. -/
theorem cycleSwitchRowFn_def [DecidableEq α] (L : LatinSquare α) (r s : α) (C : Set α)
    [DecidablePred (· ∈ C)] (i j : α) :
    cycleSwitchRowFn L r s C i j =
      if i = r ∧ j ∈ C then L s j else if i = s ∧ j ∈ C then L r j else L i j := rfl

private lemma cycleSwitch_col_perm_bijective (π : Equiv.Perm α) (C : Set α)
    [DecidablePred (· ∈ C)] (hC : ∀ j, j ∈ C ↔ π j ∈ C) :
    Function.Bijective (fun j : α ↦ if j ∈ C then π j else j) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun j ↦ if j ∈ C then π.symm j else j, fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j ∈ C
    · have hpj : π j ∈ C := (hC j).mp hj
      simp [hj, hpj]
    · simp [hj]
  · by_cases hj : j ∈ C
    · have hspj : π.symm j ∈ C := (hC (π.symm j)).mpr (by simpa using hj)
      simp [hj, hspj]
    · simp [hj]

/-- Swapping two distinct rows `r ≠ s` of a Latin square `L` on any column set `C` invariant under
`rowCyclePerm L r s` yields a Latin square (`main.tex:646-657`). -/
noncomputable def cycleSwitchLatinSquare [DecidableEq α] (L : LatinSquare α) {r s : α}
    (hrs : r ≠ s) (C : Set α) [DecidablePred (· ∈ C)]
    (hC : ∀ j, j ∈ C ↔ rowCyclePerm L r s j ∈ C) : LatinSquare α where
  toFun := cycleSwitchRowFn L r s C
  row_bijective i := by
    by_cases hir : i = r
    · have hfn : cycleSwitchRowFn L r s C i =
          fun j ↦ L r (if j ∈ C then rowCyclePerm L r s j else j) := by
        funext j; by_cases hj : j ∈ C <;> simp [cycleSwitchRowFn, hir, hj]
      rw [hfn]
      exact (L.row_bijective r).comp (cycleSwitch_col_perm_bijective (rowCyclePerm L r s) C hC)
    · by_cases his : i = s
      · have hC' : ∀ j, j ∈ C ↔ (rowCyclePerm L r s).symm j ∈ C := fun j ↦ by
          simpa using (hC ((rowCyclePerm L r s).symm j)).symm
        have hfn : cycleSwitchRowFn L r s C i =
            fun j ↦ L s (if j ∈ C then (rowCyclePerm L r s).symm j else j) := by
          funext j
          by_cases hj : j ∈ C
          · simp only [cycleSwitchRowFn, hrs.symm, his, false_and, ↓reduceIte, true_and, hj]
            have h1 := apply_rowCyclePerm L r s ((rowCyclePerm L r s).symm j)
            simpa using h1
          · simp [cycleSwitchRowFn, his, hj]
        rw [hfn]
        exact (L.row_bijective s).comp
          (cycleSwitch_col_perm_bijective (rowCyclePerm L r s).symm C hC')
      · have hfn : cycleSwitchRowFn L r s C i = L i := by
          funext j; simp [cycleSwitchRowFn, hir, his]
        rw [hfn]; exact L.row_bijective i
  col_bijective j := by
    by_cases hj : j ∈ C
    · have hfn : (fun i ↦ cycleSwitchRowFn L r s C i j) =
          fun i ↦ L (Equiv.swap r s i) j := by
        funext i
        by_cases hir : i = r
        · subst hir; simp [cycleSwitchRowFn, hj]
        · by_cases his : i = s
          · subst his; simp [cycleSwitchRowFn, hj, hrs.symm]
          · simp [cycleSwitchRowFn, hir, his, Equiv.swap_apply_of_ne_of_ne]
      rw [hfn]; exact (L.col_bijective j).comp (Equiv.swap r s).bijective
    · have hfn : (fun i ↦ cycleSwitchRowFn L r s C i j) = fun i ↦ L i j := by
        funext i; simp [cycleSwitchRowFn, hj]
      rw [hfn]; exact L.col_bijective j

/-- Entrywise evaluation of `cycleSwitchLatinSquare`. -/
@[simp]
theorem cycleSwitchLatinSquare_apply [DecidableEq α] (L : LatinSquare α) {r s : α}
    (hrs : r ≠ s) (C : Set α) [DecidablePred (· ∈ C)]
    (hC : ∀ j, j ∈ C ↔ rowCyclePerm L r s j ∈ C) (i j : α) :
    cycleSwitchLatinSquare L hrs C hC i j =
      if i = r ∧ j ∈ C then L s j else if i = s ∧ j ∈ C then L r j else L i j := rfl

end GeneralCycleSwitching

/-! ### 2. Remark: General Cycle Switching Need Not Preserve Sudoku (`main.tex:660-677`) -/

section RemarkCounterexample

/-- Order-`4` Sudoku Latin square `L₁` from the Remark at `main.tex:663-668` (`0`-indexed). -/
def remarkCycleSwitchL1 : LatinSquare (Fin (2 * 2)) where
  toFun := ![![0, 1, 2, 3], ![2, 3, 0, 1], ![1, 0, 3, 2], ![3, 2, 1, 0]]
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Order-`4` Latin square `L₂` obtained from `remarkCycleSwitchL1` by switching entries `1, 4`
(`0, 3`) in rows `2` and `3` (`1` and `2`) (`main.tex:668-673`). -/
def remarkCycleSwitchL2 : LatinSquare (Fin (2 * 2)) where
  toFun := ![![0, 1, 2, 3], ![2, 0, 3, 1], ![1, 3, 0, 2], ![3, 2, 1, 0]]
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- `remarkCycleSwitchL2` is obtained from `remarkCycleSwitchL1` by a `2`-cycle switch on rows `1`
and `2` across columns `{1, 2}`. -/
theorem remarkCycleSwitchL2_eq_cycleSwitchLatinSquare :
    ∃ hC : ∀ j, j ∈ ({1, 2} : Set (Fin (2 * 2))) ↔
        rowCyclePerm remarkCycleSwitchL1 1 2 j ∈ ({1, 2} : Set (Fin (2 * 2))),
      remarkCycleSwitchL2 =
        cycleSwitchLatinSquare remarkCycleSwitchL1 (by decide : (1 : Fin (2 * 2)) ≠ 2)
          {1, 2} hC := by
  have hperm : ∀ j : Fin (2 * 2),
      rowCyclePerm remarkCycleSwitchL1 1 2 j =
        (![3, 2, 1, 0] : Fin 4 → Fin 4) j := fun j ↦ by
    apply (remarkCycleSwitchL1.row_bijective 1).injective
    rw [apply_rowCyclePerm]
    fin_cases j <;> decide
  have hC : ∀ j, j ∈ ({1, 2} : Set (Fin (2 * 2))) ↔
      rowCyclePerm remarkCycleSwitchL1 1 2 j ∈ ({1, 2} : Set (Fin (2 * 2))) := fun j ↦ by
    rw [hperm]; fin_cases j <;> decide
  refine ⟨hC, ?_⟩
  ext i j
  simp only [remarkCycleSwitchL2, cycleSwitchLatinSquare_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- `remarkCycleSwitchL1` is a Sudoku Latin square of type `(2, 2)` (`main.tex:661`). -/
theorem isSudoku_remarkCycleSwitchL1 : IsSudoku remarkCycleSwitchL1 (q := 2) (r := 2) := by
  rw [isSudoku_iff_injective]; intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `remarkCycleSwitchL2` is NOT a Sudoku Latin square of type `(2, 2)` (`main.tex:675`). -/
theorem not_isSudoku_remarkCycleSwitchL2 : ¬ IsSudoku remarkCycleSwitchL2 (q := 2) (r := 2) := by
  rw [isSudoku_iff_injective]
  intro h
  have h01 : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1) := by decide
  have heq : sudokuBlock remarkCycleSwitchL2 (q := 2) (r := 2) 0 0 0 0 =
      sudokuBlock remarkCycleSwitchL2 (q := 2) (r := 2) 0 0 1 1 := by decide
  exact h01 (h 0 0 heq)

end RemarkCounterexample

/-! ### 3. Block-Row Transposition Switching on Block-Permutational Squares (`main.tex:679-684`) -/

section BlockTranspositionSwitch

private lemma rowBlock_sudokuRowEquiv_symm (q r : ℕ) (x : Fin (q * r)) :
    ((sudokuRowEquiv q r).symm x).1 = ⟨x.val / q, Nat.div_lt_of_lt_mul x.isLt⟩ := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h ↦
    Nat.not_lt_zero x.val (by simpa [h] using x.isLt)
  set p := (sudokuRowEquiv q r).symm x
  have hx : p.2.val + q * p.1.val = x.val := by
    have h := congrArg Fin.val ((sudokuRowEquiv q r).apply_symm_apply x)
    simp only [sudokuRowEquiv_val] at h
    exact h
  ext
  have hd := congrArg (· / q) hx
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add] at hd
  exact hd

/-- Predicate stating that `k₁, k₂` appear in the same column `c` of the top-left `(0, 0)`-block
of `L` (`main.tex:680`). -/
def SameFirstBlockCol {q r : ℕ} (L : LatinSquare (Fin (q * r))) (k₁ k₂ : Fin (q * r)) : Prop :=
  ∃ (c : Fin r) (a₁ a₂ : Fin q),
    sudokuBlock L (q := q) (r := r) ⟨0, Fin.pos c⟩ ⟨0, Fin.pos a₁⟩ a₁ c = k₁ ∧
    sudokuBlock L (q := q) (r := r) ⟨0, Fin.pos c⟩ ⟨0, Fin.pos a₁⟩ a₂ c = k₂

private lemma first_row_block_col_mem_iff {q r : ℕ} [NeZero q] [NeZero r]
    {L : LatinSquare (Fin (q * r))}
    (hSud : IsSudoku L (q := q) (r := r)) (hBP : IsBlockPermutational L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_col : SameFirstBlockCol L k₁ k₂) (y : Fin (q * r)) :
    (∃ a : Fin q, L (sudokuRowEquiv q r (0, a)) y = k₁) ↔
      (∃ a : Fin q, L (sudokuRowEquiv q r (0, a)) y = k₂) := by
  obtain ⟨c, a₁, a₂, hk₁, hk₂⟩ := hk_col
  let jb := (sudokuColEquiv q r).symm y
  have hy : sudokuColEquiv q r jb = y := (sudokuColEquiv q r).apply_symm_apply y
  obtain ⟨σ, τ, hblk⟩ :=
    ((isBlockPermutational_iff_exists_perm (q := q) (r := r) L).mp hBP) 0 0 jb.1 0
  have hbij00 : Function.Bijective (Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0)) :=
    hSud 0 0
  have hmem : ∀ (k : Fin (q * r)) (ak : Fin q),
      sudokuBlock L (q := q) (r := r) 0 0 ak c = k →
      ((∃ a : Fin q, L (sudokuRowEquiv q r (0, a)) y = k) ↔ τ jb.2 = c) := by
    intro k ak hkak
    constructor
    · rintro ⟨a, ha⟩
      have h1 : sudokuBlock L (q := q) (r := r) 0 jb.1 a jb.2 = k := by
        simpa [sudokuBlock_apply, hy] using ha
      rw [hblk a jb.2, ← hkak] at h1
      have heq : Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0) (σ a, τ jb.2) =
          Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0) (ak, c) := h1
      exact congrArg Prod.snd (hbij00.injective heq)
    · intro hτ
      refine ⟨σ.symm ak, ?_⟩
      have h1 : sudokuBlock L (q := q) (r := r) 0 jb.1 (σ.symm ak) jb.2 =
          sudokuBlock L (q := q) (r := r) 0 0 ak c := by
        rw [hblk (σ.symm ak) jb.2, Equiv.apply_symm_apply, hτ]
      rw [sudokuBlock_apply, hy, hkak] at h1
      exact h1
  exact (hmem k₁ a₁ hk₁).trans (hmem k₂ a₂ hk₂).symm

/-- Sudoku Latin square `L'` obtained from a block-permutational Sudoku Latin square `L` by
applying the transposition `Equiv.swap k₁ k₂` across the first row-block
`B_{0, 0}, ..., B_{0, q-1}`,
where `k₁, k₂` appear in a common column of `B_{0, 0}` (`main.tex:680-681`). -/
noncomputable def blockRowTranspositionSwitch {q r : ℕ} (L : LatinSquare (Fin (q * r)))
    (hSud : IsSudoku L (q := q) (r := r)) (hBP : IsBlockPermutational L (q := q) (r := r))
    (k₁ k₂ : Fin (q * r)) (hk_col : SameFirstBlockCol L k₁ k₂) :
    LatinSquare (Fin (q * r)) where
  toFun x y :=
    if ((sudokuRowEquiv q r).symm x).1.val = 0 then Equiv.swap k₁ k₂ (L x y) else L x y
  row_bijective x := by
    by_cases hx : ((sudokuRowEquiv q r).symm x).1.val = 0
    · have hfn : (fun y ↦ if ((sudokuRowEquiv q r).symm x).1.val = 0 then
          Equiv.swap k₁ k₂ (L x y) else L x y) = fun y ↦ Equiv.swap k₁ k₂ (L x y) := by
        funext y; simp [hx]
      rw [hfn]; exact (Equiv.swap k₁ k₂).bijective.comp (L.row_bijective x)
    · have hfn : (fun y ↦ if ((sudokuRowEquiv q r).symm x).1.val = 0 then
          Equiv.swap k₁ k₂ (L x y) else L x y) = fun y ↦ L x y := by
        funext y; simp [hx]
      rw [hfn]; exact L.row_bijective x
  col_bijective y := by
    have ⟨c₀, a₀, _, _, _⟩ := hk_col
    have : NeZero q := ⟨(Fin.pos a₀).ne'⟩
    have : NeZero r := ⟨(Fin.pos c₀).ne'⟩
    have hiff := first_row_block_col_mem_iff hSud hBP hk_col y
    by_cases hk₁ : ∃ a : Fin q, L (sudokuRowEquiv q r (0, a)) y = k₁
    · obtain ⟨a₁, ha₁⟩ := hk₁
      obtain ⟨a₂, ha₂⟩ := hiff.mp ⟨a₁, ha₁⟩
      let x₁ := sudokuRowEquiv q r (0, a₁)
      let x₂ := sudokuRowEquiv q r (0, a₂)
      have hx₁_blk : ((sudokuRowEquiv q r).symm x₁).1.val = 0 := by simp [x₁]
      have hx₂_blk : ((sudokuRowEquiv q r).symm x₂).1.val = 0 := by simp [x₂]
      have hfn : (fun x ↦ if ((sudokuRowEquiv q r).symm x).1.val = 0 then
            Equiv.swap k₁ k₂ (L x y) else L x y) =
          fun x ↦ L (Equiv.swap x₁ x₂ x) y := by
        funext x
        by_cases hx : ((sudokuRowEquiv q r).symm x).1.val = 0
        · simp only [hx, ↓reduceIte]
          obtain ⟨⟨p1, p2⟩, rfl⟩ := (sudokuRowEquiv q r).surjective x
          simp only [Equiv.symm_apply_apply, Fin.val_eq_zero_iff] at hx
          subst hx
          by_cases hp1 : p2 = a₁
          · subst hp1
            have heq : sudokuRowEquiv q r (0, p2) = x₁ := rfl
            rw [heq, Equiv.swap_apply_left, ha₁, ha₂, Equiv.swap_apply_left]
          · by_cases hp2 : p2 = a₂
            · subst hp2
              have heq : sudokuRowEquiv q r (0, p2) = x₂ := rfl
              rw [heq, Equiv.swap_apply_right, ha₁, ha₂, Equiv.swap_apply_right]
            · have hne1 : sudokuRowEquiv q r (0, p2) ≠ x₁ := fun h ↦
                hp1 (congrArg Prod.snd ((sudokuRowEquiv q r).injective h))
              have hne2 : sudokuRowEquiv q r (0, p2) ≠ x₂ := fun h ↦
                hp2 (congrArg Prod.snd ((sudokuRowEquiv q r).injective h))
              have hvk1 : L (sudokuRowEquiv q r (0, p2)) y ≠ k₁ := fun h ↦
                hne1 ((L.col_bijective y).injective (h.trans ha₁.symm))
              have hvk2 : L (sudokuRowEquiv q r (0, p2)) y ≠ k₂ := fun h ↦
                hne2 ((L.col_bijective y).injective (h.trans ha₂.symm))
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hvk1 hvk2]
        · simp only [hx, ↓reduceIte]
          have hne1 : x ≠ x₁ := fun h ↦ hx (h ▸ hx₁_blk)
          have hne2 : x ≠ x₂ := fun h ↦ hx (h ▸ hx₂_blk)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [hfn]; exact (L.col_bijective y).comp (Equiv.swap x₁ x₂).bijective
    · have hk₂ : ¬ ∃ a : Fin q, L (sudokuRowEquiv q r (0, a)) y = k₂ := fun h ↦ hk₁ (hiff.mpr h)
      have hfn : (fun x ↦ if ((sudokuRowEquiv q r).symm x).1.val = 0 then
            Equiv.swap k₁ k₂ (L x y) else L x y) = fun x ↦ L x y := by
        funext x
        by_cases hx : ((sudokuRowEquiv q r).symm x).1.val = 0
        · simp only [hx, ↓reduceIte]
          obtain ⟨⟨p1, p2⟩, rfl⟩ := (sudokuRowEquiv q r).surjective x
          simp only [Equiv.symm_apply_apply, Fin.val_eq_zero_iff] at hx
          subst hx
          have hne1 : L (sudokuRowEquiv q r (0, p2)) y ≠ k₁ := fun h ↦ hk₁ ⟨p2, h⟩
          have hne2 : L (sudokuRowEquiv q r (0, p2)) y ≠ k₂ := fun h ↦ hk₂ ⟨p2, h⟩
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · simp [hx]
      rw [hfn]; exact L.col_bijective y

/-- Entrywise evaluation of `blockRowTranspositionSwitch`. -/
@[simp]
theorem blockRowTranspositionSwitch_apply {q r : ℕ} (L : LatinSquare (Fin (q * r)))
    (hSud : IsSudoku L (q := q) (r := r)) (hBP : IsBlockPermutational L (q := q) (r := r))
    (k₁ k₂ : Fin (q * r)) (hk_col : SameFirstBlockCol L k₁ k₂) (x y : Fin (q * r)) :
    blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col x y =
      if ((sudokuRowEquiv q r).symm x).1.val = 0 then Equiv.swap k₁ k₂ (L x y) else L x y := rfl

/-- `blockRowTranspositionSwitch` preserves the Sudoku property (`main.tex:681`). -/
theorem isSudoku_blockRowTranspositionSwitch {q r : ℕ} (L : LatinSquare (Fin (q * r)))
    (hSud : IsSudoku L (q := q) (r := r)) (hBP : IsBlockPermutational L (q := q) (r := r))
    (k₁ k₂ : Fin (q * r)) (hk_col : SameFirstBlockCol L k₁ k₂) :
    IsSudoku (blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col) (q := q) (r := r) := by
  have ⟨c₀, a₀, _, _, _⟩ := hk_col
  have : NeZero q := ⟨(Fin.pos a₀).ne'⟩
  have : NeZero r := ⟨(Fin.pos c₀).ne'⟩
  rw [isSudoku_iff]
  intro i j
  by_cases hi : i = 0
  · subst hi
    have hfn : (fun p : Fin q × Fin r ↦
          sudokuBlock (blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col)
            (q := q) (r := r) 0 j p.1 p.2) =
        fun p : Fin q × Fin r ↦
          Equiv.swap k₁ k₂ (sudokuBlock L (q := q) (r := r) 0 j p.1 p.2) := by
      funext ⟨a, b⟩
      simp only [sudokuBlock_apply, blockRowTranspositionSwitch_apply,
        Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte]
    change Function.Bijective (fun p : Fin q × Fin r ↦
      sudokuBlock (blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col)
        (q := q) (r := r) 0 j p.1 p.2)
    rw [hfn]
    exact (Equiv.swap k₁ k₂).bijective.comp (hSud 0 j)
  · have hfn : (fun p : Fin q × Fin r ↦
          sudokuBlock (blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col)
            (q := q) (r := r) i j p.1 p.2) =
        fun p : Fin q × Fin r ↦ sudokuBlock L (q := q) (r := r) i j p.1 p.2 := by
      funext ⟨a, b⟩
      simp only [sudokuBlock_apply, blockRowTranspositionSwitch_apply,
        Equiv.symm_apply_apply, Fin.val_eq_zero_iff, hi, ↓reduceIte]
    change Function.Bijective (fun p : Fin q × Fin r ↦
      sudokuBlock (blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col)
        (q := q) (r := r) i j p.1 p.2)
    rw [hfn]
    exact hSud i j

end BlockTranspositionSwitch

/-! ### 4. Rank-2 Adjacency Perturbation and `moslsB` Projection Evaluations (`main.tex:703-832`) -/

section RankTwoPerturbation

/-- Support vector `u` supported on row-blocks `i ≥ 1`, taking `-1` where `L x.1 x.2 = k₁` and
`+1` where `L x.1 x.2 = k₂` (`main.tex:725`). -/
def cycleSwitchVecU {q r : ℕ} (L : LatinSquare (Fin (q * r))) (k₁ k₂ : Fin (q * r))
    (x : Fin (q * r) × Fin (q * r)) : ℝ :=
  if ((sudokuRowEquiv q r).symm x.1).1.val ≠ 0 then
    if L x.1 x.2 = k₁ then -1 else if L x.1 x.2 = k₂ then 1 else 0
  else 0

/-- Support vector `v` supported on row-block `i = 0`, taking `+1` where `L x.1 x.2 = k₁` and
`-1` where `L x.1 x.2 = k₂` (`main.tex:726`). -/
def cycleSwitchVecV {q r : ℕ} (L : LatinSquare (Fin (q * r))) (k₁ k₂ : Fin (q * r))
    (x : Fin (q * r) × Fin (q * r)) : ℝ :=
  if ((sudokuRowEquiv q r).symm x.1).1.val = 0 then
    if L x.1 x.2 = k₁ then 1 else if L x.1 x.2 = k₂ then -1 else 0
  else 0

/-- Rank-2 difference decomposition `A_{L'} - A_L = vecMulVec u v + vecMulVec v u`
(`main.tex:711-722`). -/
theorem molsAdjMatrixFinset_blockRowTranspositionSwitch_sub {q r : ℕ}
    (L : LatinSquare (Fin (q * r))) (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    let L' := blockRowTranspositionSwitch L hSud hBP k₁ k₂ hk_col
    molsAdjMatrixFinset (fun _ : Fin 1 ↦ L') Finset.univ -
        molsAdjMatrixFinset (fun _ : Fin 1 ↦ L) Finset.univ =
      Matrix.vecMulVec (cycleSwitchVecU L k₁ k₂) (cycleSwitchVecV L k₁ k₂) +
        Matrix.vecMulVec (cycleSwitchVecV L k₁ k₂) (cycleSwitchVecU L k₁ k₂) := by
  intro L'
  have hL_orth : AreMutuallyOrthogonal (fun _ : Fin 1 ↦ L) := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  have hL'_orth : AreMutuallyOrthogonal (fun _ : Fin 1 ↦ L') := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  rw [molsAdjMatrixFinset_eq_rook_add_sum_symbol hL'_orth,
    molsAdjMatrixFinset_eq_rook_add_sum_symbol hL_orth, Fin.sum_univ_one, Fin.sum_univ_one]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, molsRookAdjMatrix_apply,
    molsSymbolOnlyAdjMatrix_apply, Matrix.vecMulVec_apply, cycleSwitchVecU, cycleSwitchVecV]
  have hrow_col_imp : ∀ a b : Fin (q * r), L' x.1 x.2 = a → L' y.1 y.2 = b → a = b →
      x.1 ≠ y.1 → x.2 ≠ y.2 := by
    intro a b ha hb hab hx1 hx2
    exact hx1 ((L'.col_bijective x.2).injective (ha.trans (hab.trans (hx2 ▸ hb.symm))))
  have hrow_col_imp_L : ∀ a b : Fin (q * r), L x.1 x.2 = a → L y.1 y.2 = b → a = b →
      x.1 ≠ y.1 → x.2 ≠ y.2 := by
    intro a b ha hb hab hx1 hx2
    exact hx1 ((L.col_bijective x.2).injective (ha.trans (hab.trans (hx2 ▸ hb.symm))))
  by_cases hx0 : ((sudokuRowEquiv q r).symm x.1).1.val = 0 <;>
    by_cases hy0 : ((sudokuRowEquiv q r).symm y.1).1.val = 0
  · simp [L', blockRowTranspositionSwitch_apply, hx0, hy0]
  · have hx1_ne_y1 : x.1 ≠ y.1 := fun h ↦ hy0 (h ▸ hx0)
    have hL'x : L' x.1 x.2 = Equiv.swap k₁ k₂ (L x.1 x.2) := by
      simp [L', blockRowTranspositionSwitch_apply, hx0]
    have hL'y : L' y.1 y.2 = L y.1 y.2 := by
      simp [L', blockRowTranspositionSwitch_apply, hy0]
    rw [hL'x, hL'y]
    by_cases hxk1 : L x.1 x.2 = k₁
    · rw [hxk1, Equiv.swap_apply_left]
      by_cases hyk1 : L y.1 y.2 = k₁
      · have hxy2 : x.2 ≠ y.2 := hrow_col_imp_L k₁ k₁ hxk1 hyk1 rfl hx1_ne_y1
        simp [hx0, hy0, hyk1, hk_ne.symm, hx1_ne_y1, hxy2]
      · by_cases hyk2 : L y.1 y.2 = k₂
        · have hxy2 : x.2 ≠ y.2 :=
            hrow_col_imp k₂ k₂ (by simp [hL'x, hxk1]) (by simp [hL'y, hyk2]) rfl hx1_ne_y1
          simp [hx0, hy0, hyk2, hk_ne, hk_ne.symm, hx1_ne_y1, hxy2]
        · simp [hx0, hy0, hyk1, hyk2, Ne.symm hyk1, Ne.symm hyk2]
    · by_cases hxk2 : L x.1 x.2 = k₂
      · rw [hxk2, Equiv.swap_apply_right]
        by_cases hyk1 : L y.1 y.2 = k₁
        · have hxy2 : x.2 ≠ y.2 :=
            hrow_col_imp k₁ k₁ (by simp [hL'x, hxk2]) (by simp [hL'y, hyk1]) rfl hx1_ne_y1
          simp [hx0, hy0, hyk1, hk_ne.symm, hx1_ne_y1, hxy2]
        · by_cases hyk2 : L y.1 y.2 = k₂
          · have hxy2 : x.2 ≠ y.2 := hrow_col_imp_L k₂ k₂ hxk2 hyk2 rfl hx1_ne_y1
            simp [hx0, hy0, hyk2, hk_ne, hk_ne.symm, hx1_ne_y1, hxy2]
          · simp [hx0, hy0, hyk1, hyk2, hk_ne.symm, Ne.symm hyk1, Ne.symm hyk2]
      · rw [Equiv.swap_apply_of_ne_of_ne hxk1 hxk2]
        simp [hx0, hy0, hxk1, hxk2]
  · have hx1_ne_y1 : x.1 ≠ y.1 := fun h ↦ hx0 (h ▸ hy0)
    have hL'x : L' x.1 x.2 = L x.1 x.2 := by
      simp [L', blockRowTranspositionSwitch_apply, hx0]
    have hL'y : L' y.1 y.2 = Equiv.swap k₁ k₂ (L y.1 y.2) := by
      simp [L', blockRowTranspositionSwitch_apply, hy0]
    rw [hL'x, hL'y]
    by_cases hyk1 : L y.1 y.2 = k₁
    · rw [hyk1, Equiv.swap_apply_left]
      by_cases hxk1 : L x.1 x.2 = k₁
      · have hxy2 : x.2 ≠ y.2 := hrow_col_imp_L k₁ k₁ hxk1 hyk1 rfl hx1_ne_y1
        simp [hx0, hy0, hxk1, hk_ne, hx1_ne_y1, hxy2]
      · by_cases hxk2 : L x.1 x.2 = k₂
        · have hxy2 : x.2 ≠ y.2 :=
            hrow_col_imp k₂ k₂ (by simp [hL'x, hxk2]) (by simp [hL'y, hyk1]) rfl hx1_ne_y1
          simp [hx0, hy0, hxk2, hk_ne.symm, hx1_ne_y1, hxy2]
        · simp [hx0, hy0, hxk1, hxk2]
    · by_cases hyk2 : L y.1 y.2 = k₂
      · rw [hyk2, Equiv.swap_apply_right]
        by_cases hxk1 : L x.1 x.2 = k₁
        · have hxy2 : x.2 ≠ y.2 :=
            hrow_col_imp k₁ k₁ (by simp [hL'x, hxk1]) (by simp [hL'y, hyk2]) rfl hx1_ne_y1
          simp [hx0, hy0, hxk1, hk_ne, hk_ne.symm, hx1_ne_y1, hxy2]
        · by_cases hxk2 : L x.1 x.2 = k₂
          · have hxy2 : x.2 ≠ y.2 := hrow_col_imp_L k₂ k₂ hxk2 hyk2 rfl hx1_ne_y1
            simp [hx0, hy0, hxk2, hk_ne.symm, hx1_ne_y1, hxy2]
          · simp [hx0, hy0, hxk1, hxk2, hk_ne.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hyk1 hyk2]
        simp [hx0, hy0, hyk1, hyk2]
  · simp [L', blockRowTranspositionSwitch_apply, hx0, hy0]

private lemma sum_block_symbol_indicator {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hSud : IsSudoku L (q := q) (r := r)) (i : Fin r) (j : Fin q) (k : Fin (q * r)) :
    (∑ a : Fin q, ∑ b : Fin r,
      if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k then (1 : ℝ) else 0) =
      1 := by
  have hbij : Function.Bijective (Function.uncurry (sudokuBlock L (q := q) (r := r) i j)) :=
    hSud i j
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hbij.surjective k
  let g : Fin q × Fin r → ℝ := fun p ↦
    if L.toFun (sudokuRowEquiv q r (i, p.1)) (sudokuColEquiv q r (j, p.2)) = k then 1 else 0
  have hsum : (∑ a : Fin q, ∑ b : Fin r, g (a, b)) = ∑ p : Fin q × Fin r, g p :=
    (Fintype.sum_prod_type g).symm
  rw [hsum, Finset.sum_eq_single (a₀, b₀)]
  · have h0 : L (sudokuRowEquiv q r (i, a₀)) (sudokuColEquiv q r (j, b₀)) = k := hab₀
    simp [g, h0]
  · intro p _ hp
    have hne : L (sudokuRowEquiv q r (i, p.1)) (sudokuColEquiv q r (j, p.2)) ≠ k := fun h ↦
      hp (hbij.injective (h.trans hab₀.symm))
    simp [g, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Squared norm `u ⬝ᵥ u = 2q(r - 1)` (`main.tex:719`). -/
theorem dotProduct_cycleSwitchVecU {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂) :
    cycleSwitchVecU L k₁ k₂ ⬝ᵥ cycleSwitchVecU L k₁ k₂ = 2 * (q : ℝ) * ((r : ℝ) - 1) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  rw [dotProduct, Fintype.sum_equiv (sudokuBlockCoordEquiv q r).symm
    (fun x ↦ cycleSwitchVecU L k₁ k₂ x * cycleSwitchVecU L k₁ k₂ x)
    (fun bp ↦ cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r bp) *
      cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r bp))
    (fun x ↦ by simp), Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hblk : ∀ (i : Fin r) (j : Fin q),
      (∑ p : Fin q × Fin r,
        cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), p)) *
          cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), p))) =
      if i ≠ 0 then 2 else 0 := fun i j ↦ by
    by_cases hi : i = 0
    · subst hi; simp [cycleSwitchVecU, sudokuBlockCoordEquiv_apply]
    · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (a : Fin q) (b : Fin r),
          cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b))) *
            cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b))) =
          (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) +
          (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂ then (1 : ℝ) else 0) :=
        fun a b ↦ by
          simp only [cycleSwitchVecU, sudokuBlockCoordEquiv_apply, Equiv.symm_apply_apply, hi,
            ne_eq, not_false_eq_true, ↓reduceIte, Fin.val_eq_zero_iff]
          by_cases h1 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ <;>
            by_cases h2 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂
          · exact absurd (h1.symm.trans h2) hk_ne
          · simp [h1, hk_ne]
          · simp [h2, hk_ne.symm]
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib]
      rw [sum_block_symbol_indicator hSud i j k₁, sum_block_symbol_indicator hSud i j k₂]
      norm_num
  have hsum_r : (∑ i : Fin r, if i ≠ (0 : Fin r) then (2 : ℝ) else 0) = ((r : ℝ) - 1) * 2 := by
    have h1 : (∑ i : Fin r, if i ≠ (0 : Fin r) then (2 : ℝ) else 0) =
        (∑ i : Fin r, (2 : ℝ)) - (if (0 : Fin r) ∈ Finset.univ then (2 : ℝ) else 0) := by
      rw [← Finset.sum_ite_eq' Finset.univ (0 : Fin r) (fun _ ↦ (2 : ℝ)),
        eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = 0 <;> simp [hi]
    rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mem_univ, ↓reduceIte]
    ring
  simp only [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, hsum_r]
  ring

/-- Squared norm `v ⬝ᵥ v = 2q` (`main.tex:719`). -/
theorem dotProduct_cycleSwitchVecV {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂) :
    cycleSwitchVecV L k₁ k₂ ⬝ᵥ cycleSwitchVecV L k₁ k₂ = 2 * (q : ℝ) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  rw [dotProduct, Fintype.sum_equiv (sudokuBlockCoordEquiv q r).symm
    (fun x ↦ cycleSwitchVecV L k₁ k₂ x * cycleSwitchVecV L k₁ k₂ x)
    (fun bp ↦ cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r bp) *
      cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r bp))
    (fun x ↦ by simp), Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hblk : ∀ (i : Fin r) (j : Fin q),
      (∑ p : Fin q × Fin r,
        cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), p)) *
          cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), p))) =
      if i = 0 then 2 else 0 := fun i j ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; rw [Fintype.sum_prod_type]
      have hterm : ∀ (a : Fin q) (b : Fin r),
          cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((0, j), (a, b))) *
            cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((0, j), (a, b))) =
          (if L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) +
          (if L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₂ then (1 : ℝ) else 0) :=
        fun a b ↦ by
          simp only [cycleSwitchVecV, sudokuBlockCoordEquiv_apply, Equiv.symm_apply_apply,
            Fin.val_zero, ↓reduceIte]
          by_cases h1 : L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₁ <;>
            by_cases h2 : L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₂
          · exact absurd (h1.symm.trans h2) hk_ne
          · simp [h1, hk_ne]
          · simp [h2, hk_ne.symm]
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib]
      rw [sum_block_symbol_indicator hSud 0 j k₁, sum_block_symbol_indicator hSud 0 j k₂]
      norm_num
    · simp [hi, cycleSwitchVecV, sudokuBlockCoordEquiv_apply, Fin.val_eq_zero_iff]
  simp only [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Orthogonality `u ⬝ᵥ v = 0` (`main.tex:719`). -/
theorem dotProduct_cycleSwitchVecU_cycleSwitchVecV {q r : ℕ}
    (L : LatinSquare (Fin (q * r))) (k₁ k₂ : Fin (q * r)) :
    cycleSwitchVecU L k₁ k₂ ⬝ᵥ cycleSwitchVecV L k₁ k₂ = 0 := by
  rw [dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : ((sudokuRowEquiv q r).symm x.1).1.val = 0 <;>
    simp [cycleSwitchVecU, cycleSwitchVecV, hx]

/-- `molsProj1 (Fin (q * r))` annihilates `u` (`E₁ u = 0`, `main.tex:736`). -/
theorem molsProj1_mulVec_cycleSwitchVecU {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂) :
    (molsProj1 (Fin (q * r))).mulVec (cycleSwitchVecU L k₁ k₂) = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  ext x
  simp only [Matrix.mulVec, dotProduct, molsProj1_apply, Pi.zero_apply]
  rw [Fintype.sum_equiv (sudokuBlockCoordEquiv q r).symm
    (fun y ↦ (1 / ((Fintype.card (Fin (q * r)) : ℝ) ^ 2)) * cycleSwitchVecU L k₁ k₂ y)
    (fun bp ↦ (1 / ((Fintype.card (Fin (q * r)) : ℝ) ^ 2)) *
      cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r bp))
    (fun y ↦ by simp), ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hblk : ∀ (i : Fin r) (j : Fin q),
      (∑ p : Fin q × Fin r, cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), p))) = 0 :=
    fun i j ↦ by
      by_cases hi : i = 0
      · subst hi; simp [cycleSwitchVecU, sudokuBlockCoordEquiv_apply]
      · rw [Fintype.sum_prod_type]
        have hterm : ∀ (a : Fin q) (b : Fin r),
            cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b))) =
          -(if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) +
          (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂ then (1 : ℝ) else 0) :=
          fun a b ↦ by
            simp only [cycleSwitchVecU, sudokuBlockCoordEquiv_apply, Equiv.symm_apply_apply, hi,
              ne_eq, not_false_eq_true, ↓reduceIte, Fin.val_eq_zero_iff]
            by_cases h1 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ <;>
              by_cases h2 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂ <;>
              simp [h1, h2, hk_ne, hk_ne.symm]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [sum_block_symbol_indicator hSud i j k₁, sum_block_symbol_indicator hSud i j k₂]
        ring
  simp only [hblk, Finset.sum_const_zero, mul_zero]

private lemma cycleSwitchVecV_zero_row {q r : ℕ} [NeZero r]
    (L : LatinSquare (Fin (q * r))) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (j : Fin q) (a : Fin q) (b : Fin r) :
    cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((0, j), (a, b))) =
      (if L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) +
      -(if L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₂ then (1 : ℝ) else 0) := by
  simp only [cycleSwitchVecV, sudokuBlockCoordEquiv_apply, Equiv.symm_apply_apply,
    ↓reduceIte, Fin.val_zero]
  by_cases h1 : L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₁ <;>
    by_cases h2 : L (sudokuRowEquiv q r (0, a)) (sudokuColEquiv q r (j, b)) = k₂ <;>
    simp [h1, h2, hk_ne, hk_ne.symm]

/-- `molsProj1 (Fin (q * r))` annihilates `v` (`E₁ v = 0`, `main.tex:736`). -/
theorem molsProj1_mulVec_cycleSwitchVecV {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂) :
    (molsProj1 (Fin (q * r))).mulVec (cycleSwitchVecV L k₁ k₂) = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  ext x
  simp only [Matrix.mulVec, dotProduct, molsProj1_apply, Pi.zero_apply]
  rw [Fintype.sum_equiv (sudokuBlockCoordEquiv q r).symm
    (fun y ↦ (1 / ((Fintype.card (Fin (q * r)) : ℝ) ^ 2)) * cycleSwitchVecV L k₁ k₂ y)
    (fun bp ↦ (1 / ((Fintype.card (Fin (q * r)) : ℝ) ^ 2)) *
      cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r bp))
    (fun y ↦ by simp), ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hblk : ∀ (i : Fin r) (j : Fin q),
      (∑ p : Fin q × Fin r, cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), p))) = 0 :=
    fun i j ↦ by
      by_cases hi : i = 0
      · subst hi; rw [Fintype.sum_prod_type]
        simp only [cycleSwitchVecV_zero_row L hk_ne j, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        rw [sum_block_symbol_indicator hSud 0 j k₁, sum_block_symbol_indicator hSud 0 j k₂]
        ring
      · simp [hi, cycleSwitchVecV, sudokuBlockCoordEquiv_apply, Fin.val_eq_zero_iff]
  simp only [hblk, Finset.sum_const_zero, mul_zero]

private lemma block_col_sum_indicator {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hSud : IsSudoku L (q := q) (r := r)) (hBP : IsBlockPermutational L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_col : SameFirstBlockCol L k₁ k₂)
    (i : Fin r) (j : Fin q) (b : Fin r) :
    (∑ a : Fin q,
      (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0)) =
    (∑ a : Fin q,
      (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂ then (1 : ℝ) else 0)) := by
  obtain ⟨c, a₁, a₂, hk₁, hk₂⟩ := hk_col
  have : NeZero q := ⟨(Fin.pos a₁).ne'⟩
  have : NeZero r := ⟨(Fin.pos c).ne'⟩
  obtain ⟨σ, τ, hblk⟩ := ((isBlockPermutational_iff_exists_perm (q := q) (r := r) L).mp hBP) i 0 j 0
  have hbij00 : Function.Bijective (Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0)) :=
    hSud 0 0
  by_cases hτ : τ b = c
  · have hsum_one : ∀ (k : Fin (q * r)) (ak : Fin q),
        sudokuBlock L (q := q) (r := r) 0 0 ak c = k →
        (∑ a : Fin q,
          if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k then (1 : ℝ) else 0) =
          1 := by
      intro k ak hkak
      rw [Finset.sum_eq_single (σ.symm ak)]
      · have h1 : sudokuBlock L (q := q) (r := r) i j (σ.symm ak) b = k := by
          rw [hblk (σ.symm ak) b, Equiv.apply_symm_apply, hτ, hkak]
        have h1' : L (sudokuRowEquiv q r (i, σ.symm ak)) (sudokuColEquiv q r (j, b)) = k := h1
        simp [h1']
      · intro a _ ha
        have hne : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) ≠ k := by
          intro heq
          have h1 : sudokuBlock L (q := q) (r := r) i j a b =
              sudokuBlock L (q := q) (r := r) 0 0 ak c := heq.trans hkak.symm
          rw [hblk a b] at h1
          have heq : Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0) (σ a, τ b) =
              Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0) (ak, c) := h1
          exact ha ((Equiv.symm_apply_eq σ).mpr
            (congrArg Prod.fst (hbij00.injective heq)).symm).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_one k₁ a₁ hk₁, hsum_one k₂ a₂ hk₂]
  · have hsum_zero : ∀ (k : Fin (q * r)) (ak : Fin q),
        sudokuBlock L (q := q) (r := r) 0 0 ak c = k →
        (∑ a : Fin q,
          if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k then (1 : ℝ) else 0) =
          0 := by
      intro k ak hkak
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) ≠ k := by
        intro heq
        have h1 : sudokuBlock L (q := q) (r := r) i j a b =
            sudokuBlock L (q := q) (r := r) 0 0 ak c := heq.trans hkak.symm
        rw [hblk a b] at h1
        have heq : Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0) (σ a, τ b) =
            Function.uncurry (sudokuBlock L (q := q) (r := r) 0 0) (ak, c) := h1
        exact hτ (congrArg Prod.snd (hbij00.injective heq))
      simp [hne]
    rw [hsum_zero k₁ a₁ hk₁, hsum_zero k₂ a₂ hk₂]

private lemma moslsBProj_mulVec_of_block_col_sum_zero {q r : ℕ} [NeZero q]
    (w : Fin (q * r) × Fin (q * r) → ℝ)
    (hcol : ∀ (i : Fin r) (j : Fin q) (b : Fin r),
      (∑ a : Fin q, w (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) = 0) :
    (moslsBProj q r 0).mulVec w = 0 ∧ (moslsBProj q r 2).mulVec w = 0 := by
  have hzero : ∀ (k : Fin 4),
      (∀ (a₁ a₂ : Fin q) (b₁ b₂ : Fin r),
        moslsBBlockProj q r k (a₁, b₁) (a₂, b₂) =
          moslsBBlockProj q r k (a₁, b₁) (0, b₂)) →
      (moslsBProj q r k).mulVec w = 0 := by
    intro k hk_indep
    ext x
    simp only [Matrix.mulVec, dotProduct, moslsBProj_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Pi.zero_apply]
    rw [Fintype.sum_equiv (sudokuBlockCoordEquiv q r).symm
      (fun y ↦ ((if ((sudokuBlockCoordEquiv q r).symm x).1 = ((sudokuBlockCoordEquiv q r).symm y).1
        then (1 : ℝ) else 0) *
        moslsBBlockProj q r k ((sudokuBlockCoordEquiv q r).symm x).2
          ((sudokuBlockCoordEquiv q r).symm y).2) * w y)
      (fun bp ↦ ((if ((sudokuBlockCoordEquiv q r).symm x).1 = bp.1 then (1 : ℝ) else 0) *
        moslsBBlockProj q r k ((sudokuBlockCoordEquiv q r).symm x).2 bp.2) *
        w (sudokuBlockCoordEquiv q r bp))
      (fun y ↦ by simp), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((sudokuBlockCoordEquiv q r).symm x).1]
    · simp only [↓reduceIte, one_mul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hterm : ∀ a : Fin q,
          moslsBBlockProj q r k ((sudokuBlockCoordEquiv q r).symm x).2 (a, b) *
            w (sudokuBlockCoordEquiv q r (((sudokuBlockCoordEquiv q r).symm x).1, (a, b))) =
          moslsBBlockProj q r k ((sudokuBlockCoordEquiv q r).symm x).2 (0, b) *
            w (sudokuBlockCoordEquiv q r (((sudokuBlockCoordEquiv q r).symm x).1, (a, b))) :=
        fun a ↦ by rw [hk_indep _ a _ b]
      simp_rw [hterm, ← Finset.mul_sum, hcol, mul_zero]
    · intro ij _ hij
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      change (if ((sudokuBlockCoordEquiv q r).symm x).1 = ij then (1 : ℝ) else 0) *
        moslsBBlockProj q r k ((sudokuBlockCoordEquiv q r).symm x).2 y *
        w (sudokuBlockCoordEquiv q r (ij, y)) = 0
      rw [ite_eq_right (fun h ↦ absurd h hij.symm)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hzero 0 fun a₁ a₂ b₁ b₂ ↦ ?_, hzero 2 fun a₁ a₂ b₁ b₂ ↦ ?_⟩
  · simp [moslsBBlockProj_def, allOnesProj_apply]
  · simp [moslsBBlockProj_def, allOnesProj_apply]

private lemma block_col_sum_cycleSwitchVecU {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hSud : IsSudoku L (q := q) (r := r)) (hBP : IsBlockPermutational L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂) (hk_col : SameFirstBlockCol L k₁ k₂)
    (i : Fin r) (j : Fin q) (b : Fin r) :
    (∑ a : Fin q, cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) = 0 := by
  have : NeZero q := ⟨(Fin.pos j).ne'⟩
  have : NeZero r := ⟨(Fin.pos i).ne'⟩
  by_cases hi : i = 0
  · subst hi; simp [cycleSwitchVecU, sudokuBlockCoordEquiv_apply]
  · have hterm : ∀ a : Fin q,
        cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b))) =
      -(if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) +
      (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂ then (1 : ℝ) else 0) :=
      fun a ↦ by
        simp only [cycleSwitchVecU, sudokuBlockCoordEquiv_apply, Equiv.symm_apply_apply, hi,
          ne_eq, not_false_eq_true, ↓reduceIte, Fin.val_eq_zero_iff]
        by_cases h1 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ <;>
          by_cases h2 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂ <;>
          simp [h1, h2, hk_ne, hk_ne.symm]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [block_col_sum_indicator hSud hBP hk_col i j b]
    ring

/-- `F₁ u = 0` (`moslsBProj q r 0`) (`main.tex:807`). -/
theorem moslsBProj_mulVec_cycleSwitchVecU_zero {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    (moslsBProj q r 0).mulVec (cycleSwitchVecU L k₁ k₂) = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  exact (moslsBProj_mulVec_of_block_col_sum_zero (cycleSwitchVecU L k₁ k₂)
    (block_col_sum_cycleSwitchVecU hSud hBP hk_ne hk_col)).1

/-- `F₃ u = 0` (`moslsBProj q r 2`) (`main.tex:807`). -/
theorem moslsBProj_mulVec_cycleSwitchVecU_two {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    (moslsBProj q r 2).mulVec (cycleSwitchVecU L k₁ k₂) = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  exact (moslsBProj_mulVec_of_block_col_sum_zero (cycleSwitchVecU L k₁ k₂)
    (block_col_sum_cycleSwitchVecU hSud hBP hk_ne hk_col)).2

private lemma block_col_sum_cycleSwitchVecV {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hSud : IsSudoku L (q := q) (r := r)) (hBP : IsBlockPermutational L (q := q) (r := r))
    {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂) (hk_col : SameFirstBlockCol L k₁ k₂)
    (i : Fin r) (j : Fin q) (b : Fin r) :
    (∑ a : Fin q, cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) = 0 := by
  have : NeZero q := ⟨(Fin.pos j).ne'⟩
  have : NeZero r := ⟨(Fin.pos i).ne'⟩
  by_cases hi : i = 0
  · subst hi
    simp only [cycleSwitchVecV_zero_row L hk_ne j, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [block_col_sum_indicator hSud hBP hk_col 0 j b]
    ring
  · simp [hi, cycleSwitchVecV, sudokuBlockCoordEquiv_apply, Fin.val_eq_zero_iff]

/-- `F₁ v = 0` (`moslsBProj q r 0`) (`main.tex:807`). -/
theorem moslsBProj_mulVec_cycleSwitchVecV_zero {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    (moslsBProj q r 0).mulVec (cycleSwitchVecV L k₁ k₂) = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  exact (moslsBProj_mulVec_of_block_col_sum_zero (cycleSwitchVecV L k₁ k₂)
    (block_col_sum_cycleSwitchVecV hSud hBP hk_ne hk_col)).1

/-- `F₃ v = 0` (`moslsBProj q r 2`) (`main.tex:807`). -/
theorem moslsBProj_mulVec_cycleSwitchVecV_two {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    (moslsBProj q r 2).mulVec (cycleSwitchVecV L k₁ k₂) = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  exact (moslsBProj_mulVec_of_block_col_sum_zero (cycleSwitchVecV L k₁ k₂)
    (block_col_sum_cycleSwitchVecV hSud hBP hk_ne hk_col)).2

private lemma moslsBBlockProj_three_apply {q r : ℕ}
    (p₁ p₂ : Fin q × Fin r) :
    moslsBBlockProj q r 3 p₁ p₂ =
      ((if p₁.1 = p₂.1 then (1 : ℝ) else 0) - 1 / (q : ℝ)) * (1 / (r : ℝ)) := by
  simp [moslsBBlockProj_def, allOnesPerp_def, allOnesProj_apply, Matrix.one_apply]

private lemma moslsBProj_three_mulVec_of_block_col_sum_zero {q r : ℕ}
    (w : Fin (q * r) × Fin (q * r) → ℝ)
    (hcol : ∀ (i : Fin r) (j : Fin q) (b : Fin r),
      (∑ a : Fin q, w (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) = 0)
    (x : Fin (q * r) × Fin (q * r)) :
    (moslsBProj q r 3).mulVec w x =
      (1 / (r : ℝ)) *
        ∑ b' : Fin r, w (sudokuBlockCoordEquiv q r
          (((sudokuBlockCoordEquiv q r).symm x).1,
           (((sudokuBlockCoordEquiv q r).symm x).2.1, b'))) := by
  simp only [Matrix.mulVec, dotProduct, moslsBProj_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_equiv (sudokuBlockCoordEquiv q r).symm
    (fun y ↦ ((if ((sudokuBlockCoordEquiv q r).symm x).1 = ((sudokuBlockCoordEquiv q r).symm y).1
      then (1 : ℝ) else 0) *
      moslsBBlockProj q r 3 ((sudokuBlockCoordEquiv q r).symm x).2
        ((sudokuBlockCoordEquiv q r).symm y).2) * w y)
    (fun bp ↦ ((if ((sudokuBlockCoordEquiv q r).symm x).1 = bp.1 then (1 : ℝ) else 0) *
      moslsBBlockProj q r 3 ((sudokuBlockCoordEquiv q r).symm x).2 bp.2) *
      w (sudokuBlockCoordEquiv q r bp))
    (fun y ↦ by simp), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((sudokuBlockCoordEquiv q r).symm x).1]
  · simp only [↓reduceIte, one_mul, Fintype.sum_prod_type, moslsBBlockProj_three_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ b' : Fin r,
        (∑ a' : Fin q,
          ((if ((sudokuBlockCoordEquiv q r).symm x).2.1 = a' then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
            (1 / (r : ℝ)) *
            w (sudokuBlockCoordEquiv q r (((sudokuBlockCoordEquiv q r).symm x).1, (a', b')))) =
        (1 / (r : ℝ)) *
          w (sudokuBlockCoordEquiv q r
            (((sudokuBlockCoordEquiv q r).symm x).1,
             (((sudokuBlockCoordEquiv q r).symm x).2.1, b'))) := fun b' ↦ by
      simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_zero,
        sub_zero]
      rw [Finset.sum_eq_single ((sudokuBlockCoordEquiv q r).symm x).2.1]
      · simp
      · intro a' _ ha'; rw [ite_eq_right (fun h ↦ absurd h ha'.symm)]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
  · intro ij _ hij
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    change (if ((sudokuBlockCoordEquiv q r).symm x).1 = ij then (1 : ℝ) else 0) *
      moslsBBlockProj q r 3 ((sudokuBlockCoordEquiv q r).symm x).2 y *
      w (sudokuBlockCoordEquiv q r (ij, y)) = 0
    rw [ite_eq_right (fun h ↦ absurd h hij.symm)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Quadratic forms of `u` and `v` against `F₂` and `F₄` (`main.tex:816-817`). -/
theorem dotProduct_moslsBProj_cycleSwitchVec {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {L : LatinSquare (Fin (q * r))} (hSud : IsSudoku L (q := q) (r := r))
    (hBP : IsBlockPermutational L (q := q) (r := r)) {k₁ k₂ : Fin (q * r)} (hk_ne : k₁ ≠ k₂)
    (hk_col : SameFirstBlockCol L k₁ k₂) :
    let u := cycleSwitchVecU L k₁ k₂
    let v := cycleSwitchVecV L k₁ k₂
    u ⬝ᵥ (moslsBProj q r 1).mulVec u = 2 * (q : ℝ) * ((r : ℝ) - 1) ^ 2 / (r : ℝ) ∧
    v ⬝ᵥ (moslsBProj q r 1).mulVec v = 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) ∧
    u ⬝ᵥ (moslsBProj q r 1).mulVec v = 0 ∧
    u ⬝ᵥ (moslsBProj q r 3).mulVec u = 2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) ∧
    v ⬝ᵥ (moslsBProj q r 3).mulVec v = 2 * (q : ℝ) / (r : ℝ) ∧
    u ⬝ᵥ (moslsBProj q r 3).mulVec v = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hcolU := block_col_sum_cycleSwitchVecU hSud hBP hk_ne hk_col
  have hcolV := block_col_sum_cycleSwitchVecV hSud hBP hk_ne hk_col
  -- Evaluate `w ⬝ᵥ (moslsBProj q r 3).mulVec w` via row-sum within each block
  have hrow_sq_sum : ∀ (w : Fin (q * r) × Fin (q * r) → ℝ)
      (hw_col : ∀ (i : Fin r) (j : Fin q) (b : Fin r),
        (∑ a : Fin q, w (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) = 0),
      w ⬝ᵥ (moslsBProj q r 3).mulVec w =
        (1 / (r : ℝ)) * ∑ i : Fin r, ∑ j : Fin q, ∑ a : Fin q,
          (∑ b : Fin r, w (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) ^ 2 := by
    intro w hw_col
    rw [dotProduct, Fintype.sum_equiv (sudokuBlockCoordEquiv q r).symm
      (fun x ↦ w x * (moslsBProj q r 3).mulVec w x)
      (fun bp ↦ w (sudokuBlockCoordEquiv q r bp) *
        (moslsBProj q r 3).mulVec w (sudokuBlockCoordEquiv q r bp))
      (fun x ↦ by simp), Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [moslsBProj_three_mulVec_of_block_col_sum_zero w hw_col, Equiv.symm_apply_apply,
      Fintype.sum_prod_type]
    have hblk : ∀ (i : Fin r) (j : Fin q),
        (∑ a : Fin q, ∑ b : Fin r,
          w (sudokuBlockCoordEquiv q r ((i, j), (a, b))) *
            ((1 / (r : ℝ)) * ∑ b' : Fin r, w (sudokuBlockCoordEquiv q r ((i, j), (a, b'))))) =
        (1 / (r : ℝ)) * ∑ a : Fin q,
          (∑ b : Fin r, w (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) ^ 2 := fun i j ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [← mul_assoc]
      conv_lhs => arg 2; ext b; rw [mul_comm _ (1 / (r : ℝ)), mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hsum_blk : (∑ i : Fin r, ∑ j : Fin q, ∑ a : Fin q, ∑ b : Fin r,
          w (sudokuBlockCoordEquiv q r ((i, j), (a, b))) *
            ((1 / (r : ℝ)) * ∑ b' : Fin r, w (sudokuBlockCoordEquiv q r ((i, j), (a, b'))))) =
        ∑ i : Fin r, ∑ j : Fin q, (1 / (r : ℝ)) * ∑ a : Fin q,
          (∑ b : Fin r, w (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hblk i j
    rw [hsum_blk]
    simp only [← Finset.mul_sum]
  -- Within each block `(i, j)`, `k₁` and `k₂` sit in the SAME column `c'` and DISTINCT rows
  have hrow_indicator_sq : ∀ (i : Fin r) (j : Fin q),
      (∑ a : Fin q,
        (∑ b : Fin r,
          ((if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) -
           (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂
              then (1 : ℝ) else 0))) ^ 2) = 2 := by
    intro i j
    obtain ⟨c, a₁, a₂, hk₁, hk₂⟩ := hk_col
    obtain ⟨σ, τ, hblk⟩ :=
      ((isBlockPermutational_iff_exists_perm (q := q) (r := r) L).mp hBP) i 0 j 0
    have hbij : Function.Bijective (Function.uncurry (sudokuBlock L (q := q) (r := r) i j)) :=
      hSud i j
    let p₁ := (σ.symm a₁, τ.symm c)
    let p₂ := (σ.symm a₂, τ.symm c)
    have hp₁ : sudokuBlock L (q := q) (r := r) i j p₁.1 p₁.2 = k₁ := by
      simp only [p₁, hblk, Equiv.apply_symm_apply]; exact hk₁
    have hp₂ : sudokuBlock L (q := q) (r := r) i j p₂.1 p₂.2 = k₂ := by
      simp only [p₂, hblk, Equiv.apply_symm_apply]; exact hk₂
    have hp_ne : p₁.1 ≠ p₂.1 := fun h ↦ hk_ne <|
      hp₁.symm.trans
        ((congrArg (fun a ↦ sudokuBlock L (q := q) (r := r) i j a (τ.symm c)) h).trans hp₂)
    have hrow_val : ∀ a : Fin q,
        (∑ b : Fin r,
          ((if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) -
           (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂
              then (1 : ℝ) else 0))) =
        if a = p₁.1 then 1 else if a = p₂.1 then -1 else 0 := fun a ↦ by
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ b : Fin r,
          if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ) else 0) =
          if a = p₁.1 then 1 else 0 := by
        by_cases ha : a = p₁.1
        · subst ha
          rw [Finset.sum_eq_single p₁.2]
          · have h0 : L (sudokuRowEquiv q r (i, p₁.1)) (sudokuColEquiv q r (j, p₁.2)) = k₁ := hp₁
            simp [h0]
          · intro b _ hb
            have hne : L (sudokuRowEquiv q r (i, p₁.1)) (sudokuColEquiv q r (j, b)) ≠ k₁ := fun h ↦
              hb (congrArg Prod.snd (hbij.injective
                (show Function.uncurry (sudokuBlock L (q := q) (r := r) i j) (p₁.1, b) =
                  Function.uncurry (sudokuBlock L (q := q) (r := r) i j) p₁ from
                  h.trans hp₁.symm)))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) ≠ k₁ := fun h ↦
            ha (congrArg Prod.fst (hbij.injective
              (show Function.uncurry (sudokuBlock L (q := q) (r := r) i j) (a, b) =
                Function.uncurry (sudokuBlock L (q := q) (r := r) i j) p₁ from
                h.trans hp₁.symm)))
          simp [hne]
      have h2 : (∑ b : Fin r,
          if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂ then (1 : ℝ) else 0) =
          if a = p₂.1 then 1 else 0 := by
        by_cases ha : a = p₂.1
        · subst ha
          rw [Finset.sum_eq_single p₂.2]
          · have h0 : L (sudokuRowEquiv q r (i, p₂.1)) (sudokuColEquiv q r (j, p₂.2)) = k₂ := hp₂
            simp [h0]
          · intro b _ hb
            have hne : L (sudokuRowEquiv q r (i, p₂.1)) (sudokuColEquiv q r (j, b)) ≠ k₂ := fun h ↦
              hb (congrArg Prod.snd (hbij.injective
                (show Function.uncurry (sudokuBlock L (q := q) (r := r) i j) (p₂.1, b) =
                  Function.uncurry (sudokuBlock L (q := q) (r := r) i j) p₂ from
                  h.trans hp₂.symm)))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) ≠ k₂ := fun h ↦
            ha (congrArg Prod.fst (hbij.injective
              (show Function.uncurry (sudokuBlock L (q := q) (r := r) i j) (a, b) =
                Function.uncurry (sudokuBlock L (q := q) (r := r) i j) p₂ from
                h.trans hp₂.symm)))
          simp [hne]
      rw [h1, h2]
      by_cases ha1 : a = p₁.1
      · subst ha1; simp [hp_ne]
      · by_cases ha2 : a = p₂.1
        · subst ha2; simp [ha1]
        · simp [ha1, ha2]
    simp_rw [hrow_val]
    have hsq : ∀ a : Fin q,
        (if a = p₁.1 then (1 : ℝ) else if a = p₂.1 then -1 else 0) ^ 2 =
        (if a = p₁.1 then 1 else 0) + (if a = p₂.1 then 1 else 0) := fun a ↦ by
      by_cases ha1 : a = p₁.1
      · subst ha1; simp [hp_ne]
      · by_cases ha2 : a = p₂.1
        · subst ha2; simp [ha1]
        · simp [ha1, ha2]
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    norm_num
  have hF3U : cycleSwitchVecU L k₁ k₂ ⬝ᵥ (moslsBProj q r 3).mulVec (cycleSwitchVecU L k₁ k₂) =
      2 * (q : ℝ) * ((r : ℝ) - 1) / (r : ℝ) := by
    rw [hrow_sq_sum _ hcolU]
    have hblk : ∀ (i : Fin r) (j : Fin q),
        (∑ a : Fin q,
          (∑ b : Fin r, cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) ^ 2) =
        if i ≠ 0 then 2 else 0 := fun i j ↦ by
      by_cases hi : i = 0
      · subst hi; simp [cycleSwitchVecU, sudokuBlockCoordEquiv_apply]
      · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
        have hterm : ∀ (a : Fin q) (b : Fin r),
            cycleSwitchVecU L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b))) =
          -((if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ then (1 : ℝ)
                else 0) -
            (if L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂
              then (1 : ℝ) else 0)) := fun a b ↦ by
          simp only [cycleSwitchVecU, sudokuBlockCoordEquiv_apply, Equiv.symm_apply_apply, hi,
            ne_eq, not_false_eq_true, ↓reduceIte, Fin.val_eq_zero_iff]
          by_cases h1 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₁ <;>
            by_cases h2 : L (sudokuRowEquiv q r (i, a)) (sudokuColEquiv q r (j, b)) = k₂
          · exact absurd (h1.symm.trans h2) hk_ne
          · simp [h1, hk_ne]
          · simp [h2, hk_ne.symm]
          · simp [h1, h2]
        simp only [hterm, Finset.sum_neg_distrib, neg_sq]
        exact hrow_indicator_sq i j
    have hsum_r : (∑ i : Fin r, if i ≠ (0 : Fin r) then (2 : ℝ) else 0) = ((r : ℝ) - 1) * 2 := by
      have h1 : (∑ i : Fin r, if i ≠ (0 : Fin r) then (2 : ℝ) else 0) =
          (∑ i : Fin r, (2 : ℝ)) - (if (0 : Fin r) ∈ Finset.univ then (2 : ℝ) else 0) := by
        rw [← Finset.sum_ite_eq' Finset.univ (0 : Fin r) (fun _ ↦ (2 : ℝ)),
          eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = 0 <;> simp [hi]
      rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mem_univ, ↓reduceIte]
      ring
    simp only [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hsum_r]
    field_simp
  have hF3V : cycleSwitchVecV L k₁ k₂ ⬝ᵥ (moslsBProj q r 3).mulVec (cycleSwitchVecV L k₁ k₂) =
      2 * (q : ℝ) / (r : ℝ) := by
    rw [hrow_sq_sum _ hcolV]
    have hblk : ∀ (i : Fin r) (j : Fin q),
        (∑ a : Fin q,
          (∑ b : Fin r, cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r ((i, j), (a, b)))) ^ 2) =
        if i = 0 then 2 else 0 := fun i j ↦ by
      by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte]
        simp_rw [cycleSwitchVecV_zero_row L hk_ne j, ← sub_eq_add_neg]
        exact hrow_indicator_sq 0 j
      · simp [hi, cycleSwitchVecV, sudokuBlockCoordEquiv_apply, Fin.val_eq_zero_iff]
    simp only [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hF3UV :
      cycleSwitchVecU L k₁ k₂ ⬝ᵥ (moslsBProj q r 3).mulVec (cycleSwitchVecV L k₁ k₂) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [moslsBProj_three_mulVec_of_block_col_sum_zero _ hcolV]
    by_cases hx : ((sudokuRowEquiv q r).symm x.1).1 = 0
    · simp [cycleSwitchVecU, hx]
    · have hblk0 : ((sudokuBlockCoordEquiv q r).symm x).1.1.val ≠ 0 := Fin.val_ne_of_ne hx
      have hV0 : ∀ b' : Fin r,
          cycleSwitchVecV L k₁ k₂ (sudokuBlockCoordEquiv q r
            (((sudokuBlockCoordEquiv q r).symm x).1,
             (((sudokuBlockCoordEquiv q r).symm x).2.1, b'))) = 0 := fun b' ↦ by
        simp only [cycleSwitchVecV, sudokuBlockCoordEquiv_apply, Equiv.symm_apply_apply,
          hblk0, ↓reduceIte]
      simp only [hV0, Finset.sum_const_zero, mul_zero]
  -- Deduce `F₁` inner products from `F₀ + F₁ + F₂ + F₃ = 1` and `F₀ = F₂ = 0`
  have hsum_F : ∀ w : Fin (q * r) × Fin (q * r) → ℝ,
      (moslsBProj q r 0).mulVec w + (moslsBProj q r 1).mulVec w +
      (moslsBProj q r 2).mulVec w + (moslsBProj q r 3).mulVec w = w := fun w ↦ by
    have h1 := congrArg (fun M ↦ M.mulVec w) (sum_moslsBProj q r)
    rw [Fin.sum_univ_four] at h1
    simpa [Matrix.add_mulVec, Matrix.one_mulVec, add_assoc] using h1
  have hF1_eq : ∀ w : Fin (q * r) × Fin (q * r) → ℝ,
      (moslsBProj q r 0).mulVec w = 0 → (moslsBProj q r 2).mulVec w = 0 →
      (moslsBProj q r 1).mulVec w = w - (moslsBProj q r 3).mulVec w := fun w h0 h2 ↦ by
    have hs := hsum_F w
    rw [h0, h2, zero_add, add_zero] at hs
    exact eq_sub_of_add_eq hs
  have hF1U_vec := hF1_eq (cycleSwitchVecU L k₁ k₂)
    (moslsBProj_mulVec_cycleSwitchVecU_zero hq hr hSud hBP hk_ne hk_col)
    (moslsBProj_mulVec_cycleSwitchVecU_two hq hr hSud hBP hk_ne hk_col)
  have hF1V_vec := hF1_eq (cycleSwitchVecV L k₁ k₂)
    (moslsBProj_mulVec_cycleSwitchVecV_zero hq hr hSud hBP hk_ne hk_col)
    (moslsBProj_mulVec_cycleSwitchVecV_two hq hr hSud hBP hk_ne hk_col)
  refine ⟨?_, ?_, ?_, hF3U, hF3V, hF3UV⟩
  · rw [hF1U_vec, dotProduct_sub, dotProduct_cycleSwitchVecU hq hr hSud hk_ne, hF3U]
    field_simp [hr_ne]
  · rw [hF1V_vec, dotProduct_sub, dotProduct_cycleSwitchVecV hq hr hSud hk_ne, hF3V]
    field_simp [hr_ne]
  · rw [hF1V_vec, dotProduct_sub, dotProduct_cycleSwitchVecU_cycleSwitchVecV, hF3UV, sub_zero]

end RankTwoPerturbation

end Papers.arxiv_2111_04992

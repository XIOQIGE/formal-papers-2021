module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, Ann S. Almgren, John B.
   Bell, Marsha J. Berger, Marc T. Henry de Frahan, Deepak Rangarajan, "A Weighted State
   Redistribution Algorithm for Embedded Boundary Grids", arXiv:2112.12360v2,
   https://arxiv.org/abs/2112.12360v2, DOI: https://doi.org/10.1016/j.jcp.2022.111305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.NormNum
public import Papers.arxiv_2112_12360.Conservation
import Mathlib.Tactic.Linarith

/-!
# Concrete 3×3 Cut-Cell Benchmark and Joint Non-Vacuity

This module formalizes the concrete 9-cell (`3 × 3`) cut-cell example from Figure 3 (Section 3.1
of `main.tex`), verifies entry-by-entry the explicit `9 × 9` matrices `A^{orig}` and `A^{wght}`,
exhibits a concrete non-degenerate `CutCellGrid (Fin 9)` witness verifying joint
satisfiability of all hypotheses, and formalizes the counterexample showing that the verbal
index-order phrasing in Section 3.1 of `main.tex` (`i ∈ M_j`) differs from the actual matrix
definition (`j ∈ M_i`).

## Main declarations

- `nbhdFig2`: merging neighborhoods for the 9-cell `3 × 3` grid of Figure 3 (0-indexed `Fin 9`
  corresponding to cells `1` through `9`).
- `overlapCount_nbhdFig2`: exact overlap counts `[1, 2, 1, 2, 4, 2, 1, 2, 1]`.
- `matOrig_nbhdFig2_eq`: entry-by-entry verification of the `9 × 9` matrix `A^{orig}`.
- `matWght_nbhdFig2_eq`: entry-by-entry verification of the `9 × 9` matrix `A^{wght}`.
- `cutCellGridFig2`: non-degenerate `CutCellGrid (Fin 9)` witness with positive cut-cell and
  regular-cell volumes satisfying all neighborhood volume thresholds jointly.
- `verbalIndexOrder_ne_matOrig`: counterexample on `nbhdFig2` demonstrating the index-order
  discrepancy in Section 3.1 of `main.tex`.

## Source correspondence

- `main.tex` (`arXiv:2112.12360v2`), Section 3.1 (Figure 3): 9-cell cut-cell grid, explicit
  `9 × 9` matrices `A^{orig}` and `A^{wght}`, and verbal index description.
-/

public section

namespace Papers.arxiv_2112_12360

/-- Merging neighborhoods `M_i` on the `3 × 3` grid of Figure 3 (Section 3.1 of `main.tex`;
`0`-indexed `Fin 9` for cells `1` through `9`):
- cell 1 (`0`): `{0}`
- cell 2 (`1`): `{1}`
- cell 3 (`2`): `{1, 2}`
- cell 4 (`3`): `{3}`
- cell 5 (`4`): `{4}`
- cell 6 (`5`): `{4, 5}`
- cell 7 (`6`): `{3, 6}`
- cell 8 (`7`): `{4, 7}`
- cell 9 (`8`): `{4, 5, 7, 8}` -/
def nbhdFig2 : Fin 9 → Finset (Fin 9)
  | 0 => {0}
  | 1 => {1}
  | 2 => {1, 2}
  | 3 => {3}
  | 4 => {4}
  | 5 => {4, 5}
  | 6 => {3, 6}
  | 7 => {4, 7}
  | 8 => {4, 5, 7, 8}

theorem self_mem_nbhdFig2 (i : Fin 9) : i ∈ nbhdFig2 i := by
  fin_cases i <;> decide

private lemma overlapCount_nbhdFig2_eval :
    overlapCount nbhdFig2 0 = 1 ∧
      overlapCount nbhdFig2 1 = 2 ∧
      overlapCount nbhdFig2 2 = 1 ∧
      overlapCount nbhdFig2 3 = 2 ∧
      overlapCount nbhdFig2 4 = 4 ∧
      overlapCount nbhdFig2 5 = 2 ∧
      overlapCount nbhdFig2 6 = 1 ∧
      overlapCount nbhdFig2 7 = 2 ∧
      overlapCount nbhdFig2 8 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [overlapCount_def, overlapSet_def]; decide

/-- Exact overlap counts `N = [1, 2, 1, 2, 4, 2, 1, 2, 1]` for the 9-cell grid of Figure 3. -/
theorem overlapCount_nbhdFig2 :
    (fun i => overlapCount nbhdFig2 i) = ![1, 2, 1, 2, 4, 2, 1, 2, 1] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := overlapCount_nbhdFig2_eval
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Explicit `9 × 9` original SRD matrix `A^{orig}` given in Section 3.1 of `main.tex`. -/
noncomputable def explicitMatOrigFig2 : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => 1 / 2
    | 2, 1 => 1 / 2
    | 2, 2 => 1
    | 3, 3 => 1 / 2
    | 4, 4 => 1 / 4
    | 5, 4 => 1 / 4
    | 5, 5 => 1 / 2
    | 6, 3 => 1 / 2
    | 6, 6 => 1
    | 7, 4 => 1 / 4
    | 7, 7 => 1 / 2
    | 8, 4 => 1 / 4
    | 8, 5 => 1 / 2
    | 8, 7 => 1 / 2
    | 8, 8 => 1
    | _, _ => 0

private lemma matOrig_nbhdFig2_rows_0_2 :
    (∀ j : Fin 9, matOrig nbhdFig2 0 j = explicitMatOrigFig2 0 j) ∧
      (∀ j : Fin 9, matOrig nbhdFig2 1 j = explicitMatOrigFig2 1 j) ∧
      (∀ j : Fin 9, matOrig nbhdFig2 2 j = explicitMatOrigFig2 2 j) := by
  obtain ⟨h0, h1, h2, _, _, _, _, _, _⟩ := overlapCount_nbhdFig2_eval
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro j; fin_cases j <;> simp [matOrig_apply, explicitMatOrigFig2, nbhdFig2, h0, h1, h2])

private lemma matOrig_nbhdFig2_rows_3_5 :
    (∀ j : Fin 9, matOrig nbhdFig2 3 j = explicitMatOrigFig2 3 j) ∧
      (∀ j : Fin 9, matOrig nbhdFig2 4 j = explicitMatOrigFig2 4 j) ∧
      (∀ j : Fin 9, matOrig nbhdFig2 5 j = explicitMatOrigFig2 5 j) := by
  obtain ⟨_, _, _, h3, h4, h5, _, _, _⟩ := overlapCount_nbhdFig2_eval
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro j; fin_cases j <;> simp [matOrig_apply, explicitMatOrigFig2, nbhdFig2, h3, h4, h5])

private lemma matOrig_nbhdFig2_rows_6_8 :
    (∀ j : Fin 9, matOrig nbhdFig2 6 j = explicitMatOrigFig2 6 j) ∧
      (∀ j : Fin 9, matOrig nbhdFig2 7 j = explicitMatOrigFig2 7 j) ∧
      (∀ j : Fin 9, matOrig nbhdFig2 8 j = explicitMatOrigFig2 8 j) := by
  obtain ⟨_, _, _, h3, h4, h5, h6, h7, h8⟩ := overlapCount_nbhdFig2_eval
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro j; fin_cases j <;>
      simp [matOrig_apply, explicitMatOrigFig2, nbhdFig2, h3, h4, h5, h6, h7, h8])

/-- Entry-by-entry verification that `matOrig nbhdFig2` equals `explicitMatOrigFig2`. -/
theorem matOrig_nbhdFig2_eq : matOrig nbhdFig2 = explicitMatOrigFig2 := by
  obtain ⟨r0, r1, r2⟩ := matOrig_nbhdFig2_rows_0_2
  obtain ⟨r3, r4, r5⟩ := matOrig_nbhdFig2_rows_3_5
  obtain ⟨r6, r7, r8⟩ := matOrig_nbhdFig2_rows_6_8
  ext i j
  fin_cases i
  · exact r0 j
  · exact r1 j
  · exact r2 j
  · exact r3 j
  · exact r4 j
  · exact r5 j
  · exact r6 j
  · exact r7 j
  · exact r8 j

/-- Explicit `9 × 9` weighted SRD matrix `A^{wght}` given in Section 3.1 of `main.tex`. -/
noncomputable def explicitMatWghtFig2 (vTarget : ℝ) (V : Fin 9 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  let a := alpha vTarget nbhdFig2 V
  let b := beta vTarget nbhdFig2 V
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => a 1
    | 2, 1 => b 2 / 2
    | 2, 2 => 1
    | 3, 3 => a 3
    | 4, 4 => a 4
    | 5, 4 => b 5 / 4
    | 5, 5 => a 5
    | 6, 3 => b 6 / 2
    | 6, 6 => 1
    | 7, 4 => b 7 / 4
    | 7, 7 => a 7
    | 8, 4 => b 8 / 4
    | 8, 5 => b 8 / 2
    | 8, 7 => b 8 / 2
    | 8, 8 => 1
    | _, _ => 0

private lemma alpha_nbhdFig2_singletons (vTarget : ℝ) (V : Fin 9 → ℝ) :
    alpha vTarget nbhdFig2 V 0 = 1 ∧
      alpha vTarget nbhdFig2 V 2 = 1 ∧
      alpha vTarget nbhdFig2 V 6 = 1 ∧
      alpha vTarget nbhdFig2 V 8 = 1 := by
  have h0 : puncturedOverlapSet nbhdFig2 0 = ∅ := by
    rw [puncturedOverlapSet_def, overlapSet_def]; decide
  have h2 : puncturedOverlapSet nbhdFig2 2 = ∅ := by
    rw [puncturedOverlapSet_def, overlapSet_def]; decide
  have h6 : puncturedOverlapSet nbhdFig2 6 = ∅ := by
    rw [puncturedOverlapSet_def, overlapSet_def]; decide
  have h8 : puncturedOverlapSet nbhdFig2 8 = ∅ := by
    rw [puncturedOverlapSet_def, overlapSet_def]; decide
  simp [alpha_def, h0, h2, h6, h8]

private lemma matWght_nbhdFig2_row (vTarget : ℝ) (V : Fin 9 → ℝ) (i : Fin 9) :
    ∀ j : Fin 9, matWght vTarget nbhdFig2 V i j = explicitMatWghtFig2 vTarget V i j := by
  obtain ⟨_, h1, _, h3, h4, h5, _, h7, _⟩ := overlapCount_nbhdFig2_eval
  obtain ⟨ha0, ha2, ha6, ha8⟩ := alpha_nbhdFig2_singletons vTarget V
  fin_cases i <;> intro j <;> fin_cases j <;>
    simp [matWght_apply, explicitMatWghtFig2, puncturedNbhd_def, nbhdFig2,
      h1, h3, h4, h5, h7, ha0, ha2, ha6, ha8]

/-- Entry-by-entry verification that `matWght vTarget nbhdFig2 V` equals
`explicitMatWghtFig2 vTarget V`. -/
theorem matWght_nbhdFig2_eq (vTarget : ℝ) (V : Fin 9 → ℝ) :
    matWght vTarget nbhdFig2 V = explicitMatWghtFig2 vTarget V := by
  ext i j
  exact matWght_nbhdFig2_row vTarget V i j

/-- Concrete cell volumes for the 9-cell cut-cell grid of Figure 3:
regular interior cells `1, 2, 4, 5` (`0, 1, 3, 4`) have volume `1`, boundary cut cells
`3, 6, 7, 8` (`2, 5, 6, 7`) have volume `3 / 10`, and corner cut cell `9` (`8`) has
volume `1 / 10`. -/
noncomputable def volFig2 : Fin 9 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 3 / 10
  | 3 => 1
  | 4 => 1
  | 5 => 3 / 10
  | 6 => 3 / 10
  | 7 => 3 / 10
  | 8 => 1 / 10

/-- Concrete cell centroids for the 9-cell cut-cell grid of Figure 3. -/
noncomputable def centroidFig2 (i : Fin 9) : Fin 3 → ℝ
  | 0 => (i.1 % 3 : ℕ) + (1 / 2 : ℝ)
  | 1 => 2 - (i.1 / 3 : ℕ) + (1 / 2 : ℝ)
  | 2 => 1 / 2

/-- Concrete non-degenerate `CutCellGrid (Fin 9)` witness with target volume `1 / 2`,
demonstrating joint satisfiability of all mesh, volume, and neighborhood hypotheses. -/
noncomputable def cutCellGridFig2 : CutCellGrid (Fin 9) where
  vol := volFig2
  vol_pos := by
    intro i
    fin_cases i <;> simp [volFig2]
  centroid := centroidFig2
  targetVol := 1 / 2
  targetVol_pos := by norm_num
  nbhd := nbhdFig2
  self_mem_nbhd := self_mem_nbhdFig2
  nbhd_vol_ge := by
    intro i
    fin_cases i <;> simp [nbhdFig2, volFig2] <;> norm_num

/-- Counterexample on the 9-cell grid of Figure 3 showing that the verbal matrix-entry rule
in Section 3.1 of `main.tex` (`1 / N_j` when `i ∈ M_j`) differs from `matOrig nbhdFig2`
(`j ∈ M_i`) and fails column-stochasticity (`eᵀ A = eᵀ`). -/
theorem verbalIndexOrder_ne_matOrig :
    let verbalMat : Matrix (Fin 9) (Fin 9) ℝ :=
      Matrix.of fun i j => if i ∈ nbhdFig2 j then 1 / (overlapCount nbhdFig2 j : ℝ) else 0
    verbalMat ≠ matOrig nbhdFig2 ∧ ∑ i : Fin 9, verbalMat i 2 = 2 := by
  intro verbalMat
  obtain ⟨_, _, h2, _, _, _, _, _, _⟩ := overlapCount_nbhdFig2_eval
  constructor
  · intro h
    have h12 := congr_fun (congr_fun h 1) 2
    have hL : verbalMat 1 2 = 1 := by
      simp [verbalMat, nbhdFig2, h2]
    have hR : matOrig nbhdFig2 1 2 = 0 := by
      simp [matOrig_apply, nbhdFig2]
    linarith
  · have hcard : (nbhdFig2 2).card = 2 := by decide
    simp only [verbalMat, Matrix.of_apply, h2, Nat.cast_one, div_one]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num

end Papers.arxiv_2112_12360

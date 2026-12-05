module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Casteels, "Scaffoldings of Totally
   Positive Matrices and Line Insertion", arXiv:2109.06369, https://arxiv.org/abs/2109.06369.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06369.Bordering

import Mathlib.Tactic.Field

/-!
# Row Insertion in Totally Positive Matrices (`arXiv:2109.06369v1`)

This module formalizes Section 4.2 ("Row Insertion") of Karel Casteels, *Scaffoldings of Totally
Positive Matrices and Line Insertion* (`arXiv:2109.06369v1`): row insertion (`insertRowMatrix`),
top/bottom block extraction (`topRowsMatrix`, `botRowsMatrix`) and Cauchon truncation
(`rowInsertionTruncatedMatrix`), block decomposition of Cauchon's algorithm on an inserted matrix,
the linear-system characterization of all totally positive row insertions (`insertionTheorem`,
`rowInsertion_bijOn`, `isTotallyPositive_insertRowMatrix_iff`), and the constructive existence
proof (`existenceTheorem`, `exists_isTotallyPositive_insertRowMatrix`).

## Main declarations

* Row insertion & block decompositions: `insertRowMatrix`, `insertRowMatrix_def`,
  `topRowsMatrix`, `botRowsMatrix`, `rowInsertionTruncatedMatrix`,
  `cauchonOutput_rowInsertionTruncatedMatrix`, `isTotallyPositive_rowInsertionTruncatedMatrix`,
  `rowInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix`,
  `cauchonAt_insertRowMatrix_blocks`, `cauchonOutput_insertRowMatrix_blocks`.
* Insertion system & characterization:
  `isRowInsertionSolution`, `isRowInsertionSolution_def`, `isRowInsertionSolution_iff`,
  `insertionRowValue`, `borderingTopEntry_botRowsMatrix_eq`, `borderingBotEntry_topRowsMatrix_eq`,
  `insertionTheorem_of_isTotallyPositive`, `isTotallyPositive_insertRowMatrix_of_solution`,
  `rowInsertion_bijOn`, `isTotallyPositive_insertRowMatrix_iff`.
* Existence: `invBorderingBot`, `invBorderingBot_def`,
  `invBorderingBot_apply`, `borderingBotEntry_invBorderingBot`, `invBorderingBot_borderingBotEntry`,
  `existenceTheorem`, `exists_isTotallyPositive_insertRowMatrix`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 4.2:
  - Equations `(\ref{EquationsSet1})`–`(\ref{EquationsSet4})` & `\label{InsertionTheorem}`:
    `insertRowMatrix`, `rowInsertionTruncatedMatrix`, `isRowInsertionSolution`,
    `insertionRowValue`, `insertionTheorem_of_isTotallyPositive`,
    `isTotallyPositive_insertRowMatrix_of_solution`, `rowInsertion_bijOn`,
    `isTotallyPositive_insertRowMatrix_iff`.
  - `\label{ExistenceTheorem}`: `existenceTheorem`, `exists_isTotallyPositive_insertRowMatrix`.

## Formalization Notes

None in the theorems of Section 4.2 (the typographical equation error in
`\label{InsertionExampleEqn1}` is documented in `InsertionExamples.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 1. Row insertion matrix and top/bottom submatrix blocks -/

section RowInsertionDefs

/-- Insert a new row `v : Fin n → ℝ` into an `m × n` real matrix `X` at 0-indexed row position
`k ≤ m` (between rows `k - 1` and `k` in 0-indexed coordinates, or between rows `k` and `k + 1` in
1-indexed coordinates). -/
def insertRowMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (_hk : k ≤ m)
    (v : Fin n → ℝ) : Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hlt : i.1 < k then X ⟨i.1, by omega⟩ j
    else if heq : i.1 = k then v j
    else X ⟨i.1 - 1, by omega⟩ j

theorem insertRowMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ m)
    (v : Fin n → ℝ) :
    insertRowMatrix X k hk v = Matrix.of fun i j ↦
      if hlt : i.1 < k then X ⟨i.1, by omega⟩ j
      else if heq : i.1 = k then v j
      else X ⟨i.1 - 1, by omega⟩ j := by rfl

@[simp, grind =]
theorem insertRowMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ m)
    (v : Fin n → ℝ) (i : Fin (m + 1)) (j : Fin n) :
    insertRowMatrix X k hk v i j =
      if hlt : i.1 < k then X ⟨i.1, by omega⟩ j
      else if heq : i.1 = k then v j
      else X ⟨i.1 - 1, by omega⟩ j := by rfl

theorem insertRowMatrix_of_lt {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k ≤ m)
    (v : Fin n → ℝ) {i : Fin (m + 1)} (hi : i.1 < k) (j : Fin n) :
    insertRowMatrix X k hk v i j = X ⟨i.1, by omega⟩ j := by
  simp [hi]

theorem insertRowMatrix_self {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k ≤ m)
    (v : Fin n → ℝ) (j : Fin n) :
    insertRowMatrix X k hk v ⟨k, Nat.lt_succ_of_le hk⟩ j = v j := by
  simp

theorem insertRowMatrix_of_gt {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k ≤ m)
    (v : Fin n → ℝ) {i : Fin (m + 1)} (hi : k < i.1) (j : Fin n) :
    insertRowMatrix X k hk v i j = X ⟨i.1 - 1, by omega⟩ j := by
  have h1 : ¬ i.1 < k := by omega
  have h2 : i.1 ≠ k := by omega
  simp [h1, h2]

theorem insertRowMatrix_castSucc_of_lt {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : k ≤ m) (v : Fin n → ℝ) {i : Fin m} (hi : i.1 < k) (j : Fin n) :
    insertRowMatrix X k hk v i.castSucc j = X i j := by
  rw [insertRowMatrix_of_lt X hk v hi j]
  rfl

theorem insertRowMatrix_succ_of_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : k ≤ m) (v : Fin n → ℝ) {i : Fin m} (hi : k ≤ i.1) (j : Fin n) :
    insertRowMatrix X k hk v i.succ j = X i j := by
  rw [insertRowMatrix_of_gt X hk v (show k < i.succ.1 by simp; omega) j]
  congr 1

theorem insertRowMatrix_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    insertRowMatrix X 0 (Nat.zero_le m) v = borderTopMatrix v X := by
  ext i j
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

theorem insertRowMatrix_last {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    insertRowMatrix X m le_rfl v = borderBotMatrix X v := by
  ext i j
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem insertRowMatrix_submatrix_succAbove {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : k ≤ m) (v : Fin n → ℝ) :
    (insertRowMatrix X k hk v).submatrix (Fin.succAbove ⟨k, Nat.lt_succ_of_le hk⟩) id = X := by
  ext i j
  by_cases hi : i.1 < k
  · have hlt : i.castSucc < ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.lt_def.mpr hi
    rw [Matrix.submatrix_apply, id_eq, Fin.succAbove_of_castSucc_lt _ _ hlt,
      insertRowMatrix_castSucc_of_lt X hk v hi j]
  · have hle : ⟨k, Nat.lt_succ_of_le hk⟩ ≤ i.castSucc := Fin.le_def.mpr (not_lt.mp hi)
    rw [Matrix.submatrix_apply, id_eq, Fin.succAbove_of_le_castSucc _ _ hle,
      insertRowMatrix_succ_of_le X hk v (not_lt.mp hi) j]

theorem isTotallyPositive_of_insertRowMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    {hk : k ≤ m} {v : Fin n → ℝ} (hX' : (insertRowMatrix X k hk v).IsTotallyPositive) :
    X.IsTotallyPositive := by
  rw [← insertRowMatrix_submatrix_succAbove X hk v]
  exact hX'.submatrix (Fin.strictMono_succAbove ⟨k, Nat.lt_succ_of_le hk⟩) strictMono_id

/-- The top `k` rows `X₁` of `X` (`0 ≤ i < k`). -/
def topRowsMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ m) :
    Matrix (Fin k) (Fin n) ℝ :=
  X.submatrix (Fin.castLE hk) id

theorem topRowsMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ m) :
    topRowsMatrix X k hk = X.submatrix (Fin.castLE hk) id := by rfl

@[simp, grind =]
theorem topRowsMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ m)
    (i : Fin k) (j : Fin n) :
    topRowsMatrix X k hk i j = X (Fin.castLE hk i) j := by rfl

theorem topRowsMatrix_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (k : ℕ)
    (hk : k ≤ m) (hX : X.IsTotallyPositive) :
    (topRowsMatrix X k hk).IsTotallyPositive :=
  hX.submatrix (fun _ _ h ↦ h) strictMono_id

/-- The bottom `m - k` rows `X₂` of `X` (`k ≤ i < m`). -/
def botRowsMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (_hk : k ≤ m) :
    Matrix (Fin (m - k)) (Fin n) ℝ :=
  X.submatrix (fun i : Fin (m - k) ↦ ⟨k + i.1, by omega⟩) id

theorem botRowsMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ m) :
    botRowsMatrix X k hk = X.submatrix (fun i : Fin (m - k) ↦ ⟨k + i.1, by omega⟩) id := by rfl

@[simp, grind =]
theorem botRowsMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ m)
    (i : Fin (m - k)) (j : Fin n) :
    botRowsMatrix X k hk i j = X ⟨k + i.1, by omega⟩ j := by rfl

theorem botRowsMatrix_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (k : ℕ)
    (hk : k ≤ m) (hX : X.IsTotallyPositive) :
    (botRowsMatrix X k hk).IsTotallyPositive :=
  hX.submatrix (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp; have : _ < _ := h; omega)) strictMono_id

theorem insertRowMatrix_submatrix_top_succ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkm : k < m) (v : Fin n → ℝ) :
    (insertRowMatrix X k hkm.le v).submatrix (Fin.castLE (Nat.succ_le_succ hkm.le)) id =
      borderBotMatrix (topRowsMatrix X k hkm.le) v := by
  ext i j
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp; rfl

theorem insertRowMatrix_submatrix_bot {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : k ≤ m) (v : Fin n → ℝ) :
    (insertRowMatrix X k hk v).submatrix
        (fun a : Fin ((m - k) + 1) ↦ ⟨k + a.1, by omega⟩) id =
      borderTopMatrix v (botRowsMatrix X k hk) := by
  ext a j
  cases a using Fin.cases with
  | zero => simp
  | succ a =>
    have hgt : k < (⟨k + a.succ.1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
    simp only [Matrix.submatrix_apply, id_eq, borderTopMatrix_succ, botRowsMatrix_apply]
    rw [insertRowMatrix_of_gt X hk v hgt j]
    rfl

theorem insertRowMatrix_submatrix_bot_strict {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : k ≤ m) (v : Fin n → ℝ) :
    (insertRowMatrix X k hk v).submatrix (fun a : Fin (m - k) ↦ ⟨k + 1 + a.1, by omega⟩) id =
      botRowsMatrix X k hk := by
  ext a j
  have hgt : k < (⟨k + 1 + a.1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
  simp only [Matrix.submatrix_apply, id_eq, botRowsMatrix_apply]
  rw [insertRowMatrix_of_gt X hk v hgt j]
  congr 1; ext; simp

/-- The truncated `k × n` totally positive matrix `\hat{X}` obtained as the top `k` rows of
`Matrix.cauchonAt X ((m - k) * n)`, whose $\Gamma$-scaffolding consists of the top `k` rows of
the $\Gamma$-scaffolding of `X`. -/
noncomputable def rowInsertionTruncatedMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ m) : Matrix (Fin k) (Fin n) ℝ :=
  (Matrix.cauchonAt X ((m - k) * n)).submatrix (Fin.castLE hk) id

theorem rowInsertionTruncatedMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ m) :
    rowInsertionTruncatedMatrix X k hk =
      (Matrix.cauchonAt X ((m - k) * n)).submatrix (Fin.castLE hk) id := by rfl

@[simp, grind =]
theorem rowInsertionTruncatedMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ m) (i : Fin k) (j : Fin n) :
    rowInsertionTruncatedMatrix X k hk i j =
      Matrix.cauchonAt X ((m - k) * n) (Fin.castLE hk i) j := by rfl

/-- The $\Gamma$-scaffolding `Matrix.cauchonOutput (rowInsertionTruncatedMatrix X k hk)` equals
the top `k` rows of `Matrix.cauchonOutput X`. -/
theorem cauchonOutput_rowInsertionTruncatedMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (hk : k ≤ m) :
    Matrix.cauchonOutput (rowInsertionTruncatedMatrix X k hk) =
      (Matrix.cauchonOutput X).submatrix (Fin.castLE hk) id := by
  rw [rowInsertionTruncatedMatrix_def, ← Matrix.cauchonOutput_top_submatrix X hk]

/-- When `X` is totally positive, `rowInsertionTruncatedMatrix X k hk` (`\hat{X}`) is totally
positive. -/
theorem isTotallyPositive_rowInsertionTruncatedMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (k : ℕ) (hk : k ≤ m) :
    (rowInsertionTruncatedMatrix X k hk).IsTotallyPositive := by
  refine Matrix.isTotallyPositive_of_forall_cauchonOutput_pos fun i j ↦ ?_
  rw [cauchonOutput_rowInsertionTruncatedMatrix X k hk]
  exact hX.cauchonOutput_entry_pos (Fin.castLE hk i) j

/-- `rowInsertionTruncatedMatrix X k hk` is the unique matrix whose $\Gamma$-scaffolding equals
the first `k` rows of the $\Gamma$-scaffolding of `X`. -/
theorem rowInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X.IsTotallyPositive) (k : ℕ) (hk : k ≤ m) :
    gammaScaffoldingMatrix ((Matrix.cauchonOutput X).submatrix (Fin.castLE hk) id) =
      rowInsertionTruncatedMatrix X k hk := by
  rw [← cauchonOutput_rowInsertionTruncatedMatrix X k hk]
  exact gammaScaffoldingMatrix_cauchonOutput (isTotallyPositive_rowInsertionTruncatedMatrix hX k hk)

end RowInsertionDefs

/-! ### 2. Block decomposition of Cauchon's algorithm under row insertion -/

section InsertionCauchonBlocks

private lemma cauchonAt_submatrix_cast {m m' n : ℕ} {R : Type*} [Field R] (h : m' = m)
    (A : Matrix (Fin m) (Fin n) R) (s : ℕ) :
    (Matrix.cauchonAt A s).submatrix (Fin.cast h) id =
      Matrix.cauchonAt (A.submatrix (Fin.cast h) id) s := by
  subst h; rfl

/-- After `(m - k) * n` steps of Cauchon's algorithm on `insertRowMatrix X k hkm.le x_ins`, the
top `k` rows agree with `\hat{X} = rowInsertionTruncatedMatrix X k hkm.le`, row `k` equals row `0`
of `Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le))`, and the bottom
`m - k` rows equal `Matrix.cauchonOutput (botRowsMatrix X k hkm.le)`. -/
theorem cauchonAt_insertRowMatrix_blocks {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkm : k < m) (x_ins : Fin n → ℝ) :
    let X' := insertRowMatrix X k hkm.le x_ins
    let s₀ := (m - k) * n
    (Matrix.cauchonAt X' s₀).submatrix (Fin.castLE (Nat.le_succ_of_le hkm.le)) id =
        rowInsertionTruncatedMatrix X k hkm.le ∧
      (∀ j : Fin n, Matrix.cauchonAt X' s₀ ⟨k, Nat.lt_succ_of_le hkm.le⟩ j =
        Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le)) 0 j) ∧
      (Matrix.cauchonAt X' s₀).submatrix (Fin.castLE (Nat.succ_le_succ hkm.le)) id =
        borderBotMatrix (rowInsertionTruncatedMatrix X k hkm.le)
          (Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le)) 0) ∧
      (Matrix.cauchonAt X' s₀).submatrix
          (fun a : Fin (m - k) ↦ ⟨k + 1 + a.1, by omega⟩) id =
        Matrix.cauchonOutput (botRowsMatrix X k hkm.le) := by
  intro X' s₀
  have htop_ins : ∀ (i : Fin m), i.1 < k → ∀ j, X' i.castSucc j = X i j :=
    fun i hi j ↦ insertRowMatrix_castSucc_of_lt X hkm.le x_ins hi j
  have hbot_ins : ∀ (i : Fin m), k ≤ i.1 → ∀ j, X' i.succ j = X i j :=
    fun i hi j ↦ insertRowMatrix_succ_of_le X hkm.le x_ins hi j
  have htop : (Matrix.cauchonAt X' s₀).submatrix (Fin.castLE (Nat.le_succ_of_le hkm.le)) id =
      rowInsertionTruncatedMatrix X k hkm.le :=
    Matrix.cauchonAt_top_submatrix_eq_of_bottom_insert X X' le_rfl hkm.le htop_ins hbot_ins le_rfl
  have hcast : (m + 1) - k = (m - k) + 1 := Nat.sub_add_comm hkm.le
  have hs₀_le : s₀ ≤ (m + 1 - k) * n := by
    dsimp only [s₀]; rw [hcast]; exact Nat.mul_le_mul_right n (Nat.le_succ _)
  have hbot_k : (Matrix.cauchonAt X' s₀).submatrix
      (fun a : Fin ((m - k) + 1) ↦ ⟨k + a.1, by omega⟩) id =
      Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le)) := by
    have h1 := Matrix.cauchonAt_submatrix_bottom X' (Nat.le_succ_of_le hkm.le) hs₀_le
    have h2 := congrArg (fun M : Matrix (Fin (m + 1 - k)) (Fin n) ℝ ↦
      M.submatrix (Fin.cast hcast.symm) id) h1
    rw [Matrix.submatrix_submatrix, cauchonAt_submatrix_cast hcast.symm,
      Matrix.submatrix_submatrix] at h2
    have hsub_eq : ((fun a : Fin (m + 1 - k) ↦ (⟨k + a.1, by omega⟩ : Fin (m + 1))) ∘
        Fin.cast hcast.symm) = fun a : Fin ((m - k) + 1) ↦ ⟨k + a.1, by omega⟩ := rfl
    rw [hsub_eq, Function.comp_id, insertRowMatrix_submatrix_bot X hkm.le x_ins] at h2
    rw [h2, cauchonOutput_eq_cauchonAt_pred_mul]
    rfl
  have hrow_k : ∀ j : Fin n, Matrix.cauchonAt X' s₀ ⟨k, Nat.lt_succ_of_le hkm.le⟩ j =
      Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le)) 0 j := by
    intro j
    have h0 := congrArg (fun M : Matrix (Fin ((m - k) + 1)) (Fin n) ℝ ↦ M 0 j) hbot_k
    simpa using h0
  have hbot_top : (Matrix.cauchonAt X' s₀).submatrix (Fin.castLE (Nat.succ_le_succ hkm.le)) id =
      borderBotMatrix (rowInsertionTruncatedMatrix X k hkm.le)
        (Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le)) 0) := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      simp only [Matrix.submatrix_apply, id_eq, borderBotMatrix_last]
      exact hrow_k j
    | cast i =>
      have h0 := congrArg (fun M : Matrix (Fin k) (Fin n) ℝ ↦ M i j) htop
      simpa using h0
  have hbot_strict : (Matrix.cauchonAt X' s₀).submatrix
      (fun a : Fin (m - k) ↦ ⟨k + 1 + a.1, by omega⟩) id =
      Matrix.cauchonOutput (botRowsMatrix X k hkm.le) := by
    have h1 := Matrix.cauchonAt_submatrix_bottom_eq_cauchonOutput X' (Nat.succ_le_succ hkm.le)
    have h_eq : m + 1 - (k + 1) = m - k := by omega
    have h2 := congrArg (fun M : Matrix (Fin (m + 1 - (k + 1))) (Fin n) ℝ ↦
      M.submatrix (Fin.cast h_eq.symm) id) h1
    have hmul : (m + 1 - (k + 1)) * n = s₀ := by dsimp only [s₀]; rw [h_eq]
    rw [Matrix.cauchonOutput_def, hmul, Matrix.submatrix_submatrix,
      cauchonAt_submatrix_cast h_eq.symm, Matrix.submatrix_submatrix, Function.comp_id] at h2
    have hsub1 : ((fun a : Fin (m + 1 - (k + 1)) ↦ (⟨k.succ + a.1, by omega⟩ : Fin (m + 1))) ∘
        Fin.cast h_eq.symm) = fun a : Fin (m - k) ↦ ⟨k + 1 + a.1, by omega⟩ := rfl
    rw [hsub1, insertRowMatrix_submatrix_bot_strict X hkm.le x_ins, ← Matrix.cauchonOutput_def]
      at h2
    exact h2
  exact ⟨htop, hrow_k, hbot_top, hbot_strict⟩

/-- Final Cauchon output decomposition of `insertRowMatrix X k hkm.le x_ins`: the top `k + 1` rows
equal `Matrix.cauchonOutput (borderBotMatrix (rowInsertionTruncatedMatrix X k hkm.le) r₀)` where
`r₀ = Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le)) 0`, and the bottom
`m - k` rows equal `Matrix.cauchonOutput (botRowsMatrix X k hkm.le)`. -/
theorem cauchonOutput_insertRowMatrix_blocks {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkm : k < m) (x_ins : Fin n → ℝ) :
    let X' := insertRowMatrix X k hkm.le x_ins
    let r₀ := Matrix.cauchonOutput (borderTopMatrix x_ins (botRowsMatrix X k hkm.le)) 0
    (Matrix.cauchonOutput X').submatrix (Fin.castLE (Nat.succ_le_succ hkm.le)) id =
        Matrix.cauchonOutput (borderBotMatrix (rowInsertionTruncatedMatrix X k hkm.le) r₀) ∧
      (Matrix.cauchonOutput X').submatrix
          (fun a : Fin (m - k) ↦ ⟨k + 1 + a.1, by omega⟩) id =
        Matrix.cauchonOutput (botRowsMatrix X k hkm.le) := by
  intro X' r₀
  have hblocks := cauchonAt_insertRowMatrix_blocks X hkm x_ins
  have htop : (Matrix.cauchonOutput X').submatrix (Fin.castLE (Nat.succ_le_succ hkm.le)) id =
      Matrix.cauchonOutput (borderBotMatrix (rowInsertionTruncatedMatrix X k hkm.le) r₀) := by
    have h1 := Matrix.cauchonOutput_top_submatrix X' (Nat.succ_le_succ hkm.le)
    have h_eq : (m + 1 - (k + 1)) * n = (m - k) * n := by congr 1; omega
    rw [h_eq, hblocks.2.2.1] at h1
    exact h1
  have hbot : (Matrix.cauchonOutput X').submatrix
      (fun a : Fin (m - k) ↦ ⟨k + 1 + a.1, by omega⟩) id =
      Matrix.cauchonOutput (botRowsMatrix X k hkm.le) := by
    ext a j
    have hs_ge : ((m + 1) - 1 - (⟨k + 1 + a.1, by omega⟩ : Fin (m + 1)).1) * n ≤
        (m - k) * n := by
      refine Nat.mul_le_mul_right n ?_; dsimp; omega
    have hfrz := Matrix.cauchonAt_apply_eq_cauchonOutput_of_row_le X' j le_rfl hs_ge
    have h4 := congrArg (fun M : Matrix (Fin (m - k)) (Fin n) ℝ ↦ M a j) hblocks.2.2.2
    simpa using hfrz.symm.trans h4
  exact ⟨htop, hbot⟩

end InsertionCauchonBlocks

/-! ### 3. Linear equations and `InsertionTheorem` -/

section InsertionTheorem

theorem borderingTopEntry_botRowsMatrix_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkm : k < m) (r : Fin n → ℝ) (j : Fin n) :
    borderingTopEntry (botRowsMatrix X k hkm.le) (Nat.sub_pos_of_lt hkm) r j =
      ∑ l : Fin n,
        if hjl : j ≤ l then
          ((extSuffixSubmatrix X ⟨k, hkm⟩ (k + 1) j (l.1 + 1) (Nat.lt_succ_self _)
              (Nat.lt_succ_of_le hjl)).det /
            (suffixSubmatrix X k l.1).det) * r l
        else 0 := by
  rw [borderingTopEntry_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hjl : j ≤ l
  · rw [dite_eq_left hjl, dite_eq_left hjl]
    have hnum_sz : 1 + min ((m - k) - 1) (n - (l.1 + 1)) =
        1 + min (m - (k + 1)) (n - (l.1 + 1)) := by omega
    have hnum : (extSuffixSubmatrix (botRowsMatrix X k hkm.le) ⟨0, Nat.sub_pos_of_lt hkm⟩ 1 j
          (l.1 + 1) (Nat.lt_succ_self _) (Nat.lt_succ_of_le hjl)).det =
        (extSuffixSubmatrix X ⟨k, hkm⟩ (k + 1) j (l.1 + 1) (Nat.lt_succ_self _)
          (Nat.lt_succ_of_le hjl)).det := by
      let e := (Fin.castOrderIso hnum_sz).toEquiv
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Matrix.submatrix_apply, extSuffixSubmatrix_apply, botRowsMatrix_apply]
      have hrow : (⟨k + (extSuffixRow n ⟨0, Nat.sub_pos_of_lt hkm⟩ 1 (l.1 + 1)
            (e ⟨a, ha⟩)).1, by omega⟩ : Fin m) =
          extSuffixRow n ⟨k, hkm⟩ (k + 1) (l.1 + 1) ⟨a, ha⟩ := by
        cases a with
        | zero =>
          change (⟨k + (extSuffixRow n ⟨0, Nat.sub_pos_of_lt hkm⟩ 1 (l.1 + 1) 0).1, _⟩ : Fin m) =
            extSuffixRow n ⟨k, hkm⟩ (k + 1) (l.1 + 1) 0
          simp
        | succ a =>
          change (⟨k + (extSuffixRow n ⟨0, Nat.sub_pos_of_lt hkm⟩ 1 (l.1 + 1)
            ⟨a + 1, by omega⟩).1, _⟩ : Fin m) =
            extSuffixRow n ⟨k, hkm⟩ (k + 1) (l.1 + 1) ⟨a + 1, ha⟩
          ext; simp; omega
      have hcol : extSuffixCol (m - k) 1 j (l.1 + 1) (e ⟨b, hb⟩) =
          extSuffixCol m (k + 1) j (l.1 + 1) ⟨b, hb⟩ := by
        cases b with
        | zero =>
          change extSuffixCol (m - k) 1 j (l.1 + 1) 0 = extSuffixCol m (k + 1) j (l.1 + 1) 0
          simp
        | succ b =>
          change extSuffixCol (m - k) 1 j (l.1 + 1) ⟨b + 1, by omega⟩ =
            extSuffixCol m (k + 1) j (l.1 + 1) ⟨b + 1, hb⟩
          ext; simp
      rw [hrow, hcol]
    have hden : (suffixSubmatrix (botRowsMatrix X k hkm.le) 0 l.1).det =
        (suffixSubmatrix X k l.1).det := by
      congr 1
      ext a b
      simp [suffixSubmatrix_apply, botRowsMatrix_apply]
    rw [hnum, hden]
  · rw [dite_eq_right hjl, dite_eq_right hjl]

theorem borderingBotEntry_topRowsMatrix_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k ≤ m) (q : Fin n → ℝ) (j : Fin n) :
    borderingBotEntry (topRowsMatrix X k hkm) hk0 q j =
      ∑ i : Fin n,
        if hij : i ≤ j then
          ((extPrefixSubmatrix X (k - 1) ⟨k - 1, by omega⟩ le_rfl i.1 j hij).det /
            (prefixSubmatrix X ⟨k - 1, by omega⟩ i).det) * q i
        else 0 := by
  rw [borderingBotEntry_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i ≤ j
  · rw [dite_eq_left hij, dite_eq_left hij]
    have hnum : (extPrefixSubmatrix (topRowsMatrix X k hkm) (k - 1)
          ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl i.1 j hij).det =
        (extPrefixSubmatrix X (k - 1) ⟨k - 1, by omega⟩ le_rfl i.1 j hij).det := by
      congr 1
      ext a b
      simp only [extPrefixSubmatrix_apply, topRowsMatrix_apply]
      have hrow : Fin.castLE hkm
          (extPrefixRow (k - 1) i.1 ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl a) =
          extPrefixRow (k - 1) i.1 ⟨k - 1, by omega⟩ le_rfl a := by
        by_cases ha : a.1 < min (k - 1) i.1
        · rw [extPrefixRow_of_lt _ _ _ _ ha, extPrefixRow_of_lt _ _ _ _ ha]; rfl
        · have ha_last : a = Fin.last (min (k - 1) i.1) :=
            Fin.ext (by have := a.2; simp; omega)
          subst ha_last
          rw [extPrefixRow_last, extPrefixRow_last]; rfl
      rw [hrow]
    have hden : (prefixSubmatrix (topRowsMatrix X k hkm)
          ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ i).det =
        (prefixSubmatrix X ⟨k - 1, by omega⟩ i).det := by
      congr 1
    rw [hnum, hden]
  · rw [dite_eq_right hij, dite_eq_right hij]

/-- Homogeneous linear system of `2n` equations in `3n` unknowns `(r, q, s)` characterizing
totally positive row insertions, written directly in terms of the suffix and prefix minors of `X`
and `rowInsertionTruncatedMatrix X k hkm.le`. -/
def isRowInsertionSolution {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk0 : 0 < k)
    (hkm : k < m) (r q s : Fin n → ℝ) : Prop :=
  (∀ j : Fin n,
    (∑ l : Fin n,
      if hjl : j ≤ l then
        ((extSuffixSubmatrix X ⟨k, hkm⟩ (k + 1) j (l.1 + 1) (Nat.lt_succ_self _)
            (Nat.lt_succ_of_le hjl)).det /
          (suffixSubmatrix X k l.1).det) * r l
      else 0) =
    (∑ i : Fin n,
      if hij : i ≤ j then
        ((extPrefixSubmatrix X (k - 1) ⟨k - 1, by omega⟩ le_rfl i.1 j hij).det /
          (prefixSubmatrix X ⟨k - 1, by omega⟩ i).det) * q i
      else 0)) ∧
  (∀ j : Fin n, r j = borderingBotEntry (rowInsertionTruncatedMatrix X k hkm.le) hk0 s j)

theorem isRowInsertionSolution_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk0 : 0 < k)
    (hkm : k < m) (r q s : Fin n → ℝ) :
    isRowInsertionSolution X k hk0 hkm r q s ↔
      (∀ j : Fin n,
        (∑ l : Fin n,
          if hjl : j ≤ l then
            ((extSuffixSubmatrix X ⟨k, hkm⟩ (k + 1) j (l.1 + 1) (Nat.lt_succ_self _)
                (Nat.lt_succ_of_le hjl)).det /
              (suffixSubmatrix X k l.1).det) * r l
          else 0) =
        (∑ i : Fin n,
          if hij : i ≤ j then
            ((extPrefixSubmatrix X (k - 1) ⟨k - 1, by omega⟩ le_rfl i.1 j hij).det /
              (prefixSubmatrix X ⟨k - 1, by omega⟩ i).det) * q i
          else 0)) ∧
      (∀ j : Fin n, r j = borderingBotEntry (rowInsertionTruncatedMatrix X k hkm.le) hk0 s j) := by
  rfl

/-- Equivalence between `isRowInsertionSolution` and the matched bordering equations on `X₂`, `X₁`,
and `rowInsertionTruncatedMatrix X k hkm.le`. -/
theorem isRowInsertionSolution_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk0 : 0 < k)
    (hkm : k < m) (r q s : Fin n → ℝ) :
    isRowInsertionSolution X k hk0 hkm r q s ↔
      (∀ j : Fin n,
        borderingTopEntry (botRowsMatrix X k hkm.le) (Nat.sub_pos_of_lt hkm) r j =
          borderingBotEntry (topRowsMatrix X k hkm.le) hk0 q j) ∧
      (∀ j : Fin n, r j = borderingBotEntry (rowInsertionTruncatedMatrix X k hkm.le) hk0 s j) := by
  simp only [isRowInsertionSolution_def, borderingTopEntry_botRowsMatrix_eq X hkm,
    borderingBotEntry_topRowsMatrix_eq X hk0 hkm.le]

/-- The inserted row determined by `r` via top bordering of the bottom submatrix block
`botRowsMatrix X k hkm.le`. -/
noncomputable def insertionRowValue {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkm : k < m) (r : Fin n → ℝ) (j : Fin n) : ℝ :=
  borderingTopEntry (botRowsMatrix X k hkm.le) (Nat.sub_pos_of_lt hkm) r j

theorem insertionRowValue_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hkm : k < m)
    (r : Fin n → ℝ) (j : Fin n) :
    insertionRowValue X hkm r j =
      borderingTopEntry (botRowsMatrix X k hkm.le) (Nat.sub_pos_of_lt hkm) r j := by rfl

theorem insertionRowValue_eq_lhs {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hkm : k < m)
    (r : Fin n → ℝ) (j : Fin n) :
    insertionRowValue X hkm r j =
      ∑ l : Fin n,
        if hjl : j ≤ l then
          ((extSuffixSubmatrix X ⟨k, hkm⟩ (k + 1) j (l.1 + 1) (Nat.lt_succ_self _)
              (Nat.lt_succ_of_le hjl)).det /
            (suffixSubmatrix X k l.1).det) * r l
        else 0 :=
  borderingTopEntry_botRowsMatrix_eq X hkm r j

theorem insertionRowValue_eq_rhs_of_solution {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    {hk0 : 0 < k} {hkm : k < m} {r q s : Fin n → ℝ}
    (hsol : isRowInsertionSolution X k hk0 hkm r q s) (j : Fin n) :
    insertionRowValue X hkm r j =
      ∑ i : Fin n,
        if hij : i ≤ j then
          ((extPrefixSubmatrix X (k - 1) ⟨k - 1, by omega⟩ le_rfl i.1 j hij).det /
            (prefixSubmatrix X ⟨k - 1, by omega⟩ i).det) * q i
        else 0 := by
  rw [insertionRowValue_eq_lhs]
  exact hsol.1 j

/-- **Forward row-insertion theorem**: if `X` and `insertRowMatrix X k hkm.le x_ins` are totally
positive (`0 < k < m`), then there exists a unique strongly positive triple `(r, q, s)` satisfying
`isRowInsertionSolution X k hk0 hkm r q s`, and `x_ins` equals `insertionRowValue X hkm r`. -/
theorem insertionTheorem_of_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {k : ℕ} (hk0 : 0 < k) (hkm : k < m) (hX : X.IsTotallyPositive) {x_ins : Fin n → ℝ}
    (hX' : (insertRowMatrix X k hkm.le x_ins).IsTotallyPositive) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      IsStronglyPositive p.1 ∧ IsStronglyPositive p.2.1 ∧ IsStronglyPositive p.2.2 ∧
      isRowInsertionSolution X k hk0 hkm p.1 p.2.1 p.2.2 ∧
      (∀ j, x_ins j = insertionRowValue X hkm p.1 j) := by
  let X₁ := topRowsMatrix X k hkm.le
  let X₂ := botRowsMatrix X k hkm.le
  let Xhat := rowInsertionTruncatedMatrix X k hkm.le
  have hX₁ : X₁.IsTotallyPositive := topRowsMatrix_isTotallyPositive k hkm.le hX
  have hX₂ : X₂.IsTotallyPositive := botRowsMatrix_isTotallyPositive k hkm.le hX
  have hXhat : Xhat.IsTotallyPositive := isTotallyPositive_rowInsertionTruncatedMatrix hX k hkm.le
  have hm2 : 0 < m - k := Nat.sub_pos_of_lt hkm
  have htop_tp : (borderTopMatrix x_ins X₂).IsTotallyPositive := by
    rw [← insertRowMatrix_submatrix_bot X hkm.le x_ins]
    exact hX'.submatrix (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp; have : _ < _ := h; omega))
      strictMono_id
  have hbot_tp : (borderBotMatrix X₁ x_ins).IsTotallyPositive := by
    rw [← insertRowMatrix_submatrix_top_succ X hkm x_ins]
    exact hX'.submatrix (fun _ _ h ↦ h) strictMono_id
  have hblocks := cauchonAt_insertRowMatrix_blocks X hkm x_ins
  have hhat_tp : (borderBotMatrix Xhat
      (Matrix.cauchonOutput (borderTopMatrix x_ins X₂) 0)).IsTotallyPositive := by
    rw [← hblocks.2.2.1]
    have hk_eq : (m + 1 - 1 - (⟨k, Nat.lt_succ_of_le hkm.le⟩ : Fin (m + 1)).1) * n =
        (m - k) * n := rfl
    have hrow := hX'.cauchonAt_rowStart_isTotallyPositive ⟨k, Nat.lt_succ_of_le hkm.le⟩
    rwa [hk_eq] at hrow
  obtain ⟨r, ⟨hr, _, _, _, hx_r⟩, hr_uniq⟩ := borderingTop_of_isTotallyPositive hm2 hX₂ htop_tp
  obtain ⟨q, ⟨hq, _, _, _, hx_q⟩, hq_uniq⟩ := borderingBot_of_isTotallyPositive hk0 hX₁ hbot_tp
  have hr_eq_cauch : r = Matrix.cauchonOutput (borderTopMatrix x_ins X₂) 0 := by
    have hr_cauch : IsStronglyPositive (Matrix.cauchonOutput (borderTopMatrix x_ins X₂) 0) :=
      fun j ↦ htop_tp.cauchonOutput_entry_pos 0 j
    have heq := hr_uniq (Matrix.cauchonOutput (borderTopMatrix x_ins X₂) 0)
      ⟨hr_cauch, ?_, ?_, ?_, ?_⟩
    · exact heq.symm
    · exact (cauchonOutput_borderTopMatrix x_ins X₂).symm
    · rw [← cauchonOutput_borderTopMatrix x_ins X₂]
      exact gammaScaffoldingMatrix_cauchonOutput htop_tp
    · intro j
      have h0 := (gammaScaffoldingMatrix_borderTopMatrix_zero_row hm2
        (cauchonOutput_isPositiveMatrix hX₂) hr_cauch j).1
      conv_lhs at h0 =>
        rw [← cauchonOutput_borderTopMatrix x_ins X₂,
          gammaScaffoldingMatrix_cauchonOutput htop_tp, borderTopMatrix_zero]
      exact h0
    · intro j
      have h0 := (gammaScaffoldingMatrix_borderTopMatrix_zero_row hm2
        (cauchonOutput_isPositiveMatrix hX₂) hr_cauch j).2
      rw [← cauchonOutput_borderTopMatrix x_ins X₂,
        gammaScaffoldingMatrix_cauchonOutput htop_tp, borderTopMatrix_zero,
        gammaScaffoldingMatrix_cauchonOutput hX₂] at h0
      exact h0
  have hhat_tp' : (borderBotMatrix Xhat r).IsTotallyPositive := hr_eq_cauch ▸ hhat_tp
  obtain ⟨s, ⟨hs, _, _, _, hr_s⟩, _⟩ := borderingBot_of_isTotallyPositive hk0 hXhat hhat_tp'
  have hsol : isRowInsertionSolution X k hk0 hkm r q s :=
    (isRowInsertionSolution_iff X k hk0 hkm r q s).mpr
      ⟨fun j ↦ (hx_r j).symm.trans (hx_q j), hr_s⟩
  refine ⟨(r, q, s), ⟨hr, hq, hs, hsol, hx_r⟩, ?_⟩
  rintro ⟨r', q', s'⟩ ⟨hr', hq', hs', hsol', hx_r'⟩
  have hiff := (isRowInsertionSolution_iff X k hk0 hkm r' q' s').mp hsol'
  have hr_eq : r' = r :=
    (borderingTop_bijOn hm2 hX₂).injOn hr' hr (funext fun j ↦ (hx_r' j).symm.trans (hx_r j))
  have hq_eq : q' = q := by
    refine (borderingBot_bijOn hk0 hX₁).injOn hq' hq (funext fun j ↦ ?_)
    exact (hiff.1 j).symm.trans ((hx_r' j).symm.trans (hx_q j))
  have hs_eq : s' = s := by
    refine (borderingBot_bijOn hk0 hXhat).injOn hs' hs (funext fun j ↦ ?_)
    exact (hiff.2 j).symm.trans (hr_eq.symm ▸ hr_s j)
  subst hr_eq; subst hq_eq; subst hs_eq; rfl

/-- **Converse row-insertion theorem**: any strongly positive solution `(r, q, s)` to
`isRowInsertionSolution X k hk0 hkm r q s` determines via `insertionRowValue X hkm r` a row
insertion preserving total positivity. -/
theorem isTotallyPositive_insertRowMatrix_of_solution {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {k : ℕ} (hk0 : 0 < k) (hkm : k < m) (hX : X.IsTotallyPositive) {r q s : Fin n → ℝ}
    (hr : IsStronglyPositive r) (_hq : IsStronglyPositive q) (hs : IsStronglyPositive s)
    (hsol : isRowInsertionSolution X k hk0 hkm r q s) :
    (insertRowMatrix X k hkm.le (insertionRowValue X hkm r)).IsTotallyPositive := by
  let X₂ := botRowsMatrix X k hkm.le
  let Xhat := rowInsertionTruncatedMatrix X k hkm.le
  have hX₂ : X₂.IsTotallyPositive := botRowsMatrix_isTotallyPositive k hkm.le hX
  have hXhat : Xhat.IsTotallyPositive := isTotallyPositive_rowInsertionTruncatedMatrix hX k hkm.le
  have hm2 : 0 < m - k := Nat.sub_pos_of_lt hkm
  have hiff := (isRowInsertionSolution_iff X k hk0 hkm r q s).mp hsol
  have htop_cauch := (isTotallyPositive_borderTopMatrix_of_stronglyPositive hm2 hX₂ hr).2
  have hr₀_eq : Matrix.cauchonOutput (borderTopMatrix (insertionRowValue X hkm r) X₂) 0 = r := by
    have hfun : insertionRowValue X hkm r = borderingTopEntry X₂ hm2 r :=
      funext (insertionRowValue_def X hkm r)
    rw [hfun, htop_cauch]
    ext j
    exact borderTopMatrix_zero r (Matrix.cauchonOutput X₂) j
  have hhat_tp : (borderBotMatrix Xhat r).IsTotallyPositive := by
    have hr_fun : r = borderingBotEntry Xhat hk0 s := funext hiff.2
    rw [hr_fun]
    exact (isTotallyPositive_borderBotMatrix_of_stronglyPositive hk0 hXhat hs).1
  have hblocks := cauchonOutput_insertRowMatrix_blocks X hkm (insertionRowValue X hkm r)
  refine Matrix.isTotallyPositive_of_forall_cauchonOutput_pos fun i j ↦ ?_
  by_cases hi : i.1 < k + 1
  · have htop_entry := congrArg (fun M : Matrix (Fin (k + 1)) (Fin n) ℝ ↦ M ⟨i.1, hi⟩ j) hblocks.1
    simp only [Matrix.submatrix_apply, Fin.castLE_mk, id_eq] at htop_entry
    change Matrix.cauchonOutput (insertRowMatrix X k hkm.le (insertionRowValue X hkm r)) i j =
      Matrix.cauchonOutput (borderBotMatrix Xhat _) ⟨i.1, hi⟩ j at htop_entry
    rw [htop_entry, hr₀_eq]
    exact hhat_tp.cauchonOutput_entry_pos ⟨i.1, hi⟩ j
  · have hge : k + 1 ≤ i.1 := not_lt.mp hi
    let a : Fin (m - k) := ⟨i.1 - (k + 1), by omega⟩
    have hbot_entry := congrArg (fun M : Matrix (Fin (m - k)) (Fin n) ℝ ↦ M a j) hblocks.2
    have hi_eq : (⟨k + 1 + a.1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp [a]; omega)
    simp only [Matrix.submatrix_apply, id_eq, hi_eq] at hbot_entry
    rw [hbot_entry]
    exact hX₂.cauchonOutput_entry_pos a j

/-- **Row-insertion bijection**: for a totally positive matrix `X` and `0 < k < m`, mapping
`(r, q, s) ↦ insertionRowValue X hkm r` restricts to a bijection from strongly positive solutions
of `isRowInsertionSolution` onto rows `x_ins` preserving total positivity. -/
theorem rowInsertion_bijOn {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} (hk0 : 0 < k)
    (hkm : k < m) (hX : X.IsTotallyPositive) :
    Set.BijOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ insertionRowValue X hkm p.1)
      {p | IsStronglyPositive p.1 ∧ IsStronglyPositive p.2.1 ∧ IsStronglyPositive p.2.2 ∧
        isRowInsertionSolution X k hk0 hkm p.1 p.2.1 p.2.2}
      {x_ins : Fin n → ℝ | (insertRowMatrix X k hkm.le x_ins).IsTotallyPositive} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, q, s⟩ ⟨hr, hq, hs, hsol⟩
    exact isTotallyPositive_insertRowMatrix_of_solution hk0 hkm hX hr hq hs hsol
  · rintro ⟨r₁, q₁, s₁⟩ ⟨hr₁, hq₁, hs₁, hsol₁⟩ ⟨r₂, q₂, s₂⟩ ⟨hr₂, hq₂, hs₂, hsol₂⟩ heq
    have htp := isTotallyPositive_insertRowMatrix_of_solution hk0 hkm hX hr₁ hq₁ hs₁ hsol₁
    obtain ⟨_, _, huniq⟩ := insertionTheorem_of_isTotallyPositive hk0 hkm hX htp
    have he1 := huniq (r₁, q₁, s₁) ⟨hr₁, hq₁, hs₁, hsol₁, fun _ ↦ rfl⟩
    have he2 := huniq (r₂, q₂, s₂) ⟨hr₂, hq₂, hs₂, hsol₂, fun j ↦ congrFun heq j⟩
    exact he1.trans he2.symm
  · intro x_ins hx_ins
    obtain ⟨⟨r, q, s⟩, ⟨hr, hq, hs, hsol, hval⟩, _⟩ :=
      insertionTheorem_of_isTotallyPositive hk0 hkm hX hx_ins
    exact ⟨(r, q, s), ⟨hr, hq, hs, hsol⟩, (funext hval).symm⟩

/-- Equivalence characterizing all totally positive row insertions between rows `k - 1` and `k`
(0-indexed) via `isRowInsertionSolution`. -/
theorem isTotallyPositive_insertRowMatrix_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (hX : X.IsTotallyPositive) (x_ins : Fin n → ℝ) :
    (insertRowMatrix X k hkm.le x_ins).IsTotallyPositive ↔
      ∃ r q s : Fin n → ℝ,
        IsStronglyPositive r ∧ IsStronglyPositive q ∧ IsStronglyPositive s ∧
        isRowInsertionSolution X k hk0 hkm r q s ∧
        x_ins = insertionRowValue X hkm r := by
  constructor
  · intro hx_ins
    obtain ⟨⟨r, q, s⟩, ⟨hr, hq, hs, hsol⟩, hval⟩ := (rowInsertion_bijOn hk0 hkm hX).surjOn hx_ins
    exact ⟨r, q, s, hr, hq, hs, hsol, hval.symm⟩
  · rintro ⟨r, q, s, hr, hq, hs, hsol, rfl⟩
    exact isTotallyPositive_insertRowMatrix_of_solution hk0 hkm hX hr hq hs hsol

end InsertionTheorem

/-! ### 4. Proof of `ExistenceTheorem` -/

section ExistenceTheorem

private noncomputable def invBorderingBotAux {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ)
    (hk0 : 0 < k) (y : Fin n → ℝ) (j : ℕ) (hj : j < n) : ℝ :=
  y ⟨j, hj⟩ - ∑ i : Fin j,
    ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
        i.1 ⟨j, hj⟩ i.2.le).det /
      (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
      invBorderingBotAux X₁ hk0 y i.1 (by omega)
  termination_by j

/-- Explicit lower-triangular inverse of `borderingBotEntry X₁ hk0` solving
`borderingBotEntry X₁ hk0 q = y` for any `y : Fin n → ℝ` when `X₁` has nonzero leading prefix
minors. -/
noncomputable def invBorderingBot {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (y : Fin n → ℝ) (j : Fin n) : ℝ :=
  invBorderingBotAux X₁ hk0 y j.1 j.2

private lemma invBorderingBotAux_eq {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (y : Fin n → ℝ) (j : ℕ) (hj : j < n) :
    invBorderingBotAux X₁ hk0 y j hj =
      y ⟨j, hj⟩ - ∑ i : Fin j,
        ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
            i.1 ⟨j, hj⟩ i.2.le).det /
          (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
          invBorderingBotAux X₁ hk0 y i.1 (by omega) := by
  rw [invBorderingBotAux]

private lemma invBorderingBotAux_add {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (y₁ y₂ : Fin n → ℝ) (j : ℕ) (hj : j < n) :
    invBorderingBotAux X₁ hk0 (y₁ + y₂) j hj =
      invBorderingBotAux X₁ hk0 y₁ j hj + invBorderingBotAux X₁ hk0 y₂ j hj := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [invBorderingBotAux_eq, invBorderingBotAux_eq, invBorderingBotAux_eq]
    have hsum : (∑ i : Fin j,
        ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
            i.1 ⟨j, hj⟩ i.2.le).det /
          (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
          invBorderingBotAux X₁ hk0 (y₁ + y₂) i.1 (by omega)) =
        (∑ i : Fin j,
          ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
              i.1 ⟨j, hj⟩ i.2.le).det /
            (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
            invBorderingBotAux X₁ hk0 y₁ i.1 (by omega)) +
        (∑ i : Fin j,
          ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
              i.1 ⟨j, hj⟩ i.2.le).det /
            (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
            invBorderingBotAux X₁ hk0 y₂ i.1 (by omega)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i.1 i.2 (by omega), mul_add]
    rw [Pi.add_apply, hsum]
    ring

private lemma invBorderingBotAux_smul {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (c : ℝ) (y : Fin n → ℝ) (j : ℕ) (hj : j < n) :
    invBorderingBotAux X₁ hk0 (c • y) j hj = c * invBorderingBotAux X₁ hk0 y j hj := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [invBorderingBotAux_eq, invBorderingBotAux_eq]
    have hsum : (∑ i : Fin j,
        ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
            i.1 ⟨j, hj⟩ i.2.le).det /
          (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
          invBorderingBotAux X₁ hk0 (c • y) i.1 (by omega)) =
        c * ∑ i : Fin j,
          ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
              i.1 ⟨j, hj⟩ i.2.le).det /
            (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
            invBorderingBotAux X₁ hk0 y i.1 (by omega) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i.1 i.2 (by omega)]
      ring
    rw [Pi.smul_apply, smul_eq_mul, hsum]
    ring

theorem invBorderingBot_add {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (y₁ y₂ : Fin n → ℝ) :
    invBorderingBot X₁ hk0 (y₁ + y₂) =
      invBorderingBot X₁ hk0 y₁ + invBorderingBot X₁ hk0 y₂ :=
  funext fun j ↦ invBorderingBotAux_add X₁ hk0 y₁ y₂ j.1 j.2

theorem invBorderingBot_smul {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (c : ℝ) (y : Fin n → ℝ) :
    invBorderingBot X₁ hk0 (c • y) = c • invBorderingBot X₁ hk0 y :=
  funext fun j ↦ invBorderingBotAux_smul X₁ hk0 c y j.1 j.2

private lemma borderingBotEntry_split_lt {k n : ℕ} {X₁ : Matrix (Fin k) (Fin n) ℝ} {hk0 : 0 < k}
    (hX₁ : X₁.IsTotallyPositive) (q : Fin n → ℝ) (j : Fin n) :
    borderingBotEntry X₁ hk0 q j = q j +
      ∑ i : Fin j.1,
        ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
            i.1 j i.2.le).det /
          (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
          q ⟨i.1, by omega⟩ := by
  rw [borderingBotEntry_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), dite_eq_left le_rfl]
  have hdiag : (extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
      j.1 j le_rfl).det /
      (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ j).det = 1 := by
    rw [extPrefixSubmatrix_eq_prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ j, div_self]
    exact (det_prefixSubmatrix_pos hX₁ _ _).ne'
  rw [hdiag, one_mul]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (fun i : Fin n ↦ i.1 < j.1)]
  have hzero : ∑ i ∈ (Finset.univ.erase j).filter (fun i : Fin n ↦ ¬ i.1 < j.1),
      (if hij : i ≤ j then
        ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
            i.1 j hij).det /
          (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ i).det) * q i
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter, Finset.mem_erase] at hi
    rw [dite_eq_right (fun hij ↦ hi.1.1 (Fin.ext (by have : i.1 ≤ j.1 := hij; omega)))]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (i : Fin j.1) _ ↦ (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)), Finset.mem_univ _⟩,
       by dsimp; exact i.2⟩
  · intro a _ b _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact ⟨⟨i.1, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    rw [dite_eq_left (Fin.le_def.mpr (by dsimp; omega))]

theorem invBorderingBot_apply {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (y : Fin n → ℝ) (j : Fin n) :
    invBorderingBot X₁ hk0 y j = y j - ∑ i : Fin j.1,
      ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
          i.1 j i.2.le).det /
        (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
        invBorderingBot X₁ hk0 y ⟨i.1, by omega⟩ :=
  invBorderingBotAux_eq X₁ hk0 y j.1 j.2

theorem invBorderingBot_def {k n : ℕ} (X₁ : Matrix (Fin k) (Fin n) ℝ) (hk0 : 0 < k)
    (y : Fin n → ℝ) :
    invBorderingBot X₁ hk0 y = fun j ↦ y j - ∑ i : Fin j.1,
      ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
          i.1 j i.2.le).det /
        (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
        invBorderingBot X₁ hk0 y ⟨i.1, by omega⟩ :=
  funext (invBorderingBot_apply X₁ hk0 y)

/-- Right inversion: for any totally positive matrix `X₁` (`0 < k`), `invBorderingBot X₁ hk0`
is a right inverse of `borderingBotEntry X₁ hk0`. -/
theorem borderingBotEntry_invBorderingBot {k n : ℕ} {X₁ : Matrix (Fin k) (Fin n) ℝ}
    {hk0 : 0 < k} (hX₁ : X₁.IsTotallyPositive) (y : Fin n → ℝ) :
    borderingBotEntry X₁ hk0 (invBorderingBot X₁ hk0 y) = y := by
  ext j
  rw [borderingBotEntry_split_lt hX₁, invBorderingBot_apply]
  ring

/-- Left inversion: for any totally positive matrix `X₁` (`0 < k`), `invBorderingBot X₁ hk0`
is a left inverse of `borderingBotEntry X₁ hk0`. -/
theorem invBorderingBot_borderingBotEntry {k n : ℕ} {X₁ : Matrix (Fin k) (Fin n) ℝ}
    {hk0 : 0 < k} (hX₁ : X₁.IsTotallyPositive) (q : Fin n → ℝ) :
    invBorderingBot X₁ hk0 (borderingBotEntry X₁ hk0 q) = q := by
  ext j
  have hind : ∀ (m : ℕ) (hm : m < n),
      invBorderingBot X₁ hk0 (borderingBotEntry X₁ hk0 q) ⟨m, hm⟩ = q ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rw [invBorderingBot_apply, borderingBotEntry_split_lt hX₁]
      have hsum : (∑ i : Fin m,
          ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
              i.1 ⟨m, hm⟩ i.2.le).det /
            (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
            invBorderingBot X₁ hk0 (borderingBotEntry X₁ hk0 q) ⟨i.1, by omega⟩) =
          ∑ i : Fin m,
            ((extPrefixSubmatrix X₁ (k - 1) ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ le_rfl
                i.1 ⟨m, hm⟩ i.2.le).det /
              (prefixSubmatrix X₁ ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ ⟨i.1, by omega⟩).det) *
              q ⟨i.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ih i.1 i.2 (by omega)]
      rw [hsum]
      ring
  exact hind j.1 j.2

/-- **Row-insertion existence theorem**: for any totally positive matrix `X` and row position
`0 < k < m`, there always exists a strongly positive solution `(r, q, s)` to
`isRowInsertionSolution X k hk0 hkm r q s`. -/
theorem existenceTheorem {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} (hk0 : 0 < k)
    (hkm : k < m) (hX : X.IsTotallyPositive) :
    ∃ r q s : Fin n → ℝ,
      IsStronglyPositive r ∧ IsStronglyPositive q ∧ IsStronglyPositive s ∧
      isRowInsertionSolution X k hk0 hkm r q s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩
  let X₁ := topRowsMatrix X k hkm.le
  let X₂ := botRowsMatrix X k hkm.le
  let Xhat := rowInsertionTruncatedMatrix X k hkm.le
  have hX₁ : X₁.IsTotallyPositive := topRowsMatrix_isTotallyPositive k hkm.le hX
  have hXhat : Xhat.IsTotallyPositive := isTotallyPositive_rowInsertionTruncatedMatrix hX k hkm.le
  have hm2 : 0 < m - k := Nat.sub_pos_of_lt hkm
  let rOfS : (Fin n → ℝ) → (Fin n → ℝ) := fun s ↦ borderingBotEntry Xhat hk0 s
  let qOfS : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun s ↦ invBorderingBot X₁ hk0 (borderingTopEntry X₂ hm2 (rOfS s))
  have hq_add : ∀ s₁ s₂, qOfS (s₁ + s₂) = qOfS s₁ + qOfS s₂ := fun s₁ s₂ ↦ by
    simp only [qOfS, rOfS, borderingBotEntry_add, borderingTopEntry_add, invBorderingBot_add]
  have hq_smul : ∀ (c : ℝ) (s : Fin n → ℝ), qOfS (c • s) = c • qOfS s := fun c s ↦ by
    simp only [qOfS, rOfS, borderingBotEntry_smul, borderingTopEntry_smul, invBorderingBot_smul]
  have hq_sol : ∀ s, isRowInsertionSolution X k hk0 hkm (rOfS s) (qOfS s) s := fun s ↦
    (isRowInsertionSolution_iff X k hk0 hkm (rOfS s) (qOfS s) s).mpr
      ⟨fun j ↦ (congrFun (borderingBotEntry_invBorderingBot hX₁ _) j).symm, fun _ ↦ rfl⟩
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let e_last : Fin n → ℝ := Pi.single j_last 1
  let x_k : Fin n → ℝ := X ⟨k, hkm⟩
  let sStar : Fin n → ℝ := x_k j_last • e_last
  have hs_ne : ∀ i : Fin n, i ≠ j_last → sStar i = 0 := fun i hi ↦ by
    simp [sStar, e_last, hi]
  have hrStar : ∀ j : Fin n, rOfS sStar j = if j = j_last then x_k j_last else 0 := by
    intro j
    rw [show rOfS sStar j = borderingBotEntry Xhat hk0 sStar j from rfl, borderingBotEntry_def,
      Finset.sum_eq_single j_last]
    · by_cases hjj : j = j_last
      · subst hjj
        rw [ite_eq_left rfl, dite_eq_left le_rfl,
          extPrefixSubmatrix_eq_prefixSubmatrix Xhat ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ j_last,
          div_self (det_prefixSubmatrix_pos hXhat _ _).ne', one_mul]
        simp [sStar, e_last]
      · have hnot : ¬ j_last ≤ j := fun h ↦ hjj (Fin.ext (by
          have := j.isLt; have hle : n - 1 ≤ j.1 := h; change j.1 = n - 1; omega))
        rw [ite_eq_right hjj, dite_eq_right hnot]
    · intro i _ hi
      split_ifs <;> simp [hs_ne i hi]
    · exact fun h ↦ absurd (Finset.mem_univ j_last) h
  have hyStar : ∀ j : Fin n, borderingTopEntry X₂ hm2 (rOfS sStar) j = x_k j := by
    intro j
    rw [borderingTopEntry_def, Finset.sum_eq_single j_last]
    · have hj_le : j ≤ j_last :=
        Fin.le_def.mpr (by have := j.isLt; simp [j_last]; omega)
      rw [dite_eq_left hj_le, hrStar j_last, ite_eq_left rfl]
      have h1 : 1 + min ((m - k) - 1) (n - (j_last.1 + 1)) = 1 := by
        simp [j_last]; omega
      have h2 : min (m - k) (n - j_last.1) = 1 := by
        simp [j_last]; omega
      have hnum : (extSuffixSubmatrix X₂ ⟨0, hm2⟩ 1 j (j_last.1 + 1)
          (Nat.lt_succ_self _) (Nat.lt_succ_of_le hj_le)).det = x_k j := by
        rw [← Matrix.det_submatrix_equiv_self (Fin.castOrderIso h1).toEquiv.symm,
          Matrix.det_fin_one]
        simp [extSuffixSubmatrix_apply, X₂, x_k]
      have hden : (suffixSubmatrix X₂ 0 j_last.1).det = x_k j_last := by
        rw [← Matrix.det_submatrix_equiv_self (Fin.castOrderIso h2).toEquiv.symm,
          Matrix.det_fin_one]
        simp [suffixSubmatrix_apply, X₂, x_k]
      rw [hnum, hden, div_mul_cancel₀ _ (hX.entry_pos ⟨k, hkm⟩ j_last).ne']
    · intro l _ hl
      split_ifs <;> simp [hrStar l, hl]
    · exact fun h ↦ absurd (Finset.mem_univ j_last) h
  have hXbar_eq :
      X.submatrix (Fin.castLE (Nat.succ_le_of_lt hkm)) id = borderBotMatrix X₁ x_k := by
    ext i j
    cases i using Fin.lastCases with
    | last => simp only [Matrix.submatrix_apply, id_eq, borderBotMatrix_last]; rfl
    | cast i => simp [X₁]
  have hXbar_tp : (borderBotMatrix X₁ x_k).IsTotallyPositive :=
    hXbar_eq ▸ hX.submatrix (fun _ _ h ↦ h) strictMono_id
  obtain ⟨qBar, ⟨hqBar, _, _, _, hqBar_eq⟩, _⟩ :=
    borderingBot_of_isTotallyPositive hk0 hX₁ hXbar_tp
  have hq_sStar : qOfS sStar = qBar := by
    dsimp only [qOfS]
    rw [funext hyStar, funext hqBar_eq, invBorderingBot_borderingBotEntry hX₁ qBar]
  have hx_pos : 0 < x_k j_last := hX.entry_pos ⟨k, hkm⟩ j_last
  have hq_e : IsStronglyPositive (qOfS e_last) := fun j ↦ by
    have hmul : x_k j_last * qOfS e_last j = qBar j := by
      have h := congrFun (hq_smul (x_k j_last) e_last) j
      dsimp only [Pi.smul_apply, smul_eq_mul] at h
      rw [← h, show x_k j_last • e_last = sStar from rfl, hq_sStar]
    exact pos_of_mul_pos_right (hmul.symm ▸ hqBar j) hx_pos.le
  let s₀ : Fin n → ℝ := fun _ ↦ 1
  let t : ℝ := 1 + ∑ j : Fin n, |qOfS s₀ j| / qOfS e_last j
  let s : Fin n → ℝ := s₀ + t • e_last
  have ht : 0 < t := by
    have hsum : 0 ≤ ∑ j : Fin n, |qOfS s₀ j| / qOfS e_last j :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (hq_e j).le
    dsimp only [t]
    linarith
  have hs : IsStronglyPositive s := fun i ↦ by
    dsimp only [s, s₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ t * e_last i := by
      refine mul_nonneg ht.le ?_
      simp [e_last, Pi.single_apply]
      split_ifs <;> norm_num
    linarith
  have hr : IsStronglyPositive (rOfS s) := fun j ↦ by
    have htp := (isTotallyPositive_borderBotMatrix_of_stronglyPositive hk0 hXhat hs).1
    simpa using htp.entry_pos (Fin.last k) j
  have hq : IsStronglyPositive (qOfS s) := fun j ↦ by
    rw [hq_add, hq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hterm_le : |qOfS s₀ j| / qOfS e_last j ≤
        ∑ i : Fin n, |qOfS s₀ i| / qOfS e_last i :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (abs_nonneg _) (hq_e i).le) (Finset.mem_univ j)
    have hmul : (1 + |qOfS s₀ j| / qOfS e_last j) * qOfS e_last j ≤ t * qOfS e_last j :=
      mul_le_mul_of_nonneg_right (by dsimp [t]; linarith) (hq_e j).le
    have hdiv : (1 + |qOfS s₀ j| / qOfS e_last j) * qOfS e_last j =
        qOfS e_last j + |qOfS s₀ j| := by
      field_simp [(hq_e j).ne']
    have habs : -|qOfS s₀ j| ≤ qOfS s₀ j := neg_abs_le _
    linarith [hq_e j]
  exact ⟨rOfS s, qOfS s, s, hr, hq, hs, hq_sol s⟩

/-- Every totally positive `m × n` matrix (`0 < k < m`) admits at least one row `x_ins` whose
insertion at position `k` preserves total positivity. -/
theorem exists_isTotallyPositive_insertRowMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {k : ℕ} (hk0 : 0 < k) (hkm : k < m) (hX : X.IsTotallyPositive) :
    ∃ x_ins : Fin n → ℝ, (insertRowMatrix X k hkm.le x_ins).IsTotallyPositive := by
  obtain ⟨r, q, s, hr, hq, hs, hsol⟩ := existenceTheorem hk0 hkm hX
  exact ⟨insertionRowValue X hkm r,
    isTotallyPositive_insertRowMatrix_of_solution hk0 hkm hX hr hq hs hsol⟩

end ExistenceTheorem

end Papers.arxiv_2109_06369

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

public import Papers.arxiv_2109_06369.RowInsertion
public import Papers.arxiv_2109_06369.ColumnBordering

/-!
# Column Insertion in Totally Positive Matrices (`arXiv:2109.06369v1`)

This module formalizes column insertion in totally positive matrices from Karel Casteels,
*Scaffoldings of Totally Positive Matrices and Line Insertion* (`arXiv:2109.06369v1`), deduced
from row insertion via matrix transposition and anti-transposition under standard Lean axioms:
column insertion (`insertColMatrix`) and its compatibility with `Matrix.transpose` and
`antitranspose`, left/right column submatrix blocks (`leftColsMatrix`, `rightColsMatrix`) and the
truncated column-scaffolding matrix (`colInsertionTruncatedMatrix`), the homogeneous linear system
characterizing totally positive column insertions (`isColInsertionSolution`,
`colInsertionTheorem_of_isTotallyPositive`, `colInsertion_bijOn`,
`isTotallyPositive_insertColMatrix_iff`), and existence of totally positive column insertions
(`colExistenceTheorem`, `exists_isTotallyPositive_insertColMatrix`).

## Main declarations

* Column insertion & transposition/anti-transposition:
  `insertColMatrix`, `insertColMatrix_def`, `insertColMatrix_apply`, `insertColMatrix_of_lt`,
  `insertColMatrix_of_eq`, `insertColMatrix_self`, `insertColMatrix_of_gt`,
  `insertColMatrix_zero`, `insertColMatrix_last`, `insertColMatrix_transpose`,
  `insertColMatrix_antitranspose`, `antitranspose_insertRowMatrix`.
* Left/right block submatrices & scaffolding truncation:
  `leftColsMatrix`, `rightColsMatrix`, `cauchonOutput_transpose`, `colInsertionTruncatedMatrix`,
  `cauchonOutput_colInsertionTruncatedMatrix`, `isTotallyPositive_colInsertionTruncatedMatrix`,
  `colInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix`.
* Column-insertion linear system, characterization & existence:
  `borderingLeftEntry_rightColsMatrix_eq`, `borderingRightEntry_leftColsMatrix_eq`,
  `isColInsertionSolution`, `isColInsertionSolution_def`, `isColInsertionSolution_iff`,
  `isColInsertionSolution_iff_minors`, `insertionColValue`, `insertionColValue_def`,
  `insertionColValue_eq_borderingLeftEntry`, `insertionColValue_eq_lhs`,
  `insertionColValue_eq_rhs_of_solution`, `colInsertionTheorem_of_isTotallyPositive`,
  `isTotallyPositive_insertColMatrix_of_solution`, `colInsertion_bijOn`,
  `isTotallyPositive_insertColMatrix_iff`, `colExistenceTheorem`,
  `exists_isTotallyPositive_insertColMatrix`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`):
  - Section 2 (`\label{AntitransposeProp}` and reduction of line insertion to row insertion via
    transpose or anti-transpose): `insertColMatrix`, `insertColMatrix_transpose`,
    `insertColMatrix_antitranspose`, `antitranspose_insertRowMatrix`,
    `isTotallyPositive_insertColMatrix_iff_antitranspose`.
  - Section 4.2 (`\label{InsertionTheorem}`, `\label{ExistenceTheorem}` for column insertion):
    `leftColsMatrix`, `rightColsMatrix`, `colInsertionTruncatedMatrix`,
    `colInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix`, `isColInsertionSolution`,
    `insertionColValue`, `colInsertionTheorem_of_isTotallyPositive`,
    `isTotallyPositive_insertColMatrix_of_solution`, `colInsertion_bijOn`,
    `isTotallyPositive_insertColMatrix_iff`, `colExistenceTheorem`,
    `exists_isTotallyPositive_insertColMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 1. Column insertion matrix, transpose, and anti-transpose compatibility -/

section ColInsertionDefs

/-- Insert a new column `c : Fin m → ℝ` into an `m × n` real matrix `X` at 0-indexed column
position `k ≤ n` (between columns `k - 1` and `k` in 0-indexed coordinates, or between columns `k`
and `k + 1` in 1-indexed coordinates). -/
def insertColMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n)
    (c : Fin m → ℝ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  (insertRowMatrix Xᵀ k hk c)ᵀ

theorem insertColMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n)
    (c : Fin m → ℝ) :
    insertColMatrix X k hk c = (insertRowMatrix Xᵀ k hk c)ᵀ := by rfl

@[simp, grind =]
theorem insertColMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n)
    (c : Fin m → ℝ) (i : Fin m) (j : Fin (n + 1)) :
    insertColMatrix X k hk c i j =
      if hlt : j.1 < k then X i ⟨j.1, by omega⟩
      else if heq : j.1 = k then c i
      else X i ⟨j.1 - 1, by omega⟩ := by
  simp [insertColMatrix_def]

theorem insertColMatrix_of_lt {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n)
    (c : Fin m → ℝ) (i : Fin m) {j : Fin (n + 1)} (hj : j.1 < k) :
    insertColMatrix X k hk c i j = X i ⟨j.1, by omega⟩ := by
  simp [hj]

theorem insertColMatrix_of_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n)
    (c : Fin m → ℝ) (i : Fin m) {j : Fin (n + 1)} (hj : j.1 = k) :
    insertColMatrix X k hk c i j = c i := by
  simp [hj]

theorem insertColMatrix_self {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n)
    (c : Fin m → ℝ) (i : Fin m) :
    insertColMatrix X k hk c i ⟨k, Nat.lt_succ_of_le hk⟩ = c i := by
  simp

theorem insertColMatrix_of_gt {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n)
    (c : Fin m → ℝ) (i : Fin m) {j : Fin (n + 1)} (hj : k < j.1) :
    insertColMatrix X k hk c i j = X i ⟨j.1 - 1, by omega⟩ := by
  have h1 : ¬ j.1 < k := by omega
  have h2 : j.1 ≠ k := by omega
  simp [h1, h2]

theorem insertColMatrix_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    insertColMatrix X 0 (Nat.zero_le n) c = borderLeftMatrix c X := by
  rw [insertColMatrix_def, insertRowMatrix_zero, borderLeftMatrix_def]

theorem insertColMatrix_last {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    insertColMatrix X n le_rfl c = borderRightMatrix X c := by
  rw [insertColMatrix_def, insertRowMatrix_last, borderRightMatrix_def]

theorem insertColMatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n)
    (c : Fin m → ℝ) :
    (insertColMatrix X k hk c)ᵀ = insertRowMatrix Xᵀ k hk c := by
  rw [insertColMatrix_def, Matrix.transpose_transpose]

theorem insertColMatrix_submatrix_succAbove {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : k ≤ n) (c : Fin m → ℝ) :
    (insertColMatrix X k hk c).submatrix id (Fin.succAbove ⟨k, Nat.lt_succ_of_le hk⟩) = X := by
  rw [← Matrix.transpose_inj, Matrix.transpose_submatrix, insertColMatrix_transpose,
    insertRowMatrix_submatrix_succAbove]

theorem isTotallyPositive_of_insertColMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    {hk : k ≤ n} {c : Fin m → ℝ} (hX' : (insertColMatrix X k hk c).IsTotallyPositive) :
    X.IsTotallyPositive := by
  have hrow : (insertRowMatrix Xᵀ k hk c).IsTotallyPositive := by
    rw [← insertColMatrix_transpose]
    exact hX'.transpose
  exact (isTotallyPositive_of_insertRowMatrix hrow).transpose

/-- Anti-transposition converts column insertion at column position `k ≤ n` into row insertion at
row position `n - k` with reversed vector `c ∘ Fin.rev`. -/
theorem insertColMatrix_antitranspose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ n) (c : Fin m → ℝ) :
    antitranspose (insertColMatrix X k hk c) =
      insertRowMatrix (antitranspose X) (n - k) (Nat.sub_le n k) (c ∘ Fin.rev) := by
  ext a b
  have ha_lt : a.1 < n + 1 := a.2
  have hrev_val : (Fin.rev a).1 = n - a.1 := by
    rw [Fin.val_rev]
    omega
  rw [antitranspose_apply]
  by_cases hlt : a.1 < n - k
  · have hgt : k < (Fin.rev a).1 := by omega
    rw [insertColMatrix_of_gt X hk c (Fin.rev b) hgt,
      insertRowMatrix_of_lt (antitranspose X) (Nat.sub_le n k) (c ∘ Fin.rev) hlt b,
      antitranspose_apply]
    congr 1
    ext
    dsimp
    omega
  · by_cases heq : a.1 = n - k
    · have hrev_eq : (Fin.rev a).1 = k := by omega
      have ha_eq : a = ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ := Fin.ext heq
      rw [insertColMatrix_of_eq X hk c (Fin.rev b) hrev_eq, ha_eq,
        insertRowMatrix_self (antitranspose X) (Nat.sub_le n k) (c ∘ Fin.rev) b]
      rfl
    · have ha_gt : n - k < a.1 := by omega
      have hrev_lt : (Fin.rev a).1 < k := by omega
      rw [insertColMatrix_of_lt X hk c (Fin.rev b) hrev_lt,
        insertRowMatrix_of_gt (antitranspose X) (Nat.sub_le n k) (c ∘ Fin.rev) ha_gt b,
        antitranspose_apply]
      congr 1
      ext
      dsimp
      omega

/-- Anti-transposition converts row insertion at row position `k ≤ m` into column insertion at
column position `m - k` with reversed vector `v ∘ Fin.rev`. -/
theorem antitranspose_insertRowMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ m) (v : Fin n → ℝ) :
    antitranspose (insertRowMatrix X k hk v) =
      insertColMatrix (antitranspose X) (m - k) (Nat.sub_le m k) (v ∘ Fin.rev) := by
  have hX : insertRowMatrix X k hk v = (insertColMatrix Xᵀ k hk v)ᵀ := by
    rw [insertColMatrix_def, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [hX, ← antitranspose_transpose, insertColMatrix_antitranspose, ← antitranspose_transpose,
    insertColMatrix_def]

/-- Total positivity of a column insertion is equivalent under anti-transposition to total
positivity of the corresponding row insertion. -/
theorem isTotallyPositive_insertColMatrix_iff_antitranspose {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) (c : Fin m → ℝ) :
    (insertColMatrix X k hk c).IsTotallyPositive ↔
      (insertRowMatrix (antitranspose X) (n - k) (Nat.sub_le n k)
        (c ∘ Fin.rev)).IsTotallyPositive := by
  rw [← isTotallyPositive_antitranspose_iff (insertColMatrix X k hk c),
    insertColMatrix_antitranspose]

end ColInsertionDefs

/-! ### 2. Left/right block submatrices and Cauchon-transpose truncation -/

section ColInsertionBlocks

/-- The leftmost `k` columns of `X` (`0 ≤ j < k`). -/
def leftColsMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin m) (Fin k) ℝ :=
  (topRowsMatrix Xᵀ k hk)ᵀ

theorem leftColsMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    leftColsMatrix X k hk = (topRowsMatrix Xᵀ k hk)ᵀ := by rfl

@[simp, grind =]
theorem leftColsMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n)
    (i : Fin m) (j : Fin k) :
    leftColsMatrix X k hk i j = X i (Fin.castLE hk j) := by
  simp [leftColsMatrix_def]

theorem leftColsMatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    (leftColsMatrix X k hk)ᵀ = topRowsMatrix Xᵀ k hk := by
  rw [leftColsMatrix_def, Matrix.transpose_transpose]

theorem leftColsMatrix_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (k : ℕ)
    (hk : k ≤ n) (hX : X.IsTotallyPositive) :
    (leftColsMatrix X k hk).IsTotallyPositive :=
  (topRowsMatrix_isTotallyPositive k hk hX.transpose).transpose

/-- The rightmost `n - k` columns of `X` (`k ≤ j < n`). -/
def rightColsMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin m) (Fin (n - k)) ℝ :=
  (botRowsMatrix Xᵀ k hk)ᵀ

theorem rightColsMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    rightColsMatrix X k hk = (botRowsMatrix Xᵀ k hk)ᵀ := by rfl

@[simp, grind =]
theorem rightColsMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n)
    (i : Fin m) (j : Fin (n - k)) :
    rightColsMatrix X k hk i j = X i ⟨k + j.1, by omega⟩ := by
  simp [rightColsMatrix_def]

theorem rightColsMatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    (rightColsMatrix X k hk)ᵀ = botRowsMatrix Xᵀ k hk := by
  rw [rightColsMatrix_def, Matrix.transpose_transpose]

theorem rightColsMatrix_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (k : ℕ)
    (hk : k ≤ n) (hX : X.IsTotallyPositive) :
    (rightColsMatrix X k hk).IsTotallyPositive :=
  (botRowsMatrix_isTotallyPositive k hk hX.transpose).transpose

/-- For a totally positive matrix `X`, Cauchon's output commutes with matrix transposition. -/
theorem cauchonOutput_transpose {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) :
    Matrix.cauchonOutput Xᵀ = (Matrix.cauchonOutput X)ᵀ := by
  have hpos : IsPositiveMatrix (Matrix.cauchonOutput X)ᵀ :=
    (cauchonOutput_isPositiveMatrix hX).transpose
  have hscaff : gammaScaffoldingMatrix (Matrix.cauchonOutput X)ᵀ = Xᵀ := by
    rw [gammaScaffoldingMatrix_transpose (cauchonOutput_isPositiveMatrix hX),
      gammaScaffoldingMatrix_cauchonOutput hX]
  exact (gammaScaffolding_eq_cauchonOutput_of_eq hpos hscaff).symm

/-- The truncated `m × k` matrix obtained as `(rowInsertionTruncatedMatrix Xᵀ k hk)ᵀ`, whose
$\Gamma$-scaffolding for totally positive `X` consists of the leftmost `k` columns of
`Matrix.cauchonOutput X`. -/
noncomputable def colInsertionTruncatedMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ n) : Matrix (Fin m) (Fin k) ℝ :=
  (rowInsertionTruncatedMatrix Xᵀ k hk)ᵀ

theorem colInsertionTruncatedMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ n) :
    colInsertionTruncatedMatrix X k hk = (rowInsertionTruncatedMatrix Xᵀ k hk)ᵀ := by rfl

@[simp, grind =]
theorem colInsertionTruncatedMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ n) (i : Fin m) (j : Fin k) :
    colInsertionTruncatedMatrix X k hk i j =
      Matrix.cauchonAt Xᵀ ((n - k) * m) (Fin.castLE hk j) i := by
  simp [colInsertionTruncatedMatrix_def]

theorem colInsertionTruncatedMatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ n) :
    (colInsertionTruncatedMatrix X k hk)ᵀ = rowInsertionTruncatedMatrix Xᵀ k hk := by
  rw [colInsertionTruncatedMatrix_def, Matrix.transpose_transpose]

/-- When `X` is totally positive, `colInsertionTruncatedMatrix X k hk` is totally positive. -/
theorem isTotallyPositive_colInsertionTruncatedMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (k : ℕ) (hk : k ≤ n) :
    (colInsertionTruncatedMatrix X k hk).IsTotallyPositive :=
  (isTotallyPositive_rowInsertionTruncatedMatrix hX.transpose k hk).transpose

/-- For totally positive `X`, `colInsertionTruncatedMatrix X k hk` equals the $\Gamma$-scaffolding
matrix of the leftmost `k` columns of `Matrix.cauchonOutput X`. -/
theorem colInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X.IsTotallyPositive) (k : ℕ) (hk : k ≤ n) :
    colInsertionTruncatedMatrix X k hk =
      gammaScaffoldingMatrix ((Matrix.cauchonOutput X).submatrix id (Fin.castLE hk)) := by
  have hsub_pos : IsPositiveMatrix ((Matrix.cauchonOutput X).submatrix id (Fin.castLE hk)) :=
    fun i j ↦ hX.cauchonOutput_entry_pos i (Fin.castLE hk j)
  have hsub_tr : ((Matrix.cauchonOutput X).submatrix id (Fin.castLE hk))ᵀ =
      (Matrix.cauchonOutput Xᵀ).submatrix (Fin.castLE hk) id := by
    rw [cauchonOutput_transpose hX]
    rfl
  rw [← Matrix.transpose_inj, colInsertionTruncatedMatrix_transpose,
    ← gammaScaffoldingMatrix_transpose hsub_pos, hsub_tr,
    rowInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix hX.transpose k hk]

/-- For totally positive `X`, the $\Gamma$-scaffolding of `colInsertionTruncatedMatrix X k hk`
equals the leftmost `k` columns of `Matrix.cauchonOutput X`. -/
theorem cauchonOutput_colInsertionTruncatedMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (k : ℕ) (hk : k ≤ n) :
    Matrix.cauchonOutput (colInsertionTruncatedMatrix X k hk) =
      (Matrix.cauchonOutput X).submatrix id (Fin.castLE hk) := by
  have hsub_pos : IsPositiveMatrix ((Matrix.cauchonOutput X).submatrix id (Fin.castLE hk)) :=
    fun i j ↦ hX.cauchonOutput_entry_pos i (Fin.castLE hk j)
  rw [colInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix hX k hk,
    cauchonOutput_gammaScaffoldingMatrix hsub_pos]

end ColInsertionBlocks

/-! ### 3. Column-insertion linear system, characterization, and existence -/

section ColInsertionTheorem

private theorem det_suffixSubmatrix_transpose' {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℕ) : (suffixSubmatrix Xᵀ b a).det = (suffixSubmatrix X a b).det := by
  let e := (Fin.castOrderIso (min_comm (n - b) (m - a))).toEquiv
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self e]
  congr 1

private theorem det_extSuffixSubmatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i₀ : Fin m) (i : ℕ) (j₀ : Fin n) (j : ℕ) (hi : i₀.1 < i) (hj : j₀.1 < j) :
    (extSuffixSubmatrix Xᵀ j₀ j i₀ i hj hi).det =
      (extSuffixSubmatrix X i₀ i j₀ j hi hj).det := by
  have hsz : 1 + min (n - j) (m - i) = 1 + min (m - i) (n - j) := by rw [min_comm]
  let e := (Fin.castOrderIso hsz).toEquiv
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self e.symm]
  congr 1
  ext ⟨a, ha⟩ ⟨b, hb⟩
  have hrow : extSuffixCol n j i₀ i (e.symm ⟨a, ha⟩) = extSuffixRow n i₀ i j ⟨a, ha⟩ := by
    cases a with
    | zero => rfl
    | succ a => rfl
  have hcol : extSuffixRow m j₀ j i (e.symm ⟨b, hb⟩) = extSuffixCol m i j₀ j ⟨b, hb⟩ := by
    cases b with
    | zero => rfl
    | succ b => rfl
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, extSuffixSubmatrix_apply, hrow, hcol]

private theorem det_prefixSubmatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    (prefixSubmatrix Xᵀ j i).det = (prefixSubmatrix X i j).det := by
  let e := (Fin.castOrderIso (min_comm (j.1 + 1) (i.1 + 1))).toEquiv
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self e.symm]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, prefixSubmatrix_apply]
  have hcomm : min (j.1 + 1) (i.1 + 1) = min (i.1 + 1) (j.1 + 1) := min_comm _ _
  have ha : (e.symm a).1 = a.1 := rfl
  have hb : (e.symm b).1 = b.1 := rfl
  congr 1 <;> ext <;> simp [ha, hb, hcomm]

private theorem det_extPrefixSubmatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (i₀ : Fin m) (hp : p ≤ i₀.1) (q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1) :
    (extPrefixSubmatrix Xᵀ q j₀ hq p i₀ hp).det =
      (extPrefixSubmatrix X p i₀ hp q j₀ hq).det := by
  have hsz : min q p + 1 = min p q + 1 := by rw [min_comm]
  let e := (Fin.castOrderIso hsz).toEquiv
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self e.symm]
  congr 1
  ext a b
  have hcomm : min q p = min p q := min_comm q p
  have hrow : extPrefixCol q p i₀ hp (e.symm a) = extPrefixRow p q i₀ hp a := by
    change extPrefixCol q p i₀ hp ⟨a.1, _⟩ = extPrefixRow p q i₀ hp a
    by_cases ha : a.1 < min p q
    · have ha' : (⟨a.1, by omega⟩ : Fin (min q p + 1)).1 < min q p := by dsimp; omega
      rw [extPrefixCol_of_lt _ _ _ _ ha', extPrefixRow_of_lt _ _ _ _ ha]
      ext
      simp [hcomm]
    · have ha_last : a = Fin.last (min p q) := Fin.ext (by have := a.2; simp; omega)
      have ha'_last : (⟨a.1, by omega⟩ : Fin (min q p + 1)) = Fin.last (min q p) :=
        Fin.ext (by have := a.2; simp; omega)
      rw [ha'_last, ha_last, extPrefixCol_last, extPrefixRow_last]
  have hcol : extPrefixRow q p j₀ hq (e.symm b) = extPrefixCol p q j₀ hq b := by
    change extPrefixRow q p j₀ hq ⟨b.1, _⟩ = extPrefixCol p q j₀ hq b
    by_cases hb : b.1 < min p q
    · have hb' : (⟨b.1, by omega⟩ : Fin (min q p + 1)).1 < min q p := by dsimp; omega
      rw [extPrefixRow_of_lt _ _ _ _ hb', extPrefixCol_of_lt _ _ _ _ hb]
      ext
      simp [hcomm]
    · have hb_last : b = Fin.last (min p q) := Fin.ext (by have := b.2; simp; omega)
      have hb'_last : (⟨b.1, by omega⟩ : Fin (min q p + 1)) = Fin.last (min q p) :=
        Fin.ext (by have := b.2; simp; omega)
      rw [hb'_last, hb_last, extPrefixRow_last, extPrefixCol_last]
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, extPrefixSubmatrix_apply, hrow, hcol]

/-- Explicit suffix-minor formula for left bordering of the right submatrix block
`rightColsMatrix X k hkn.le`. -/
theorem borderingLeftEntry_rightColsMatrix_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkn : k < n) (r : Fin m → ℝ) (i : Fin m) :
    borderingLeftEntry (rightColsMatrix X k hkn.le) (Nat.sub_pos_of_lt hkn) r i =
      ∑ l : Fin m,
        if hil : i ≤ l then
          ((extSuffixSubmatrix X i (l.1 + 1) ⟨k, hkn⟩ (k + 1) (Nat.lt_succ_of_le hil)
              (Nat.lt_succ_self _)).det /
            (suffixSubmatrix X l.1 k).det) * r l
        else 0 := by
  rw [borderingLeftEntry_def, rightColsMatrix_transpose,
    borderingTopEntry_botRowsMatrix_eq Xᵀ hkn]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hil
  · rw [det_extSuffixSubmatrix_transpose, det_suffixSubmatrix_transpose']
  · rfl

/-- Explicit prefix-minor formula for right bordering of the left submatrix block
`leftColsMatrix X k hkn`. -/
theorem borderingRightEntry_leftColsMatrix_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) (q : Fin m → ℝ) (i : Fin m) :
    borderingRightEntry (leftColsMatrix X k hkn) hk0 q i =
      ∑ a : Fin m,
        if hai : a ≤ i then
          ((extPrefixSubmatrix X a.1 i hai (k - 1) ⟨k - 1, by omega⟩ le_rfl).det /
            (prefixSubmatrix X a ⟨k - 1, by omega⟩).det) * q a
        else 0 := by
  rw [borderingRightEntry_def, leftColsMatrix_transpose,
    borderingBotEntry_topRowsMatrix_eq Xᵀ hk0 hkn]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with hai
  · rw [det_extPrefixSubmatrix_transpose, det_prefixSubmatrix_transpose]
  · rfl

/-- Homogeneous linear system of `2m` equations in `3m` unknowns `(r, q, s)` characterizing
totally positive column insertions at column position `k` (`0 < k < n`). -/
def isColInsertionSolution {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk0 : 0 < k)
    (hkn : k < n) (r q s : Fin m → ℝ) : Prop :=
  isRowInsertionSolution Xᵀ k hk0 hkn r q s

theorem isColInsertionSolution_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk0 : 0 < k)
    (hkn : k < n) (r q s : Fin m → ℝ) :
    isColInsertionSolution X k hk0 hkn r q s ↔
      isRowInsertionSolution Xᵀ k hk0 hkn r q s := by rfl

/-- Equivalence between `isColInsertionSolution` and the matched left/right column-bordering
equations on `rightColsMatrix X k hkn.le`, `leftColsMatrix X k hkn.le`, and
`colInsertionTruncatedMatrix X k hkn.le`. -/
theorem isColInsertionSolution_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk0 : 0 < k)
    (hkn : k < n) (r q s : Fin m → ℝ) :
    isColInsertionSolution X k hk0 hkn r q s ↔
      (∀ i : Fin m,
        borderingLeftEntry (rightColsMatrix X k hkn.le) (Nat.sub_pos_of_lt hkn) r i =
          borderingRightEntry (leftColsMatrix X k hkn.le) hk0 q i) ∧
      (∀ i : Fin m,
        r i = borderingRightEntry (colInsertionTruncatedMatrix X k hkn.le) hk0 s i) := by
  rw [isColInsertionSolution_def, isRowInsertionSolution_iff]
  simp only [borderingLeftEntry_def, rightColsMatrix_transpose, borderingRightEntry_def,
    leftColsMatrix_transpose, colInsertionTruncatedMatrix_transpose]

/-- Explicit minor-ratio characterization of `isColInsertionSolution` directly in terms of suffix
and prefix minors of `X` and right bordering of `colInsertionTruncatedMatrix X k hkn.le`. -/
theorem isColInsertionSolution_iff_minors {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk0 : 0 < k) (hkn : k < n) (r q s : Fin m → ℝ) :
    isColInsertionSolution X k hk0 hkn r q s ↔
      (∀ i : Fin m,
        (∑ l : Fin m,
          if hil : i ≤ l then
            ((extSuffixSubmatrix X i (l.1 + 1) ⟨k, hkn⟩ (k + 1) (Nat.lt_succ_of_le hil)
                (Nat.lt_succ_self _)).det /
              (suffixSubmatrix X l.1 k).det) * r l
          else 0) =
        (∑ a : Fin m,
          if hai : a ≤ i then
            ((extPrefixSubmatrix X a.1 i hai (k - 1) ⟨k - 1, by omega⟩ le_rfl).det /
              (prefixSubmatrix X a ⟨k - 1, by omega⟩).det) * q a
          else 0)) ∧
      (∀ i : Fin m,
        r i = borderingRightEntry (colInsertionTruncatedMatrix X k hkn.le) hk0 s i) := by
  rw [isColInsertionSolution_iff]
  simp only [borderingLeftEntry_rightColsMatrix_eq X hkn,
    borderingRightEntry_leftColsMatrix_eq X hk0 hkn.le]

/-- The inserted column determined by `r` via left bordering of the right submatrix block
`rightColsMatrix X k hkn.le`. -/
noncomputable def insertionColValue {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkn : k < n) (r : Fin m → ℝ) (i : Fin m) : ℝ :=
  insertionRowValue Xᵀ hkn r i

theorem insertionColValue_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hkn : k < n)
    (r : Fin m → ℝ) (i : Fin m) :
    insertionColValue X hkn r i = insertionRowValue Xᵀ hkn r i := by rfl

theorem insertionColValue_eq_borderingLeftEntry {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hkn : k < n) (r : Fin m → ℝ) (i : Fin m) :
    insertionColValue X hkn r i =
      borderingLeftEntry (rightColsMatrix X k hkn.le) (Nat.sub_pos_of_lt hkn) r i := by
  rw [insertionColValue_def, insertionRowValue_def, borderingLeftEntry_def,
    rightColsMatrix_transpose]

theorem insertionColValue_eq_lhs {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hkn : k < n)
    (r : Fin m → ℝ) (i : Fin m) :
    insertionColValue X hkn r i =
      ∑ l : Fin m,
        if hil : i ≤ l then
          ((extSuffixSubmatrix X i (l.1 + 1) ⟨k, hkn⟩ (k + 1) (Nat.lt_succ_of_le hil)
              (Nat.lt_succ_self _)).det /
            (suffixSubmatrix X l.1 k).det) * r l
        else 0 := by
  rw [insertionColValue_eq_borderingLeftEntry, borderingLeftEntry_rightColsMatrix_eq]

theorem insertionColValue_eq_rhs_of_solution {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    {hk0 : 0 < k} {hkn : k < n} {r q s : Fin m → ℝ}
    (hsol : isColInsertionSolution X k hk0 hkn r q s) (i : Fin m) :
    insertionColValue X hkn r i =
      ∑ a : Fin m,
        if hai : a ≤ i then
          ((extPrefixSubmatrix X a.1 i hai (k - 1) ⟨k - 1, by omega⟩ le_rfl).det /
            (prefixSubmatrix X a ⟨k - 1, by omega⟩).det) * q a
        else 0 := by
  rw [insertionColValue_eq_lhs]
  exact ((isColInsertionSolution_iff_minors X k hk0 hkn r q s).mp hsol).1 i

/-- **Forward column-insertion theorem**: if `X` and `insertColMatrix X k hkn.le c_ins` are
totally positive (`0 < k < n`), then there exists a unique strongly positive triple `(r, q, s)`
satisfying `isColInsertionSolution X k hk0 hkn r q s`, and `c_ins` equals
`insertionColValue X hkn r`. -/
theorem colInsertionTheorem_of_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hX : X.IsTotallyPositive) {c_ins : Fin m → ℝ}
    (hX' : (insertColMatrix X k hkn.le c_ins).IsTotallyPositive) :
    ∃! p : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ),
      IsStronglyPositive p.1 ∧ IsStronglyPositive p.2.1 ∧ IsStronglyPositive p.2.2 ∧
      isColInsertionSolution X k hk0 hkn p.1 p.2.1 p.2.2 ∧
      (∀ i, c_ins i = insertionColValue X hkn p.1 i) := by
  have hX'T : (insertRowMatrix Xᵀ k hkn.le c_ins).IsTotallyPositive := by
    rw [← insertColMatrix_transpose]
    exact hX'.transpose
  simpa only [isColInsertionSolution_def, insertionColValue_def] using
    insertionTheorem_of_isTotallyPositive hk0 hkn hX.transpose hX'T

/-- **Converse column-insertion theorem**: any strongly positive solution `(r, q, s)` to
`isColInsertionSolution X k hk0 hkn r q s` determines via `insertionColValue X hkn r` a column
insertion preserving total positivity. -/
theorem isTotallyPositive_insertColMatrix_of_solution {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hX : X.IsTotallyPositive) {r q s : Fin m → ℝ}
    (hr : IsStronglyPositive r) (hq : IsStronglyPositive q) (hs : IsStronglyPositive s)
    (hsol : isColInsertionSolution X k hk0 hkn r q s) :
    (insertColMatrix X k hkn.le (insertionColValue X hkn r)).IsTotallyPositive := by
  rw [← Matrix.isTotallyPositive_transpose_iff, insertColMatrix_transpose]
  have hval : insertionColValue X hkn r = insertionRowValue Xᵀ hkn r :=
    funext (insertionColValue_def X hkn r)
  rw [hval]
  exact isTotallyPositive_insertRowMatrix_of_solution hk0 hkn hX.transpose hr hq hs
    ((isColInsertionSolution_def X k hk0 hkn r q s).mp hsol)

/-- **Column-insertion bijection**: for a totally positive matrix `X` and `0 < k < n`, mapping
`(r, q, s) ↦ insertionColValue X hkn r` restricts to a bijection from strongly positive solutions
of `isColInsertionSolution` onto columns `c_ins` preserving total positivity. -/
theorem colInsertion_bijOn {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} (hk0 : 0 < k)
    (hkn : k < n) (hX : X.IsTotallyPositive) :
    Set.BijOn (fun p : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦ insertionColValue X hkn p.1)
      {p | IsStronglyPositive p.1 ∧ IsStronglyPositive p.2.1 ∧ IsStronglyPositive p.2.2 ∧
        isColInsertionSolution X k hk0 hkn p.1 p.2.1 p.2.2}
      {c_ins : Fin m → ℝ | (insertColMatrix X k hkn.le c_ins).IsTotallyPositive} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, q, s⟩ ⟨hr, hq, hs, hsol⟩
    exact isTotallyPositive_insertColMatrix_of_solution hk0 hkn hX hr hq hs hsol
  · rintro ⟨r₁, q₁, s₁⟩ ⟨hr₁, hq₁, hs₁, hsol₁⟩ ⟨r₂, q₂, s₂⟩ ⟨hr₂, hq₂, hs₂, hsol₂⟩ heq
    have htp := isTotallyPositive_insertColMatrix_of_solution hk0 hkn hX hr₁ hq₁ hs₁ hsol₁
    obtain ⟨_, _, huniq⟩ := colInsertionTheorem_of_isTotallyPositive hk0 hkn hX htp
    have he1 := huniq (r₁, q₁, s₁) ⟨hr₁, hq₁, hs₁, hsol₁, fun _ ↦ rfl⟩
    have he2 := huniq (r₂, q₂, s₂) ⟨hr₂, hq₂, hs₂, hsol₂, fun i ↦ congrFun heq i⟩
    exact he1.trans he2.symm
  · intro c_ins hc_ins
    obtain ⟨⟨r, q, s⟩, ⟨hr, hq, hs, hsol, hval⟩, _⟩ :=
      colInsertionTheorem_of_isTotallyPositive hk0 hkn hX hc_ins
    exact ⟨(r, q, s), ⟨hr, hq, hs, hsol⟩, (funext hval).symm⟩

/-- Equivalence characterizing all totally positive column insertions between columns `k - 1` and
`k` (0-indexed) via `isColInsertionSolution`. -/
theorem isTotallyPositive_insertColMatrix_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) (hX : X.IsTotallyPositive) (c_ins : Fin m → ℝ) :
    (insertColMatrix X k hkn.le c_ins).IsTotallyPositive ↔
      ∃ r q s : Fin m → ℝ,
        IsStronglyPositive r ∧ IsStronglyPositive q ∧ IsStronglyPositive s ∧
        isColInsertionSolution X k hk0 hkn r q s ∧
        c_ins = insertionColValue X hkn r := by
  constructor
  · intro hc_ins
    obtain ⟨⟨r, q, s⟩, ⟨hr, hq, hs, hsol⟩, hval⟩ := (colInsertion_bijOn hk0 hkn hX).surjOn hc_ins
    exact ⟨r, q, s, hr, hq, hs, hsol, hval.symm⟩
  · rintro ⟨r, q, s, hr, hq, hs, hsol, rfl⟩
    exact isTotallyPositive_insertColMatrix_of_solution hk0 hkn hX hr hq hs hsol

/-- **Column-insertion existence theorem**: for any totally positive matrix `X` and column
position `0 < k < n`, there always exists a strongly positive solution `(r, q, s)` to
`isColInsertionSolution X k hk0 hkn r q s`. -/
theorem colExistenceTheorem {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} (hk0 : 0 < k)
    (hkn : k < n) (hX : X.IsTotallyPositive) :
    ∃ r q s : Fin m → ℝ,
      IsStronglyPositive r ∧ IsStronglyPositive q ∧ IsStronglyPositive s ∧
      isColInsertionSolution X k hk0 hkn r q s := by
  simpa only [isColInsertionSolution_def] using existenceTheorem hk0 hkn hX.transpose

/-- Every totally positive `m × n` matrix (`0 < k < n`) admits at least one column `c_ins` whose
insertion at position `k` preserves total positivity. -/
theorem exists_isTotallyPositive_insertColMatrix {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hX : X.IsTotallyPositive) :
    ∃ c_ins : Fin m → ℝ, (insertColMatrix X k hkn.le c_ins).IsTotallyPositive := by
  obtain ⟨r, q, s, hr, hq, hs, hsol⟩ := colExistenceTheorem hk0 hkn hX
  exact ⟨insertionColValue X hkn r,
    isTotallyPositive_insertColMatrix_of_solution hk0 hkn hX hr hq hs hsol⟩

end ColInsertionTheorem

end Papers.arxiv_2109_06369

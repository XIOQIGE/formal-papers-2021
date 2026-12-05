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

/-!
# Running Row-Insertion Examples and Source Discrepancy Witnesses (`arXiv:2109.06369v1`)

This module formalizes the running `3 × 3` row-insertion example of Section 4.2
(`\label{InsertionExample}`, `\label{InsertionExampleEqn1}`–`\label{InsertionExampleEqn3}`, and
its continuation `casteels1.tex:1051–1159`), an explicit counterexample demonstrating the
insufficiency of the first `n` bordering equations alone (`casteels1.tex:1040–1041`), and
compiling real-carrier counterexamples documenting the three typographical discrepancies recorded
in `README.md#formalization-notes`. All proofs rely strictly on standard Lean axioms.

## Main declarations

* Running `3 × 3` row-insertion example:
  `insertionExampleX`, `insertionExampleX_def`, `insertionExampleX_apply`,
  `gammaScaffoldingMatrix_ones_eq_insertionExampleX`, `insertionExampleX_isTotallyPositive`,
  `cauchonOutput_insertionExampleX`, `topRowsMatrix_insertionExampleX`,
  `lCauchonOutput_topRowsMatrix_insertionExampleX`, `botRowsMatrix_insertionExampleX`,
  `cauchonOutput_botRowsMatrix_insertionExampleX`,
  `borderingTopEntry_botRowsMatrix_insertionExampleX`,
  `borderingBotEntry_topRowsMatrix_insertionExampleX`,
  `rowInsertionTruncatedMatrix_insertionExampleX`,
  `lCauchonOutput_rowInsertionTruncatedMatrix_insertionExampleX`,
  `borderingBotEntry_rowInsertionTruncatedMatrix_insertionExampleX`,
  `insertionExampleR`, `insertionExampleQ`, `insertionExampleS`,
  `insertionExample_stronglyPositive`, `insertionExample_isRowInsertionSolution`,
  `insertionRowValue_insertionExampleR`, `insertRowMatrix_insertionExampleR`,
  `insertRowMatrix_insertionExampleR_isTotallyPositive`.
* Insufficiency of the first `n` bordering equations alone (`casteels1.tex:1040–1041`):
  `insufficiency_firstBorderingEquations_insertionExampleX`.
* Compiling errata witnesses (`README.md#formalization-notes`):
  - `\label{InsertionExampleEqn1}` (`casteels1.tex:1032`): `erratum_insertionExampleEqn1`.
  - `\label{PathNotation}` item 4 (`casteels1.tex:140`) & `casteels1.tex:471`:
    `erratum_turnWeight_secondGammaTurn_subscript`,
    `erratum_turnWeight_fiveTurn_secondGammaTurn`,
    `erratum_lTurnWeight_secondLTurn_subscript`.
  - $\reflectbox{L}$-Cauchon ordering & `\label{Leexample1}` (`casteels1.tex:583, 595`):
    `erratum_lCauchon_order_and_stepLabel`.
-/

public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 1. Running `3 × 3` row-insertion example -/

section InsertionExample

/-- The `3 × 3` symmetric Pascal totally positive matrix `[[6, 3, 1], [3, 2, 1], [1, 1, 1]]` used
in the running row-insertion example. -/
noncomputable def insertionExampleX : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 6 | 0, 1 => 3 | 0, _ => 1
    | 1, 0 => 3 | 1, 1 => 2 | 1, _ => 1
    | _, 0 => 1 | _, 1 => 1 | _, _ => 1

/-- Unapplied definitional equation for `insertionExampleX`. -/
theorem insertionExampleX_def :
    insertionExampleX = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 6 | 0, 1 => 3 | 0, _ => 1
      | 1, 0 => 3 | 1, 1 => 2 | 1, _ => 1
      | _, 0 => 1 | _, 1 => 1 | _, _ => 1 := by rfl

/-- Entrywise evaluation rule for `insertionExampleX`. -/
@[simp, grind =]
theorem insertionExampleX_apply (i j : Fin 3) :
    insertionExampleX i j =
      match i.1, j.1 with
      | 0, 0 => 6 | 0, 1 => 3 | 0, _ => 1
      | 1, 0 => 3 | 1, 1 => 2 | 1, _ => 1
      | _, 0 => 1 | _, 1 => 1 | _, _ => 1 := by rfl

private theorem isPositiveMatrix_ones (m n : ℕ) :
    IsPositiveMatrix (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)) :=
  fun _ _ ↦ zero_lt_one

/-- The `3 × 3` all-ones matrix has $\Gamma$-scaffolding matrix equal to `insertionExampleX`. -/
theorem gammaScaffoldingMatrix_ones_eq_insertionExampleX :
    gammaScaffoldingMatrix (Matrix.of fun (_ : Fin 3) (_ : Fin 3) ↦ (1 : ℝ)) =
      insertionExampleX := by
  rw [gammaScaffoldingMatrix_finThree_formula (isPositiveMatrix_ones 3 3)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `insertionExampleX` is totally positive. -/
theorem insertionExampleX_isTotallyPositive : insertionExampleX.IsTotallyPositive := by
  rw [← gammaScaffoldingMatrix_ones_eq_insertionExampleX]
  exact gammaScaffoldingMatrix_isTotallyPositive (isPositiveMatrix_ones 3 3)

/-- Cauchon's deleting derivations algorithm on `insertionExampleX` produces the `3 × 3` all-ones
matrix. -/
theorem cauchonOutput_insertionExampleX :
    Matrix.cauchonOutput insertionExampleX =
      Matrix.of fun (_ : Fin 3) (_ : Fin 3) ↦ (1 : ℝ) := by
  rw [← gammaScaffoldingMatrix_ones_eq_insertionExampleX]
  exact cauchonOutput_gammaScaffoldingMatrix (isPositiveMatrix_ones 3 3)

/-- Top two rows `X₁` of `insertionExampleX` at row insertion index `k = 2`. -/
theorem topRowsMatrix_insertionExampleX :
    topRowsMatrix insertionExampleX 2 (by decide) =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 6 | 0, 1 => 3 | 0, _ => 1
        | _, 0 => 3 | _, 1 => 2 | _, _ => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem lCauchonOutput_finTwo_finThree (A : Matrix (Fin 2) (Fin 3) ℝ) :
    lCauchonOutput A = lCauchonStep 0 1 (lCauchonStep 0 0 A) := by
  have h1 : lCauchonAt A 1 = lCauchonStep 0 0 A := by
    rw [lCauchonAt_succ_of_lt A (by decide), lCauchonAt_zero]
    rfl
  have h2 : lCauchonAt A 2 = lCauchonStep 0 0 A := by
    rw [lCauchonAt_succ_of_lt A (by decide), lCauchonStep_of_row_eq_last (by decide), h1]
  have h3 : lCauchonAt A 3 = lCauchonStep 0 1 (lCauchonStep 0 0 A) := by
    rw [lCauchonAt_succ_of_lt A (by decide), h2]
    rfl
  rw [lCauchonOutput_def, show (2 * 3 : ℕ) = 5 + 1 from rfl,
    lCauchonAt_succ_of_lt A (by decide), lCauchonStep_of_row_eq_last (by decide),
    lCauchonAt_succ_of_lt A (by decide), lCauchonStep_of_col_eq_last _ (by decide),
    lCauchonAt_succ_of_lt A (by decide), lCauchonStep_of_row_eq_last (by decide), h3]

/-- The $\reflectbox{L}$-scaffolding `T₁` of `topRowsMatrix insertionExampleX 2 (by decide)`
equals `[[6, 3, 1], [3, 1/2, 1/3]]`. -/
theorem lCauchonOutput_topRowsMatrix_insertionExampleX :
    lCauchonOutput (topRowsMatrix insertionExampleX 2 (by decide)) =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 6 | 0, 1 => 3 | 0, _ => 1
        | _, 0 => 3 | _, 1 => 1 / 2 | _, _ => 1 / 3 := by
  rw [topRowsMatrix_insertionExampleX, lCauchonOutput_finTwo_finThree]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem fin_three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-- Bottom row `X₂` of `insertionExampleX` at row insertion index `k = 2`. -/
theorem botRowsMatrix_insertionExampleX :
    botRowsMatrix insertionExampleX 2 (by decide) =
      Matrix.of fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ) := by
  ext i j
  fin_cases i
  fin_cases j <;> simp

/-- The $\Gamma$-scaffolding `T₂` of `botRowsMatrix insertionExampleX 2 (by decide)` equals
`[[1, 1, 1]]`. -/
theorem cauchonOutput_botRowsMatrix_insertionExampleX :
    Matrix.cauchonOutput (botRowsMatrix insertionExampleX 2 (by decide)) =
      Matrix.of fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ) := by
  have hscaff :
      gammaScaffoldingMatrix (Matrix.of fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ)) =
        Matrix.of fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ) := by
    ext i j
    fin_cases i
    simpa using gammaScaffoldingMatrix_last_row (isPositiveMatrix_ones 1 3) 0 rfl j
  conv_lhs => rw [botRowsMatrix_insertionExampleX, ← hscaff]
  exact cauchonOutput_gammaScaffoldingMatrix (isPositiveMatrix_ones 1 3)

/-- Explicit evaluation of `borderingTopEntry` on the bottom block
`botRowsMatrix insertionExampleX 2 (by decide)` at each column `j = 0, 1, 2`. -/
theorem borderingTopEntry_botRowsMatrix_insertionExampleX (r : Fin 3 → ℝ) :
    borderingTopEntry (botRowsMatrix insertionExampleX 2 (by decide)) (by decide) r 0 =
        r 0 + r 1 + r 2 ∧
      borderingTopEntry (botRowsMatrix insertionExampleX 2 (by decide)) (by decide) r 1 =
        r 1 + r 2 ∧
      borderingTopEntry (botRowsMatrix insertionExampleX 2 (by decide)) (by decide) r 2 =
        r 2 := by
  let X₂ := botRowsMatrix insertionExampleX 2 (by decide)
  have hX₂ : ∀ j : Fin 3, X₂ 0 j = 1 := fun j ↦ by
    change botRowsMatrix insertionExampleX 2 (by decide) 0 j = 1
    rw [botRowsMatrix_insertionExampleX]
    simp
  have hval : ∀ j : Fin 3, borderingTopEntry X₂ (by decide) r j =
      ∑ l : Fin 3, if j ≤ l then r l else 0 := by
    intro j
    rw [borderingTopEntry_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hjl : j ≤ l
    · rw [dite_eq_left hjl, ite_eq_left hjl]
      have h1 : 1 + min (1 - 1) (3 - (l.1 + 1)) = 1 := by omega
      have h2 : min 1 (3 - l.1) = 1 := by have := l.isLt; omega
      have hnum : (extSuffixSubmatrix X₂ ⟨0, by decide⟩ 1 j (l.1 + 1)
          (Nat.lt_succ_self _) (Nat.lt_succ_of_le hjl)).det = 1 := by
        rw [← Matrix.det_submatrix_equiv_self (Fin.castOrderIso h1).toEquiv.symm,
          Matrix.det_fin_one]
        simp [extSuffixSubmatrix_apply, hX₂]
      have hden : (suffixSubmatrix X₂ 0 l.1).det = 1 := by
        rw [← Matrix.det_submatrix_equiv_self (Fin.castOrderIso h2).toEquiv.symm,
          Matrix.det_fin_one]
        simp [suffixSubmatrix_apply, hX₂]
      rw [hnum, hden, div_one, one_mul]
    · rw [dite_eq_right hjl, ite_eq_right hjl]
  refine ⟨?_, ?_, ?_⟩
  · rw [hval 0, Fin.sum_univ_three]
    simp [add_assoc]
  · rw [hval 1, Fin.sum_univ_three]
    simp
  · rw [hval 2, Fin.sum_univ_three]
    simp

private theorem borderingBotEntry_finTwo_finThree {X : Matrix (Fin 2) (Fin 3) ℝ}
    (hX : X.IsTotallyPositive) (q : Fin 3 → ℝ) (j : Fin 3) :
    let T := lCauchonOutput X
    borderingBotEntry X (by decide) q j =
      match j.1 with
      | 0 => q 0
      | 1 => ((T 1 0)⁻¹ * T 1 1 + (T 0 0)⁻¹ * T 0 1) * q 0 + q 1
      | _ => ((T 1 0)⁻¹ * T 1 2 + (T 1 0)⁻¹ * T 1 1 * (T 0 1)⁻¹ * T 0 2 +
            (T 0 0)⁻¹ * T 0 2) * q 0 +
          ((T 1 1)⁻¹ * T 1 2 + (T 0 1)⁻¹ * T 0 2) * q 1 + q 2 := by
  intro T
  have hT : IsPositiveMatrix T := lCauchonOutput_isPositiveMatrix hX
  have hXT : lScaffoldingMatrix T = X := lScaffoldingMatrix_lCauchonOutput hX
  have hpos : ∀ (v : Fin 3 → ℝ), IsStronglyPositive v →
      borderingBotEntry X (by decide) v j =
        match j.1 with
        | 0 => v 0
        | 1 => ((T 1 0)⁻¹ * T 1 1 + (T 0 0)⁻¹ * T 0 1) * v 0 + v 1
        | _ => ((T 1 0)⁻¹ * T 1 2 + (T 1 0)⁻¹ * T 1 1 * (T 0 1)⁻¹ * T 0 2 +
              (T 0 0)⁻¹ * T 0 2) * v 0 +
            ((T 1 1)⁻¹ * T 1 2 + (T 0 1)⁻¹ * T 0 2) * v 1 + v 2 := by
    intro v hv
    have hT' : IsPositiveMatrix (borderBotMatrix T v) :=
      (isPositiveMatrix_borderBotMatrix_iff T v).mpr ⟨hT, hv⟩
    have hrow := (lScaffoldingMatrix_borderBotMatrix_last_row (by decide) hT hv j).2
    rw [hXT] at hrow
    rw [← hrow, lScaffoldingMatrix_finThree_formula hT']
    have hc0 : borderBotMatrix T v 0 = T 0 := funext (borderBotMatrix_castSucc T v 0)
    have hc1 : borderBotMatrix T v 1 = T 1 := funext (borderBotMatrix_castSucc T v 1)
    have hc2 : borderBotMatrix T v 2 = v := funext (borderBotMatrix_last T v)
    have hl : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hl]
    rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp only [Matrix.of_apply, hc0, hc1, hc2, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      ring
  let c : ℝ := 1 + |q 0| + |q 1| + |q 2|
  let u : Fin 3 → ℝ := fun _ ↦ c
  let v : Fin 3 → ℝ := q + u
  have hu : IsStronglyPositive u := fun _ ↦ by
    dsimp [u, c]
    linarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]
  have hv : IsStronglyPositive v := fun i ↦ by
    dsimp [v, u, c]
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      linarith [neg_abs_le (q 0), neg_abs_le (q 1), neg_abs_le (q 2),
        abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]
  have hqu : q = v + (-1 : ℝ) • u := by
    ext i
    simp [v, u]
  rw [hqu, borderingBotEntry_add_apply, borderingBotEntry_smul_apply, hpos v hv, hpos u hu]
  rcases fin_three_cases j with rfl | rfl | rfl <;> simp [v, u] <;> ring

/-- Explicit evaluation of `borderingBotEntry` on the top block
`topRowsMatrix insertionExampleX 2 (by decide)` at each column `j = 0, 1, 2`. -/
theorem borderingBotEntry_topRowsMatrix_insertionExampleX (q : Fin 3 → ℝ) :
    borderingBotEntry (topRowsMatrix insertionExampleX 2 (by decide)) (by decide) q 0 = q 0 ∧
      borderingBotEntry (topRowsMatrix insertionExampleX 2 (by decide)) (by decide) q 1 =
        (2 / 3 : ℝ) * q 0 + q 1 ∧
      borderingBotEntry (topRowsMatrix insertionExampleX 2 (by decide)) (by decide) q 2 =
        (1 / 3 : ℝ) * q 0 + q 1 + q 2 := by
  have hX₁ : (topRowsMatrix insertionExampleX 2 (by decide)).IsTotallyPositive :=
    topRowsMatrix_isTotallyPositive 2 (by decide) insertionExampleX_isTotallyPositive
  refine ⟨?_, ?_, ?_⟩
  · simpa using borderingBotEntry_finTwo_finThree hX₁ q 0
  · rw [borderingBotEntry_finTwo_finThree hX₁ q 1, lCauchonOutput_topRowsMatrix_insertionExampleX]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
    ring
  · rw [borderingBotEntry_finTwo_finThree hX₁ q 2, lCauchonOutput_topRowsMatrix_insertionExampleX]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

/-- The Cauchon-truncated matrix `rowInsertionTruncatedMatrix insertionExampleX 2 (by decide)`
equals `[[3, 2, 1], [1, 1, 1]]`. -/
theorem rowInsertionTruncatedMatrix_insertionExampleX :
    rowInsertionTruncatedMatrix insertionExampleX 2 (by decide) =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 3 | 0, 1 => 2 | 0, _ => 1
        | _, 0 => 1 | _, 1 => 1 | _, _ => 1 := by
  rw [ ← rowInsertionTruncatedMatrix_eq_gammaScaffoldingMatrix insertionExampleX_isTotallyPositive
      2 (by decide), cauchonOutput_insertionExampleX]
  let T₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  have hsub :
      (Matrix.of fun (_ : Fin 3) (_ : Fin 3) ↦ (1 : ℝ)).submatrix
          (Fin.castLE (by decide : 2 ≤ 3)) id =
        Matrix.of fun (_ : Fin 2) (_ : Fin 3) ↦ (1 : ℝ) := by
    ext i j
    rfl
  rw [hsub]
  ext i j
  have hlift := gammaScaffoldingMatrix_borderTopMatrix_succ (fun _ : Fin 3 ↦ (1 : ℝ))
    (Matrix.of fun (_ : Fin 2) (_ : Fin 3) ↦ (1 : ℝ)) i j
  have hbord : borderTopMatrix (fun _ : Fin 3 ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 2) (_ : Fin 3) ↦ (1 : ℝ)) = T₃ := by
    ext a b
    cases a using Fin.cases <;> rfl
  rw [hbord, show T₃ = Matrix.of fun (_ : Fin 3) (_ : Fin 3) ↦ (1 : ℝ) from rfl,
    gammaScaffoldingMatrix_ones_eq_insertionExampleX] at hlift
  rw [← hlift]
  fin_cases i <;> fin_cases j <;> simp

/-- The $\reflectbox{L}$-scaffolding of
`rowInsertionTruncatedMatrix insertionExampleX 2 (by decide)` equals
`[[3, 2, 1], [1, 1/3, 1/2]]`. -/
theorem lCauchonOutput_rowInsertionTruncatedMatrix_insertionExampleX :
    lCauchonOutput (rowInsertionTruncatedMatrix insertionExampleX 2 (by decide)) =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 3 | 0, 1 => 2 | 0, _ => 1
        | _, 0 => 1 | _, 1 => 1 / 3 | _, _ => 1 / 2 := by
  rw [rowInsertionTruncatedMatrix_insertionExampleX, lCauchonOutput_finTwo_finThree]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Explicit evaluation of `borderingBotEntry` on
`rowInsertionTruncatedMatrix insertionExampleX 2 (by decide)` at each column `j = 0, 1, 2`. -/
theorem borderingBotEntry_rowInsertionTruncatedMatrix_insertionExampleX (s : Fin 3 → ℝ) :
    borderingBotEntry (rowInsertionTruncatedMatrix insertionExampleX 2 (by decide))
          (by decide) s 0 = s 0 ∧
      borderingBotEntry (rowInsertionTruncatedMatrix insertionExampleX 2 (by decide))
          (by decide) s 1 = s 0 + s 1 ∧
      borderingBotEntry (rowInsertionTruncatedMatrix insertionExampleX 2 (by decide))
          (by decide) s 2 = s 0 + 2 * s 1 + s 2 := by
  have hXhat : (rowInsertionTruncatedMatrix insertionExampleX 2 (by decide)).IsTotallyPositive :=
    isTotallyPositive_rowInsertionTruncatedMatrix insertionExampleX_isTotallyPositive 2
      (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simpa using borderingBotEntry_finTwo_finThree hXhat s 0
  · rw [borderingBotEntry_finTwo_finThree hXhat s 1,
      lCauchonOutput_rowInsertionTruncatedMatrix_insertionExampleX]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
    ring
  · rw [borderingBotEntry_finTwo_finThree hXhat s 2,
      lCauchonOutput_rowInsertionTruncatedMatrix_insertionExampleX]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

/-- Explicit strongly positive vector `r = ![1, 2, 6]` in the running row-insertion example. -/
noncomputable def insertionExampleR : Fin 3 → ℝ := ![1, 2, 6]

/-- Unapplied definitional equation for `insertionExampleR`. -/
theorem insertionExampleR_def : insertionExampleR = ![1, 2, 6] := by rfl

/-- Coordinatewise evaluation of `insertionExampleR`. -/
@[simp, grind =]
theorem insertionExampleR_apply (j : Fin 3) :
    insertionExampleR j = (![1, 2, 6] : Fin 3 → ℝ) j := by rfl

/-- Explicit strongly positive vector `q = ![9, 2, 1]` in the running row-insertion example. -/
noncomputable def insertionExampleQ : Fin 3 → ℝ := ![9, 2, 1]

/-- Unapplied definitional equation for `insertionExampleQ`. -/
theorem insertionExampleQ_def : insertionExampleQ = ![9, 2, 1] := by rfl

/-- Coordinatewise evaluation of `insertionExampleQ`. -/
@[simp, grind =]
theorem insertionExampleQ_apply (j : Fin 3) :
    insertionExampleQ j = (![9, 2, 1] : Fin 3 → ℝ) j := by rfl

/-- Explicit strongly positive vector `s = ![1, 1, 3]` in the running row-insertion example. -/
noncomputable def insertionExampleS : Fin 3 → ℝ := ![1, 1, 3]

/-- Unapplied definitional equation for `insertionExampleS`. -/
theorem insertionExampleS_def : insertionExampleS = ![1, 1, 3] := by rfl

/-- Coordinatewise evaluation of `insertionExampleS`. -/
@[simp, grind =]
theorem insertionExampleS_apply (j : Fin 3) :
    insertionExampleS j = (![1, 1, 3] : Fin 3 → ℝ) j := by rfl

/-- Strong positivity of `insertionExampleR`, `insertionExampleQ`, and `insertionExampleS`. -/
theorem insertionExample_stronglyPositive :
    IsStronglyPositive insertionExampleR ∧
      IsStronglyPositive insertionExampleQ ∧
      IsStronglyPositive insertionExampleS := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> (fin_cases j <;> simp)

/-- `(insertionExampleR, insertionExampleQ, insertionExampleS)` satisfies `isRowInsertionSolution`
for `insertionExampleX` at row position `k = 2`. -/
theorem insertionExample_isRowInsertionSolution :
    isRowInsertionSolution insertionExampleX 2 (by decide) (by decide)
      insertionExampleR insertionExampleQ insertionExampleS := by
  rw [isRowInsertionSolution_iff]
  have htop := borderingTopEntry_botRowsMatrix_insertionExampleX insertionExampleR
  have hbot := borderingBotEntry_topRowsMatrix_insertionExampleX insertionExampleQ
  have hhat := borderingBotEntry_rowInsertionTruncatedMatrix_insertionExampleX insertionExampleS
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases fin_three_cases j with rfl | rfl | rfl
    · rw [htop.1, hbot.1]; simp; norm_num
    · rw [htop.2.1, hbot.2.1]; simp; norm_num
    · rw [htop.2.2, hbot.2.2]; simp; norm_num
  · rcases fin_three_cases j with rfl | rfl | rfl
    · rw [hhat.1]; simp
    · rw [hhat.2.1]; simp; norm_num
    · rw [hhat.2.2]; simp; norm_num

/-- The inserted row determined by `insertionExampleR` on `insertionExampleX` at `k = 2` is
`![9, 8, 6]`. -/
theorem insertionRowValue_insertionExampleR :
    insertionRowValue insertionExampleX (k := 2) (by decide) insertionExampleR =
      ![(9 : ℝ), 8, 6] := by
  have htop := borderingTopEntry_botRowsMatrix_insertionExampleX insertionExampleR
  ext j
  rw [insertionRowValue_def]
  rcases fin_three_cases j with rfl | rfl | rfl
  · rw [htop.1]; simp; norm_num
  · rw [htop.2.1]; simp; norm_num
  · rw [htop.2.2]; simp

/-- Inserting `insertionRowValue insertionExampleX (by decide) insertionExampleR` at row `k = 2`
of `insertionExampleX` yields `[[6, 3, 1], [3, 2, 1], [9, 8, 6], [1, 1, 1]]`. -/
theorem insertRowMatrix_insertionExampleR :
    insertRowMatrix insertionExampleX 2 (by decide)
        (insertionRowValue insertionExampleX (k := 2) (by decide) insertionExampleR) =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 6 | 0, 1 => 3 | 0, _ => 1
        | 1, 0 => 3 | 1, 1 => 2 | 1, _ => 1
        | 2, 0 => 9 | 2, 1 => 8 | 2, _ => 6
        | _, 0 => 1 | _, 1 => 1 | _, _ => 1 := by
  rw [insertionRowValue_insertionExampleR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Total positivity of the `4 × 3` matrix obtained by inserting `![9, 8, 6]` into
`insertionExampleX` at row `k = 2`. -/
theorem insertRowMatrix_insertionExampleR_isTotallyPositive :
    (insertRowMatrix insertionExampleX 2 (by decide)
      (insertionRowValue insertionExampleX (k := 2) (by decide)
        insertionExampleR)).IsTotallyPositive := by
  obtain ⟨hr, hq, hs⟩ := insertionExample_stronglyPositive
  exact isTotallyPositive_insertRowMatrix_of_solution (by decide) (by decide)
    insertionExampleX_isTotallyPositive hr hq hs insertionExample_isRowInsertionSolution

end InsertionExample

/-! ### 2. Insufficiency of the first `n` bordering equations alone (`casteels1.tex:1040–1041`) -/

section Insufficiency

/-- Solving only the first `n` bordering equations with strongly positive vectors `(r, q)` makes
both the top-block and bottom-block borderings totally positive, yet fails in general to make the
full row-inserted matrix totally positive: for `r = ![3, 2, 6]` and `q = ![11, 2/3, 5/3]` on
`insertionExampleX` at `k = 2`, the inserted row `![11, 8, 6]` produces a `3 × 3` minor spanning
`X₁`, the inserted row, and `X₂` with determinant `-1 < 0`. -/
theorem insufficiency_firstBorderingEquations_insertionExampleX :
    let r_bad : Fin 3 → ℝ := ![3, 2, 6]
    let q_bad : Fin 3 → ℝ := ![11, 2 / 3, 5 / 3]
    let x_bad : Fin 3 → ℝ := insertionRowValue insertionExampleX (k := 2) (by decide) r_bad
    let X'_bad : Matrix (Fin 4) (Fin 3) ℝ :=
      insertRowMatrix insertionExampleX 2 (by decide) x_bad
    IsStronglyPositive r_bad ∧
      IsStronglyPositive q_bad ∧
      (∀ j : Fin 3,
        borderingTopEntry (botRowsMatrix insertionExampleX 2 (by decide)) (by decide) r_bad j =
          borderingBotEntry (topRowsMatrix insertionExampleX 2 (by decide)) (by decide) q_bad j) ∧
      x_bad = ![(11 : ℝ), 8, 6] ∧
      (borderBotMatrix (topRowsMatrix insertionExampleX 2 (by decide)) x_bad).IsTotallyPositive ∧
      (borderTopMatrix x_bad (botRowsMatrix insertionExampleX 2 (by decide))).IsTotallyPositive ∧
      (X'_bad.submatrix ![1, 2, 3] id).det = -1 ∧
      ¬ X'_bad.IsTotallyPositive := by
  intro r_bad q_bad x_bad X'_bad
  have hr : IsStronglyPositive r_bad := fun j ↦ by fin_cases j <;> simp [r_bad]
  have hq : IsStronglyPositive q_bad := fun j ↦ by fin_cases j <;> simp [q_bad]
  have htop := borderingTopEntry_botRowsMatrix_insertionExampleX r_bad
  have hbot := borderingBotEntry_topRowsMatrix_insertionExampleX q_bad
  have heq : ∀ j : Fin 3,
      borderingTopEntry (botRowsMatrix insertionExampleX 2 (by decide)) (by decide) r_bad j =
        borderingBotEntry (topRowsMatrix insertionExampleX 2 (by decide)) (by decide)
          q_bad j := by
    intro j
    rcases fin_three_cases j with rfl | rfl | rfl
    · rw [htop.1, hbot.1]; simp [r_bad, q_bad]; norm_num
    · rw [htop.2.1, hbot.2.1]; simp [r_bad, q_bad]; norm_num
    · rw [htop.2.2, hbot.2.2]; simp [r_bad, q_bad]; norm_num
  have hx_def : x_bad =
      borderingTopEntry (botRowsMatrix insertionExampleX 2 (by decide)) (by decide) r_bad :=
    funext (insertionRowValue_def insertionExampleX (by decide) r_bad)
  have hx : x_bad = ![(11 : ℝ), 8, 6] := by
    ext j
    rw [hx_def]
    rcases fin_three_cases j with rfl | rfl | rfl
    · rw [htop.1]; simp [r_bad]; norm_num
    · rw [htop.2.1]; simp [r_bad]; norm_num
    · rw [htop.2.2]; simp [r_bad]
  have hX₁ : (topRowsMatrix insertionExampleX 2 (by decide)).IsTotallyPositive :=
    topRowsMatrix_isTotallyPositive 2 (by decide) insertionExampleX_isTotallyPositive
  have hX₂ : (botRowsMatrix insertionExampleX 2 (by decide)).IsTotallyPositive :=
    botRowsMatrix_isTotallyPositive 2 (by decide) insertionExampleX_isTotallyPositive
  have htop_tp :
      (borderTopMatrix x_bad
        (botRowsMatrix insertionExampleX 2 (by decide))).IsTotallyPositive := by
    rw [hx_def]
    exact (isTotallyPositive_borderTopMatrix_of_stronglyPositive (by decide) hX₂ hr).1
  have hbot_tp :
      (borderBotMatrix (topRowsMatrix insertionExampleX 2 (by decide))
        x_bad).IsTotallyPositive := by
    have hxb : x_bad =
        borderingBotEntry (topRowsMatrix insertionExampleX 2 (by decide)) (by decide) q_bad :=
      hx_def.trans (funext heq)
    rw [hxb]
    exact (isTotallyPositive_borderBotMatrix_of_stronglyPositive (by decide) hX₁ hq).1
  have hdet : (X'_bad.submatrix ![1, 2, 3] id).det = -1 := by
    rw [Matrix.det_fin_three]
    simp [X'_bad, hx]
    norm_num
  have hmono : StrictMono (![1, 2, 3] : Fin 3 → Fin 4) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hnot_tp : ¬ X'_bad.IsTotallyPositive := by
    intro htp
    have hpos := htp hmono strictMono_id
    linarith [hdet]
  exact ⟨hr, hq, heq, hx, hbot_tp, htop_tp, hdet, hnot_tp⟩

end Insufficiency

/-! ### 3. Compiling real-carrier counterexamples for source discrepancies
(`README.md#formalization-notes`) -/

section ErrataWitnesses

/-- Real-carrier witness for the first bordering equation typo `r_1 + r_2 + r_2 = q_1` vs.
`r_1 + r_2 + r_3 = q_1`: the running solution `(insertionExampleR, insertionExampleQ,
insertionExampleS)` satisfies `isRowInsertionSolution` and `r 0 + r 1 + r 2 = q 0`, whereas
`r 0 + r 1 + r 1 = 5 ≠ 9 = q 0`; more generally, any solution with `r 2 ≠ r 1` violates
`r 0 + r 1 + r 1 = q 0`. -/
theorem erratum_insertionExampleEqn1 :
    isRowInsertionSolution insertionExampleX 2 (by decide) (by decide)
        insertionExampleR insertionExampleQ insertionExampleS ∧
      insertionExampleR 0 + insertionExampleR 1 + insertionExampleR 2 = insertionExampleQ 0 ∧
      insertionExampleR 0 + insertionExampleR 1 + insertionExampleR 1 ≠ insertionExampleQ 0 ∧
      ∀ r q s : Fin 3 → ℝ,
        isRowInsertionSolution insertionExampleX 2 (by decide) (by decide) r q s →
        r 2 ≠ r 1 → r 0 + r 1 + r 1 ≠ q 0 := by
  refine ⟨insertionExample_isRowInsertionSolution, by simp; norm_num, by simp; norm_num, ?_⟩
  intro r q s hsol hne hbad
  have h0 := ((isRowInsertionSolution_iff insertionExampleX 2 (by decide) (by decide) r q s).mp
    hsol).1 0
  rw [(borderingTopEntry_botRowsMatrix_insertionExampleX r).1,
    (borderingBotEntry_topRowsMatrix_insertionExampleX q).1] at h0
  exact hne (by linarith)

/-- Real-carrier 3-turn walk witness for the turn-weight subscript typo `t_{i_3 j_3}` vs.
`t_{i_2 j_2}`: the walk `.row 0 → (0, 2) → (0, 1) → (1, 1) → (1, 0) → .col 0` in
`gammaDigraph 2 3` has 3-element turn sequence `[(0, 1, true), (1, 1, false), (1, 0, true)]`
(`i = 0, j₁ = 1, i₂ = 1, j₂ = 0`, so `i₃` is out of bounds) and weight
`T 0 1 * (T 1 1)⁻¹ * T 1 0` on `T = [[2, 3, 5], [7, 11, 13]]`. -/
theorem erratum_turnWeight_secondGammaTurn_subscript :
    let T : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 2 | 0, 1 => 3 | 0, _ => 5
      | _, 0 => 7 | _, 1 => 11 | _, _ => 13
    let e₁ : (gammaDigraph 2 3).AdjHom (.row 0) (.grid 0 2) := ⟨⟨rfl, rfl⟩⟩
    let e₂ : (gammaDigraph 2 3).AdjHom (.grid 0 2) (.grid 0 1) := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let e₃ : (gammaDigraph 2 3).AdjHom (.grid 0 1) (.grid 1 1) := ⟨Or.inr ⟨rfl, rfl⟩⟩
    let e₄ : (gammaDigraph 2 3).AdjHom (.grid 1 1) (.grid 1 0) := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let e₅ : (gammaDigraph 2 3).AdjHom (.grid 1 0) (.col 0) := ⟨⟨rfl, rfl⟩⟩
    let p : TauCeti.ArrowWalk (gammaDigraph 2 3).AdjHom (.row 0) (.col 0) :=
      (((((TauCeti.ArrowWalk.nil (GammaVertex.row 0)).cons e₁).cons e₂).cons e₃).cons e₄).cons e₅
    IsPositiveMatrix T ∧
      gammaPathTurnSeq p = [(0, 1, true), (1, 1, false), (1, 0, true)] ∧
      (gammaPathTurnSeq p).length = 3 ∧
      TauCeti.pathWeight (gammaEdgeWeight T) p = T 0 1 * (T 1 1)⁻¹ * T 1 0 ∧
      TauCeti.pathWeight (gammaEdgeWeight T) p ≠ T 0 1 * (T 1 1)⁻¹ * T 1 1 := by
  intro T e₁ e₂ e₃ e₄ e₅ p
  have hT : IsPositiveMatrix T := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [T]
  have hseq : gammaPathTurnSeq p = [(0, 1, true), (1, 1, false), (1, 0, true)] := by decide
  have hwt : TauCeti.pathWeight (gammaEdgeWeight T) p = T 0 1 * (T 1 1)⁻¹ * T 1 0 := by
    rw [gammaTurnWeightFormula hT p, gammaPathTurnWeight_def, hseq]
    simp
    ring
  refine ⟨hT, hseq, by simp [hseq], hwt, ?_⟩
  rw [hwt]
  simp [T]
  norm_num

/-- Real-carrier 5-turn walk witness in `gammaDigraph 3 3` where `(i₃, j₃)` is in-bounds
(`i = 0, j₁ = 2, i₂ = 1, j₂ = 1, i₃ = 2, j₃ = 0`), showing that the third turn-weight factor uses
the second $\Gamma$-turn `T 1 1 = T i₂ j₂` rather than `T 2 0 = T i₃ j₃`. -/
theorem erratum_turnWeight_fiveTurn_secondGammaTurn :
    let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 2 | 0, 1 => 3 | 0, _ => 5
      | 1, 0 => 7 | 1, 1 => 11 | 1, _ => 13
      | _, 0 => 17 | _, 1 => 19 | _, _ => 23
    let e₁ : (gammaDigraph 3 3).AdjHom (.row 0) (.grid 0 2) := ⟨⟨rfl, rfl⟩⟩
    let e₂ : (gammaDigraph 3 3).AdjHom (.grid 0 2) (.grid 1 2) := ⟨Or.inr ⟨rfl, rfl⟩⟩
    let e₃ : (gammaDigraph 3 3).AdjHom (.grid 1 2) (.grid 1 1) := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let e₄ : (gammaDigraph 3 3).AdjHom (.grid 1 1) (.grid 2 1) := ⟨Or.inr ⟨rfl, rfl⟩⟩
    let e₅ : (gammaDigraph 3 3).AdjHom (.grid 2 1) (.grid 2 0) := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let e₆ : (gammaDigraph 3 3).AdjHom (.grid 2 0) (.col 0) := ⟨⟨rfl, rfl⟩⟩
    let p : TauCeti.ArrowWalk (gammaDigraph 3 3).AdjHom (.row 0) (.col 0) :=
      ((((((TauCeti.ArrowWalk.nil (GammaVertex.row 0)).cons e₁).cons e₂).cons e₃).cons
        e₄).cons e₅).cons e₆
    IsPositiveMatrix T ∧
      gammaPathTurnSeq p =
        [(0, 2, true), (1, 2, false), (1, 1, true), (2, 1, false), (2, 0, true)] ∧
      TauCeti.pathWeight (gammaEdgeWeight T) p =
        T 0 2 * (T 1 2)⁻¹ * T 1 1 * (T 2 1)⁻¹ * T 2 0 ∧
      TauCeti.pathWeight (gammaEdgeWeight T) p ≠
        T 0 2 * (T 1 2)⁻¹ * T 2 0 * (T 2 1)⁻¹ * T 2 0 := by
  intro T e₁ e₂ e₃ e₄ e₅ e₆ p
  have hT : IsPositiveMatrix T := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [T]
  have hseq : gammaPathTurnSeq p =
      [(0, 2, true), (1, 2, false), (1, 1, true), (2, 1, false), (2, 0, true)] := by decide
  have hwt : TauCeti.pathWeight (gammaEdgeWeight T) p =
      T 0 2 * (T 1 2)⁻¹ * T 1 1 * (T 2 1)⁻¹ * T 2 0 := by
    rw [gammaTurnWeightFormula hT p, gammaPathTurnWeight_def, hseq]
    simp
    ring
  refine ⟨hT, hseq, hwt, ?_⟩
  rw [hwt]
  simp [T]

/-- Real-carrier 3-turn walk witness in `lDigraph 2 3` for the $\reflectbox{L}$-turn-weight
subscript typo `t_{i_3 j_3}` vs. `t_{i_2 j_2}`: the walk
`.row 1 → (1, 0) → (1, 1) → (0, 1) → (0, 2) → .col 2` has 3-element turn sequence
`[(1, 1, true), (0, 1, false), (0, 2, true)]` (`i = 1, j₁ = 1, i₂ = 0, j₂ = 2`) and weight
`T 1 1 * (T 0 1)⁻¹ * T 0 2` on `T = [[2, 3, 5], [7, 11, 13]]`. -/
theorem erratum_lTurnWeight_secondLTurn_subscript :
    let T : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 2 | 0, 1 => 3 | 0, _ => 5
      | _, 0 => 7 | _, 1 => 11 | _, _ => 13
    let e₁ : (lDigraph 2 3).AdjHom (.row 1) (.grid 1 0) := ⟨⟨rfl, rfl⟩⟩
    let e₂ : (lDigraph 2 3).AdjHom (.grid 1 0) (.grid 1 1) := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let e₃ : (lDigraph 2 3).AdjHom (.grid 1 1) (.grid 0 1) := ⟨Or.inr ⟨rfl, rfl⟩⟩
    let e₄ : (lDigraph 2 3).AdjHom (.grid 0 1) (.grid 0 2) := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let e₅ : (lDigraph 2 3).AdjHom (.grid 0 2) (.col 2) := ⟨⟨rfl, rfl⟩⟩
    let p : TauCeti.ArrowWalk (lDigraph 2 3).AdjHom (.row 1) (.col 2) :=
      (((((TauCeti.ArrowWalk.nil (LVertex.row 1)).cons e₁).cons e₂).cons e₃).cons e₄).cons e₅
    IsPositiveMatrix T ∧
      lPathTurnSeq p = [(1, 1, true), (0, 1, false), (0, 2, true)] ∧
      (lPathTurnSeq p).length = 3 ∧
      TauCeti.pathWeight (lEdgeWeight T) p = T 1 1 * (T 0 1)⁻¹ * T 0 2 ∧
      TauCeti.pathWeight (lEdgeWeight T) p ≠ T 1 1 * (T 0 1)⁻¹ * T 0 1 := by
  intro T e₁ e₂ e₃ e₄ e₅ p
  have hT : IsPositiveMatrix T := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [T]
  have hseq : lPathTurnSeq p = [(1, 1, true), (0, 1, false), (0, 2, true)] := by decide
  have hwt : TauCeti.pathWeight (lEdgeWeight T) p = T 1 1 * (T 0 1)⁻¹ * T 0 2 := by
    rw [lTurnWeightFormula hT p, lPathTurnWeight_def, hseq]
    simp
    ring
  refine ⟨hT, hseq, by simp [hseq], hwt, ?_⟩
  rw [hwt]
  simp [T]
  norm_num

/-- Real-carrier witness on `example1X` for the $\reflectbox{L}$-Cauchon ordering typo
(`\prec` vs. `\prec_0`) and the intermediate matrix superscript `X^{(1,2)}` vs. `X^{(2,2)}`:
(1) under reverse-lexicographic `Matrix.cauchonRevIdx`, `(1, 2)` has index `0`, so
`Matrix.cauchonRevIdx i j < Matrix.cauchonRevIdx 1 2` is empty;
(2) under componentwise strict inequality, `(0, 0) < (1, 2)` holds while `(1, 0) < (1, 2)` fails,
whereas `lCauchonIdx (1 : Fin 2) (0 : Fin 3) < lCauchonIdx (1 : Fin 2) (2 : Fin 3)`, and stopping
at step 2 skips pivot `(0, 1)` (`lCauchonAt example1X 2 ≠ lCauchonOutput example1X`);
(3) in 0-indexed coordinates, `lCauchonMatrix example1X 0 1 = lCauchonMatrix example1X 1 0` has
bottom-right entry `7 / 8`, whereas `lCauchonMatrix example1X 1 1 = lCauchonOutput example1X` has
bottom-right entry `6 / 7`. -/
theorem erratum_lCauchon_order_and_stepLabel :
    (∀ (i : Fin 2) (j : Fin 3),
      ¬ Matrix.cauchonRevIdx i j < Matrix.cauchonRevIdx (1 : Fin 2) (2 : Fin 3)) ∧
    (((0 : Fin 2) < 1 ∧ (0 : Fin 3) < 2) ∧ ¬ ((1 : Fin 2) < 1 ∧ (0 : Fin 3) < 2)) ∧
    lCauchonIdx (1 : Fin 2) (0 : Fin 3) < lCauchonIdx (1 : Fin 2) (2 : Fin 3) ∧
    lCauchonAt example1X 2 ≠ lCauchonOutput example1X ∧
    lCauchonMatrix example1X 0 1 = lCauchonMatrix example1X 1 0 ∧
    lCauchonMatrix example1X 1 1 = lCauchonOutput example1X ∧
    (lCauchonMatrix example1X 0 1 1 2 = 7 / 8 ∧
      lCauchonMatrix example1X 1 1 1 2 = 6 / 7) := by
  have hrev : ∀ (i : Fin 2) (j : Fin 3),
      ¬ Matrix.cauchonRevIdx i j < Matrix.cauchonRevIdx (1 : Fin 2) (2 : Fin 3) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hstep2 : lCauchonAt example1X 2 = lCauchonAt example1X 1 := by
    rw [lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_row_eq_last (by decide)]
  have h01_val : lCauchonMatrix example1X 0 1 1 2 = 7 / 8 := by
    rw [lCauchonMatrix_def, show lCauchonIdx (0 : Fin 2) (1 : Fin 3) = 2 from rfl, hstep2,
      lCauchonAt_example1X_step1]
    simp
  have h11_eq : lCauchonMatrix example1X 1 1 = lCauchonOutput example1X := by
    rw [lCauchonMatrix_def, show lCauchonIdx (1 : Fin 2) (1 : Fin 3) = 3 from rfl]
    conv_rhs =>
      rw [lCauchonOutput_def, show (2 * 3 : ℕ) = 5 + 1 from rfl,
        lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_row_eq_last (by decide),
        lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_col_eq_last _ (by decide),
        lCauchonAt_succ_of_lt example1X (by decide), lCauchonStep_of_row_eq_last (by decide)]
  have h11_val : lCauchonMatrix example1X 1 1 1 2 = 6 / 7 := by
    rw [h11_eq, lCauchonOutput_example1X]
    simp
  have hne : lCauchonAt example1X 2 ≠ lCauchonOutput example1X := by
    intro heq
    have hv := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 1 2) heq
    rw [hstep2, lCauchonAt_example1X_step1, lCauchonOutput_example1X] at hv
    simp at hv
    norm_num at hv
  have hmat_eq : lCauchonMatrix example1X 0 1 = lCauchonMatrix example1X 1 0 := by
    rw [lCauchonMatrix_def, lCauchonMatrix_def,
      show lCauchonIdx (0 : Fin 2) (1 : Fin 3) = 2 from rfl,
      show lCauchonIdx (1 : Fin 2) (0 : Fin 3) = 1 from rfl, hstep2]
  exact ⟨hrev, by decide, by decide, hne, hmat_eq, h11_eq, h01_val, h11_val⟩

end ErrataWitnesses

end Papers.arxiv_2109_06369

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15126.PlanarNonTensorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Non-Tensorial Prolongation Relations and Vessiot Structure Equations

This module continues the formalization of Section 2 (Example 2.2) of J.-F. Pommaret, *How Many
Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **Six prolongation relations, $6 \times 6$ matrix, and rational recovery**: the coefficient
   matrix `ex22ProlongMatrix` with exact determinant $-(\omega^3)^2 (1 - \omega^1 \omega^2)$
   (and a counterexample `det_ex22ProlongMatrix_ne_unsquared` showing both the value and absolute
   value differ from the un-squared expression in the source remark), the predicate
   `Ex22ProlongRelations`, and rational recovery of $(\omega^4, \dots, \omega^9)$.
2. **Prolonged Medolaghi operators, differential elimination, and linear Jacobi condition**: the
   prolonged operators `ex22Omega4`–`ex22Omega8` (with `ex22Omega4_parenthesis_counterexample`
   for the factor-of-$2$ misprint in $\Omega^4$), exact differential elimination of second-order
   terms, the zero-order Vessiot quotient equations, constancy on connected open domains, and
   the linear Jacobi condition $c' = c''$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_15126

open scoped Topology
open Set Filter

/-! ## Section 1: Six Prolongation Relations, $6 \times 6$ Matrix, and Rational Formulas -/

/-- The $6 \times 6$ coefficient matrix of the linear prolongation relations in
`(ω⁴, ω⁵, ω⁶, ω⁷, ω⁸, ω⁹)`:
1. `ω¹ ω⁴ - ω⁵ = -∂₁ ω¹`
2. `ω¹ ω⁵ - ω⁶ = -∂₂ ω¹`
3. `ω² ω⁸ - ω⁹ = -∂₁ ω²`
4. `ω² ω⁷ - ω⁸ = -∂₂ ω²`
5. `-ω³ ω⁴ - ω³ ω⁸ = -∂₁ ω³`
6. `-ω³ ω⁵ - ω³ ω⁷ = -∂₂ ω³`. -/
def ex22ProlongMatrix (w1 w2 w3 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => w1
    | 0, 1 => -1
    | 1, 1 => w1
    | 1, 2 => -1
    | 2, 4 => w2
    | 2, 5 => -1
    | 3, 3 => w2
    | 3, 4 => -1
    | 4, 0 => -w3
    | 4, 4 => -w3
    | 5, 1 => -w3
    | 5, 3 => -w3
    | _, _ => 0

/-- Definitional unfolding of `ex22ProlongMatrix`. -/
theorem ex22ProlongMatrix_def (w1 w2 w3 : ℝ) :
    ex22ProlongMatrix w1 w2 w3 =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => w1
        | 0, 1 => -1
        | 1, 1 => w1
        | 1, 2 => -1
        | 2, 4 => w2
        | 2, 5 => -1
        | 3, 3 => w2
        | 3, 4 => -1
        | 4, 0 => -w3
        | 4, 4 => -w3
        | 5, 1 => -w3
        | 5, 3 => -w3
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `ex22ProlongMatrix`. -/
@[simp, grind =] theorem ex22ProlongMatrix_apply (w1 w2 w3 : ℝ) (i j : Fin 6) :
    ex22ProlongMatrix w1 w2 w3 i j =
      match i, j with
      | 0, 0 => w1
      | 0, 1 => -1
      | 1, 1 => w1
      | 1, 2 => -1
      | 2, 4 => w2
      | 2, 5 => -1
      | 3, 3 => w2
      | 3, 4 => -1
      | 4, 0 => -w3
      | 4, 4 => -w3
      | 5, 1 => -w3
      | 5, 3 => -w3
      | _, _ => 0 := by rfl

/-- Exact determinant of the $6 \times 6$ prolongation matrix:
`det (ex22ProlongMatrix w1 w2 w3) = -(w3 ^ 2 * (1 - w1 * w2))`. -/
theorem det_ex22ProlongMatrix (w1 w2 w3 : ℝ) :
    Matrix.det (ex22ProlongMatrix w1 w2 w3) = -(w3 ^ 2 * (1 - w1 * w2)) := by
  have hcol2 : Matrix.det (ex22ProlongMatrix w1 w2 w3) =
      Matrix.det ((ex22ProlongMatrix w1 w2 w3).submatrix
        (Fin.succAbove (1 : Fin 6)) (Fin.succAbove (2 : Fin 6))) := by
    rw [Matrix.det_succ_column (ex22ProlongMatrix w1 w2 w3) 2, Fin.sum_univ_six]
    simp only [ex22ProlongMatrix_apply, mul_zero, zero_mul, add_zero, zero_add]
    norm_num
  set M5 : Matrix (Fin 5) (Fin 5) ℝ :=
    (ex22ProlongMatrix w1 w2 w3).submatrix (Fin.succAbove 1) (Fin.succAbove 2)
  have hM5_col4 : ∀ i : Fin 5, M5 i 4 = if i = 1 then -1 else 0 := by
    intro i; fin_cases i <;> rfl
  have hcol4 : M5.det = (M5.submatrix (Fin.succAbove 1) (Fin.succAbove 4)).det := by
    rw [Matrix.det_succ_column M5 4, Fin.sum_univ_five]
    simp only [hM5_col4]
    norm_num
  set M4 : Matrix (Fin 4) (Fin 4) ℝ := M5.submatrix (Fin.succAbove 1) (Fin.succAbove 4)
  have hM4_row0 : ∀ j : Fin 4, M4 0 j = if j = 0 then w1 else if j = 1 then -1 else 0 := by
    intro j; fin_cases j <;> rfl
  have hM4_det : M4.det =
      w1 * (M4.submatrix Fin.succ (Fin.succAbove 0)).det +
      (M4.submatrix Fin.succ (Fin.succAbove 1)).det := by
    rw [Matrix.det_succ_row_zero M4, Fin.sum_univ_four]
    simp only [hM4_row0]
    norm_num
  have h3a : (M4.submatrix Fin.succ (Fin.succAbove 0)).det = w2 * w3 ^ 2 := by
    have hmat : M4.submatrix Fin.succ (Fin.succAbove 0) =
        Matrix.of ![![0, w2, -1], ![0, 0, -w3], ![-w3, -w3, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hmat, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h3b : (M4.submatrix Fin.succ (Fin.succAbove 1)).det = -w3 ^ 2 := by
    have hmat : M4.submatrix Fin.succ (Fin.succAbove 1) =
        Matrix.of ![![0, w2, -1], ![-w3, 0, -w3], ![0, -w3, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hmat, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hcol2, hcol4, hM4_det, h3a, h3b]
  ring

/-- Counterexample demonstrating that the literal $6 \times 6$ determinant at `(w1, w2, w3) =
(0, 0, 2)` is `-4` (with absolute value `4 ≠ 2 = |w3 * (1 - w1 * w2)|`), showing the missing
square on `w3` in the source remark is not merely a row/column ordering sign convention
(both expressions have the same vanishing locus `w3 * (1 - w1 * w2) = 0`). -/
theorem det_ex22ProlongMatrix_ne_unsquared :
    Matrix.det (ex22ProlongMatrix 0 0 2) = -4 ∧
    Matrix.det (ex22ProlongMatrix 0 0 2) ≠ (2 : ℝ) * (1 - 0 * 0) ∧
    |Matrix.det (ex22ProlongMatrix 0 0 2)| = 4 ∧
    |Matrix.det (ex22ProlongMatrix 0 0 2)| ≠ |(2 : ℝ) * (1 - 0 * 0)| := by
  rw [det_ex22ProlongMatrix]
  norm_num

/-- The six first-order prolongation relations relating `∂ω¹, ∂ω², ∂ω³` to `ω⁴, …, ω⁹` at `x`. -/
def Ex22ProlongRelations (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) : Prop :=
  partial2 0 ω₁ x - ω₅ x + ω₁ x * ω₄ x = 0 ∧
  partial2 1 ω₁ x - ω₆ x + ω₁ x * ω₅ x = 0 ∧
  partial2 0 ω₂ x - ω₉ x + ω₂ x * ω₈ x = 0 ∧
  partial2 1 ω₂ x - ω₈ x + ω₂ x * ω₇ x = 0 ∧
  partial2 0 ω₃ x - ω₃ x * (ω₄ x + ω₈ x) = 0 ∧
  partial2 1 ω₃ x - ω₃ x * (ω₅ x + ω₇ x) = 0

/-- Definitional unfolding of `Ex22ProlongRelations`. -/
theorem ex22ProlongRelations_iff (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) :
    Ex22ProlongRelations ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ x ↔
      partial2 0 ω₁ x - ω₅ x + ω₁ x * ω₄ x = 0 ∧
      partial2 1 ω₁ x - ω₆ x + ω₁ x * ω₅ x = 0 ∧
      partial2 0 ω₂ x - ω₉ x + ω₂ x * ω₈ x = 0 ∧
      partial2 1 ω₂ x - ω₈ x + ω₂ x * ω₇ x = 0 ∧
      partial2 0 ω₃ x - ω₃ x * (ω₄ x + ω₈ x) = 0 ∧
      partial2 1 ω₃ x - ω₃ x * (ω₅ x + ω₇ x) = 0 := by rfl

/-- Matrix-vector equivalence for the six prolongation relations: applying `ex22ProlongMatrix`
to `![ω₄ x, ω₅ x, ω₆ x, ω₇ x, ω₈ x, ω₉ x]` yields
`![-∂₁ω¹, -∂₂ω¹, -∂₁ω², -∂₂ω², -∂₁ω³, -∂₂ω³]` iff `Ex22ProlongRelations` holds at `x`. -/
theorem ex22ProlongMatrix_mulVec_eq_iff (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) :
    (ex22ProlongMatrix (ω₁ x) (ω₂ x) (ω₃ x)).mulVec
        ![ω₄ x, ω₅ x, ω₆ x, ω₇ x, ω₈ x, ω₉ x] =
      ![-partial2 0 ω₁ x, -partial2 1 ω₁ x, -partial2 0 ω₂ x, -partial2 1 ω₂ x,
        -partial2 0 ω₃ x, -partial2 1 ω₃ x] ↔
      Ex22ProlongRelations ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ x := by
  rw [ex22ProlongRelations_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := congrFun h 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, -partial2_apply] at h0; linarith
    · have h1 := congrFun h 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, -partial2_apply] at h1; linarith
    · have h2 := congrFun h 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, -partial2_apply] at h2; linarith
    · have h3 := congrFun h 3
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, -partial2_apply] at h3; linarith
    · have h4 := congrFun h 4
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, -partial2_apply] at h4; linarith
    · have h5 := congrFun h 5
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, -partial2_apply] at h5; linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, -partial2_apply] <;> linarith

/-- Exact rational elimination formula for `ω⁴` from the six prolongation relations:
`ω³ ∂₂ ω² - ∂₁ ω³ + ω² ∂₂ ω³ - ω² ω³ ∂₁ ω¹ + ω³ (1 - ω¹ ω²) ω⁴ = 0`. -/
theorem ex22_rational_omega4 {ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → ℝ} (h : Ex22ProlongRelations ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ x) :
    ω₃ x * partial2 1 ω₂ x - partial2 0 ω₃ x + ω₂ x * partial2 1 ω₃ x -
      ω₂ x * ω₃ x * partial2 0 ω₁ x + ω₃ x * (1 - ω₁ x * ω₂ x) * ω₄ x = 0 := by
  obtain ⟨h1, _, _, h4, h5, h6⟩ := (ex22ProlongRelations_iff ..).mp h
  linear_combination -ω₂ x * ω₃ x * h1 + ω₃ x * h4 - h5 + ω₂ x * h6

/-- Rational recovery of `(ω⁴, …, ω⁹)` whenever `ω³ (1 - ω¹ ω²) ≠ 0`: all six prolonged
components are uniquely determined as rational functions of `(ω¹, ω², ω³)` and their first
partials. -/
theorem ex22_prolong_unique {ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → ℝ} (h : Ex22ProlongRelations ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ x)
    (hD : ω₃ x * (1 - ω₁ x * ω₂ x) ≠ 0) :
    ω₄ x = (partial2 0 ω₃ x - ω₃ x * partial2 1 ω₂ x - ω₂ x * partial2 1 ω₃ x +
        ω₂ x * ω₃ x * partial2 0 ω₁ x) / (ω₃ x * (1 - ω₁ x * ω₂ x)) ∧
    ω₅ x = partial2 0 ω₁ x + ω₁ x * ω₄ x ∧
    ω₆ x = partial2 1 ω₁ x + ω₁ x * ω₅ x ∧
    ω₈ x = partial2 0 ω₃ x / ω₃ x - ω₄ x ∧
    ω₇ x = partial2 1 ω₃ x / ω₃ x - ω₅ x ∧
    ω₉ x = partial2 0 ω₂ x + ω₂ x * ω₈ x := by
  have h3 : ω₃ x ≠ 0 := left_ne_zero_of_mul hD
  have hrat := ex22_rational_omega4 h
  obtain ⟨h1, h2, h3r, _, h5, h6⟩ := (ex22ProlongRelations_iff ..).mp h
  refine ⟨?_, by linarith, by linarith, ?_, ?_, by linarith⟩
  · exact eq_div_of_mul_eq hD (by linear_combination hrat)
  · field_simp [h3]; linarith
  · field_simp [h3]; linarith

/-! ## Section 2: Prolonged Medolaghi Equations, Elimination, and Linear Jacobi Condition -/

/-- Prolonged Medolaghi operator `Ω⁴` (exact Lie derivative of `ω⁴`):
`ξ¹₁₁ + ω¹ ξ²₁₁ + ω⁴ ξ¹₁ + (2 ω⁵ - ω¹ ω⁴) ξ²₁ + ξʳ ∂ᵣ ω⁴`. -/
noncomputable def ex22Omega4 (ω₁ ω₄ ω₅ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (partial2 0 (fun z ↦ ξ z 0)) x +
    ω₁ x * partial2 0 (partial2 0 (fun z ↦ ξ z 1)) x +
    ω₄ x * partial2 0 (fun z ↦ ξ z 0) x +
    (2 * ω₅ x - ω₁ x * ω₄ x) * partial2 0 (fun z ↦ ξ z 1) x +
    ξ x 0 * partial2 0 ω₄ x + ξ x 1 * partial2 1 ω₄ x

/-- Prolonged Medolaghi operator `Ω⁵` (exact Lie derivative of `ω⁵`):
`ξ¹₁₂ + ω¹ ξ²₁₂ + ω⁴ ξ¹₂ + (ω⁶ - ω¹ ω⁵) ξ²₁ + ω⁵ ξ²₂ + ξʳ ∂ᵣ ω⁵`. -/
noncomputable def ex22Omega5 (ω₁ ω₄ ω₅ ω₆ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (partial2 0 (fun z ↦ ξ z 0)) x +
    ω₁ x * partial2 1 (partial2 0 (fun z ↦ ξ z 1)) x +
    ω₄ x * partial2 1 (fun z ↦ ξ z 0) x +
    (ω₆ x - ω₁ x * ω₅ x) * partial2 0 (fun z ↦ ξ z 1) x +
    ω₅ x * partial2 1 (fun z ↦ ξ z 1) x +
    ξ x 0 * partial2 0 ω₅ x + ξ x 1 * partial2 1 ω₅ x

/-- Prolonged Medolaghi operator `Ω⁶` (exact Lie derivative of `ω⁶`):
`ξ¹₂₂ + ω¹ ξ²₂₂ + 2 ω⁶ ξ²₂ + 2 ω⁵ ξ¹₂ - ω⁶ ξ¹₁ - ω¹ ω⁶ ξ²₁ + ξʳ ∂ᵣ ω⁶`. -/
noncomputable def ex22Omega6 (ω₁ ω₅ ω₆ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (partial2 1 (fun z ↦ ξ z 0)) x +
    ω₁ x * partial2 1 (partial2 1 (fun z ↦ ξ z 1)) x +
    2 * ω₆ x * partial2 1 (fun z ↦ ξ z 1) x +
    2 * ω₅ x * partial2 1 (fun z ↦ ξ z 0) x -
    ω₆ x * partial2 0 (fun z ↦ ξ z 0) x -
    ω₁ x * ω₆ x * partial2 0 (fun z ↦ ξ z 1) x +
    ξ x 0 * partial2 0 ω₆ x + ξ x 1 * partial2 1 ω₆ x

/-- Prolonged Medolaghi operator `Ω⁷` (exact Lie derivative of `ω⁷`, symmetric to `Ω⁴`):
`ξ²₂₂ + ω² ξ¹₂₂ + ω⁷ ξ²₂ + (2 ω⁸ - ω² ω⁷) ξ¹₂ + ξʳ ∂ᵣ ω⁷`. -/
noncomputable def ex22Omega7 (ω₂ ω₇ ω₈ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (partial2 1 (fun z ↦ ξ z 1)) x +
    ω₂ x * partial2 1 (partial2 1 (fun z ↦ ξ z 0)) x +
    ω₇ x * partial2 1 (fun z ↦ ξ z 1) x +
    (2 * ω₈ x - ω₂ x * ω₇ x) * partial2 1 (fun z ↦ ξ z 0) x +
    ξ x 0 * partial2 0 ω₇ x + ξ x 1 * partial2 1 ω₇ x

/-- Prolonged Medolaghi operator `Ω⁸` (exact Lie derivative of `ω⁸`, symmetric to `Ω⁵`):
`ξ²₁₂ + ω² ξ¹₁₂ + ω⁷ ξ²₁ + (ω⁹ - ω² ω⁸) ξ¹₂ + ω⁸ ξ¹₁ + ξʳ ∂ᵣ ω⁸`. -/
noncomputable def ex22Omega8 (ω₂ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (partial2 1 (fun z ↦ ξ z 1)) x +
    ω₂ x * partial2 0 (partial2 1 (fun z ↦ ξ z 0)) x +
    ω₇ x * partial2 0 (fun z ↦ ξ z 1) x +
    (ω₉ x - ω₂ x * ω₈ x) * partial2 1 (fun z ↦ ξ z 0) x +
    ω₈ x * partial2 0 (fun z ↦ ξ z 0) x +
    ξ x 0 * partial2 0 ω₈ x + ξ x 1 * partial2 1 ω₈ x

/-- Pointwise evaluation of `ex22Omega4`. -/
@[simp, grind =] theorem ex22Omega4_apply (ω₁ ω₄ ω₅ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega4 ω₁ ω₄ ω₅ ξ x =
      partial2 0 (partial2 0 (fun z ↦ ξ z 0)) x +
        ω₁ x * partial2 0 (partial2 0 (fun z ↦ ξ z 1)) x +
        ω₄ x * partial2 0 (fun z ↦ ξ z 0) x +
        (2 * ω₅ x - ω₁ x * ω₄ x) * partial2 0 (fun z ↦ ξ z 1) x +
        ξ x 0 * partial2 0 ω₄ x + ξ x 1 * partial2 1 ω₄ x := by rfl

/-- Pointwise evaluation of `ex22Omega5`. -/
@[simp, grind =] theorem ex22Omega5_apply (ω₁ ω₄ ω₅ ω₆ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega5 ω₁ ω₄ ω₅ ω₆ ξ x =
      partial2 1 (partial2 0 (fun z ↦ ξ z 0)) x +
        ω₁ x * partial2 1 (partial2 0 (fun z ↦ ξ z 1)) x +
        ω₄ x * partial2 1 (fun z ↦ ξ z 0) x +
        (ω₆ x - ω₁ x * ω₅ x) * partial2 0 (fun z ↦ ξ z 1) x +
        ω₅ x * partial2 1 (fun z ↦ ξ z 1) x +
        ξ x 0 * partial2 0 ω₅ x + ξ x 1 * partial2 1 ω₅ x := by rfl

/-- Pointwise evaluation of `ex22Omega6`. -/
@[simp, grind =] theorem ex22Omega6_apply (ω₁ ω₅ ω₆ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega6 ω₁ ω₅ ω₆ ξ x =
      partial2 1 (partial2 1 (fun z ↦ ξ z 0)) x +
        ω₁ x * partial2 1 (partial2 1 (fun z ↦ ξ z 1)) x +
        2 * ω₆ x * partial2 1 (fun z ↦ ξ z 1) x +
        2 * ω₅ x * partial2 1 (fun z ↦ ξ z 0) x -
        ω₆ x * partial2 0 (fun z ↦ ξ z 0) x -
        ω₁ x * ω₆ x * partial2 0 (fun z ↦ ξ z 1) x +
        ξ x 0 * partial2 0 ω₆ x + ξ x 1 * partial2 1 ω₆ x := by rfl

/-- Pointwise evaluation of `ex22Omega7`. -/
@[simp, grind =] theorem ex22Omega7_apply (ω₂ ω₇ ω₈ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega7 ω₂ ω₇ ω₈ ξ x =
      partial2 1 (partial2 1 (fun z ↦ ξ z 1)) x +
        ω₂ x * partial2 1 (partial2 1 (fun z ↦ ξ z 0)) x +
        ω₇ x * partial2 1 (fun z ↦ ξ z 1) x +
        (2 * ω₈ x - ω₂ x * ω₇ x) * partial2 1 (fun z ↦ ξ z 0) x +
        ξ x 0 * partial2 0 ω₇ x + ξ x 1 * partial2 1 ω₇ x := by rfl

/-- Pointwise evaluation of `ex22Omega8`. -/
@[simp, grind =] theorem ex22Omega8_apply (ω₂ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega8 ω₂ ω₇ ω₈ ω₉ ξ x =
      partial2 0 (partial2 1 (fun z ↦ ξ z 1)) x +
        ω₂ x * partial2 0 (partial2 1 (fun z ↦ ξ z 0)) x +
        ω₇ x * partial2 0 (fun z ↦ ξ z 1) x +
        (ω₉ x - ω₂ x * ω₈ x) * partial2 1 (fun z ↦ ξ z 0) x +
        ω₈ x * partial2 0 (fun z ↦ ξ z 0) x +
        ξ x 0 * partial2 0 ω₈ x + ξ x 1 * partial2 1 ω₈ x := by rfl

/-- Counterexample showing that replacing `(2 ω⁵ - ω¹ ω⁴) ξ²₁` in `ex22Omega4` by the
parenthesized literal `2 (ω⁵ - ω¹ ω⁴) ξ²₁` breaks the exact elimination identity
`∂₂ Ω⁴ - ∂₁ Ω⁵ = (∂₂ ω⁴ - ∂₁ ω⁵)(ξ¹₁ + ξ²₂) + ξʳ ∂ᵣ (∂₂ ω⁴ - ∂₁ ω⁵)`: for constant
`ω¹ = ω⁴ = ω⁵ = ω⁶ = 1` (which satisfies `∂₁ ω¹ - ω⁵ + ω¹ ω⁴ = 0` and
`∂₂ ω¹ - ω⁶ + ω¹ ω⁵ = 0`) and `ξ(x) = (0, x₀ x₁)`, the modified expression gives
`∂₂ Ω⁴_lit - ∂₁ Ω⁵ = -1 ≠ 0`. -/
theorem ex22Omega4_parenthesis_counterexample :
    let ω₁ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let ω₄ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let ω₅ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let ω₆ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![0, z 0 * z 1]
    let Ω4_lit : (Fin 2 → ℝ) → ℝ := fun z ↦
      partial2 0 (partial2 0 (fun w ↦ ξ w 0)) z +
        ω₁ z * partial2 0 (partial2 0 (fun w ↦ ξ w 1)) z +
        ω₄ z * partial2 0 (fun w ↦ ξ w 0) z +
        2 * (ω₅ z - ω₁ z * ω₄ z) * partial2 0 (fun w ↦ ξ w 1) z +
        ξ z 0 * partial2 0 ω₄ z + ξ z 1 * partial2 1 ω₄ z
    (∀ x, partial2 0 ω₁ x - ω₅ x + ω₁ x * ω₄ x = 0 ∧
      partial2 1 ω₁ x - ω₆ x + ω₁ x * ω₅ x = 0) ∧
    partial2 1 Ω4_lit 0 - partial2 0 (ex22Omega5 ω₁ ω₄ ω₅ ω₆ ξ) 0 = -1 := by
  intro ω₁ ω₄ ω₅ ω₆ ξ Ω4_lit
  have hp0 : ∀ z : Fin 2 → ℝ, partial2 0 (fun w ↦ ξ w 0) z = 0 := fun z ↦ by
    change partial2 0 (fun _ ↦ (0 : ℝ)) z = 0; exact partial2_const 0 0 z
  have hp1 : ∀ z : Fin 2 → ℝ, partial2 1 (fun w ↦ ξ w 0) z = 0 := fun z ↦ by
    change partial2 1 (fun _ ↦ (0 : ℝ)) z = 0; exact partial2_const 1 0 z
  have hq0 : ∀ z : Fin 2 → ℝ, partial2 0 (fun w ↦ ξ w 1) z = z 1 := fun z ↦ by
    change partial2 0 (fun w : Fin 2 → ℝ ↦ w 0 * w 1) z = z 1
    have hd0 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ w 0) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ w 1) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    rw [partial2_mul hd0 hd1, partial2_proj, partial2_proj]; simp
  have hq1 : ∀ z : Fin 2 → ℝ, partial2 1 (fun w ↦ ξ w 1) z = z 0 := fun z ↦ by
    change partial2 1 (fun w : Fin 2 → ℝ ↦ w 0 * w 1) z = z 0
    have hd0 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ w 0) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ w 1) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    rw [partial2_mul hd0 hd1, partial2_proj, partial2_proj]; simp
  have hΩ4 : Ω4_lit = fun _ ↦ 0 := by
    funext z
    simp only [Ω4_lit, ω₁, ω₄, ω₅, show partial2 0 (fun w ↦ ξ w 0) = fun _ ↦ 0 from funext hp0,
      show partial2 0 (fun w ↦ ξ w 1) = fun w ↦ w 1 from funext hq0, partial2_const, partial2_proj]
    simp
  have hΩ5 : ex22Omega5 ω₁ ω₄ ω₅ ω₆ ξ = fun z ↦ 1 + z 0 := by
    funext z
    simp only [ex22Omega5_apply, ω₁, ω₄, ω₅, ω₆,
      show partial2 0 (fun w ↦ ξ w 0) = fun _ ↦ 0 from funext hp0,
      show partial2 1 (fun w ↦ ξ w 0) = fun _ ↦ 0 from funext hp1,
      show partial2 0 (fun w ↦ ξ w 1) = fun w ↦ w 1 from funext hq0,
      show partial2 1 (fun w ↦ ξ w 1) = fun w ↦ w 0 from funext hq1,
      partial2_const, partial2_proj]
    norm_num
  refine ⟨fun x ↦ by simp [ω₁, ω₄, ω₅, ω₆], ?_⟩
  rw [hΩ4, hΩ5, partial2_const]
  have hd0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  rw [partial2_add (differentiableAt_const 1) hd0, partial2_const, partial2_proj]
  norm_num

/-- Exact differential elimination identity for `(Ω⁴, Ω⁵)`: when the prolongation relations for
`ω¹` hold in a neighborhood of `x` and `ω, ξ` have the required regularity,
`∂₂ Ω⁴ - ∂₁ Ω⁵ = (∂₂ ω⁴ - ∂₁ ω⁵)(ξ¹₁ + ξ²₂) + ξʳ ∂ᵣ (∂₂ ω⁴ - ∂₁ ω⁵)`. -/
theorem ex22_elim_omega45 {ω₁ ω₄ ω₅ ω₆ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hω1 : ContDiffAt ℝ 2 ω₁ x) (hω4 : ContDiffAt ℝ 2 ω₄ x)
    (hω5 : ContDiffAt ℝ 2 ω₅ x) (hω6 : DifferentiableAt ℝ ω₆ x)
    (hξ0 : ContDiffAt ℝ 3 (fun z ↦ ξ z 0) x) (hξ1 : ContDiffAt ℝ 3 (fun z ↦ ξ z 1) x)
    (hr1 : ∀ᶠ z in 𝓝 x, partial2 0 ω₁ z - ω₅ z + ω₁ z * ω₄ z = 0)
    (hr2 : ∀ᶠ z in 𝓝 x, partial2 1 ω₁ z - ω₆ z + ω₁ z * ω₅ z = 0) :
    partial2 1 (ex22Omega4 ω₁ ω₄ ω₅ ξ) x - partial2 0 (ex22Omega5 ω₁ ω₄ ω₅ ω₆ ξ) x =
      (partial2 1 ω₄ x - partial2 0 ω₅ x) *
        (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
      ξ x 0 * partial2 0 (fun z ↦ partial2 1 ω₄ z - partial2 0 ω₅ z) x +
      ξ x 1 * partial2 1 (fun z ↦ partial2 1 ω₄ z - partial2 0 ω₅ z) x := by
  have hdω1 : DifferentiableAt ℝ ω₁ x := hω1.differentiableAt (by norm_num)
  have hdω4 : DifferentiableAt ℝ ω₄ x := hω4.differentiableAt (by norm_num)
  have hdω5 : DifferentiableAt ℝ ω₅ x := hω5.differentiableAt (by norm_num)
  have hdω4_0 : DifferentiableAt ℝ (partial2 0 ω₄) x := differentiableAt_partial2 hω4
  have hdω4_1 : DifferentiableAt ℝ (partial2 1 ω₄) x := differentiableAt_partial2 hω4
  have hdω5_0 : DifferentiableAt ℝ (partial2 0 ω₅) x := differentiableAt_partial2 hω5
  have hdω5_1 : DifferentiableAt ℝ (partial2 1 ω₅) x := differentiableAt_partial2 hω5
  have hdξ0 : DifferentiableAt ℝ (fun z ↦ ξ z 0) x := hξ0.differentiableAt (by norm_num)
  have hdξ1 : DifferentiableAt ℝ (fun z ↦ ξ z 1) x := hξ1.differentiableAt (by norm_num)
  have hcξ0_0 : ContDiffAt ℝ 2 (partial2 0 (fun z ↦ ξ z 0)) x := contDiffAt_partial2 (n := 2) hξ0
  have hcξ1_0 : ContDiffAt ℝ 2 (partial2 0 (fun z ↦ ξ z 1)) x := contDiffAt_partial2 (n := 2) hξ1
  have hcξ0_1 : ContDiffAt ℝ 2 (partial2 1 (fun z ↦ ξ z 0)) x := contDiffAt_partial2 (n := 2) hξ0
  have hcξ1_1 : ContDiffAt ℝ 2 (partial2 1 (fun z ↦ ξ z 1)) x := contDiffAt_partial2 (n := 2) hξ1
  have hdξ0_0 : DifferentiableAt ℝ (partial2 0 (fun z ↦ ξ z 0)) x :=
    hcξ0_0.differentiableAt (by norm_num)
  have hdξ0_1 : DifferentiableAt ℝ (partial2 1 (fun z ↦ ξ z 0)) x :=
    hcξ0_1.differentiableAt (by norm_num)
  have hdξ1_0 : DifferentiableAt ℝ (partial2 0 (fun z ↦ ξ z 1)) x :=
    hcξ1_0.differentiableAt (by norm_num)
  have hdξ1_1 : DifferentiableAt ℝ (partial2 1 (fun z ↦ ξ z 1)) x :=
    hcξ1_1.differentiableAt (by norm_num)
  have hdξ0_00 : DifferentiableAt ℝ (partial2 0 (partial2 0 (fun z ↦ ξ z 0))) x :=
    differentiableAt_partial2 hcξ0_0
  have hdξ1_00 : DifferentiableAt ℝ (partial2 0 (partial2 0 (fun z ↦ ξ z 1))) x :=
    differentiableAt_partial2 hcξ1_0
  have hdξ0_10 : DifferentiableAt ℝ (partial2 1 (partial2 0 (fun z ↦ ξ z 0))) x :=
    differentiableAt_partial2 hcξ0_0
  have hdξ1_10 : DifferentiableAt ℝ (partial2 1 (partial2 0 (fun z ↦ ξ z 1))) x :=
    differentiableAt_partial2 hcξ1_0
  have h1x : partial2 0 ω₁ x - ω₅ x + ω₁ x * ω₄ x = 0 := hr1.self_of_nhds
  have h2x : partial2 1 ω₁ x - ω₆ x + ω₁ x * ω₅ x = 0 := hr2.self_of_nhds
  have hd_r1 : partial2 1 (partial2 0 ω₁) x - partial2 1 ω₅ x +
      (partial2 1 ω₁ x * ω₄ x + ω₁ x * partial2 1 ω₄ x) = 0 := by
    have h0 := partial2_congr (i := 1) hr1
    rw [partial2_const] at h0
    have ha : DifferentiableAt ℝ (fun z ↦ partial2 0 ω₁ z - ω₅ z) x :=
      (differentiableAt_partial2 hω1).sub hdω5
    have hb : DifferentiableAt ℝ (fun z ↦ ω₁ z * ω₄ z) x := hdω1.mul hdω4
    rw [partial2_add ha hb, partial2_sub (differentiableAt_partial2 hω1) hdω5,
      partial2_mul hdω1 hdω4] at h0
    exact h0
  have hd_r2 : partial2 0 (partial2 1 ω₁) x - partial2 0 ω₆ x +
      (partial2 0 ω₁ x * ω₅ x + ω₁ x * partial2 0 ω₅ x) = 0 := by
    have h0 := partial2_congr (i := 0) hr2
    rw [partial2_const] at h0
    have ha : DifferentiableAt ℝ (fun z ↦ partial2 1 ω₁ z - ω₆ z) x :=
      (differentiableAt_partial2 hω1).sub hω6
    have hb : DifferentiableAt ℝ (fun z ↦ ω₁ z * ω₅ z) x := hdω1.mul hdω5
    rw [partial2_add ha hb, partial2_sub (differentiableAt_partial2 hω1) hω6,
      partial2_mul hdω1 hdω5] at h0
    exact h0
  have hsω1 := partial2_comm hω1
  have hsω4 := partial2_comm hω4
  have hsω5 := partial2_comm hω5
  have hsξ0 := partial2_comm (hξ0.of_le (by norm_num))
  have hsξ1 := partial2_comm (hξ1.of_le (by norm_num))
  have hsξ0_0 := partial2_comm hcξ0_0
  have hsξ1_0 := partial2_comm hcξ1_0
  have hA : partial2 1 (ex22Omega4 ω₁ ω₄ ω₅ ξ) x =
      partial2 1 (partial2 0 (partial2 0 (fun z ↦ ξ z 0))) x +
      (partial2 1 ω₁ x * partial2 0 (partial2 0 (fun z ↦ ξ z 1)) x +
        ω₁ x * partial2 1 (partial2 0 (partial2 0 (fun z ↦ ξ z 1))) x) +
      (partial2 1 ω₄ x * partial2 0 (fun z ↦ ξ z 0) x +
        ω₄ x * partial2 1 (partial2 0 (fun z ↦ ξ z 0)) x) +
      ((2 * partial2 1 ω₅ x - (partial2 1 ω₁ x * ω₄ x + ω₁ x * partial2 1 ω₄ x)) *
          partial2 0 (fun z ↦ ξ z 1) x +
        (2 * ω₅ x - ω₁ x * ω₄ x) * partial2 1 (partial2 0 (fun z ↦ ξ z 1)) x) +
      (partial2 1 (fun z ↦ ξ z 0) x * partial2 0 ω₄ x +
        ξ x 0 * partial2 1 (partial2 0 ω₄) x) +
      (partial2 1 (fun z ↦ ξ z 1) x * partial2 1 ω₄ x +
        ξ x 1 * partial2 1 (partial2 1 ω₄) x) := by
    have h4c : DifferentiableAt ℝ (fun z ↦ 2 * ω₅ z - ω₁ z * ω₄ z) x :=
      (hdω5.const_mul 2).sub (hdω1.mul hdω4)
    have hEq : ex22Omega4 ω₁ ω₄ ω₅ ξ = fun z ↦
        partial2 0 (partial2 0 (fun w ↦ ξ w 0)) z +
          ω₁ z * partial2 0 (partial2 0 (fun w ↦ ξ w 1)) z +
          ω₄ z * partial2 0 (fun w ↦ ξ w 0) z +
          (2 * ω₅ z - ω₁ z * ω₄ z) * partial2 0 (fun w ↦ ξ w 1) z +
          ξ z 0 * partial2 0 ω₄ z + ξ z 1 * partial2 1 ω₄ z := rfl
    rw [hEq]
    repeat rw [partial2_add (by fun_prop) (by fun_prop)]
    rw [partial2_mul hdω1 hdξ1_00, partial2_mul hdω4 hdξ0_0, partial2_mul h4c hdξ1_0,
      partial2_sub (hdω5.const_mul 2) (by fun_prop), partial2_const_mul 2 hdω5,
      partial2_mul hdω1 hdω4, partial2_mul hdξ0 hdω4_0, partial2_mul hdξ1 hdω4_1]
  have hB : partial2 0 (ex22Omega5 ω₁ ω₄ ω₅ ω₆ ξ) x =
      partial2 0 (partial2 1 (partial2 0 (fun z ↦ ξ z 0))) x +
      (partial2 0 ω₁ x * partial2 1 (partial2 0 (fun z ↦ ξ z 1)) x +
        ω₁ x * partial2 0 (partial2 1 (partial2 0 (fun z ↦ ξ z 1))) x) +
      (partial2 0 ω₄ x * partial2 1 (fun z ↦ ξ z 0) x +
        ω₄ x * partial2 0 (partial2 1 (fun z ↦ ξ z 0)) x) +
      ((partial2 0 ω₆ x - (partial2 0 ω₁ x * ω₅ x + ω₁ x * partial2 0 ω₅ x)) *
          partial2 0 (fun z ↦ ξ z 1) x +
        (ω₆ x - ω₁ x * ω₅ x) * partial2 0 (partial2 0 (fun z ↦ ξ z 1)) x) +
      (partial2 0 ω₅ x * partial2 1 (fun z ↦ ξ z 1) x +
        ω₅ x * partial2 0 (partial2 1 (fun z ↦ ξ z 1)) x) +
      (partial2 0 (fun z ↦ ξ z 0) x * partial2 0 ω₅ x +
        ξ x 0 * partial2 0 (partial2 0 ω₅) x) +
      (partial2 0 (fun z ↦ ξ z 1) x * partial2 1 ω₅ x +
        ξ x 1 * partial2 0 (partial2 1 ω₅) x) := by
    have h5c : DifferentiableAt ℝ (fun z ↦ ω₆ z - ω₁ z * ω₅ z) x :=
      hω6.sub (hdω1.mul hdω5)
    have hEq : ex22Omega5 ω₁ ω₄ ω₅ ω₆ ξ = fun z ↦
        partial2 1 (partial2 0 (fun w ↦ ξ w 0)) z +
          ω₁ z * partial2 1 (partial2 0 (fun w ↦ ξ w 1)) z +
          ω₄ z * partial2 1 (fun w ↦ ξ w 0) z +
          (ω₆ z - ω₁ z * ω₅ z) * partial2 0 (fun w ↦ ξ w 1) z +
          ω₅ z * partial2 1 (fun w ↦ ξ w 1) z +
          ξ z 0 * partial2 0 ω₅ z + ξ z 1 * partial2 1 ω₅ z := rfl
    rw [hEq]
    repeat rw [partial2_add (by fun_prop) (by fun_prop)]
    rw [partial2_mul hdω1 hdξ1_10, partial2_mul hdω4 hdξ0_1, partial2_mul h5c hdξ1_0,
      partial2_sub hω6 (by fun_prop), partial2_mul hdω1 hdω5,
      partial2_mul hdω5 hdξ1_1, partial2_mul hdξ0 hdω5_0, partial2_mul hdξ1 hdω5_1]
  rw [hA, hB, partial2_sub hdω4_1 hdω5_0, partial2_sub hdω4_1 hdω5_0]
  linear_combination
    -hsξ0_0 - ω₁ x * hsξ1_0 - ω₄ x * hsξ0 - ω₅ x * hsξ1 +
    partial2 0 (partial2 0 (fun z ↦ ξ z 1)) x * h2x -
    partial2 1 (partial2 0 (fun z ↦ ξ z 1)) x * h1x -
    partial2 0 (fun z ↦ ξ z 1) x * hd_r1 +
    partial2 0 (fun z ↦ ξ z 1) x * hd_r2 -
    partial2 0 (fun z ↦ ξ z 1) x * hsω1 -
    ξ x 0 * hsω4 - ξ x 1 * hsω5

/-- Symmetric differential elimination identity for `(Ω⁷, Ω⁸)`: when the prolongation relations
for `ω²` hold in a neighborhood of `x` and `ω, ξ` have the required regularity,
`∂₁ Ω⁷ - ∂₂ Ω⁸ = (∂₁ ω⁷ - ∂₂ ω⁸)(ξ¹₁ + ξ²₂) + ξʳ ∂ᵣ (∂₁ ω⁷ - ∂₂ ω⁸)`. -/
theorem ex22_elim_omega78 {ω₂ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hω2 : ContDiffAt ℝ 2 ω₂ x) (hω7 : ContDiffAt ℝ 2 ω₇ x)
    (hω8 : ContDiffAt ℝ 2 ω₈ x) (hω9 : DifferentiableAt ℝ ω₉ x)
    (hξ0 : ContDiffAt ℝ 3 (fun z ↦ ξ z 0) x) (hξ1 : ContDiffAt ℝ 3 (fun z ↦ ξ z 1) x)
    (hr3 : ∀ᶠ z in 𝓝 x, partial2 0 ω₂ z - ω₉ z + ω₂ z * ω₈ z = 0)
    (hr4 : ∀ᶠ z in 𝓝 x, partial2 1 ω₂ z - ω₈ z + ω₂ z * ω₇ z = 0) :
    partial2 0 (ex22Omega7 ω₂ ω₇ ω₈ ξ) x - partial2 1 (ex22Omega8 ω₂ ω₇ ω₈ ω₉ ξ) x =
      (partial2 0 ω₇ x - partial2 1 ω₈ x) *
        (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
      ξ x 0 * partial2 0 (fun z ↦ partial2 0 ω₇ z - partial2 1 ω₈ z) x +
      ξ x 1 * partial2 1 (fun z ↦ partial2 0 ω₇ z - partial2 1 ω₈ z) x := by
  have hdω2 : DifferentiableAt ℝ ω₂ x := hω2.differentiableAt (by norm_num)
  have hdω7 : DifferentiableAt ℝ ω₇ x := hω7.differentiableAt (by norm_num)
  have hdω8 : DifferentiableAt ℝ ω₈ x := hω8.differentiableAt (by norm_num)
  have hdω7_0 : DifferentiableAt ℝ (partial2 0 ω₇) x := differentiableAt_partial2 hω7
  have hdω7_1 : DifferentiableAt ℝ (partial2 1 ω₇) x := differentiableAt_partial2 hω7
  have hdω8_0 : DifferentiableAt ℝ (partial2 0 ω₈) x := differentiableAt_partial2 hω8
  have hdω8_1 : DifferentiableAt ℝ (partial2 1 ω₈) x := differentiableAt_partial2 hω8
  have hdξ0 : DifferentiableAt ℝ (fun z ↦ ξ z 0) x := hξ0.differentiableAt (by norm_num)
  have hdξ1 : DifferentiableAt ℝ (fun z ↦ ξ z 1) x := hξ1.differentiableAt (by norm_num)
  have hcξ0_0 : ContDiffAt ℝ 2 (partial2 0 (fun z ↦ ξ z 0)) x := contDiffAt_partial2 (n := 2) hξ0
  have hcξ1_0 : ContDiffAt ℝ 2 (partial2 0 (fun z ↦ ξ z 1)) x := contDiffAt_partial2 (n := 2) hξ1
  have hcξ0_1 : ContDiffAt ℝ 2 (partial2 1 (fun z ↦ ξ z 0)) x := contDiffAt_partial2 (n := 2) hξ0
  have hcξ1_1 : ContDiffAt ℝ 2 (partial2 1 (fun z ↦ ξ z 1)) x := contDiffAt_partial2 (n := 2) hξ1
  have hdξ0_0 : DifferentiableAt ℝ (partial2 0 (fun z ↦ ξ z 0)) x :=
    hcξ0_0.differentiableAt (by norm_num)
  have hdξ0_1 : DifferentiableAt ℝ (partial2 1 (fun z ↦ ξ z 0)) x :=
    hcξ0_1.differentiableAt (by norm_num)
  have hdξ1_0 : DifferentiableAt ℝ (partial2 0 (fun z ↦ ξ z 1)) x :=
    hcξ1_0.differentiableAt (by norm_num)
  have hdξ1_1 : DifferentiableAt ℝ (partial2 1 (fun z ↦ ξ z 1)) x :=
    hcξ1_1.differentiableAt (by norm_num)
  have hdξ0_11 : DifferentiableAt ℝ (partial2 1 (partial2 1 (fun z ↦ ξ z 0))) x :=
    differentiableAt_partial2 hcξ0_1
  have hdξ1_11 : DifferentiableAt ℝ (partial2 1 (partial2 1 (fun z ↦ ξ z 1))) x :=
    differentiableAt_partial2 hcξ1_1
  have hdξ0_01 : DifferentiableAt ℝ (partial2 0 (partial2 1 (fun z ↦ ξ z 0))) x :=
    differentiableAt_partial2 hcξ0_1
  have hdξ1_01 : DifferentiableAt ℝ (partial2 0 (partial2 1 (fun z ↦ ξ z 1))) x :=
    differentiableAt_partial2 hcξ1_1
  have h3x : partial2 0 ω₂ x - ω₉ x + ω₂ x * ω₈ x = 0 := hr3.self_of_nhds
  have h4x : partial2 1 ω₂ x - ω₈ x + ω₂ x * ω₇ x = 0 := hr4.self_of_nhds
  have hd_r3 : partial2 1 (partial2 0 ω₂) x - partial2 1 ω₉ x +
      (partial2 1 ω₂ x * ω₈ x + ω₂ x * partial2 1 ω₈ x) = 0 := by
    have h0 := partial2_congr (i := 1) hr3
    rw [partial2_const] at h0
    have ha : DifferentiableAt ℝ (fun z ↦ partial2 0 ω₂ z - ω₉ z) x :=
      (differentiableAt_partial2 hω2).sub hω9
    have hb : DifferentiableAt ℝ (fun z ↦ ω₂ z * ω₈ z) x := hdω2.mul hdω8
    rw [partial2_add ha hb, partial2_sub (differentiableAt_partial2 hω2) hω9,
      partial2_mul hdω2 hdω8] at h0
    exact h0
  have hd_r4 : partial2 0 (partial2 1 ω₂) x - partial2 0 ω₈ x +
      (partial2 0 ω₂ x * ω₇ x + ω₂ x * partial2 0 ω₇ x) = 0 := by
    have h0 := partial2_congr (i := 0) hr4
    rw [partial2_const] at h0
    have ha : DifferentiableAt ℝ (fun z ↦ partial2 1 ω₂ z - ω₈ z) x :=
      (differentiableAt_partial2 hω2).sub hdω8
    have hb : DifferentiableAt ℝ (fun z ↦ ω₂ z * ω₇ z) x := hdω2.mul hdω7
    rw [partial2_add ha hb, partial2_sub (differentiableAt_partial2 hω2) hdω8,
      partial2_mul hdω2 hdω7] at h0
    exact h0
  have hsω2 := partial2_comm hω2
  have hsω7 := partial2_comm hω7
  have hsω8 := partial2_comm hω8
  have hsξ0 := partial2_comm (hξ0.of_le (by norm_num))
  have hsξ1 := partial2_comm (hξ1.of_le (by norm_num))
  have hsξ0_1 := partial2_comm hcξ0_1
  have hsξ1_1 := partial2_comm hcξ1_1
  have hA : partial2 0 (ex22Omega7 ω₂ ω₇ ω₈ ξ) x =
      partial2 0 (partial2 1 (partial2 1 (fun z ↦ ξ z 1))) x +
      (partial2 0 ω₂ x * partial2 1 (partial2 1 (fun z ↦ ξ z 0)) x +
        ω₂ x * partial2 0 (partial2 1 (partial2 1 (fun z ↦ ξ z 0))) x) +
      (partial2 0 ω₇ x * partial2 1 (fun z ↦ ξ z 1) x +
        ω₇ x * partial2 0 (partial2 1 (fun z ↦ ξ z 1)) x) +
      ((2 * partial2 0 ω₈ x - (partial2 0 ω₂ x * ω₇ x + ω₂ x * partial2 0 ω₇ x)) *
          partial2 1 (fun z ↦ ξ z 0) x +
        (2 * ω₈ x - ω₂ x * ω₇ x) * partial2 0 (partial2 1 (fun z ↦ ξ z 0)) x) +
      (partial2 0 (fun z ↦ ξ z 0) x * partial2 0 ω₇ x +
        ξ x 0 * partial2 0 (partial2 0 ω₇) x) +
      (partial2 0 (fun z ↦ ξ z 1) x * partial2 1 ω₇ x +
        ξ x 1 * partial2 0 (partial2 1 ω₇) x) := by
    have h7c : DifferentiableAt ℝ (fun z ↦ 2 * ω₈ z - ω₂ z * ω₇ z) x :=
      (hdω8.const_mul 2).sub (hdω2.mul hdω7)
    have hEq : ex22Omega7 ω₂ ω₇ ω₈ ξ = fun z ↦
        partial2 1 (partial2 1 (fun w ↦ ξ w 1)) z +
          ω₂ z * partial2 1 (partial2 1 (fun w ↦ ξ w 0)) z +
          ω₇ z * partial2 1 (fun w ↦ ξ w 1) z +
          (2 * ω₈ z - ω₂ z * ω₇ z) * partial2 1 (fun w ↦ ξ w 0) z +
          ξ z 0 * partial2 0 ω₇ z + ξ z 1 * partial2 1 ω₇ z := rfl
    rw [hEq]
    repeat rw [partial2_add (by fun_prop) (by fun_prop)]
    rw [partial2_mul hdω2 hdξ0_11, partial2_mul hdω7 hdξ1_1, partial2_mul h7c hdξ0_1,
      partial2_sub (hdω8.const_mul 2) (by fun_prop), partial2_const_mul 2 hdω8,
      partial2_mul hdω2 hdω7, partial2_mul hdξ0 hdω7_0, partial2_mul hdξ1 hdω7_1]
  have hB : partial2 1 (ex22Omega8 ω₂ ω₇ ω₈ ω₉ ξ) x =
      partial2 1 (partial2 0 (partial2 1 (fun z ↦ ξ z 1))) x +
      (partial2 1 ω₂ x * partial2 0 (partial2 1 (fun z ↦ ξ z 0)) x +
        ω₂ x * partial2 1 (partial2 0 (partial2 1 (fun z ↦ ξ z 0))) x) +
      (partial2 1 ω₇ x * partial2 0 (fun z ↦ ξ z 1) x +
        ω₇ x * partial2 1 (partial2 0 (fun z ↦ ξ z 1)) x) +
      ((partial2 1 ω₉ x - (partial2 1 ω₂ x * ω₈ x + ω₂ x * partial2 1 ω₈ x)) *
          partial2 1 (fun z ↦ ξ z 0) x +
        (ω₉ x - ω₂ x * ω₈ x) * partial2 1 (partial2 1 (fun z ↦ ξ z 0)) x) +
      (partial2 1 ω₈ x * partial2 0 (fun z ↦ ξ z 0) x +
        ω₈ x * partial2 1 (partial2 0 (fun z ↦ ξ z 0)) x) +
      (partial2 1 (fun z ↦ ξ z 0) x * partial2 0 ω₈ x +
        ξ x 0 * partial2 1 (partial2 0 ω₈) x) +
      (partial2 1 (fun z ↦ ξ z 1) x * partial2 1 ω₈ x +
        ξ x 1 * partial2 1 (partial2 1 ω₈) x) := by
    have h8c : DifferentiableAt ℝ (fun z ↦ ω₉ z - ω₂ z * ω₈ z) x :=
      hω9.sub (hdω2.mul hdω8)
    have hEq : ex22Omega8 ω₂ ω₇ ω₈ ω₉ ξ = fun z ↦
        partial2 0 (partial2 1 (fun w ↦ ξ w 1)) z +
          ω₂ z * partial2 0 (partial2 1 (fun w ↦ ξ w 0)) z +
          ω₇ z * partial2 0 (fun w ↦ ξ w 1) z +
          (ω₉ z - ω₂ z * ω₈ z) * partial2 1 (fun w ↦ ξ w 0) z +
          ω₈ z * partial2 0 (fun w ↦ ξ w 0) z +
          ξ z 0 * partial2 0 ω₈ z + ξ z 1 * partial2 1 ω₈ z := rfl
    rw [hEq]
    repeat rw [partial2_add (by fun_prop) (by fun_prop)]
    rw [partial2_mul hdω2 hdξ0_01, partial2_mul hdω7 hdξ1_0, partial2_mul h8c hdξ0_1,
      partial2_sub hω9 (by fun_prop), partial2_mul hdω2 hdω8,
      partial2_mul hdω8 hdξ0_0, partial2_mul hdξ0 hdω8_0, partial2_mul hdξ1 hdω8_1]
  rw [hA, hB, partial2_sub hdω7_0 hdω8_1, partial2_sub hdω7_0 hdω8_1]
  linear_combination
    hsξ1_1 + ω₂ x * hsξ0_1 + ω₇ x * hsξ1 + ω₈ x * hsξ0 +
    partial2 1 (partial2 1 (fun z ↦ ξ z 0)) x * h3x -
    partial2 0 (partial2 1 (fun z ↦ ξ z 0)) x * h4x -
    partial2 1 (fun z ↦ ξ z 0) x * hd_r4 +
    partial2 1 (fun z ↦ ξ z 0) x * hd_r3 +
    partial2 1 (fun z ↦ ξ z 0) x * hsω2 +
    ξ x 1 * hsω7 + ξ x 0 * hsω8

/-- General quotient-density Lie derivative lemma: if `N` and `D` both satisfy the density
transport equation `F (ξ¹₁ + ξ²₂) + ξʳ ∂ᵣ F = 0` at `x` with `D x ≠ 0`, then the quotient
`q = N / D` satisfies the zero-order transport equation `ξ¹ ∂₁ q + ξ² ∂₂ q = 0`. -/
theorem ex22_quotient_zero_order_eq {N D : (Fin 2 → ℝ) → ℝ} {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {x : Fin 2 → ℝ} (hN : DifferentiableAt ℝ N x) (hD : DifferentiableAt ℝ D x) (hDx : D x ≠ 0)
    (heqN : N x * (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
      ξ x 0 * partial2 0 N x + ξ x 1 * partial2 1 N x = 0)
    (heqD : D x * (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
      ξ x 0 * partial2 0 D x + ξ x 1 * partial2 1 D x = 0) :
    ξ x 0 * partial2 0 (fun z ↦ N z / D z) x +
      ξ x 1 * partial2 1 (fun z ↦ N z / D z) x = 0 := by
  rw [partial2_div hN hD hDx, partial2_div hN hD hDx]
  field_simp [hDx]
  linear_combination D x * heqN - N x * heqD

/-- Zero-order Vessiot quotient equation for `q₁ = (∂₂ ω⁴ - ∂₁ ω⁵) / (ω³ (1 - ω¹ ω²))`:
when `Ω¹ = Ω² = Ω³ = 0` and `∂₂ Ω⁴ - ∂₁ Ω⁵ = 0`, we get `ξ¹ ∂₁ q₁ + ξ² ∂₂ q₁ = 0`. -/
theorem ex22_vessiot_quotient1_eq_zero {ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hω1 : ContDiffAt ℝ 2 ω₁ x) (hω2 : DifferentiableAt ℝ ω₂ x)
    (hω3 : DifferentiableAt ℝ ω₃ x) (hω4 : ContDiffAt ℝ 2 ω₄ x)
    (hω5 : ContDiffAt ℝ 2 ω₅ x) (hω6 : DifferentiableAt ℝ ω₆ x)
    (hξ0 : ContDiffAt ℝ 3 (fun z ↦ ξ z 0) x) (hξ1 : ContDiffAt ℝ 3 (fun z ↦ ξ z 1) x)
    (hr1 : ∀ᶠ z in 𝓝 x, partial2 0 ω₁ z - ω₅ z + ω₁ z * ω₄ z = 0)
    (hr2 : ∀ᶠ z in 𝓝 x, partial2 1 ω₁ z - ω₆ z + ω₁ z * ω₅ z = 0)
    (hDx : ω₃ x * (1 - ω₁ x * ω₂ x) ≠ 0)
    (ho1 : ex22Omega1 ω₁ ξ x = 0) (ho2 : ex22Omega2 ω₂ ξ x = 0)
    (ho3 : ex22Omega3 ω₁ ω₂ ω₃ ξ x = 0)
    (ho45 : partial2 1 (ex22Omega4 ω₁ ω₄ ω₅ ξ) x -
      partial2 0 (ex22Omega5 ω₁ ω₄ ω₅ ω₆ ξ) x = 0) :
    let q₁ : (Fin 2 → ℝ) → ℝ :=
      fun z ↦ (partial2 1 ω₄ z - partial2 0 ω₅ z) / (ω₃ z * (1 - ω₁ z * ω₂ z))
    ξ x 0 * partial2 0 q₁ x + ξ x 1 * partial2 1 q₁ x = 0 := by
  have hdN : DifferentiableAt ℝ (fun z ↦ partial2 1 ω₄ z - partial2 0 ω₅ z) x :=
    (differentiableAt_partial2 hω4).sub (differentiableAt_partial2 hω5)
  have hdD : DifferentiableAt ℝ (fun z ↦ ω₃ z * (1 - ω₁ z * ω₂ z)) x :=
    hω3.mul ((differentiableAt_const 1).sub ((hω1.differentiableAt (by norm_num)).mul hω2))
  have heqN := (ex22_elim_omega45 hω1 hω4 hω5 hω6 hξ0 hξ1 hr1 hr2).symm.trans ho45
  have heqD := ex22_jacobian_density_eq_zero (hω1.differentiableAt (by norm_num)) hω2 hω3
    ho1 ho2 ho3
  exact ex22_quotient_zero_order_eq hdN hdD hDx heqN heqD

/-- Zero-order Vessiot quotient equation for `q₂ = (∂₁ ω⁷ - ∂₂ ω⁸) / (ω³ (1 - ω¹ ω²))`:
when `Ω¹ = Ω² = Ω³ = 0` and `∂₁ Ω⁷ - ∂₂ Ω⁸ = 0`, we get `ξ¹ ∂₁ q₂ + ξ² ∂₂ q₂ = 0`. -/
theorem ex22_vessiot_quotient2_eq_zero {ω₁ ω₂ ω₃ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hω1 : DifferentiableAt ℝ ω₁ x) (hω2 : ContDiffAt ℝ 2 ω₂ x)
    (hω3 : DifferentiableAt ℝ ω₃ x) (hω7 : ContDiffAt ℝ 2 ω₇ x)
    (hω8 : ContDiffAt ℝ 2 ω₈ x) (hω9 : DifferentiableAt ℝ ω₉ x)
    (hξ0 : ContDiffAt ℝ 3 (fun z ↦ ξ z 0) x) (hξ1 : ContDiffAt ℝ 3 (fun z ↦ ξ z 1) x)
    (hr3 : ∀ᶠ z in 𝓝 x, partial2 0 ω₂ z - ω₉ z + ω₂ z * ω₈ z = 0)
    (hr4 : ∀ᶠ z in 𝓝 x, partial2 1 ω₂ z - ω₈ z + ω₂ z * ω₇ z = 0)
    (hDx : ω₃ x * (1 - ω₁ x * ω₂ x) ≠ 0)
    (ho1 : ex22Omega1 ω₁ ξ x = 0) (ho2 : ex22Omega2 ω₂ ξ x = 0)
    (ho3 : ex22Omega3 ω₁ ω₂ ω₃ ξ x = 0)
    (ho78 : partial2 0 (ex22Omega7 ω₂ ω₇ ω₈ ξ) x -
      partial2 1 (ex22Omega8 ω₂ ω₇ ω₈ ω₉ ξ) x = 0) :
    let q₂ : (Fin 2 → ℝ) → ℝ :=
      fun z ↦ (partial2 0 ω₇ z - partial2 1 ω₈ z) / (ω₃ z * (1 - ω₁ z * ω₂ z))
    ξ x 0 * partial2 0 q₂ x + ξ x 1 * partial2 1 q₂ x = 0 := by
  have hdN : DifferentiableAt ℝ (fun z ↦ partial2 0 ω₇ z - partial2 1 ω₈ z) x :=
    (differentiableAt_partial2 hω7).sub (differentiableAt_partial2 hω8)
  have hdD : DifferentiableAt ℝ (fun z ↦ ω₃ z * (1 - ω₁ z * ω₂ z)) x :=
    hω3.mul ((differentiableAt_const 1).sub (hω1.mul (hω2.differentiableAt (by norm_num))))
  have heqN := (ex22_elim_omega78 hω2 hω7 hω8 hω9 hξ0 hξ1 hr3 hr4).symm.trans ho78
  have heqD := ex22_jacobian_density_eq_zero hω1 (hω2.differentiableAt (by norm_num)) hω3
    ho1 ho2 ho3
  exact ex22_quotient_zero_order_eq hdN hdD hDx heqN heqD

/-- Formal integrability (vanishing of `v₀ ∂₁ q + v₁ ∂₂ q = 0` for all `v ∈ ℝ²` on a connected
open set `U`) forces `q` to be constant on `U`. -/
theorem ex22_vessiot_const_of_connected {U : Set (Fin 2 → ℝ)} {q : (Fin 2 → ℝ) → ℝ}
    (hUo : IsOpen U) (hUc : IsConnected U)
    (hq : ∀ x ∈ U, DifferentiableAt ℝ q x)
    (hvan : ∀ x ∈ U, ∀ v : Fin 2 → ℝ, v 0 * partial2 0 q x + v 1 * partial2 1 q x = 0) :
    ∃ c : ℝ, ∀ x ∈ U, q x = c := by
  have hzero : ∀ x ∈ U, fderiv ℝ q x = 0 := by
    intro x hx
    ext v
    rw [fderiv_apply_eq_partial2, hvan x hx v, zero_apply]
  obtain ⟨x₀, hx₀⟩ := hUc.nonempty
  refine ⟨q x₀, fun x hx ↦ ?_⟩
  exact hUo.is_const_of_fderiv_eq_zero hUc.isPreconnected
    (fun y hy ↦ (hq y hy).differentiableWithinAt)
    (fun y hy ↦ hzero y hy) hx hx₀

/-- Linear Jacobi condition: from `∂₁ ω³ = ω³ (ω⁴ + ω⁸)` and `∂₂ ω³ = ω³ (ω⁵ + ω⁷)` on a
neighborhood of `x` with `ω³(x) ≠ 0` and `ω³` of class `C²`, we get
`∂₂ (ω⁴ + ω⁸) - ∂₁ (ω⁵ + ω⁷) = 0`. -/
theorem ex22_linear_jacobi_identity {ω₃ ω₄ ω₅ ω₇ ω₈ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hω3 : ContDiffAt ℝ 2 ω₃ x) (hω3x : ω₃ x ≠ 0)
    (hω4 : DifferentiableAt ℝ ω₄ x) (hω5 : DifferentiableAt ℝ ω₅ x)
    (hω7 : DifferentiableAt ℝ ω₇ x) (hω8 : DifferentiableAt ℝ ω₈ x)
    (hr5 : ∀ᶠ z in 𝓝 x, partial2 0 ω₃ z - ω₃ z * (ω₄ z + ω₈ z) = 0)
    (hr6 : ∀ᶠ z in 𝓝 x, partial2 1 ω₃ z - ω₃ z * (ω₅ z + ω₇ z) = 0) :
    partial2 1 (fun z ↦ ω₄ z + ω₈ z) x - partial2 0 (fun z ↦ ω₅ z + ω₇ z) x = 0 := by
  have hdω3 : DifferentiableAt ℝ ω₃ x := hω3.differentiableAt (by norm_num)
  have h5x : partial2 0 ω₃ x - ω₃ x * (ω₄ x + ω₈ x) = 0 := hr5.self_of_nhds
  have h6x : partial2 1 ω₃ x - ω₃ x * (ω₅ x + ω₇ x) = 0 := hr6.self_of_nhds
  have h48 : DifferentiableAt ℝ (fun z ↦ ω₄ z + ω₈ z) x := hω4.add hω8
  have h57 : DifferentiableAt ℝ (fun z ↦ ω₅ z + ω₇ z) x := hω5.add hω7
  have hm5 : DifferentiableAt ℝ (fun z ↦ ω₃ z * (ω₄ z + ω₈ z)) x := hdω3.mul h48
  have hm6 : DifferentiableAt ℝ (fun z ↦ ω₃ z * (ω₅ z + ω₇ z)) x := hdω3.mul h57
  have hd5 : partial2 1 (partial2 0 ω₃) x -
      (partial2 1 ω₃ x * (ω₄ x + ω₈ x) + ω₃ x * partial2 1 (fun z ↦ ω₄ z + ω₈ z) x) = 0 := by
    have h0 := partial2_congr (i := 1) hr5
    rw [partial2_const, partial2_sub (differentiableAt_partial2 hω3) hm5,
      partial2_mul hdω3 h48] at h0
    exact h0
  have hd6 : partial2 0 (partial2 1 ω₃) x -
      (partial2 0 ω₃ x * (ω₅ x + ω₇ x) + ω₃ x * partial2 0 (fun z ↦ ω₅ z + ω₇ z) x) = 0 := by
    have h0 := partial2_congr (i := 0) hr6
    rw [partial2_const, partial2_sub (differentiableAt_partial2 hω3) hm6,
      partial2_mul hdω3 h57] at h0
    exact h0
  have hsymm := partial2_comm hω3
  have hmul : ω₃ x * (partial2 1 (fun z ↦ ω₄ z + ω₈ z) x -
      partial2 0 (fun z ↦ ω₅ z + ω₇ z) x) = 0 := by
    linear_combination -hd5 + hd6 - hsymm - (ω₄ x + ω₈ x) * h6x + (ω₅ x + ω₇ x) * h5x
  exact (mul_eq_zero.mp hmul).resolve_left hω3x

/-- Consequence of the linear Jacobi condition: if both Vessiot structure equations hold at `x`
with constants `c', c''` where `ω³ (1 - ω¹ ω²) ≠ 0`, then `c' = c''`. -/
theorem ex22_vessiot_constants_eq {ω₁ ω₂ ω₃ ω₄ ω₅ ω₇ ω₈ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    {c' c'' : ℝ}
    (hω3 : ContDiffAt ℝ 2 ω₃ x) (hDx : ω₃ x * (1 - ω₁ x * ω₂ x) ≠ 0)
    (hω4 : DifferentiableAt ℝ ω₄ x) (hω5 : DifferentiableAt ℝ ω₅ x)
    (hω7 : DifferentiableAt ℝ ω₇ x) (hω8 : DifferentiableAt ℝ ω₈ x)
    (hr5 : ∀ᶠ z in 𝓝 x, partial2 0 ω₃ z - ω₃ z * (ω₄ z + ω₈ z) = 0)
    (hr6 : ∀ᶠ z in 𝓝 x, partial2 1 ω₃ z - ω₃ z * (ω₅ z + ω₇ z) = 0)
    (hv1 : partial2 1 ω₄ x - partial2 0 ω₅ x = c' * (ω₃ x * (1 - ω₁ x * ω₂ x)))
    (hv2 : partial2 0 ω₇ x - partial2 1 ω₈ x = c'' * (ω₃ x * (1 - ω₁ x * ω₂ x))) :
    c' = c'' := by
  have h3x : ω₃ x ≠ 0 := left_ne_zero_of_mul hDx
  have hjac := ex22_linear_jacobi_identity hω3 h3x hω4 hω5 hω7 hω8 hr5 hr6
  rw [partial2_add hω4 hω8, partial2_add hω5 hω7] at hjac
  have hdiff : (c' - c'') * (ω₃ x * (1 - ω₁ x * ω₂ x)) = 0 := by
    linear_combination hjac - hv1 + hv2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hDx)

end Papers.arxiv_2105_15126

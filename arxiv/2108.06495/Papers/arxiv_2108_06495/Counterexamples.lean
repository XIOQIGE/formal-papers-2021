module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Jana, A. K. Das, "On Column
   Competent Matrices and Linear Complementarity Problem", arXiv:2108.06495v1,
   https://arxiv.org/abs/2108.06495. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.MonotoneLCP
public import Papers.arxiv_2108_06495.Defs

/-!
# Counterexamples and Edge-Case Witnesses for Printed Statements

This module collects genuine non-vacuous counterexamples and hypothesis-consistency witnesses on
the unwarped matrix and LCP definitions for the statements in Section 3 and Section 3.1 of
`arXiv:2108.06495v1` (`samplepaper.tex`) whose literal printed formulations omit a complementarity
condition, restrict a sign-indefinite kernel vector to `z ≥ 0`, substitute `E₀ ∩ R₀` for `P₀`, or
exhibit boundary behavior on empty/relaxed pivot blocks:

- `Papers.arxiv_2108_06495.exists_isColumnCompetent_isP0Matrix_not_lcpSolution_zero`
  (Section 3, Theorem 3.3, ``, `samplepaper.tex:L299–304`)
- `Papers.arxiv_2108_06495.exists_not_isColumnCompetent_satisfies_nonneg_kernel_condition`
  (Section 3, Theorem 3.8, ``, `samplepaper.tex:L383–415`)
- `Papers.arxiv_2108_06495.exists_isColumnCompetent_isE0Matrix_isR0Matrix_not_isColumnAdequate`
  (Section 3, Theorem 3.10, `samplepaper.tex:L478–486`)
- `Papers.arxiv_2108_06495.exists_isColumnCompetent_empty_alpha_pos_ppt_null_solution`,
  `Papers.arxiv_2108_06495.exists_isColumnCompetent_nonneg_pos_ppt_null_solution`
  (Section 3.1, Theorem 3.11, ``, `samplepaper.tex:L540–577`)
- `Papers.arxiv_2108_06495.not_jointly_satisfiable_thm312_hypotheses`
  (Section 3.1, Theorem 3.12, `samplepaper.tex:L578–621`)

## Source correspondence

- `samplepaper.tex` (`arXiv:2108.06495v1`, Section 3 & Section 3.1).

## Formalization notes

See `Papers/arxiv_2108_06495/README.md` (`## Formalization Notes`) for detailed mathematical notes
on each statement and its paired sharp theorem in `ColumnCompetentProps.lean` and
`LCPCharacterization.lean`.
-/

public section

namespace Papers.arxiv_2108_06495

open scoped Matrix

section Section3Counterexamples

/-- Counterexample to the literal statement of **Theorem 3.3** (``,
`samplepaper.tex:L299–304`): `A = I₂` is column competent and a `P₀`-matrix, and
`z = (1, 2)ᵀ ≠ 0` satisfies `z ≥ 0`, yet `(z, 0)` does not solve `LCP(0, A)` because
`A z + 0 = z ≠ 0` when the complementarity hypothesis `z_i (A z)_i = 0` is omitted. -/
theorem exists_isColumnCompetent_isP0Matrix_not_lcpSolution_zero :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ),
      IsColumnCompetent A ∧ A.IsP0Matrix ∧ z ≠ 0 ∧ (∀ i, 0 ≤ z i) ∧
        ¬ Complementarity.IsLCPSolution A 0 z := by
  refine ⟨1, ![1, 2], ?_, Matrix.isP0Matrix_one, ?_, ?_, ?_⟩
  · intro z hz
    ext i
    have hi := hz i
    simp only [Matrix.one_mulVec] at hi ⊢
    exact mul_self_eq_zero.mp hi
  · intro h0
    have := congrFun h0 0
    norm_num at this
  · intro i
    fin_cases i
    · norm_num
    · norm_num
  · rw [Complementarity.isLCPSolution_iff]
    rintro ⟨_, _, hcomp⟩
    have h0 := hcomp 0
    simp only [Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.cons_val_zero]
      at h0
    norm_num at h0

/-- Counterexample to the literal statement of **Theorem 3.8** (``,
`samplepaper.tex:L383–415`): `A = [[1, 1, 0], [1, 1, 0], [1, 0, 1]]` admits no nonzero `z ≥ 0`
supported on `α` with `A_{α, α} z_α = 0`, so condition `(b)` restricted to `z ≥ 0` holds
vacuously, yet `A` is not column competent (witnessed by `z = (1, -1, 0)ᵀ`). -/
theorem exists_not_isColumnCompetent_satisfies_nonneg_kernel_condition :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ (α : Finset (Fin 3)) (z : Fin 3 → ℝ),
        z ≠ 0 → (∀ i, 0 ≤ z i) → (∀ i ∉ α, z i = 0) →
        submatrixBlock A α α *ᵥ (fun i : ↥α ↦ z i.1) = 0 → A *ᵥ z = 0) ∧
      ¬ IsColumnCompetent A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 1, 0], ![1, 0, 1]]
  refine ⟨A, ?_, ?_⟩
  · intro α z hzne hz_nonneg hz_supp hsub
    have hrow : ∀ i ∈ α, (A *ᵥ z) i = 0 := by
      intro i hi
      have hi0 := congrFun hsub ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, submatrixBlock_apply, Pi.zero_apply] at hi0 ⊢
      rw [← hi0, Finset.sum_coe_sort α (fun x ↦ A i x * z x)]
      symm
      refine Finset.sum_subset (Finset.subset_univ (α := Fin 3) α) fun j _ hjα ↦ ?_
      simp [hz_supp j hjα]
    have h01 : z 0 = 0 ∧ z 1 = 0 := by
      by_cases h0 : (0 : Fin 3) ∈ α
      · have hr := hrow 0 h0
        simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr
        norm_num at hr
        exact ⟨by linarith [hz_nonneg 0, hz_nonneg 1], by linarith [hz_nonneg 0, hz_nonneg 1]⟩
      · by_cases h1 : (1 : Fin 3) ∈ α
        · have hr := hrow 1 h1
          simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr
          norm_num at hr
          exact ⟨by linarith [hz_nonneg 0, hz_nonneg 1], by linarith [hz_nonneg 0, hz_nonneg 1]⟩
        · exact ⟨hz_supp 0 h0, hz_supp 1 h1⟩
    have h2 : z 2 = 0 := by
      by_cases h2α : (2 : Fin 3) ∈ α
      · have hr := hrow 2 h2α
        simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01.1] at hr
        norm_num at hr
        exact hr
      · exact hz_supp 2 h2α
    exfalso
    apply hzne
    ext i
    fin_cases i
    · simp [h01.1]
    · simp [h01.2]
    · simp [h2]
  · intro hcomp
    have hAz := hcomp ![1, -1, 0] (by
      intro i
      fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    have h2 := congrFun hAz 2
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2

/-- Counterexample to the literal statement of **Theorem 3.10** (`samplepaper.tex:L478–486`):
The matrix `A = [[1, 2], [2, 1]]` is column competent, belongs to `E₀ ∩ R₀`, and has nonsingular
leading principal submatrix `A_{0, 0} = [1]` and Schur complement `A / A_{0, 0} = [-3]`, yet `A`
is not column adequate (witnessed by `z = (1, -1)ᵀ`, where `z_i (A z)_i = -1 ≤ 0` and
`A z = (-1, 1)ᵀ ≠ 0`). -/
theorem exists_isColumnCompetent_isE0Matrix_isR0Matrix_not_isColumnAdequate :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsColumnCompetent A ∧ IsE0Matrix A ∧ A.IsR0Matrix ∧
      IsUnit (submatrixBlock A {0} {0}).det ∧
      IsUnit (schurComplementBlock A {0}).det ∧
      ¬ IsColumnAdequate A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h0 := hz 0
    have h1 := hz 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
    have hz0 : z 0 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · have h1' : z 1 * (2 * z 0 + z 1) = 0 := h1
        rcases mul_eq_zero.mp h1' with h1z | h1lin
        · linarith
        · linarith
    have hz1 : z 1 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · linarith
    ext i
    fin_cases i
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0, hz1]
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0, hz1]
  · intro z hnn hzne
    by_cases h0 : 0 < z 0
    · refine ⟨0, h0, ?_⟩
      have h1 := hnn 1
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      linarith
    · have hz0 : z 0 = 0 := le_antisymm (not_lt.mp h0) (hnn 0)
      have hz1_ne : z 1 ≠ 0 := by
        intro h1
        apply hzne
        ext i
        fin_cases i
        · simp [hz0]
        · simp [h1]
      have h1 : 0 < z 1 := lt_of_le_of_ne (hnn 1) hz1_ne.symm
      refine ⟨1, h1, ?_⟩
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hz0]
      linarith
  · rw [Matrix.isR0Matrix_iff]
    intro z hz
    rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero] at hz
    have hdot := hz.2.2
    simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply,
      add_zero, one_mul] at hdot
    have hz0_nn := hz.1 0
    have hz1_nn := hz.1 1
    have hz0 : z 0 = 0 := by nlinarith
    have hz1 : z 1 = 0 := by nlinarith
    ext i
    fin_cases i
    · simp [hz0]
    · simp [hz1]
  · have hdet : (submatrixBlock A {0} {0}).det = 1 := by
      rw [Matrix.det_unique]
      simp [A, submatrixBlock_apply]
    rw [hdet]
    exact isUnit_one
  · let e1 : Unit ≃ {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} :=
      { toFun := fun _ ↦ ⟨1, by simp⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨i, hi⟩ ↦ by
          fin_cases i
          · simp at hi
          · rfl }
    have hdet : (schurComplementBlock A {0}).det = -3 := by
      rw [← Matrix.det_submatrix_equiv_self e1, Matrix.det_unique, schurComplementBlock_def]
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, A]
      have hinv : (Matrix.submatrix (Matrix.of ![![(1 : ℝ), 2], ![2, 1]])
          (Subtype.val : {i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Fin 2)
          (Subtype.val : {i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Fin 2))⁻¹ = 1 := by
        rw [Matrix.inv_eq_left_inv]
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Finset.mem_singleton] at ha hb
        subst ha hb
        simp
      rw [hinv]
      simp only [e1, Equiv.coe_fn_mk, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  · intro had
    have hAz := had ![1, -1] (by
      intro i
      fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have h0 := congrFun hAz 0
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0

end Section3Counterexamples

section Section31Counterexamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Edge-case witness for **Theorem 3.11** (``, `samplepaper.tex:L540–577`):
When `α = ∅` (e.g., `A = 0`, `q = 0`, `zStar = 0`, `wStar = 0`), `w_α > 0` holds vacuously while
`z_β = (1, 1)ᵀ > 0` solves system `(4)`. -/
theorem exists_isColumnCompetent_empty_alpha_pos_ppt_null_solution :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (q zStar : Fin 2 → ℝ),
      IsColumnCompetent A ∧ Complementarity.IsLCPSolution A q zStar ∧
      let α : Finset (Fin 2) := Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j
      IsUnit (A.submatrix
        (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2)).det ∧
      ∃ (w_α : {i // i ∈ α} → ℝ) (z_β : {i // i ∉ α} → ℝ),
        (A.submatrix
          (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹ *ᵥ w_α +
          (-(A.submatrix
            (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹ *
            A.submatrix (Subtype.val : {i // i ∈ α} → Fin 2)
              (Subtype.val : {i // i ∉ α} → Fin 2)) *ᵥ z_β = 0 ∧
        (A.submatrix (Subtype.val : {i // i ∉ α} → Fin 2)
            (Subtype.val : {i // i ∈ α} → Fin 2) *
            (A.submatrix
              (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹) *ᵥ
            w_α +
          (A.submatrix (Subtype.val : {i // i ∉ α} → Fin 2)
              (Subtype.val : {i // i ∉ α} → Fin 2) -
            A.submatrix (Subtype.val : {i // i ∉ α} → Fin 2)
              (Subtype.val : {i // i ∈ α} → Fin 2) *
              (A.submatrix
                (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹ *
              A.submatrix (Subtype.val : {i // i ∈ α} → Fin 2)
                (Subtype.val : {i // i ∉ α} → Fin 2)) *ᵥ z_β = 0 ∧
        (∀ i, 0 < w_α i) ∧ (∀ j, 0 < z_β j) := by
  refine ⟨0, 0, 0, fun _ _ ↦ by simp, Matrix.isLCPSolution_zero_zero 0, ?_, 0, fun _ ↦ 1, ?_,
    ?_, ?_, fun _ ↦ zero_lt_one⟩
  · have : IsEmpty {i // i ∈ (Finset.univ.filter fun j : Fin 2 ↦
        0 < ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ 0 + 0) j)} :=
      ⟨fun x ↦ by
        have hx := x.2
        simp at hx⟩
    rw [Matrix.det_eq_one_of_card_eq_zero Fintype.card_eq_zero]
    exact isUnit_one
  · ext ⟨i, hi⟩
    simp at hi
  · rw [Matrix.mulVec_zero, zero_add]
    ext ⟨i, hi⟩
    simp
  · rintro ⟨i, hi⟩
    simp at hi

/-- Nonnegative-orthant witness for **Theorem 3.11** (``,
`samplepaper.tex:L540–577`): For the column competent matrix `A = [[1, 0], [1, 0]]`,
`q = (1, 0)ᵀ`, and solution `zStar = (0, 0)ᵀ` (`wStar = (1, 0)ᵀ`, `α = {0}`, `β = {1}`),
`(w_α, z_β) = (0, 1) ≠ (0, 0)` solves the homogeneous PPT linear system with `w_α ≥ 0` and
`z_β > 0`. -/
theorem exists_isColumnCompetent_nonneg_pos_ppt_null_solution :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (q zStar : Fin 2 → ℝ),
      IsColumnCompetent A ∧ Complementarity.IsLCPSolution A q zStar ∧
      let α : Finset (Fin 2) := Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j
      IsUnit (A.submatrix
        (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2)).det ∧
      ∃ (w_α : {i // i ∈ α} → ℝ) (z_β : {i // i ∉ α} → ℝ),
        (A.submatrix
          (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹ *ᵥ w_α +
          (-(A.submatrix
            (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹ *
            A.submatrix (Subtype.val : {i // i ∈ α} → Fin 2)
              (Subtype.val : {i // i ∉ α} → Fin 2)) *ᵥ z_β = 0 ∧
        (A.submatrix (Subtype.val : {i // i ∉ α} → Fin 2)
            (Subtype.val : {i // i ∈ α} → Fin 2) *
            (A.submatrix
              (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹) *ᵥ
            w_α +
          (A.submatrix (Subtype.val : {i // i ∉ α} → Fin 2)
              (Subtype.val : {i // i ∉ α} → Fin 2) -
            A.submatrix (Subtype.val : {i // i ∉ α} → Fin 2)
              (Subtype.val : {i // i ∈ α} → Fin 2) *
              (A.submatrix
                (Subtype.val : {i // i ∈ α} → Fin 2) (Subtype.val : {i // i ∈ α} → Fin 2))⁻¹ *
              A.submatrix (Subtype.val : {i // i ∈ α} → Fin 2)
                (Subtype.val : {i // i ∉ α} → Fin 2)) *ᵥ z_β = 0 ∧
        (∀ i, 0 ≤ w_α i) ∧ (∀ j, 0 < z_β j) ∧ z_β ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
  let q : Fin 2 → ℝ := ![1, 0]
  have hA_ab : A.submatrix
      (Subtype.val : {i // i ∈ Finset.univ.filter fun j : Fin 2 ↦ 0 < (A *ᵥ 0 + q) j} → Fin 2)
      (Subtype.val : {i // i ∉ Finset.univ.filter fun j : Fin 2 ↦ 0 < (A *ᵥ 0 + q) j} → Fin 2) =
      0 := by
    ext ⟨i, _⟩ ⟨j, hj⟩
    fin_cases i
    · fin_cases j
      · simp [A, q] at hj
      · simp [A, q]
    · fin_cases j
      · simp [A, q] at hj
      · simp [A, q]
  have hA_bb : A.submatrix
      (Subtype.val : {i // i ∉ Finset.univ.filter fun j : Fin 2 ↦ 0 < (A *ᵥ 0 + q) j} → Fin 2)
      (Subtype.val : {i // i ∉ Finset.univ.filter fun j : Fin 2 ↦ 0 < (A *ᵥ 0 + q) j} → Fin 2) =
      0 := by
    ext ⟨i, _⟩ ⟨j, hj⟩
    fin_cases i
    · fin_cases j
      · simp [A, q] at hj
      · simp [A, q]
    · fin_cases j
      · simp [A, q] at hj
      · simp [A, q]
  refine ⟨A, q, 0, ?_, ?_, ?_, 0, fun _ ↦ 1, ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, ?_⟩
  · intro z hz
    have h0 := hz 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0
    have hz0 : z 0 = 0 := mul_self_eq_zero.mp h0
    ext i
    fin_cases i
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0]
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0]
  · rw [Complementarity.isLCPSolution_iff]
    refine ⟨fun _ ↦ le_rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp [q]
      · simp [q]
    · fin_cases i
      · simp
      · simp
  · have hα_eq : (Finset.univ.filter fun j : Fin 2 ↦ 0 < (A *ᵥ 0 + q) j) = {0} := by
      ext i
      fin_cases i
      · simp [q]
      · simp [q]
    rw [hα_eq, Matrix.det_unique]
    simp [A]
  · simp only [Matrix.mulVec_zero, zero_add, hA_ab, Matrix.mul_zero, Matrix.zero_mulVec]
  · simp only [Matrix.mulVec_zero, zero_add, hA_ab, hA_bb, Matrix.mul_zero, sub_zero,
      Matrix.zero_mulVec]
  · intro h0
    have h1 : (1 : Fin 2) ∉ Finset.univ.filter fun j : Fin 2 ↦ 0 < (A *ᵥ 0 + q) j := by
      simp [q]
    have := congrFun h0 ⟨1, h1⟩
    norm_num at this

omit [Fintype ι] in
private lemma ppt_null_block_relations {A : Matrix ι ι ℝ} {p : ι → Prop}
    {inst1 : Fintype {i // p i}} {inst2 : Fintype {i // ¬ p i}}
    (hunit : IsUnit (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val).det)
    (w_α : {i // p i} → ℝ) (z_β : {i // ¬ p i} → ℝ)
    (heq1 : (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)⁻¹ *ᵥ w_α +
      (-(A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)⁻¹ *
        A.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // ¬ p i} → ι)) *ᵥ z_β = 0)
    (heq2 : (A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // p i} → ι) *
        (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)⁻¹) *ᵥ w_α +
      (A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι) -
        A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // p i} → ι) *
          (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val)⁻¹ *
          A.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // ¬ p i} → ι)) *ᵥ
        z_β = 0) :
    (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val *ᵥ (0 : {i // p i} → ℝ) +
        A.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // ¬ p i} → ι) *ᵥ z_β =
      w_α) ∧
      (A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // p i} → ι) *ᵥ
          (0 : {i // p i} → ℝ) +
        A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι) *ᵥ z_β =
        0) := by
  let A_aa : Matrix {i // p i} {i // p i} ℝ :=
    A.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι)
  let A_ab : Matrix {i // p i} {i // ¬ p i} ℝ :=
    A.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // ¬ p i} → ι)
  let A_ba : Matrix {i // ¬ p i} {i // p i} ℝ :=
    A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // p i} → ι)
  let A_bb : Matrix {i // ¬ p i} {i // ¬ p i} ℝ :=
    A.submatrix (Subtype.val : {i // ¬ p i} → ι) (Subtype.val : {i // ¬ p i} → ι)
  have h1 : A_ab *ᵥ z_β = w_α := by
    have hmul := congrArg (A_aa *ᵥ ·) heq1
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, Matrix.neg_mul, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
    linarith
  have h2 : A_bb *ᵥ z_β = 0 := by
    have hsubst : A_aa⁻¹ *ᵥ w_α = -((-A_aa⁻¹ * A_ab) *ᵥ z_β) := eq_neg_of_add_eq_zero_left heq1
    rw [← Matrix.mulVec_mulVec, hsubst] at heq2
    have hsimp : A_ba *ᵥ (-((-A_aa⁻¹ * A_ab) *ᵥ z_β)) + (A_bb - A_ba * A_aa⁻¹ * A_ab) *ᵥ z_β =
        A_bb *ᵥ z_β := by
      simp only [Matrix.neg_mul, Matrix.neg_mulVec, neg_neg, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rwa [hsimp] at heq2
  exact ⟨by simp [A_ab, h1], by simp [A_bb, h2]⟩

/-- Proof that the hypotheses of **Theorem 3.12** (`samplepaper.tex:L578–621`) are jointly
inconsistent whenever `ι` is nonempty and `A_{α, α}` is nonsingular: the PPT equations force
`A_{β, α} 0 + A_{β, β} z_β = 0`, which by the trivial-kernel assumption forces `z_β = 0`,
contradicting `z_β > 0` when `β` is nonempty (and when `β = ∅`, `A⁻¹ w_α = 0` forces `w_α = 0`,
contradicting `w_α > 0`). -/
theorem not_jointly_satisfiable_thm312_hypotheses [Nonempty ι] {A : Matrix ι ι ℝ}
    {q zStar : ι → ℝ}
    (hunit : IsUnit (A.submatrix
      (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
      Subtype.val).det)
    (w_α : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ℝ)
    (z_β : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ℝ)
    (heq1 : (A.submatrix
      (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
      Subtype.val)⁻¹ *ᵥ w_α +
      (-(A.submatrix
        (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
        Subtype.val)⁻¹ *
        A.submatrix
          (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
          (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)) *ᵥ
        z_β = 0)
    (heq2 : (A.submatrix
        (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
        (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι) *
        (A.submatrix
          (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
          Subtype.val)⁻¹) *ᵥ w_α +
      (A.submatrix
          (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
          (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι) -
        A.submatrix
          (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
          (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι) *
          (A.submatrix
            (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
            Subtype.val)⁻¹ *
          A.submatrix
            (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
            (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)) *ᵥ
        z_β = 0)
    (hw_pos : ∀ i, 0 < w_α i) (hz_pos : ∀ j, 0 < z_β j)
    (huniq_ker : ∀ (u_α : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ℝ)
      (u_β : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ℝ),
      A.submatrix
        (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
        (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι) *ᵥ u_α +
      A.submatrix
        (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
        (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι) *ᵥ u_β =
        0 →
      u_α = 0 ∧ u_β = 0) :
    False := by
  let α := Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j
  obtain ⟨hb1, hb2⟩ :
      (A.submatrix (Subtype.val : {i // i ∈ α} → ι) Subtype.val *ᵥ (0 : {i // i ∈ α} → ℝ) +
          A.submatrix (Subtype.val : {i // i ∈ α} → ι) (Subtype.val : {i // i ∉ α} → ι) *ᵥ z_β =
        w_α) ∧
        (A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∈ α} → ι) *ᵥ
            (0 : {i // i ∈ α} → ℝ) +
          A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∉ α} → ι) *ᵥ z_β =
          0) := by
    convert ppt_null_block_relations hunit w_α z_β ?_ ?_
    · convert heq1
    · convert heq2
  have hzβ0 : z_β = 0 := (huniq_ker 0 z_β hb2).2
  by_cases hβ : Nonempty {i // i ∉ α}
  · obtain ⟨j₀⟩ := hβ
    have hlt := hz_pos j₀
    rw [hzβ0, Pi.zero_apply] at hlt
    exact lt_irrefl 0 hlt
  · rw [not_nonempty_iff] at hβ
    have hzβ_empty : z_β = 0 := Subsingleton.elim _ _
    rw [hzβ_empty, Matrix.mulVec_zero, zero_add, Matrix.mulVec_zero] at hb1
    have hwα0 : w_α = 0 := hb1.symm
    by_cases hα : Nonempty {i // i ∈ α}
    · obtain ⟨i₀⟩ := hα
      have hlt := hw_pos i₀
      rw [hwα0, Pi.zero_apply] at hlt
      exact lt_irrefl 0 hlt
    · rw [not_nonempty_iff] at hα
      have h_empty : IsEmpty ι :=
        ⟨fun i ↦ if h : i ∈ α then hα.false ⟨i, h⟩ else hβ.false ⟨i, h⟩⟩
      exact h_empty.false (Classical.arbitrary ι)

end Section31Counterexamples

end Papers.arxiv_2108_06495

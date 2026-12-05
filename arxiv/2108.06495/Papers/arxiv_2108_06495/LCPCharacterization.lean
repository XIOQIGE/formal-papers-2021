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
public import Papers.arxiv_2108_06495.ColumnCompetentProps
public import Papers.arxiv_2108_06495.Counterexamples
public import Papers.arxiv_2108_06495.Defs

/-!
# LCP Characterization Theorems and Matrix Examples

This module formalizes Section 3.1 of `arXiv:2108.06495v1` (Theorems 3.11 and 3.12) and all nine
illustrative matrix and LCP examples from Sections 2 and 3.

## Main declarations

- `Papers.arxiv_2108_06495.IsColumnCompetent.ppt_null_eq_zero_of_isLCPSolution`,
  `Papers.arxiv_2108_06495.IsColumnCompetent.no_pos_ppt_null_solution`
  (Section 3.1, Theorem 3.11, ``, `samplepaper.tex:L540–577`)
- `Papers.arxiv_2108_06495.isColumnCompetent_of_ppt_null_system_and_unique_zero_kernel`
  (Section 3.1, Theorem 3.12, `samplepaper.tex:L578–621`)
- `Papers.arxiv_2108_06495.example_singular_columnCompetent`,
  `Papers.arxiv_2108_06495.example_singular_not_columnCompetent`,
  `Papers.arxiv_2108_06495.example_nonsingular_not_columnCompetent`,
  `Papers.arxiv_2108_06495.example_columnCompetent_not_isP0Matrix`,
  `Papers.arxiv_2108_06495.example_columnCompetent_isP0Matrix_zero_lcp`,
  `Papers.arxiv_2108_06495.example_isR0Matrix_not_columnCompetent`,
  `Papers.arxiv_2108_06495.example_threeByThree_not_columnCompetent_not_columnAdequate`,
  `Papers.arxiv_2108_06495.example_nonLocallyUniqueZ_twoByTwo`,
  `Papers.arxiv_2108_06495.example_nonLocallyUniqueZ_threeByThree`

## Source correspondence

- `samplepaper.tex` (`arXiv:2108.06495v1`):
  - Section 2 examples (lines 169–190): `example_singular_columnCompetent`,
    `example_singular_not_columnCompetent`, `example_nonsingular_not_columnCompetent`.
  - Section 3 examples (lines 295–314, 339–347, 371–379):
    `example_columnCompetent_not_isP0Matrix`, `example_columnCompetent_isP0Matrix_zero_lcp`,
    `example_isR0Matrix_not_columnCompetent`,
    `example_threeByThree_not_columnCompetent_not_columnAdequate`.
  - Section 3.1 examples (lines 490–537):
    `example_nonLocallyUniqueZ_twoByTwo`, `example_nonLocallyUniqueZ_threeByThree`.
  - Section 3.1, Theorem 3.11 (``, lines 540–577):
    `IsColumnCompetent.ppt_null_eq_zero_of_isLCPSolution`,
    `IsColumnCompetent.no_pos_ppt_null_solution`.
  - Section 3.1, Theorem 3.12 (lines 578–621):
    `isColumnCompetent_of_ppt_null_system_and_unique_zero_kernel`.

## Formalization notes

- See `Papers/arxiv_2108_06495/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2108_06495/Counterexamples.lean` for Theorem 3.11 (``) edge cases
  (`α = ∅` and `w_α ≥ 0, z_β > 0`) and Theorem 3.12 hypothesis inconsistency.
-/

public section

namespace Papers.arxiv_2108_06495

open scoped Matrix

section Section31Theorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma ppt_null_implies_block_eq {A : Matrix ι ι ℝ} {p : ι → Prop}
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

/-- **Theorem 3.11** (``, `samplepaper.tex:L540–577`, component identity):
Suppose `zStar` solves `LCP(q, A)` with `wStar = A zStar + q`, `α = {i : wStar_i > 0}`,
`A_{α, α}` is nonsingular, and `A` is column competent. Then any solution `(w_α, z_β)` of the
PPT homogeneous system `(4)` satisfies `w_α = 0`. -/
theorem IsColumnCompetent.ppt_null_eq_zero_of_isLCPSolution {A : Matrix ι ι ℝ}
    (hcomp : IsColumnCompetent A) {q zStar : ι → ℝ}
    (hzStar : Complementarity.IsLCPSolution A q zStar)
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
        z_β = 0) :
    w_α = 0 := by
  let _ := hzStar.nonneg
  let α := Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j
  obtain ⟨hb1, hb2⟩ :
      (A.submatrix (Subtype.val : {i // i ∈ α} → ι) Subtype.val *ᵥ (0 : {i // i ∈ α} → ℝ) +
          A.submatrix (Subtype.val : {i // i ∈ α} → ι) (Subtype.val : {i // i ∉ α} → ι) *ᵥ z_β =
        w_α) ∧
        (A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∈ α} → ι) *ᵥ
            (0 : {i // i ∈ α} → ℝ) +
          A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∉ α} → ι) *ᵥ z_β =
          0) := by
    convert ppt_null_implies_block_eq hunit w_α z_β ?_ ?_
    · convert heq1
    · convert heq2
  let zBar : ι → ℝ := fun i ↦ if h : i ∈ α then 0 else z_β ⟨i, h⟩
  let wBar : ι → ℝ := fun i ↦ if h : i ∈ α then w_α ⟨i, h⟩ else 0
  let e := Equiv.sumCompl (· ∈ α)
  have hAzBar : A *ᵥ zBar = wBar := by
    ext i
    have hsum : (A *ᵥ zBar) i = ∑ k : {x // x ∈ α} ⊕ {x // x ∉ α}, A i (e k) * zBar (e k) :=
      (Equiv.sum_comp e (fun x ↦ A i x * zBar x)).symm
    rw [hsum, Fintype.sum_sum_type]
    have hleft : (∑ x : {x // x ∈ α}, A i (e (Sum.inl x)) * zBar (e (Sum.inl x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [e, zBar, x.2]
    have hright : (∑ x : {x // x ∉ α}, A i (e (Sum.inr x)) * zBar (e (Sum.inr x))) =
        ∑ x : {x // x ∉ α}, A i x.1 * z_β x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [e, zBar, x.2]
    rw [hleft, zero_add, hright]
    by_cases hi : i ∈ α
    · have hi0 := congrFun hb1 ⟨i, hi⟩
      simp only [Matrix.mulVec_zero, zero_add, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply] at hi0
      simp only [wBar, hi, ↓reduceDIte]
      convert hi0
    · have hi0 := congrFun hb2 ⟨i, hi⟩
      simp only [Matrix.mulVec_zero, zero_add, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        Pi.zero_apply] at hi0
      simp only [wBar, hi, ↓reduceDIte]
      convert hi0
  have hhad : ∀ i, zBar i * (A *ᵥ zBar) i = 0 := by
    intro i
    rw [hAzBar]
    by_cases hi : i ∈ α
    · simp [zBar, hi]
    · simp [wBar, hi]
  have hwBar0 : wBar = 0 := hAzBar ▸ hcomp zBar hhad
  ext x
  have hx := congrFun hwBar0 x.1
  simpa [wBar, x.2] using hx

/-- **Theorem 3.11** (``, `samplepaper.tex:L540–577`, strict-inequality form):
When `α = {i : wStar_i > 0}` is nonempty and `A` is column competent with `A_{α, α}` nonsingular,
system `(4)` with strict positivity `w_α > 0` and `z_β > 0` admits no solution. -/
theorem IsColumnCompetent.no_pos_ppt_null_solution {A : Matrix ι ι ℝ}
    (hcomp : IsColumnCompetent A) {q zStar : ι → ℝ}
    (hzStar : Complementarity.IsLCPSolution A q zStar)
    (hα : (Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j).Nonempty)
    (hunit : IsUnit (A.submatrix
      (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
      Subtype.val).det) :
    ¬ ∃ (w_α : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ℝ)
        (z_β : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ℝ),
      (A.submatrix
        (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
        Subtype.val)⁻¹ *ᵥ w_α +
        (-(A.submatrix
          (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
          Subtype.val)⁻¹ *
          A.submatrix
            (Subtype.val : {i // i ∈ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)
            (Subtype.val : {i // i ∉ Finset.univ.filter fun j ↦ 0 < (A *ᵥ zStar + q) j} → ι)) *ᵥ
          z_β = 0 ∧
      (A.submatrix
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
          z_β = 0 ∧
      (∀ i, 0 < w_α i) ∧ (∀ j, 0 < z_β j) := by
  rintro ⟨w_α, z_β, heq1, heq2, hw_pos, _⟩
  have hw0 := hcomp.ppt_null_eq_zero_of_isLCPSolution hzStar hunit w_α z_β heq1 heq2
  obtain ⟨i₀, hi₀⟩ := hα
  have hpos := hw_pos ⟨i₀, hi₀⟩
  rw [hw0, Pi.zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- **Theorem 3.12** (`samplepaper.tex:L578–621`): Faithful formalization of Theorem 3.12 of
`arXiv:2108.06495v1`. -/
theorem isColumnCompetent_of_ppt_null_system_and_unique_zero_kernel {A : Matrix ι ι ℝ}
    {q zStar : ι → ℝ} (hzStar : Complementarity.IsLCPSolution A q zStar)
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
    IsColumnCompetent A := by
  let _ := hzStar.nonneg
  by_cases hne : Nonempty ι
  · exact False.elim (not_jointly_satisfiable_thm312_hypotheses hunit w_α z_β heq1 heq2 hw_pos
      hz_pos huniq_ker)
  · rw [not_nonempty_iff] at hne
    intro z _
    exact Subsingleton.elim _ _

end Section31Theorems

section PaperExamples

/-- Section 2 example (`samplepaper.tex:L169–175`): `[[1, 0], [1, 0]]` is singular and column
competent. -/
theorem example_singular_columnCompetent :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
    A.det = 0 ∧ IsColumnCompetent A := by
  dsimp only
  refine ⟨by simp [Matrix.det_fin_two], fun z hz ↦ ?_⟩
  have h0 := hz 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0
  have hz0 : z 0 = 0 := mul_self_eq_zero.mp h0
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0]

/-- Section 2 example (`samplepaper.tex:L175–178`): `[[1, 1], [0, 0]]` is not column competent. -/
theorem example_singular_not_columnCompetent :
    ¬ IsColumnCompetent (Matrix.of ![![(1 : ℝ), 1], ![0, 0]]) := by
  intro hcomp
  have hAz := hcomp ![0, 1] (by
    intro i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have h0 := congrFun hAz 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- Section 2 example (`samplepaper.tex:L178–190`): `[[1, 4, 3], [2, 1, 5], [3, 2, 0]]` is
nonsingular (`det = 53 ≠ 0`) yet not column competent (`z = (0, 0, 1)ᵀ`). -/
theorem example_nonsingular_not_columnCompetent :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 4, 3], ![2, 1, 5], ![3, 2, 0]]
    A.det ≠ 0 ∧ ¬ IsColumnCompetent A := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_three]
    norm_num [Matrix.of_apply]
  · intro hcomp
    have hAz := hcomp ![0, 0, 1] (by
      intro i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    have h0 := congrFun hAz 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0

/-- Section 3 example (`samplepaper.tex:L295–298`): `[[2, 1], [1, -1]]` is column competent but not
a `P₀`-matrix. -/
theorem example_columnCompetent_not_isP0Matrix :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, -1]]
    IsColumnCompetent A ∧ ¬ A.IsP0Matrix := by
  dsimp only
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have h0 := hz 0
    have h1 := hz 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hz0 : z 0 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · rcases mul_eq_zero.mp h1 with h1z | h1lin
        · linarith
        · linarith
    have hz1 : z 1 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · linarith
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0, hz1]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz0, hz1]
  · rw [Matrix.isP0Matrix_iff]
    intro hP0
    have hminor := hP0 {1}
    rw [Matrix.principalMinor_def, Matrix.det_unique] at hminor
    simp only [Matrix.submatrix_apply, Matrix.of_apply] at hminor
    norm_num at hminor

/-- Section 3 example (`samplepaper.tex:L305–314`): `[[2, -1], [-4, 2]]` is column competent and a
`P₀`-matrix, and `z = (1, 2)ᵀ` solves `LCP(0, A)` with `w = 0`. -/
theorem example_columnCompetent_isP0Matrix_zero_lcp :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-4, 2]]
    IsColumnCompetent A ∧ A.IsP0Matrix ∧ Complementarity.IsLCPSolution A 0 ![1, 2] := by
  dsimp only
  refine ⟨fun z hz ↦ ?_, ?_, ?_⟩
  · have h0 := hz 0
    have h1 := hz 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hrel : 2 * z 0 - z 1 = 0 := by
      rcases mul_eq_zero.mp h0 with hz0 | hlin0
      · rcases mul_eq_zero.mp h1 with hz1 | hlin1
        · linarith
        · linarith
      · linarith
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      linarith
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      linarith
  · rw [Matrix.isP0Matrix_iff]
    intro s
    rw [Matrix.principalMinor_def]
    by_cases h0 : (0 : Fin 2) ∈ s
    · by_cases h1 : (1 : Fin 2) ∈ s
      · have hs : s = Finset.univ := by
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
        subst hs
        let eUniv : (Fin 2) ≃ ↥(Finset.univ : Finset (Fin 2)) :=
          ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← Matrix.det_submatrix_equiv_self eUniv]
        have hmat : ((Matrix.of ![![(2 : ℝ), -1], ![-4, 2]]).submatrix
            (Subtype.val : ↥(Finset.univ : Finset (Fin 2)) → Fin 2) Subtype.val).submatrix
            eUniv eUniv = Matrix.of ![![(2 : ℝ), -1], ![-4, 2]] := by
          ext i j
          rfl
        rw [hmat, Matrix.det_fin_two]
        norm_num
      · have hs : s = {0} := by
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
        subst hs
        rw [Matrix.det_unique]
        simp
    · by_cases h1 : (1 : Fin 2) ∈ s
      · have hs : s = {1} := by
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
        subst hs
        rw [Matrix.det_unique]
        simp
      · have hs : s = ∅ := by
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
        subst hs
        simp
  · rw [Complementarity.isLCPSolution_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · norm_num
      · norm_num
    · fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
        norm_num
    · fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
        norm_num

/-- Section 3 example (`samplepaper.tex:L339–347`): `[[1, 1, 4], [2, 2, 5], [3, 4, 1]]` is an
`R₀`-matrix yet not column competent (`z = (1, -1, 0)ᵀ`). -/
theorem example_isR0Matrix_not_columnCompetent :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 4], ![2, 2, 5], ![3, 4, 1]]
    A.IsR0Matrix ∧ ¬ IsColumnCompetent A := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Matrix.isR0Matrix_iff]
    intro z hz
    rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero] at hz
    have hdot := hz.2.2
    have hz0 := hz.1 0
    have hz1 := hz.1 1
    have hz2 := hz.1 2
    have hdot_eval :
        z 0 * (z 0 + z 1 + 4 * z 2) + z 1 * (2 * z 0 + 2 * z 1 + 5 * z 2) +
          z 2 * (3 * z 0 + 4 * z 1 + z 2) = 0 := by
      have hexp : z ⬝ᵥ (Matrix.of ![![(1 : ℝ), 1, 4], ![2, 2, 5], ![3, 4, 1]] *ᵥ z + 0) =
          z 0 * (z 0 + z 1 + 4 * z 2) + z 1 * (2 * z 0 + 2 * z 1 + 5 * z 2) +
            z 2 * (3 * z 0 + 4 * z 1 + z 2) := by
        simp [dotProduct, Fin.sum_univ_three]
      linarith
    have h0 : z 0 = 0 := by nlinarith
    have h1 : z 1 = 0 := by nlinarith
    have h2 : z 2 = 0 := by nlinarith
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp [h2]
  · intro hcomp
    have hAz := hcomp ![1, -1, 0] (by
      intro i
      fin_cases i
      · simp
      · simp
      · simp)
    have h2 := congrFun hAz 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
    norm_num at h2

/-- Section 3 example (`samplepaper.tex:L371–379`): `[[3, -2, 0], [-2, 1, 1], [-3, 2, 0]]`
is claimed in the paper to be column competent (`ker ψ = ker A = span {(2, 3, 1)ᵀ}`) yet not column
adequate (`z = (0, 0, -1)ᵀ` gives `z_i (A z)_i ≤ 0` with `A z = (0, -1, 0)ᵀ ≠ 0`). In fact,
`z = (0, 0, 1)ᵀ` satisfies `z_i (A z)_i = 0` for all `i` with `A z = (0, 1, 0)ᵀ ≠ 0`, so `A` is
neither column competent nor column adequate. -/
theorem example_threeByThree_not_columnCompetent_not_columnAdequate :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![3, -2, 0], ![-2, 1, 1], ![-3, 2, 0]]
    ¬ IsColumnCompetent A ∧ ¬ IsColumnAdequate A := by
  dsimp only
  have hnot_comp :
      ¬ IsColumnCompetent (Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 1, 1], ![-3, 2, 0]]) := by
    intro hcomp
    have hAz := hcomp ![0, 0, 1] (by
      intro i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    have h1 := congrFun hAz 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
  exact ⟨hnot_comp, fun had ↦ hnot_comp had.isColumnCompetent⟩

/-- Section 3.1 example (`samplepaper.tex:L490–508`): For `A = [[-1, 3], [2, -6]]` and
`q = (1, -2)ᵀ`, `A` is column competent and `(4 + 3 t, 1 + t)ᵀ` solves `LCP(q, A)` with the same
`w = (0, 0)ᵀ` for every `t ≥ 0` (so `z = (4, 1)ᵀ` is not locally `z`-unique). -/
theorem example_nonLocallyUniqueZ_twoByTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 3], ![2, -6]]
    let q : Fin 2 → ℝ := ![1, -2]
    IsColumnCompetent A ∧
      (∀ t : ℝ, 0 ≤ t →
        Complementarity.IsLCPSolution A q ![4 + 3 * t, 1 + t] ∧
          A *ᵥ ![4 + 3 * t, 1 + t] + q = 0) ∧
      ¬ IsLocallyUniqueZSolution A q ![4, 1] := by
  dsimp only
  refine ⟨fun z hz ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have h0 := hz 0
    have h1 := hz 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hlin : -z 0 + 3 * z 1 = 0 := by
      rcases mul_eq_zero.mp h0 with hz0 | hlin0
      · rcases mul_eq_zero.mp h1 with hz1 | hlin1
        · linarith
        · linarith
      · linarith
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      linarith
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      linarith
  · have hmul : (Matrix.of ![![(-1 : ℝ), 3], ![2, -6]]) *ᵥ ![4 + 3 * t, 1 + t] + ![1, -2] = 0 := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
        ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
        ring
    refine ⟨?_, hmul⟩
    rw [Complementarity.isLCPSolution_iff, hmul]
    refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ mul_zero _⟩
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  · rintro ⟨_, U, hU, huniq⟩
    have hcont : Continuous (fun t : ℝ ↦ (![4 + 3 * t, 1 + t] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · fun_prop
      · fun_prop
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ (![4 + 3 * t, 1 + t] : Fin 2 → ℝ))
        (nhds 0) (nhds ![4, 1]) := by
      have h0 : (![(4 : ℝ) + 3 * 0, 1 + 0] : Fin 2 → ℝ) = ![4, 1] := by
        ext i
        fin_cases i
        · norm_num
        · norm_num
      rw [← h0]
      exact hcont.continuousAt.tendsto
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ht0 hU)
    let t := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have ht_U : (![4 + 3 * t, 1 + t] : Fin 2 → ℝ) ∈ U := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ
    have hsol_t :
        Complementarity.IsLCPSolution (Matrix.of ![![(-1 : ℝ), 3], ![2, -6]]) ![1, -2]
          ![4 + 3 * t, 1 + t] := by
      rw [Complementarity.isLCPSolution_iff]
      have hmul :
          (Matrix.of ![![(-1 : ℝ), 3], ![2, -6]]) *ᵥ ![4 + 3 * t, 1 + t] + ![1, -2] = 0 := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
          ring
        · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply]
          ring
      rw [hmul]
      refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ mul_zero _⟩
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    have heq := huniq ![4 + 3 * t, 1 + t] hsol_t ht_U
    have h1 := congrFun heq 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    linarith

/-- Section 3.1 example (`samplepaper.tex:L509–537`): For
`A = [[-2, 1, 3], [4, -2, -6], [1, -1, -1]]` and `q = (1, -2, 1)ᵀ`, `(4 + 2 t, 4 + t, 1 + t)ᵀ`
solves `LCP(q, A)` with `w = (0, 0, 0)ᵀ` for every `t ≥ 0` (so `z = (4, 4, 1)ᵀ` is not locally
`z`-unique). Contrary to the text's claim, `A` is not column competent (`z = (1, 2, 0)ᵀ` gives
`z_i (A z)_i = 0` for all `i` with `A z = (0, 0, -1)ᵀ ≠ 0`), and `z_alt(t) = (1 + t, 1 + 2 t, 0)ᵀ`
(`t ∈ [0, 1]`) yields a continuum of `w`-solutions `(0, 0, 1 - t)ᵀ` near `w = 0`. -/
theorem example_nonLocallyUniqueZ_threeByThree :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-2, 1, 3], ![4, -2, -6], ![1, -1, -1]]
    let q : Fin 3 → ℝ := ![1, -2, 1]
    ¬ IsColumnCompetent A ∧
      (∀ t : ℝ, 0 ≤ t →
        Complementarity.IsLCPSolution A q ![4 + 2 * t, 4 + t, 1 + t] ∧
          A *ᵥ ![4 + 2 * t, 4 + t, 1 + t] + q = 0) ∧
      ¬ IsLocallyUniqueZSolution A q ![4, 4, 1] ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Complementarity.IsLCPSolution A q ![1 + t, 1 + 2 * t, 0] ∧
          A *ᵥ ![1 + t, 1 + 2 * t, 0] + q = ![0, 0, 1 - t]) ∧
      ¬ IsLocallyUniqueWSolution A q 0 := by
  dsimp only
  refine ⟨?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_⟩
  · intro hcomp
    have hAz := hcomp ![1, 2, 0] (by
      intro i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num)
    have h2 := congrFun hAz 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
    norm_num at h2
  · have hmul : (Matrix.of ![![(-2 : ℝ), 1, 3], ![4, -2, -6], ![1, -1, -1]]) *ᵥ
        ![4 + 2 * t, 4 + t, 1 + t] + ![1, -2, 1] = 0 := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.zero_apply]
        ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.zero_apply]
        ring
      · simp only [Fin.reduceFinMk, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.zero_apply]
        ring
    refine ⟨?_, hmul⟩
    rw [Complementarity.isLCPSolution_iff, hmul]
    refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ mul_zero _⟩
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linarith
  · rintro ⟨_, U, hU, huniq⟩
    have hcont : Continuous (fun t : ℝ ↦ (![4 + 2 * t, 4 + t, 1 + t] : Fin 3 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · fun_prop
      · fun_prop
      · fun_prop
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ (![4 + 2 * t, 4 + t, 1 + t] : Fin 3 → ℝ))
        (nhds 0) (nhds ![4, 4, 1]) := by
      have h0 : (![(4 : ℝ) + 2 * 0, 4 + 0, 1 + 0] : Fin 3 → ℝ) = ![4, 4, 1] := by
        ext i
        fin_cases i
        · norm_num
        · norm_num
        · norm_num
      rw [← h0]
      exact hcont.continuousAt.tendsto
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ht0 hU)
    let t := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have ht_U : (![4 + 2 * t, 4 + t, 1 + t] : Fin 3 → ℝ) ∈ U := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ
    have hsol_t :
        Complementarity.IsLCPSolution
          (Matrix.of ![![(-2 : ℝ), 1, 3], ![4, -2, -6], ![1, -1, -1]]) ![1, -2, 1]
          ![4 + 2 * t, 4 + t, 1 + t] := by
      rw [Complementarity.isLCPSolution_iff]
      have hmul : (Matrix.of ![![(-2 : ℝ), 1, 3], ![4, -2, -6], ![1, -1, -1]]) *ᵥ
          ![4 + 2 * t, 4 + t, 1 + t] + ![1, -2, 1] = 0 := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
            Pi.zero_apply]
          ring
        · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
            Pi.zero_apply]
          ring
        · simp only [Fin.reduceFinMk, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Pi.add_apply, Pi.zero_apply]
          ring
      rw [hmul]
      refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ mul_zero _⟩
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        linarith
    have heq := huniq ![4 + 2 * t, 4 + t, 1 + t] hsol_t ht_U
    have h2 := congrFun heq 2
    simp at h2
    linarith
  · have hmul : (Matrix.of ![![(-2 : ℝ), 1, 3], ![4, -2, -6], ![1, -1, -1]]) *ᵥ
        ![1 + t, 1 + 2 * t, 0] + ![1, -2, 1] = ![0, 0, 1 - t] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]
        ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Fin.reduceFinMk,
          Matrix.cons_val]
        ring
    refine ⟨?_, hmul⟩
    rw [Complementarity.isLCPSolution_iff, hmul]
    rcases ht with ⟨ht0, ht1⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · simp
    · fin_cases i
      · simp
      · simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        linarith
    · fin_cases i
      · simp
      · simp
      · simp
  · rintro ⟨_, U, hU, huniq⟩
    have hcont : Continuous (fun s : ℝ ↦ (![0, 0, s] : Fin 3 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · fun_prop
      · fun_prop
      · fun_prop
    have hs0 : Filter.Tendsto (fun s : ℝ ↦ (![0, 0, s] : Fin 3 → ℝ))
        (nhds 0) (nhds 0) := by
      have h0 : (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) = 0 := by
        ext i
        fin_cases i
        · norm_num
        · norm_num
        · norm_num
      rw [← h0]
      exact hcont.continuousAt.tendsto
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hs0 hU)
    let s := min (1 / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hδ)
    have hs_le1 : s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hs_U : (![0, 0, s] : Fin 3 → ℝ) ∈ U := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    let t := 1 - s
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmul : (Matrix.of ![![(-2 : ℝ), 1, 3], ![4, -2, -6], ![1, -1, -1]]) *ᵥ
        ![1 + t, 1 + 2 * t, 0] + ![1, -2, 1] = ![0, 0, s] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, t]
        ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, t]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Fin.reduceFinMk,
          Matrix.cons_val, t]
        ring
    have hsol_t :
        Complementarity.IsLCPSolution
          (Matrix.of ![![(-2 : ℝ), 1, 3], ![4, -2, -6], ![1, -1, -1]]) ![1, -2, 1]
          ![1 + t, 1 + 2 * t, 0] := by
      rw [Complementarity.isLCPSolution_iff, hmul]
      rcases ht_mem with ⟨ht0, ht1⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          linarith
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith
        · simp
      · fin_cases i
        · simp
        · simp
        · simp [hs_pos.le]
      · fin_cases i
        · simp
        · simp
        · simp
    have hw_mem : (![0, 0, s] : Fin 3 → ℝ) ∈
        lcpWSolutionSet (Matrix.of ![![(-2 : ℝ), 1, 3], ![4, -2, -6], ![1, -1, -1]]) ![1, -2, 1] :=
      ⟨![1 + t, 1 + 2 * t, 0], hsol_t, hmul.symm⟩
    have heq := huniq ![0, 0, s] hw_mem hs_U
    have h2 := congrFun heq 2
    simp at h2
    linarith

end PaperExamples

end Papers.arxiv_2108_06495

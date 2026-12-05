module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Tolosa, "Two eigenvectors for the
   price of one", arXiv:2106.13595 (v1), https://arxiv.org/abs/2106.13595. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13595.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Eigenvectors and Generalized Eigenvectors for $3 \times 3$ Matrices (`arXiv:2106.13595v1`)

This module formalizes Section 2 (`main.tex:161-318`), Section 3 (`main.tex:324-348`), and the
$3 \times 3$ summary items of Section 4 (`main.tex:374-413`) of Juan Tolosa, *Two eigenvectors
for the price of one* (`arXiv:2106.13595v1`), over an arbitrary field `K` together with the
worked rational examples from Section 2 and a counterexample documenting the Section 3
generalized-eigenvector erratum.

## Main declarations

- `Papers.arxiv_2106_13595.mul_two_ne_zero_of_three_distinct`,
  `span_col_eq_eigenspace_of_three_distinct`: when `A` has three distinct eigenvalues
  `μ₁, μ₂, μ₃`, the product `(A - μ₂ • 1) * (A - μ₃ • 1)` is nonzero and any nonzero column
  spans the `μ₁`-eigenspace (with cyclic permutations `three_distinct_second_eigenvalue` and
  `three_distinct_third_eigenvalue`).
- `Papers.arxiv_2106_13595.simple_double_finrank_eigenspace_second_dichotomy`,
  `simple_double_subcase1_eigenspace`, `simple_double_subcase2_jordanChain`: when `μ₁` is simple
  and `μ₂` is double, the dimension of the `μ₂`-eigenspace is `2` iff
  `(A - μ₂ • 1) * (A - μ₁ • 1) = 0`; when it is `1`, any column `w` of `A - μ₁ • 1` with
  `v₂ = (A - μ₂ • 1).mulVec w ≠ 0` forms a length-2 Jordan chain `(v₂, w)` extending any
  `μ₁`-eigenvector `v₁` to a linearly independent triple `![v₁, v₂, w]`.
- `Papers.arxiv_2106_13595.triple_case1_finrank_iff`,
  `triple_case2_sq_and_span_col`, `triple_case2_jordanChain`,
  `triple_case3_sq_eq_zero_and_jordanChain`: classification of triple-eigenvalue $3 \times 3$
  matrices by eigenspace dimension `3`, `1`, or `2`.
- `Papers.arxiv_2106_13595.tripleEigenvalue_case2_naive_condition_counterexample`: counterexample
  showing that `v₁ ∉ ker (A - μ • 1)` does not suffice in Case 2 (`main.tex:336`); the sharp
  condition is `v₁ ∉ ker ((A - μ • 1) ^ 2)`.

## Source correspondence

- `main.tex` (`arXiv:2106.13595v1`), Sections 2–4
  (lines 161–348 and 374–413).

## Formalization Notes

- At `main.tex:336` (Section 3, item 2), the paper states that in the triple-eigenvalue case
  with 1-dimensional eigenspace, picking any nonzero vector `v₁` not in `ker (A - λ I)` yields
  an eigenvector `v₃ = (A - λ I)^2 v₁` and two generalized eigenvectors `v₂ = (A - λ I) v₁` and
  `v₁`. When `v₁ ∈ ker ((A - λ I)^2) \ ker (A - λ I)`, we have `v₃ = 0`. Both the sharp theorem
  (`triple_case2_jordanChain`) and a rational counterexample
  (`tripleEigenvalue_case2_naive_condition_counterexample`) are proved below.
-/

public section

namespace Papers.arxiv_2106_13595

section PrivateHelpers

variable {K : Type*} [Field K]

private theorem rank_eq_finrank_range_mulVecLin (B : Matrix (Fin 3) (Fin 3) K) :
    B.rank = Module.finrank K (LinearMap.range B.mulVecLin) := by
  rw [Matrix.rank_eq_finrank_span_cols, ← range_mulVecLin_eq_span_cols]

private theorem rank_eq_zero_iff_eq_zero (B : Matrix (Fin 3) (Fin 3) K) :
    B.rank = 0 ↔ B = 0 := by
  rw [rank_eq_finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro hB
    ext i j
    have hj : B.mulVecLin (Pi.single j 1) = 0 := by rw [hB]; rfl
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hj i
  · rintro rfl; ext x i; simp

private theorem range_sq_le_range (B : Matrix (Fin 3) (Fin 3) K) :
    LinearMap.range (B ^ 2).mulVecLin ≤ LinearMap.range B.mulVecLin := by
  rintro _ ⟨x, rfl⟩
  exact ⟨B.mulVec x, by simp [sq, Matrix.mulVec_mulVec]⟩

private theorem ker_le_ker_sq (B : Matrix (Fin 3) (Fin 3) K) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker (B ^ 2).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [sq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

private theorem exists_nonzero_mem_of_finrank_eq_one {E : Submodule K (Fin 3 → K)}
    (hdim : Module.finrank K E = 1) : ∃ v ∈ E, v ≠ 0 := by
  have hne : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private theorem sub_smul_mulVec_of_mem_eigenspace {A : Matrix (Fin 3) (Fin 3) K}
    {μ ν : K} {v : Fin 3 → K} (hv : v ∈ Module.End.eigenspace A.mulVecLin μ) :
    (A - ν • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec v = (μ - ν) • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]

private theorem isEigenvector_rat_of_mulVec {A : Matrix (Fin 3) (Fin 3) ℚ} {μ : ℚ}
    {v : Fin 3 → ℚ} (hv0 : v ≠ 0) (hv : ∀ i : Fin 3, (A.mulVec v) i = (μ • v) i) :
    isEigenvector A μ v :=
  (isEigenvector_iff A μ v).mpr ⟨hv0, funext hv⟩

private theorem linearIndependent_two_rat {u v : Fin 3 → ℚ}
    (h : ∀ g₀ g₁ : ℚ,
      g₀ * u 0 + g₁ * v 0 = 0 → g₀ * u 1 + g₁ * v 1 = 0 → g₀ * u 2 + g₁ * v 2 = 0 →
      g₀ = 0 ∧ g₁ = 0) :
    LinearIndependent ℚ (![u, v] : Fin 2 → Fin 3 → ℚ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congr_fun hg 0
  have h1 := congr_fun hg 1
  have h2 := congr_fun hg 2
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1 h2
  obtain ⟨hg0, hg1⟩ := h (g 0) (g 1) h0 h1 h2
  intro i; fin_cases i <;> assumption

end PrivateHelpers

section ThreeDistinct

variable {K : Type*} [Field K]

/-- If `A` has characteristic polynomial `(X - C μ₁) * (X - C μ₂) * (X - C μ₃)`, then
`(A - μ₁ • 1) * ((A - μ₂ • 1) * (A - μ₃ • 1)) = 0` (`main.tex:167-168`). -/
theorem mul_three_distinct_eq_zero (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃)) :
    (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))) = 0 :=
  mul_sub_smul_eq_zero_of_charpoly_eq_mul_three A hcp

/-- When `μ₁, μ₂, μ₃` are distinct eigenvalues of `A`, the `μ₁`-eigenspace has dimension `1`. -/
theorem finrank_eigenspace_eq_one_of_three_distinct (A : Matrix (Fin 3) (Fin 3) K)
    {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃))
    (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ₁) = 1 := by
  have hcp' : A.charpoly = (Polynomial.X - Polynomial.C μ₁) *
      ((Polynomial.X - Polynomial.C μ₂) * (Polynomial.X - Polynomial.C μ₃)) := by
    rw [hcp, mul_assoc]
  refine finrank_eigenspace_eq_one_of_charpoly_eq_mul A hcp' ?_
  simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h13]

/-- When `μ₁, μ₂, μ₃` are distinct eigenvalues of `A`, `(A - μ₂ • 1) * (A - μ₃ • 1) ≠ 0`
(`main.tex:196-200`). -/
theorem mul_two_ne_zero_of_three_distinct (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃))
    (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) :
    (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K)) ≠ 0 := by
  obtain ⟨v₁, hv₁, hv₁0⟩ := exists_nonzero_mem_of_finrank_eq_one
    (finrank_eigenspace_eq_one_of_three_distinct A hcp h12 h13)
  intro hzero
  have hact : ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).mulVec v₁ =
      ((μ₁ - μ₂) * (μ₁ - μ₃)) • v₁ := by
    rw [← Matrix.mulVec_mulVec, sub_smul_mulVec_of_mem_eigenspace hv₁, Matrix.mulVec_smul,
      sub_smul_mulVec_of_mem_eigenspace hv₁, smul_smul, mul_comm (μ₁ - μ₃)]
  rw [hzero, Matrix.zero_mulVec] at hact
  exact hv₁0 ((smul_eq_zero.mp hact.symm).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)))

/-- Every nonzero column of `(A - μ₂ • 1) * (A - μ₃ • 1)` is an eigenvector of `A` for `μ₁`
(`main.tex:168-170, 377-378`). -/
theorem isEigenvector_col_of_three_distinct (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃))
    {j : Fin 3}
    (hj : ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j ≠ 0) :
    isEigenvector A μ₁
      (((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j) :=
  isEigenvector_col_of_sub_smul_mul_eq_zero (mul_three_distinct_eq_zero A hcp) hj

/-- Any nonzero column of `(A - μ₂ • 1) * (A - μ₃ • 1)` spans the `μ₁`-eigenspace when
`μ₁, μ₂, μ₃` are distinct. -/
theorem span_col_eq_eigenspace_of_three_distinct (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃))
    (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) {j : Fin 3}
    (hj : ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j ≠ 0) :
    Submodule.span K
      {((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j} =
      Module.End.eigenspace A.mulVecLin μ₁ := by
  have heig := (isEigenvector_iff_mem_eigenspace _ _ _).mp
    (isEigenvector_col_of_three_distinct A hcp hj)
  exact span_singleton_eq_eigenspace_of_finrank_eq_one heig.1 heig.2
    (finrank_eigenspace_eq_one_of_three_distinct A hcp h12 h13)

/-- There exists a column of `(A - μ₂ • 1) * (A - μ₃ • 1)` that is an eigenvector for `μ₁` and
spans the `μ₁`-eigenspace (`main.tex:196`). -/
theorem exists_col_isEigenvector_of_three_distinct (A : Matrix (Fin 3) (Fin 3) K)
    {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃))
    (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) :
    ∃ j : Fin 3,
      isEigenvector A μ₁
        (((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j) ∧
      Submodule.span K
        {((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j} =
        Module.End.eigenspace A.mulVecLin μ₁ := by
  obtain ⟨j, hj⟩ := exists_col_ne_zero_of_ne_zero
    (mul_two_ne_zero_of_three_distinct A hcp h12 h13)
  exact ⟨j, isEigenvector_col_of_three_distinct A hcp hj,
    span_col_eq_eigenspace_of_three_distinct A hcp h12 h13 hj⟩

/-- Cyclic permutation for `μ₂`: `(A - μ₁ • 1) * (A - μ₃ • 1) ≠ 0` and any nonzero column
is an eigenvector for `μ₂` spanning its eigenspace (`main.tex:378`). -/
theorem three_distinct_second_eigenvalue (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃))
    (h12 : μ₁ ≠ μ₂) (h23 : μ₂ ≠ μ₃) :
    (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K)) ≠ 0 ∧
    ∀ {j : Fin 3},
      ((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j ≠ 0 →
      isEigenvector A μ₂
        (((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j) ∧
      Submodule.span K
        {((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₃ • (1 : Matrix (Fin 3) (Fin 3) K))).col j} =
        Module.End.eigenspace A.mulVecLin μ₂ := by
  have hcp2 : A.charpoly = (Polynomial.X - Polynomial.C μ₂) *
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₃) := by
    rw [hcp, mul_comm (Polynomial.X - Polynomial.C μ₁)]
  refine ⟨mul_two_ne_zero_of_three_distinct A hcp2 h12.symm h23, fun hj ↦ ?_⟩
  exact ⟨isEigenvector_col_of_three_distinct A hcp2 hj,
    span_col_eq_eigenspace_of_three_distinct A hcp2 h12.symm h23 hj⟩

/-- Cyclic permutation for `μ₃`: `(A - μ₁ • 1) * (A - μ₂ • 1) ≠ 0` and any nonzero column
is an eigenvector for `μ₃` spanning its eigenspace (`main.tex:378`). -/
theorem three_distinct_third_eigenvalue (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃))
    (h13 : μ₁ ≠ μ₃) (h23 : μ₂ ≠ μ₃) :
    (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ≠ 0 ∧
    ∀ {j : Fin 3},
      ((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K))).col j ≠ 0 →
      isEigenvector A μ₃
        (((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K))).col j) ∧
      Submodule.span K
        {((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K))).col j} =
        Module.End.eigenspace A.mulVecLin μ₃ := by
  have hcp3 : A.charpoly = (Polynomial.X - Polynomial.C μ₃) *
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
    rw [hcp, mul_comm _ (Polynomial.X - Polynomial.C μ₃), ← mul_assoc]
  refine ⟨mul_two_ne_zero_of_three_distinct A hcp3 h13.symm h23.symm, fun hj ↦ ?_⟩
  exact ⟨isEigenvector_col_of_three_distinct A hcp3 hj,
    span_col_eq_eigenspace_of_three_distinct A hcp3 h13.symm h23.symm hj⟩

/-- Worked example with three distinct rational eigenvalues `1, 2, -2` (`main.tex:170-195`). -/
def exampleThreeDistinctMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![7, -4, -5; 3, -2, -3; 6, -4, -4]

/-- Verification of the characteristic polynomial, product `(A - 2I)(A + 2I)`, and eigenvector
for `λ₁ = 1` in `exampleThreeDistinctMatrix` (`main.tex:176-195`). -/
theorem example_three_distinct_properties :
    exampleThreeDistinctMatrix.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X - Polynomial.C (-2)) ∧
    (exampleThreeDistinctMatrix - (2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
      (exampleThreeDistinctMatrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) =
      !![3, 0, -3; -3, 0, 3; 6, 0, -6] ∧
    ((exampleThreeDistinctMatrix - (2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
      (exampleThreeDistinctMatrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ))).col 0 =
      ![3, -3, 6] ∧
    isEigenvector exampleThreeDistinctMatrix 1 ![3, -3, 6] ∧
    isEigenvector exampleThreeDistinctMatrix 1 ![1, -1, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [exampleThreeDistinctMatrix, Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix]
    ring_nf
    ext k
    rcases k with _ | _ | _ | _ | k <;> simp [sq] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleThreeDistinctMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i
    fin_cases i <;>
      simp [exampleThreeDistinctMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · refine isEigenvector_rat_of_mulVec (by decide) fun i ↦ ?_
    fin_cases i <;>
      simp [exampleThreeDistinctMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  · refine isEigenvector_rat_of_mulVec (by decide) fun i ↦ ?_
    fin_cases i <;>
      simp [exampleThreeDistinctMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num

end ThreeDistinct

section SimpleAndDouble

variable {K : Type*} [Field K]

/-- If `A.charpoly = (X - C μ₁) * (X - C μ₂) ^ 2`, then `(A - μ₁ • 1) * (A - μ₂ • 1) ^ 2 = 0`
and `(A - μ₂ • 1) ^ 2 * (A - μ₁ • 1) = 0` (`main.tex:211, 250, 381`). -/
theorem simple_double_mul_sq_eq_zero (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2) :
    (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 = 0 ∧
    (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 *
      (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) = 0 := by
  set B₁ := A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)
  set B₂ := A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)
  have hcp3 : A.charpoly = (Polynomial.X - Polynomial.C μ₁) *
      (Polynomial.X - Polynomial.C μ₂) * (Polynomial.X - Polynomial.C μ₂) := by
    rw [hcp, sq, mul_assoc]
  have h1 : B₁ * B₂ ^ 2 = 0 := by
    rw [sq, ← mul_assoc]
    have hch := mul_three_distinct_eq_zero A hcp3
    rwa [← mul_assoc] at hch
  have hcomm : B₂ * B₁ = B₁ * B₂ := commute_sub_smul_one A μ₁ μ₂
  refine ⟨h1, ?_⟩
  calc B₂ ^ 2 * B₁ = B₂ * (B₂ * B₁) := by rw [sq, mul_assoc]
    _ = B₂ * (B₁ * B₂) := by rw [hcomm]
    _ = (B₂ * B₁) * B₂ := by rw [mul_assoc]
    _ = (B₁ * B₂) * B₂ := by rw [hcomm]
    _ = B₁ * B₂ ^ 2 := by rw [mul_assoc, ← sq]
    _ = 0 := h1

/-- For a simple eigenvalue `μ₁` and double eigenvalue `μ₂`, the `μ₁`-eigenspace has
dimension `1` (`main.tex:213-214`). -/
theorem simple_double_finrank_eigenspace_first (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2)
    (h12 : μ₁ ≠ μ₂) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ₁) = 1 := by
  refine finrank_eigenspace_eq_one_of_charpoly_eq_mul A hcp ?_
  simp [sub_ne_zero.mpr h12]

/-- `(A - μ₂ • 1) ^ 2 ≠ 0` when `μ₁ ≠ μ₂` is simple and `μ₂` is double. -/
theorem simple_double_sq_ne_zero (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2)
    (h12 : μ₁ ≠ μ₂) :
    (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 ≠ 0 := by
  obtain ⟨v₁, hv₁, hv₁0⟩ := exists_nonzero_mem_of_finrank_eq_one
    (simple_double_finrank_eigenspace_first A hcp h12)
  intro hzero
  have hact : ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).mulVec v₁ =
      (μ₁ - μ₂) ^ 2 • v₁ := by
    rw [sq, ← Matrix.mulVec_mulVec, sub_smul_mulVec_of_mem_eigenspace hv₁, Matrix.mulVec_smul,
      sub_smul_mulVec_of_mem_eigenspace hv₁, smul_smul, ← sq]
  rw [hzero, Matrix.zero_mulVec] at hact
  exact hv₁0 ((smul_eq_zero.mp hact.symm).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr h12)))

/-- Any nonzero column of `(A - μ₂ • 1) ^ 2` is an eigenvector for `μ₁` and spans the
`μ₁`-eigenspace (`main.tex:381`). -/
theorem simple_double_span_col_sq_eq_eigenspace (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2)
    (h12 : μ₁ ≠ μ₂) {j : Fin 3}
    (hj : ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).col j ≠ 0) :
    isEigenvector A μ₁ (((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).col j) ∧
    Submodule.span K {((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).col j} =
      Module.End.eigenspace A.mulVecLin μ₁ := by
  have heig := isEigenvector_col_of_sub_smul_mul_eq_zero
    (simple_double_mul_sq_eq_zero A hcp).1 hj
  have hmem := (isEigenvector_iff_mem_eigenspace _ _ _).mp heig
  exact ⟨heig, span_singleton_eq_eigenspace_of_finrank_eq_one hmem.1 hmem.2
    (simple_double_finrank_eigenspace_first A hcp h12)⟩

/-- Rank and range–kernel identity: `(A - μ₁ • 1).rank = 2`,
`finrank (ker ((A - μ₂ • 1) ^ 2).mulVecLin) = 2`, and
`range (A - μ₁ • 1).mulVecLin = ker ((A - μ₂ • 1) ^ 2).mulVecLin` (`main.tex:213-214, 251-256`). -/
theorem simple_double_rank_and_range_eq_ker_sq (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2)
    (h12 : μ₁ ≠ μ₂) :
    (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).rank = 2 ∧
    Module.finrank K
      (LinearMap.ker ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).mulVecLin) = 2 ∧
    LinearMap.range (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVecLin =
      LinearMap.ker ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).mulVecLin := by
  set B₁ := A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)
  set B₂ := A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)
  have hrn := finrank_eigenspace_add_rank_sub_smul A μ₁
  rw [simple_double_finrank_eigenspace_first A hcp h12, Fintype.card_fin,
    show A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K) = B₁ from rfl] at hrn
  have hrank : B₁.rank = 2 := by omega
  have hle : LinearMap.range B₁.mulVecLin ≤ LinearMap.ker (B₂ ^ 2).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, (simple_double_mul_sq_eq_zero A hcp).2, Matrix.zero_mulVec]
  have hdim_ge : 2 ≤ Module.finrank K (LinearMap.ker (B₂ ^ 2).mulVecLin) := by
    calc 2 = B₁.rank := hrank.symm
      _ = Module.finrank K (LinearMap.range B₁.mulVecLin) :=
        rank_eq_finrank_range_mulVecLin B₁
      _ ≤ Module.finrank K (LinearMap.ker (B₂ ^ 2).mulVecLin) := Submodule.finrank_mono hle
  have hdim_le : Module.finrank K (LinearMap.ker (B₂ ^ 2).mulVecLin) ≤ 3 := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.ker (B₂ ^ 2).mulVecLin)
  have hdim_ne3 : Module.finrank K (LinearMap.ker (B₂ ^ 2).mulVecLin) ≠ 3 := by
    intro h3
    have htop : LinearMap.ker (B₂ ^ 2).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using h3)
    apply simple_double_sq_ne_zero A hcp h12
    ext i j
    have hj : (B₂ ^ 2).mulVecLin (Pi.single j 1) = 0 := by
      rw [← LinearMap.mem_ker, htop]; trivial
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hj i
  have hkerdim : Module.finrank K (LinearMap.ker (B₂ ^ 2).mulVecLin) = 2 := by omega
  refine ⟨hrank, hkerdim, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  rw [← rank_eq_finrank_range_mulVecLin, hrank, hkerdim]

/-- Dimension dichotomy for the double eigenvalue `μ₂`: `finrank (eigenspace A μ₂) ∈ {1, 2}`,
equals `2` iff `(A - μ₂ • 1) * (A - μ₁ • 1) = 0`, and equals `1` iff
`(A - μ₂ • 1) * (A - μ₁ • 1) ≠ 0` (`main.tex:209-216, 247-253, 384-390`). -/
theorem simple_double_finrank_eigenspace_second_dichotomy (A : Matrix (Fin 3) (Fin 3) K)
    {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2)
    (h12 : μ₁ ≠ μ₂) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) ∈ ({1, 2} : Set ℕ) ∧
    (Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) = 2 ↔
      (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) = 0) ∧
    (Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) = 1 ↔
      (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) ≠ 0) := by
  set B₁ := A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)
  set B₂ := A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)
  have hchar : A.mulVecLin.charpoly = A.charpoly := Matrix.charpoly_toLin' A
  have hroot : A.mulVecLin.charpoly.IsRoot μ₂ := by rw [hchar, hcp]; simp
  have heig : Module.End.HasEigenvalue A.mulVecLin μ₂ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin μ₂).mpr hroot
  have hpos : 1 ≤ Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) := by
    have hne : Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) ≠ 0 :=
      fun h0 ↦ heig (Submodule.finrank_eq_zero.mp h0)
    omega
  obtain ⟨hrank, hkerdim, hrange_ker⟩ := simple_double_rank_and_range_eq_ker_sq A hcp h12
  have hle2 : Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) ≤ 2 := by
    rw [← ker_sub_smul_mulVecLin_eq_eigenspace, ← hkerdim]
    exact Submodule.finrank_mono (ker_le_ker_sq B₂)
  have hiff2 : Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) = 2 ↔ B₂ * B₁ = 0 := by
    constructor
    · intro h2
      have heq : LinearMap.ker B₂.mulVecLin = LinearMap.ker (B₂ ^ 2).mulVecLin := by
        apply Submodule.eq_of_le_of_finrank_eq (ker_le_ker_sq B₂)
        rw [ker_sub_smul_mulVecLin_eq_eigenspace, h2, hkerdim]
      rw [← hrange_ker] at heq
      ext i j
      have hj : B₁.mulVecLin (Pi.single j 1) ∈ LinearMap.ker B₂.mulVecLin := by
        rw [heq]; exact ⟨Pi.single j 1, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec] at hj
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hj i
    · intro hmul0
      have hle' : LinearMap.range B₁.mulVecLin ≤ Module.End.eigenspace A.mulVecLin μ₂ := by
        rw [← ker_sub_smul_mulVecLin_eq_eigenspace]
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hmul0, Matrix.zero_mulVec]
      have hge2 : 2 ≤ Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) := by
        calc 2 = B₁.rank := hrank.symm
          _ = Module.finrank K (LinearMap.range B₁.mulVecLin) :=
            rank_eq_finrank_range_mulVecLin B₁
          _ ≤ Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) :=
            Submodule.finrank_mono hle'
      omega
  refine ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega, hiff2, ?_⟩
  constructor
  · intro h1 h0; have := hiff2.mpr h0; omega
  · intro hne; have hne2 : Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) ≠ 2 :=
      fun h2 ↦ hne (hiff2.mp h2); omega

/-- Subcase 1 (`(A - μ₂ • 1) * (A - μ₁ • 1) = 0`): every nonzero column of `A - μ₁ • 1` is an
eigenvector for `μ₂`, and any two linearly independent columns span the `μ₂`-eigenspace
(`main.tex:209-216, 385-386`). -/
theorem simple_double_subcase1_eigenspace (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2)
    (h12 : μ₁ ≠ μ₂)
    (hsub1 : (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) = 0) :
    (∀ {j : Fin 3}, (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j ≠ 0 →
      isEigenvector A μ₂ ((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j)) ∧
    (∀ {j₁ j₂ : Fin 3},
      LinearIndependent K
        ![(A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j₁,
          (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j₂] →
      Submodule.span K
        {(A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j₁,
         (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j₂} =
        Module.End.eigenspace A.mulVecLin μ₂) := by
  have hdim2 : Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) = 2 :=
    (simple_double_finrank_eigenspace_second_dichotomy A hcp h12).2.1.mpr hsub1
  refine ⟨fun hj ↦ isEigenvector_col_of_sub_smul_mul_eq_zero hsub1 hj, fun hli ↦ ?_⟩
  have hm₁ := ((isEigenvector_iff_mem_eigenspace _ _ _).mp
    (isEigenvector_col_of_sub_smul_mul_eq_zero hsub1 (hli.ne_zero 0))).2
  have hm₂ := ((isEigenvector_iff_mem_eigenspace _ _ _).mp
    (isEigenvector_col_of_sub_smul_mul_eq_zero hsub1 (hli.ne_zero 1))).2
  exact span_pair_eq_of_finrank_eq_two hm₁ hm₂ hli hdim2

/-- Worked example for Subcase 1 (`λ₁ = 1` simple, `λ₂ = -2` double with 2-dimensional
eigenspace, `main.tex:218-245`). -/
def exampleSimpleDoubleSubcase1Matrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![4, -9, -6; -6, 7, 6; 12, -18, -14]

/-- Verification of `exampleSimpleDoubleSubcase1Matrix` (`main.tex:224-244`). -/
theorem example_simple_double_subcase1_properties :
    exampleSimpleDoubleSubcase1Matrix.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-2)) ^ 2 ∧
    (exampleSimpleDoubleSubcase1Matrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
      (exampleSimpleDoubleSubcase1Matrix - (1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) = 0 ∧
    isEigenvector exampleSimpleDoubleSubcase1Matrix 1 ![1, -1, 2] ∧
    isEigenvector exampleSimpleDoubleSubcase1Matrix (-2) ![1, -2, 4] ∧
    isEigenvector exampleSimpleDoubleSubcase1Matrix (-2) ![-3, 2, -6] ∧
    Submodule.span ℚ ({![1, -2, 4], ![-3, 2, -6]} : Set (Fin 3 → ℚ)) =
      Module.End.eigenspace exampleSimpleDoubleSubcase1Matrix.mulVecLin (-2) := by
  have hcp : exampleSimpleDoubleSubcase1Matrix.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-2)) ^ 2 := by
    simp [exampleSimpleDoubleSubcase1Matrix, Matrix.charpoly, Matrix.det_fin_three,
      Matrix.charmatrix]
    ring_nf
    ext k
    rcases k with _ | _ | _ | _ | k <;> simp [sq] <;> ring
  have hmul :
      (exampleSimpleDoubleSubcase1Matrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
        (exampleSimpleDoubleSubcase1Matrix - (1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleSimpleDoubleSubcase1Matrix, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hv1 : isEigenvector exampleSimpleDoubleSubcase1Matrix 1 ![1, -1, 2] := by
    refine isEigenvector_rat_of_mulVec (by decide) fun i ↦ ?_
    fin_cases i <;>
      simp [exampleSimpleDoubleSubcase1Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hv2 : isEigenvector exampleSimpleDoubleSubcase1Matrix (-2) ![1, -2, 4] := by
    refine isEigenvector_rat_of_mulVec (by decide) fun i ↦ ?_
    fin_cases i <;>
      simp [exampleSimpleDoubleSubcase1Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hv3 : isEigenvector exampleSimpleDoubleSubcase1Matrix (-2) ![-3, 2, -6] := by
    refine isEigenvector_rat_of_mulVec (by decide) fun i ↦ ?_
    fin_cases i <;>
      simp [exampleSimpleDoubleSubcase1Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hdim2 : Module.finrank ℚ
      (Module.End.eigenspace exampleSimpleDoubleSubcase1Matrix.mulVecLin (-2)) = 2 :=
    (simple_double_finrank_eigenspace_second_dichotomy
      exampleSimpleDoubleSubcase1Matrix hcp (by norm_num)).2.1.mpr hmul
  have hli := linearIndependent_two_rat (u := ![1, -2, 4]) (v := ![-3, 2, -6])
    fun g₀ g₁ h0 h1 _ ↦ by
      norm_num at h0 h1
      exact ⟨by linarith, by linarith⟩
  refine ⟨hcp, hmul, hv1, hv2, hv3, span_pair_eq_of_finrank_eq_two
    ((isEigenvector_iff_mem_eigenspace _ _ _).mp hv2).2
    ((isEigenvector_iff_mem_eigenspace _ _ _).mp hv3).2 hli hdim2⟩

/-- Subcase 2 (`(A - μ₂ • 1) * (A - μ₁ • 1) ≠ 0`, `main.tex:247-274, 388-389`): any nonzero
column of `(A - μ₂ • 1) * (A - μ₁ • 1)` spans the `μ₂`-eigenspace, there exists a column `w`
of `A - μ₁ • 1` with `v₂ = (A - μ₂ • 1).mulVec w ≠ 0`, and for every such column `(v₂, w)` is
a length-2 Jordan chain that extends any `μ₁`-eigenvector `v₁` to a linearly independent
triple `![v₁, v₂, w]`. -/
theorem simple_double_subcase2_jordanChain (A : Matrix (Fin 3) (Fin 3) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ^ 2)
    (h12 : μ₁ ≠ μ₂)
    (hsub2 : (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)) ≠ 0) :
    (∀ {j : Fin 3},
      ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K))).col j ≠ 0 →
      isEigenvector A μ₂
        (((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K))).col j) ∧
      Submodule.span K
        {((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
          (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K))).col j} =
        Module.End.eigenspace A.mulVecLin μ₂) ∧
    (∃ j : Fin 3,
      (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec
        ((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j) ≠ 0) ∧
    (∀ {j : Fin 3},
      (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec
        ((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j) ≠ 0 →
      let w := (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j
      let v₂ := (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec w
      isJordanChain2 A μ₂ v₂ w ∧
      isGenEigenvector A μ₂ 2 w ∧
      ∀ {v₁ : Fin 3 → K}, isEigenvector A μ₁ v₁ → LinearIndependent K ![v₁, v₂, w]) := by
  have hdim1 : Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) = 1 :=
    (simple_double_finrank_eigenspace_second_dichotomy A hcp h12).2.2.mpr hsub2
  have hprod0 : (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
      ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K))) = 0 := by
    rw [← mul_assoc, ← sq]; exact (simple_double_mul_sq_eq_zero A hcp).2
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have heig := isEigenvector_col_of_sub_smul_mul_eq_zero hprod0 hj
    have hmem := (isEigenvector_iff_mem_eigenspace _ _ _).mp heig
    exact ⟨heig, span_singleton_eq_eigenspace_of_finrank_eq_one hmem.1 hmem.2 hdim1⟩
  · obtain ⟨j, hj⟩ := exists_col_ne_zero_of_ne_zero hsub2
    refine ⟨j, ?_⟩
    have hcol : ((A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)) *
        (A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K))).col j =
        (A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec
          ((A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)).col j) := by
      ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col]
    rwa [← hcol]
  · intro j hj
    dsimp only
    set B₁ := A - μ₁ • (1 : Matrix (Fin 3) (Fin 3) K)
    set B₂ := A - μ₂ • (1 : Matrix (Fin 3) (Fin 3) K)
    set w := B₁.col j
    set v₂ := B₂.mulVec w
    have hw0 : w ≠ 0 := fun hw ↦ hj (by simp [v₂, hw])
    have hB2sq_w : (B₂ ^ 2).mulVec w = 0 := by
      have hcol : (B₂ ^ 2 * B₁).col j = 0 := by
        rw [(simple_double_mul_sq_eq_zero A hcp).2]; rfl
      ext i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col, w] using congr_fun hcol i
    have hB2_v2 : B₂.mulVec v₂ = 0 := by rw [Matrix.mulVec_mulVec, ← sq, hB2sq_w]
    have hjc : isJordanChain2 A μ₂ v₂ w := by
      rw [isJordanChain2_iff, isEigenvector_iff_sub_smul_mulVec_eq_zero]
      refine ⟨⟨hj, hB2_v2⟩, ?_⟩
      have hsub : B₂.mulVec w = A.mulVec w - μ₂ • w := by
        simp [B₂, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [show v₂ = B₂.mulVec w from rfl, hsub, add_sub_cancel]
    refine ⟨hjc, (isGenEigenvector_iff A μ₂ 2 w).mpr ⟨hw0, hB2sq_w⟩, fun {v₁} hv₁ ↦ ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] at hg
    have hB2sq_v₂ : (B₂ ^ 2).mulVec v₂ = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec, hB2_v2, Matrix.mulVec_zero]
    have hv₁' := (isEigenvector_iff_mem_eigenspace A μ₁ v₁).mp hv₁
    have hB2sq_v₁ : (B₂ ^ 2).mulVec v₁ = (μ₁ - μ₂) ^ 2 • v₁ := by
      rw [sq, ← Matrix.mulVec_mulVec, sub_smul_mulVec_of_mem_eigenspace hv₁'.2,
        Matrix.mulVec_smul, sub_smul_mulVec_of_mem_eigenspace hv₁'.2, smul_smul, ← sq]
    have hact : (B₂ ^ 2).mulVec (g 0 • v₁ + g 1 • v₂ + g 2 • w) = 0 := by
      rw [hg, Matrix.mulVec_zero]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hB2sq_v₁, hB2sq_v₂, hB2sq_w,
      smul_zero, add_zero, smul_smul] at hact
    have hg0 : g 0 = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp hact).resolve_right hv₁'.1)).resolve_right
        (pow_ne_zero 2 (sub_ne_zero.mpr h12))
    rw [hg0, zero_smul, zero_add] at hg
    have hli2 := linearIndependent_jordanChain2 hjc
    rw [Fintype.linearIndependent_iff] at hli2
    have h12' := hli2 ![g 1, g 2] (by simpa [Fin.sum_univ_two] using hg)
    intro i; fin_cases i
    · exact hg0
    · exact h12' 0
    · exact h12' 1

/-- Worked example for Subcase 2 (`λ₁ = 1` simple, `λ₂ = -2` double with 1-dimensional
eigenspace, `main.tex:276-318`). -/
def exampleSimpleDoubleSubcase2Matrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![5, -10, -7; -6, 7, 6; 13, -19, -15]

/-- Verification of `exampleSimpleDoubleSubcase2Matrix` (`main.tex:284-317`). -/
theorem example_simple_double_subcase2_properties :
    exampleSimpleDoubleSubcase2Matrix.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-2)) ^ 2 ∧
    (exampleSimpleDoubleSubcase2Matrix - (1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).col 0 =
      ![4, -6, 13] ∧
    (exampleSimpleDoubleSubcase2Matrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec
      ![4, -6, 13] = ![-3, 0, -3] ∧
    isEigenvector exampleSimpleDoubleSubcase2Matrix 1 ![1, -1, 2] ∧
    isJordanChain2 exampleSimpleDoubleSubcase2Matrix (-2) ![-3, 0, -3] ![4, -6, 13] ∧
    isGenEigenvector exampleSimpleDoubleSubcase2Matrix (-2) 2 ![4, -6, 13] ∧
    LinearIndependent ℚ
      (![![1, -1, 2], ![-3, 0, -3], ![4, -6, 13]] : Fin 3 → Fin 3 → ℚ) := by
  have hcp : exampleSimpleDoubleSubcase2Matrix.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-2)) ^ 2 := by
    simp [exampleSimpleDoubleSubcase2Matrix, Matrix.charpoly, Matrix.det_fin_three,
      Matrix.charmatrix]
    ring_nf
    ext k
    rcases k with _ | _ | _ | _ | k <;> simp [sq] <;> ring
  have hcol0 :
      (exampleSimpleDoubleSubcase2Matrix - (1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).col 0 =
        ![4, -6, 13] := by
    ext i; fin_cases i <;> simp [exampleSimpleDoubleSubcase2Matrix]; norm_num
  have hv2 :
      (exampleSimpleDoubleSubcase2Matrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec
        ![4, -6, 13] = ![-3, 0, -3] := by
    ext i
    fin_cases i <;>
      simp [exampleSimpleDoubleSubcase2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hsub2 :
      (exampleSimpleDoubleSubcase2Matrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
        (exampleSimpleDoubleSubcase2Matrix - (1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) ≠ 0 := by
    intro h0
    have h00 :
        ((exampleSimpleDoubleSubcase2Matrix - (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
          (exampleSimpleDoubleSubcase2Matrix - (1 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ))) 0 0 =
          0 := by rw [h0]; rfl
    simp [exampleSimpleDoubleSubcase2Matrix, Matrix.mul_apply, Fin.sum_univ_three] at h00
    norm_num at h00
  have hv1 : isEigenvector exampleSimpleDoubleSubcase2Matrix 1 ![1, -1, 2] := by
    refine isEigenvector_rat_of_mulVec (by decide) fun i ↦ ?_
    fin_cases i <;>
      simp [exampleSimpleDoubleSubcase2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hjc := (simple_double_subcase2_jordanChain exampleSimpleDoubleSubcase2Matrix hcp
    (by norm_num) hsub2).2.2 (j := 0) (by rw [hcol0, hv2]; decide)
  dsimp only at hjc
  rw [hcol0, hv2] at hjc
  exact ⟨hcp, hcol0, hv2, hv1, hjc.1, hjc.2.1, hjc.2.2 hv1⟩

end SimpleAndDouble

section TripleEigenvalue

variable {K : Type*} [Field K]

/-- If `A` has triple eigenvalue `μ`, i.e. `A.charpoly = (X - C μ) ^ 3`, then `(A - μ • 1) ^ 3 = 0`
(`main.tex:324-326`). -/
theorem triple_cube_eq_zero (A : Matrix (Fin 3) (Fin 3) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3) :
    (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 3 = 0 := by
  have hch := Matrix.aeval_self_charpoly A
  rw [hcp, map_pow, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at hch
  exact hch

/-- Case 1 (`main.tex:328-330, 395-396`): the `μ`-eigenspace has dimension `3` iff
`A - μ • 1 = 0` iff `A = μ • 1`. -/
theorem triple_case1_finrank_iff (A : Matrix (Fin 3) (Fin 3) K) (μ : K) :
    (Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 3 ↔
      A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = 0) ∧
    (Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 3 ↔
      A = μ • (1 : Matrix (Fin 3) (Fin 3) K)) := by
  have hrn := finrank_eigenspace_add_rank_sub_smul A μ
  rw [Fintype.card_fin] at hrn
  have h1 : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 3 ↔
      A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = 0 := by
    rw [← rank_eq_zero_iff_eq_zero]; omega
  refine ⟨h1, ?_⟩
  rw [h1, sub_eq_zero]

/-- In Case 1 (`finrank (eigenspace A μ) = 3`), every nonzero vector is an eigenvector for `μ`. -/
theorem triple_case1_isEigenvector (A : Matrix (Fin 3) (Fin 3) K) {μ : K}
    (hdim : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 3)
    {v : Fin 3 → K} (hv : v ≠ 0) :
    isEigenvector A μ v := by
  rw [isEigenvector_iff_sub_smul_mulVec_eq_zero]
  refine ⟨hv, ?_⟩
  rw [(triple_case1_finrank_iff A μ).1.mp hdim, Matrix.zero_mulVec]

/-- Case 2 (`main.tex:332-333, 398-399`): if `A` has triple eigenvalue `μ` and `1`-dimensional
eigenspace, then `(A - μ • 1) ^ 2 ≠ 0`, `((A - μ • 1) ^ 2).rank = 1`, and any nonzero column of
`(A - μ • 1) ^ 2` spans the `μ`-eigenspace. -/
theorem triple_case2_sq_and_span_col (A : Matrix (Fin 3) (Fin 3) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3)
    (hdim : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 1) :
    (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 ≠ 0 ∧
    ((A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).rank = 1 ∧
    ∀ {j : Fin 3}, ((A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).col j ≠ 0 →
      isEigenvector A μ (((A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).col j) ∧
      Submodule.span K {((A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).col j} =
        Module.End.eigenspace A.mulVecLin μ := by
  set B := A - μ • (1 : Matrix (Fin 3) (Fin 3) K)
  have hcube : B ^ 3 = 0 := triple_cube_eq_zero A hcp
  have hrn := finrank_eigenspace_add_rank_sub_smul A μ
  rw [hdim, Fintype.card_fin, show A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = B from rfl] at hrn
  have hBrank : B.rank = 2 := by omega
  have hBsq_ne : B ^ 2 ≠ 0 := by
    intro hsq0
    have hle : LinearMap.range B.mulVecLin ≤ Module.End.eigenspace A.mulVecLin μ := by
      rw [← ker_sub_smul_mulVecLin_eq_eigenspace]
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← sq, hsq0, Matrix.zero_mulVec]
    have hge : 2 ≤ Module.finrank K (Module.End.eigenspace A.mulVecLin μ) := by
      calc 2 = B.rank := hBrank.symm
        _ = Module.finrank K (LinearMap.range B.mulVecLin) := rank_eq_finrank_range_mulVecLin B
        _ ≤ Module.finrank K (Module.End.eigenspace A.mulVecLin μ) := Submodule.finrank_mono hle
    omega
  have hBsq_pos : 1 ≤ (B ^ 2).rank := by
    have hne0 : (B ^ 2).rank ≠ 0 := fun h0 ↦ hBsq_ne ((rank_eq_zero_iff_eq_zero (B ^ 2)).mp h0)
    omega
  have hBsq_le : (B ^ 2).rank ≤ 1 := by
    have hle : LinearMap.range (B ^ 2).mulVecLin ≤ Module.End.eigenspace A.mulVecLin μ := by
      rw [← ker_sub_smul_mulVecLin_eq_eigenspace]
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← pow_succ', hcube, Matrix.zero_mulVec]
    rw [rank_eq_finrank_range_mulVecLin, ← hdim]
    exact Submodule.finrank_mono hle
  have hmul0 : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) * B ^ 2 = 0 := by
    rw [show A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = B from rfl, ← pow_succ', hcube]
  refine ⟨hBsq_ne, by omega, fun hj ↦ ?_⟩
  have heig := isEigenvector_col_of_sub_smul_mul_eq_zero hmul0 hj
  have hmem := (isEigenvector_iff_mem_eigenspace _ _ _).mp heig
  exact ⟨heig, span_singleton_eq_eigenspace_of_finrank_eq_one hmem.1 hmem.2 hdim⟩

/-- Case 2 repaired Jordan chain (`main.tex:334-338`): for any `v₁` with
`((A - μ • 1) ^ 2).mulVec v₁ ≠ 0` (i.e. `v₁ ∉ ker ((A - μ • 1) ^ 2)`), setting
`v₂ = (A - μ • 1).mulVec v₁` and `v₃ = (A - μ • 1).mulVec v₂` yields a length-3 Jordan chain
`![v₃, v₂, v₁]`. -/
theorem triple_case2_jordanChain (A : Matrix (Fin 3) (Fin 3) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3)
    {v₁ : Fin 3 → K}
    (hv₁ : ((A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2).mulVec v₁ ≠ 0) :
    let v₂ := (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec v₁
    let v₃ := (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec v₂
    isJordanChain3 A μ v₃ v₂ v₁ ∧
    isGenEigenvector A μ 2 v₂ ∧
    isGenEigenvector A μ 3 v₁ ∧
    LinearIndependent K ![v₃, v₂, v₁] := by
  dsimp only
  set B := A - μ • (1 : Matrix (Fin 3) (Fin 3) K)
  have hcube : B ^ 3 = 0 := triple_cube_eq_zero A hcp
  have hBv₂_eq : B.mulVec (B.mulVec v₁) = (B ^ 2).mulVec v₁ := by
    rw [Matrix.mulVec_mulVec, ← sq]
  have hv₂0 : B.mulVec v₁ ≠ 0 := fun h0 ↦ hv₁ (by rw [← hBv₂_eq, h0, Matrix.mulVec_zero])
  have hBsq_v₂ : (B ^ 2).mulVec (B.mulVec v₁) = 0 := by
    rw [Matrix.mulVec_mulVec, ← pow_succ, hcube, Matrix.zero_mulVec]
  obtain ⟨hjc, hgen3⟩ := isJordanChain3_of_sub_smul hcube hv₁
  rw [← hBv₂_eq] at hjc
  exact ⟨hjc, (isGenEigenvector_iff A μ 2 (B.mulVec v₁)).mpr ⟨hv₂0, hBsq_v₂⟩,
    hgen3, linearIndependent_jordanChain3 hjc⟩

/-- Erratum counterexample (`main.tex:336`): for the nilpotent Jordan block
`A = !![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ` and `μ = 0`, `A` has triple
eigenvalue `0` with `1`-dimensional eigenspace, and `v₁ = ![0, 1, 0]` is nonzero and not in
`ker (A - 0 • 1)`, yet `(A - 0 • 1).mulVec ((A - 0 • 1).mulVec v₁) = 0` so it is not an
eigenvector. -/
theorem tripleEigenvalue_case2_naive_condition_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    let v₁ : Fin 3 → ℚ := ![0, 1, 0]
    A.charpoly = (Polynomial.X - Polynomial.C 0) ^ 3 ∧
    Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 0) = 1 ∧
    v₁ ≠ 0 ∧
    (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v₁ ≠ 0 ∧
    (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec
      ((A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v₁) = 0 ∧
    ¬ isEigenvector A 0
      ((A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec
        ((A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v₁)) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  set v₁ : Fin 3 → ℚ := ![0, 1, 0]
  have hcp : A.charpoly = (Polynomial.X - Polynomial.C 0) ^ 3 := by
    simp [A, Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix]
    ring
  have hBv₁ : (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v₁ = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hB2v₁ : (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec
      ((A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec v₁) = 0 := by
    rw [hBv₁]; ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdim1 : Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 0) = 1 := by
    have heig1 : isEigenvector A 0 ![1, 0, 0] := by
      refine isEigenvector_rat_of_mulVec (by decide) fun i ↦ ?_
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hge1 : 1 ≤ Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 0) := by
      rw [← finrank_span_singleton (K := ℚ) (by decide : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0)]
      apply Submodule.finrank_mono
      rw [Submodule.span_singleton_le_iff_mem]
      exact ((isEigenvector_iff_mem_eigenspace _ _ _).mp heig1).2
    have hne3 : Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 0) ≠ 3 := by
      intro h3
      have h01 : A 0 1 = ((0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) 0 1 := by
        rw [(triple_case1_finrank_iff A 0).2.mp h3]
      simp [A] at h01
    have hne2 : Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 0) ≠ 2 := by
      intro h2
      have hrn := finrank_eigenspace_add_rank_sub_smul A 0
      rw [h2, Fintype.card_fin] at hrn
      have hr1 : (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).rank = 1 := by omega
      have hli := linearIndependent_two_rat (u := ![1, 0, 0]) (v := ![0, 1, 0])
        fun g₀ g₁ h0 h1 _ ↦ by
          norm_num at h0 h1
          exact ⟨by linarith, by linarith⟩
      have hcol1 : (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).col 1 = ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [A]
      have hcol2 : (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).col 2 = ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [A]
      have hge2 : 2 ≤ (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).rank := by
        rw [Matrix.rank_eq_finrank_span_cols]
        calc 2 = Module.finrank ℚ (Submodule.span ℚ (Set.range (![![1, 0, 0], ![0, 1, 0]] :
              Fin 2 → Fin 3 → ℚ))) := by simp [finrank_span_eq_card hli]
          _ ≤ Module.finrank ℚ (Submodule.span ℚ
              (Set.range (A - (0 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).col)) := by
            apply Submodule.finrank_mono
            rw [Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            fin_cases k
            · rw [← hcol1]; exact Submodule.subset_span ⟨1, rfl⟩
            · rw [← hcol2]; exact Submodule.subset_span ⟨2, rfl⟩
      omega
    have hle3 : Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 0) ≤ 3 := by
      simpa [Module.finrank_pi] using Submodule.finrank_le (Module.End.eigenspace A.mulVecLin 0)
    omega
  refine ⟨hcp, hdim1, by decide, by rw [hBv₁]; decide, hB2v₁, ?_⟩
  rw [hB2v₁, isEigenvector_iff]
  simp

/-- Case 3 (`main.tex:340-343, 401-409`): if `A` has triple eigenvalue `μ` and `2`-dimensional
eigenspace, then `A - μ • 1 ≠ 0`, `(A - μ • 1) ^ 2 = 0`, `(A - μ • 1).rank = 1`, any nonzero
column of `A - μ • 1` is an eigenvector, and for any `v` with `(A - μ • 1).mulVec v ≠ 0`,
`w = (A - μ • 1).mulVec v` satisfies `isJordanChain2 A μ w v` and `isGenEigenvector A μ 2 v`. -/
theorem triple_case3_sq_eq_zero_and_jordanChain (A : Matrix (Fin 3) (Fin 3) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3)
    (hdim : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 2) :
    A - μ • (1 : Matrix (Fin 3) (Fin 3) K) ≠ 0 ∧
    (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) ^ 2 = 0 ∧
    (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).rank = 1 ∧
    (∀ {j : Fin 3}, (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).col j ≠ 0 →
      isEigenvector A μ ((A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).col j)) ∧
    (∀ {v : Fin 3 → K}, (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec v ≠ 0 →
      isJordanChain2 A μ ((A - μ • (1 : Matrix (Fin 3) (Fin 3) K)).mulVec v) v ∧
      isGenEigenvector A μ 2 v) := by
  set B := A - μ • (1 : Matrix (Fin 3) (Fin 3) K)
  have hcube : B ^ 3 = 0 := triple_cube_eq_zero A hcp
  have hrn := finrank_eigenspace_add_rank_sub_smul A μ
  rw [hdim, Fintype.card_fin, show A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = B from rfl] at hrn
  have hBrank : B.rank = 1 := by omega
  have hBne : B ≠ 0 := fun h0 ↦ by
    have := (rank_eq_zero_iff_eq_zero B).mpr h0; omega
  have hBsq : B ^ 2 = 0 := by
    by_contra hsq_ne
    have hpos : 1 ≤ (B ^ 2).rank := by
      have hne0 : (B ^ 2).rank ≠ 0 := fun h0 ↦ hsq_ne ((rank_eq_zero_iff_eq_zero (B ^ 2)).mp h0)
      omega
    have hle : (B ^ 2).rank ≤ 1 := by
      calc (B ^ 2).rank = Module.finrank K (LinearMap.range (B ^ 2).mulVecLin) :=
            rank_eq_finrank_range_mulVecLin (B ^ 2)
        _ ≤ Module.finrank K (LinearMap.range B.mulVecLin) :=
            Submodule.finrank_mono (range_sq_le_range B)
        _ = B.rank := (rank_eq_finrank_range_mulVecLin B).symm
        _ = 1 := hBrank
    have hrng_eq : LinearMap.range (B ^ 2).mulVecLin = LinearMap.range B.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq (range_sq_le_range B)
      rw [← rank_eq_finrank_range_mulVecLin, ← rank_eq_finrank_range_mulVecLin, hBrank]
      omega
    apply hsq_ne
    ext i j
    have hmem : B.mulVecLin (Pi.single j 1) ∈ LinearMap.range (B ^ 2).mulVecLin := by
      rw [hrng_eq]; exact ⟨Pi.single j 1, rfl⟩
    rcases hmem with ⟨y, hy⟩
    have hy' : (B ^ 2).mulVec y = B.mulVec (Pi.single j 1) := hy
    have hsq_act : (B ^ 2).mulVec (Pi.single j 1) = 0 := by
      calc (B ^ 2).mulVec (Pi.single j 1)
          = B.mulVec (B.mulVec (Pi.single j 1)) := by rw [sq, Matrix.mulVec_mulVec]
        _ = B.mulVec ((B ^ 2).mulVec y) := by rw [hy']
        _ = (B ^ 3).mulVec y := by rw [Matrix.mulVec_mulVec, ← pow_succ']
        _ = 0 := by rw [hcube, Matrix.zero_mulVec]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hsq_act i
  have hmul0 : (A - μ • (1 : Matrix (Fin 3) (Fin 3) K)) * B = 0 := by
    rw [show A - μ • (1 : Matrix (Fin 3) (Fin 3) K) = B from rfl, ← sq, hBsq]
  refine ⟨hBne, hBsq, hBrank, fun hj ↦ isEigenvector_col_of_sub_smul_mul_eq_zero hmul0 hj,
    fun hv ↦ isJordanChain2_of_sub_smul hBsq hv⟩

end TripleEigenvalue

end Papers.arxiv_2106_13595

end

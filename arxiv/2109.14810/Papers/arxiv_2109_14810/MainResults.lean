module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Extended
   double covers of non-symmetric association schemes of class $2$", arXiv:2109.14810v2,
   https://arxiv.org/abs/2109.14810v2. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import Papers.arxiv_2109_14810.ExtendedDoubleCover

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Results: Extended Double Cover Scheme, Eigenmatrices, and Intersection Matrices

Section 4 (`\label{main sec}`) up to Theorem `\ref{thm:0514-1}` (`\eqref{PP1}`,
`\eqref{B1}`--`\eqref{B3}`, repaired `\eqref{eq:18-1}`--`\eqref{eq:18-4}`, and disproofs of the
literal `\eqref{eq:18-2}`--`\eqref{eq:18-3}` and displayed second eigenmatrix) of Ikuta and
Munemasa, *Extended double covers of non-symmetric association schemes of class $2$*,
`arXiv:2109.14810v2` (manuscript dated February 18, 2022).

## Main declarations

* `Papers.«arxiv-2109.14810».isAssociationScheme_edcAdj`,
  `Papers.«arxiv-2109.14810».isCommAssociationScheme_edcAdj`,
  `Papers.«arxiv-2109.14810».not_isSymmAssociationScheme_edcAdj`: the extended double cover
  `{C₀, C₁, C₂, C₃}` is a non-symmetric commutative class-3 association scheme on $2(m + 1)$
  points with valencies $k_0 = k_3 = 1$ and $k_1 = k_2 = m$.
* `Papers.«arxiv-2109.14810».edcIntersectionMatrixOne`,
  `Papers.«arxiv-2109.14810».edcIntersectionMatrixTwo`,
  `Papers.«arxiv-2109.14810».edcIntersectionMatrixThree`: the intersection matrices
  `\eqref{B1}`--`\eqref{B3}` matching `paperIntersectionMatrix (edcAdj A)`.
* `Papers.«arxiv-2109.14810».edcEigenmatrix`,
  `Papers.«arxiv-2109.14810».edcSecondEigenmatrix`,
  `Papers.«arxiv-2109.14810».edcIdempotent`,
  `Papers.«arxiv-2109.14810».isPrimitiveIdempotentBasis_edcIdempotent`,
  `Papers.«arxiv-2109.14810».firstEigenmatrix_edcAdj`,
  `Papers.«arxiv-2109.14810».secondEigenmatrix_edcAdj`,
  `Papers.«arxiv-2109.14810».multiplicity_edcIdempotent`: Theorem `\ref{thm:0514-1}` with the
  repaired primitive idempotents and second eigenmatrix $Q = 2(m+1) P^{-1}$.
* `Papers.«arxiv-2109.14810».edcLiteralIdempotentOne`,
  `Papers.«arxiv-2109.14810».edcLiteralIdempotentTwo`,
  `Papers.«arxiv-2109.14810».edcLiteralSecondEigenmatrix`,
  `Papers.«arxiv-2109.14810».not_idempotent_edcLiteralIdempotentOne`,
  `Papers.«arxiv-2109.14810».not_idempotent_edcLiteralIdempotentTwo`,
  `Papers.«arxiv-2109.14810».edcEigenmatrix_mul_edcLiteralSecondEigenmatrix_ne`:
  disproofs of the literal formulas in `\eqref{eq:18-2}`--`\eqref{eq:18-3}` and Section 4
  displayed $Q$ (which omit `i`).

## Source correspondence

* Section 4 `\label{main sec}`:
  * `\eqref{B1}`--`\eqref{B3}`: `edcIntersectionMatrixOne`, `edcIntersectionMatrixTwo`,
    `edcIntersectionMatrixThree`, `paperIntersectionMatrix_edcAdj_one`,
    `paperIntersectionMatrix_edcAdj_two`, `paperIntersectionMatrix_edcAdj_three`.
  * Theorem `\ref{thm:0514-1}` (`\eqref{PP1}`, repaired `\eqref{eq:18-1}`--`\eqref{eq:18-4}`):
    `isAssociationScheme_edcAdj`, `edcEigenmatrix`, `edcSecondEigenmatrix`, `edcIdempotent`,
    `isPrimitiveIdempotentBasis_edcIdempotent`, `firstEigenmatrix_edcAdj`,
    `secondEigenmatrix_edcAdj`, `multiplicity_edcIdempotent`.
  * Literal `\eqref{eq:18-2}`--`\eqref{eq:18-3}` and Section 4 $Q$ refutations:
    `not_idempotent_edcLiteralIdempotentOne`, `not_idempotent_edcLiteralIdempotentTwo`,
    `edcEigenmatrix_mul_edcLiteralSecondEigenmatrix_ne`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix
open AssociationScheme

/-! ### Association Scheme Structure and Intersection Matrices -/

section AssociationSchemeStructure

section TransposeAndZeroOne

private lemma fin_four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- The transpose of `edcAdj A 1` is `edcAdj A 2`. -/
lemma edcAdj_one_transpose {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    (edcAdj A 1)ᵀ = edcAdj A 2 := rfl

/-- The transpose of `edcAdj A 2` is `edcAdj A 1`. -/
lemma edcAdj_two_transpose {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    (edcAdj A 2)ᵀ = edcAdj A 1 := by
  rw [edcAdj_two, Matrix.transpose_transpose]

/-- The transpose of `edcAdj A 3` is `edcAdj A 3`. -/
lemma edcAdj_three_transpose {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    (edcAdj A 3)ᵀ = edcAdj A 3 := by
  rw [edcAdj_three, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_sub,
    transpose_allOnes, edcAdj_zero, Matrix.transpose_one, edcAdj_two,
    Matrix.transpose_transpose]
  abel

/-- Every extended double cover adjacency matrix has its transpose in the family. -/
lemma exists_transpose_edcAdj {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ)
    (i : Fin 4) : ∃ i', (edcAdj A i)ᵀ = edcAdj A i' := by
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [edcAdj_zero, Matrix.transpose_one]⟩
  · exact ⟨2, edcAdj_one_transpose A⟩
  · exact ⟨1, edcAdj_two_transpose A⟩
  · exact ⟨3, edcAdj_three_transpose A⟩

/-- Each extended double cover adjacency matrix `edcAdj A i` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_edcAdj {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 4) :
    IsZeroOneMatrix (edcAdj A i) := by
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · rw [edcAdj_zero]; exact IsZeroOneMatrix.one
  · rw [edcAdj_one]
    exact isZeroOneMatrix_fromBlocks4 IsZeroOneMatrix.zero (isZeroOneMatrix_rectAllOnes _ _ _)
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero IsZeroOneMatrix.zero (hA.isZeroOneMatrix 1)
      (hA.isZeroOneMatrix 2) (isZeroOneMatrix_rectAllOnes _ _ _)
      (isZeroOneMatrix_rectAllOnes _ _ _) (hA.isZeroOneMatrix 2) (hA.isZeroOneMatrix 1)
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      (isZeroOneMatrix_rectAllOnes _ _ _) IsZeroOneMatrix.zero
  · rw [edcAdj_two_eq hA hns]
    exact isZeroOneMatrix_fromBlocks4 IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      (isZeroOneMatrix_rectAllOnes _ _ _) IsZeroOneMatrix.zero
      (isZeroOneMatrix_rectAllOnes _ _ _) (hA.isZeroOneMatrix 2) (hA.isZeroOneMatrix 1)
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero (hA.isZeroOneMatrix 1) (hA.isZeroOneMatrix 2)
      (isZeroOneMatrix_rectAllOnes _ _ _) IsZeroOneMatrix.zero
      (isZeroOneMatrix_rectAllOnes _ _ _) IsZeroOneMatrix.zero IsZeroOneMatrix.zero
  · rw [edcAdj_three_eq hA hns]
    exact isZeroOneMatrix_fromBlocks4 IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      IsZeroOneMatrix.zero IsZeroOneMatrix.one IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      IsZeroOneMatrix.one IsZeroOneMatrix.zero IsZeroOneMatrix.zero IsZeroOneMatrix.one
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero IsZeroOneMatrix.one IsZeroOneMatrix.zero
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero

/-- Every extended double cover adjacency matrix `edcAdj A i` is nonzero. -/
lemma edcAdj_ne_zero {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 4) : edcAdj A i ≠ 0 := by
  obtain ⟨x⟩ := hA.nonempty_vertex
  intro h0
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · have h := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inl (.inl ()))
    rw [edcAdj_zero, Matrix.one_apply_eq, Matrix.zero_apply] at h
    exact one_ne_zero h
  · have h := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inl (.inr x))
    rw [edcAdj_one, fromBlocks4_def] at h
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, rectAllOnes_apply,
      Matrix.zero_apply] at h
    exact one_ne_zero h
  · have h := congr_fun (congr_fun h0 (.inl (.inr x))) (.inl (.inl ()))
    rw [edcAdj_two, Matrix.transpose_apply, edcAdj_one, fromBlocks4_def] at h
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, rectAllOnes_apply,
      Matrix.zero_apply] at h
    exact one_ne_zero h
  · have h := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inr (.inr ()))
    rw [edcAdj_three_eq hA hns, fromBlocks4_def] at h
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, Matrix.zero_apply] at h
    exact one_ne_zero h

end TransposeAndZeroOne

section SchemeProperties

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

private noncomputable def edcCoeff (m : ℂ) (i j k : Fin 4) : ℂ :=
  match i, j, k with
  | 0, j, k => if k = j then 1 else 0
  | i, 0, k => if k = i then 1 else 0
  | 1, 1, 1 => (m - 1) / 2
  | 1, 1, 2 => (m - 1) / 2
  | 1, 1, 3 => m
  | 1, 2, 0 => m
  | 1, 2, 1 => (m - 1) / 2
  | 1, 2, 2 => (m - 1) / 2
  | 1, 3, 2 => 1
  | 2, 1, 0 => m
  | 2, 1, 1 => (m - 1) / 2
  | 2, 1, 2 => (m - 1) / 2
  | 2, 2, 1 => (m - 1) / 2
  | 2, 2, 2 => (m - 1) / 2
  | 2, 2, 3 => m
  | 2, 3, 1 => 1
  | 3, 1, 2 => 1
  | 3, 2, 1 => 1
  | 3, 3, 0 => 1
  | _, _, _ => 0

private lemma edcAdj_mul_eq_sum (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i j : Fin 4) :
    edcAdj A i * edcAdj A j = ∑ k : Fin 4, edcCoeff (Fintype.card X : ℂ) i j k • edcAdj A k := by
  rw [Fin.sum_univ_four]
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases j with rfl | rfl | rfl | rfl
  · simp [edcCoeff, edcAdj_zero]
  · simp [edcCoeff, edcAdj_zero]
  · simp [edcCoeff, edcAdj_zero]
  · simp [edcCoeff, edcAdj_zero]
  · simp [edcCoeff, edcAdj_zero]
  · simp only [edcCoeff, zero_smul, zero_add, ← smul_add]
    exact edcAdj_one_sq hA hns
  · simp only [edcCoeff, zero_smul, add_zero, add_assoc, ← smul_add]
    exact edcAdj_one_mul_two hA hns
  · simp only [edcCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact edcAdj_one_mul_three hA hns
  · simp [edcCoeff, edcAdj_zero]
  · simp only [edcCoeff, zero_smul, add_zero, add_assoc, ← smul_add]
    exact edcAdj_two_mul_one hA hns
  · simp only [edcCoeff, zero_smul, zero_add, ← smul_add]
    exact edcAdj_two_sq hA hns
  · simp only [edcCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact edcAdj_two_mul_three hA hns
  · simp [edcCoeff, edcAdj_zero]
  · simp only [edcCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact edcAdj_three_mul_one hA hns
  · simp only [edcCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact edcAdj_three_mul_two hA hns
  · simp only [edcCoeff, zero_smul, add_zero, one_smul]
    exact edcAdj_three_sq hA hns

/-- The extended double cover `{C₀, C₁, C₂, C₃}` of a non-symmetric class-2 association scheme
is a class-3 association scheme on `EDCVertex X`. -/
theorem isAssociationScheme_edcAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    IsAssociationScheme (0 : Fin 4) (edcAdj A) :=
  ⟨isZeroOneMatrix_edcAdj hA hns, edcAdj_ne_zero hA hns, edcAdj_zero A, sum_edcAdj A,
    exists_transpose_edcAdj A, fun i j ↦ ⟨_, edcAdj_mul_eq_sum hA hns i j⟩⟩

/-- The extended double cover `edcAdj A` is commutative. -/
theorem isCommAssociationScheme_edcAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    IsCommAssociationScheme (0 : Fin 4) (edcAdj A) := by
  refine ⟨isAssociationScheme_edcAdj hA hns, fun i j ↦ ?_⟩
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases j with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | simp only [edcAdj_zero, Matrix.one_mul, Matrix.mul_one]
    | rw [edcAdj_one_mul_two hA hns, edcAdj_two_mul_one hA hns]
    | rw [edcAdj_one_mul_three hA hns, edcAdj_three_mul_one hA hns]
    | rw [edcAdj_two_mul_three hA hns, edcAdj_three_mul_two hA hns]

/-- The extended double cover `edcAdj A` is non-symmetric. -/
theorem not_isSymmAssociationScheme_edcAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    ¬ IsSymmAssociationScheme (0 : Fin 4) (edcAdj A) := fun hsym ↦ by
  have h1 : (edcAdj A 1)ᵀ = edcAdj A 1 := (hsym.isSymm 1).eq
  rw [edcAdj_one_transpose] at h1
  exact (by decide : (2 : Fin 4) ≠ 1) ((isAssociationScheme_edcAdj hA hns).injective h1)

/-- In `edcAdj A`, the transpose index of `0` is `0`. -/
lemma transposeIndex_edcAdj_zero (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (isAssociationScheme_edcAdj hA hns).transposeIndex 0 = 0 :=
  (isAssociationScheme_edcAdj hA hns).transposeIndex_i₀

/-- In `edcAdj A`, the transpose index of `1` is `2`. -/
lemma transposeIndex_edcAdj_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (isAssociationScheme_edcAdj hA hns).transposeIndex 1 = 2 :=
  (isAssociationScheme_edcAdj hA hns).injective
    (by rw [← (isAssociationScheme_edcAdj hA hns).transpose_eq, edcAdj_one_transpose])

/-- In `edcAdj A`, the transpose index of `2` is `1`. -/
lemma transposeIndex_edcAdj_two (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (isAssociationScheme_edcAdj hA hns).transposeIndex 2 = 1 :=
  (isAssociationScheme_edcAdj hA hns).injective
    (by rw [← (isAssociationScheme_edcAdj hA hns).transpose_eq, edcAdj_two_transpose])

/-- In `edcAdj A`, the transpose index of `3` is `3`. -/
lemma transposeIndex_edcAdj_three (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (isAssociationScheme_edcAdj hA hns).transposeIndex 3 = 3 :=
  (isAssociationScheme_edcAdj hA hns).injective
    (by rw [← (isAssociationScheme_edcAdj hA hns).transpose_eq, edcAdj_three_transpose])

private lemma intersectionNumber_edcAdj_cast (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i j k : Fin 4) :
    (intersectionNumber (edcAdj A) i j k : ℂ) = edcCoeff (Fintype.card X : ℂ) i j k :=
  ((isAssociationScheme_edcAdj hA hns).eq_intersectionNumber_of_mul_eq_sum
    (edcAdj_mul_eq_sum hA hns i j) k).symm

/-- The diagonal valency $k_0$ of `edcAdj A` is `1`. -/
lemma valency_edcAdj_zero (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    valency (edcAdj A) 0 = 1 :=
  (isAssociationScheme_edcAdj hA hns).valency_i₀

/-- The valency $k_1$ of `edcAdj A` is `Fintype.card X`. -/
lemma valency_edcAdj_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    valency (edcAdj A) 1 = Fintype.card X := by
  have hcast : (valency (edcAdj A) 1 : ℂ) = (Fintype.card X : ℂ) := by
    rw [(isAssociationScheme_edcAdj hA hns).valency_eq_intersectionNumber,
      transposeIndex_edcAdj_one hA hns, intersectionNumber_edcAdj_cast hA hns]
    rfl
  exact Nat.cast_injective hcast

/-- The valency $k_2$ of `edcAdj A` is `Fintype.card X`. -/
lemma valency_edcAdj_two (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    valency (edcAdj A) 2 = Fintype.card X := by
  rw [← transposeIndex_edcAdj_one hA hns,
    (isAssociationScheme_edcAdj hA hns).valency_transposeIndex, valency_edcAdj_one hA hns]

/-- The valency $k_3$ of `edcAdj A` is `1`. -/
lemma valency_edcAdj_three (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    valency (edcAdj A) 3 = 1 := by
  have hcast : (valency (edcAdj A) 3 : ℂ) = ((1 : ℕ) : ℂ) := by
    rw [(isAssociationScheme_edcAdj hA hns).valency_eq_intersectionNumber,
      transposeIndex_edcAdj_three hA hns, intersectionNumber_edcAdj_cast hA hns]
    simp [edcCoeff]
  exact Nat.cast_injective hcast

end SchemeProperties

section IntersectionMatrices

/-- First intersection matrix $B_1$ (`\eqref{B1}`) of the extended double cover on $m$ points. -/
@[expose] noncomputable def edcIntersectionMatrixOne (m : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j l ↦
    if j = 0 then if l = 1 then 1 else 0
    else if j = 1 then
      if l = 0 then 0 else if l = 3 then (m : ℂ) else ((m : ℂ) - 1) / 2
    else if j = 2 then
      if l = 0 then (m : ℂ) else if l = 3 then 0 else ((m : ℂ) - 1) / 2
    else if l = 2 then 1 else 0

/-- Definitional unfolding of `edcIntersectionMatrixOne`. -/
lemma edcIntersectionMatrixOne_def (m : ℕ) :
    edcIntersectionMatrixOne m = Matrix.of fun j l ↦
      if j = 0 then if l = 1 then 1 else 0
      else if j = 1 then
        if l = 0 then 0 else if l = 3 then (m : ℂ) else ((m : ℂ) - 1) / 2
      else if j = 2 then
        if l = 0 then (m : ℂ) else if l = 3 then 0 else ((m : ℂ) - 1) / 2
      else if l = 2 then 1 else 0 := rfl

/-- Entrywise evaluation of `edcIntersectionMatrixOne`. -/
@[simp, grind =] lemma edcIntersectionMatrixOne_apply (m : ℕ) (j l : Fin 4) :
    edcIntersectionMatrixOne m j l =
      if j = 0 then if l = 1 then 1 else 0
      else if j = 1 then
        if l = 0 then 0 else if l = 3 then (m : ℂ) else ((m : ℂ) - 1) / 2
      else if j = 2 then
        if l = 0 then (m : ℂ) else if l = 3 then 0 else ((m : ℂ) - 1) / 2
      else if l = 2 then 1 else 0 := rfl

/-- Second intersection matrix $B_2$ (`\eqref{B2}`) of the extended double cover on $m$ points.
-/
@[expose] noncomputable def edcIntersectionMatrixTwo (m : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j l ↦
    if j = 0 then if l = 2 then 1 else 0
    else if j = 1 then
      if l = 0 then (m : ℂ) else if l = 3 then 0 else ((m : ℂ) - 1) / 2
    else if j = 2 then
      if l = 0 then 0 else if l = 3 then (m : ℂ) else ((m : ℂ) - 1) / 2
    else if l = 1 then 1 else 0

/-- Definitional unfolding of `edcIntersectionMatrixTwo`. -/
lemma edcIntersectionMatrixTwo_def (m : ℕ) :
    edcIntersectionMatrixTwo m = Matrix.of fun j l ↦
      if j = 0 then if l = 2 then 1 else 0
      else if j = 1 then
        if l = 0 then (m : ℂ) else if l = 3 then 0 else ((m : ℂ) - 1) / 2
      else if j = 2 then
        if l = 0 then 0 else if l = 3 then (m : ℂ) else ((m : ℂ) - 1) / 2
      else if l = 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `edcIntersectionMatrixTwo`. -/
@[simp, grind =] lemma edcIntersectionMatrixTwo_apply (m : ℕ) (j l : Fin 4) :
    edcIntersectionMatrixTwo m j l =
      if j = 0 then if l = 2 then 1 else 0
      else if j = 1 then
        if l = 0 then (m : ℂ) else if l = 3 then 0 else ((m : ℂ) - 1) / 2
      else if j = 2 then
        if l = 0 then 0 else if l = 3 then (m : ℂ) else ((m : ℂ) - 1) / 2
      else if l = 1 then 1 else 0 := rfl

/-- Third intersection matrix $B_3$ (`\eqref{B3}`) of the extended double cover. -/
@[expose] def edcIntersectionMatrixThree : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j l ↦ if j.val + l.val = 3 then 1 else 0

/-- Definitional unfolding of `edcIntersectionMatrixThree`. -/
lemma edcIntersectionMatrixThree_def :
    edcIntersectionMatrixThree = Matrix.of fun j l : Fin 4 ↦ if j.val + l.val = 3 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `edcIntersectionMatrixThree`. -/
@[simp, grind =] lemma edcIntersectionMatrixThree_apply (j l : Fin 4) :
    edcIntersectionMatrixThree j l = if j.val + l.val = 3 then 1 else 0 := rfl

/-- The first intersection matrix of `edcAdj A` equals `edcIntersectionMatrixOne (Fintype.card X)`
(`\eqref{B1}`). -/
theorem paperIntersectionMatrix_edcAdj_one {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    paperIntersectionMatrix (edcAdj A) 1 = edcIntersectionMatrixOne (Fintype.card X) := by
  ext j l
  rw [paperIntersectionMatrix_apply, intersectionNumber_edcAdj_cast hA hns]
  fin_cases j <;> fin_cases l <;> simp [edcCoeff]

/-- The second intersection matrix of `edcAdj A` equals `edcIntersectionMatrixTwo (Fintype.card X)`
(`\eqref{B2}`). -/
theorem paperIntersectionMatrix_edcAdj_two {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    paperIntersectionMatrix (edcAdj A) 2 = edcIntersectionMatrixTwo (Fintype.card X) := by
  ext j l
  rw [paperIntersectionMatrix_apply, intersectionNumber_edcAdj_cast hA hns]
  fin_cases j <;> fin_cases l <;> simp [edcCoeff]

/-- The third intersection matrix of `edcAdj A` equals `edcIntersectionMatrixThree`
(`\eqref{B3}`). -/
theorem paperIntersectionMatrix_edcAdj_three {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    paperIntersectionMatrix (edcAdj A) 3 = edcIntersectionMatrixThree := by
  ext j l
  rw [paperIntersectionMatrix_apply, intersectionNumber_edcAdj_cast hA hns]
  fin_cases j <;> fin_cases l <;> simp [edcCoeff]

end IntersectionMatrices
end AssociationSchemeStructure

/-! ### Eigenmatrices and Repaired Primitive Idempotents (`thm:0514-1`) -/

section EigenmatricesAndIdempotents

/-- The first eigenmatrix `\eqref{PP1}` of the extended double cover on $2(m + 1)$ points. -/
@[expose] noncomputable def edcEigenmatrix (m : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j i ↦
    if j = 0 then
      if i = 0 ∨ i = 3 then 1 else (m : ℂ)
    else if j = 1 then
      if i = 0 then 1 else if i = 1 then Complex.I * (Real.sqrt m : ℂ)
      else if i = 2 then -(Complex.I * (Real.sqrt m : ℂ)) else -1
    else if j = 2 then
      if i = 0 then 1 else if i = 1 then -(Complex.I * (Real.sqrt m : ℂ))
      else if i = 2 then Complex.I * (Real.sqrt m : ℂ) else -1
    else
      if i = 0 ∨ i = 3 then 1 else -1

/-- Definitional unfolding of `edcEigenmatrix`. -/
lemma edcEigenmatrix_def (m : ℕ) :
    edcEigenmatrix m = Matrix.of fun j i ↦
      if j = 0 then
        if i = 0 ∨ i = 3 then 1 else (m : ℂ)
      else if j = 1 then
        if i = 0 then 1 else if i = 1 then Complex.I * (Real.sqrt m : ℂ)
        else if i = 2 then -(Complex.I * (Real.sqrt m : ℂ)) else -1
      else if j = 2 then
        if i = 0 then 1 else if i = 1 then -(Complex.I * (Real.sqrt m : ℂ))
        else if i = 2 then Complex.I * (Real.sqrt m : ℂ) else -1
      else
        if i = 0 ∨ i = 3 then 1 else -1 := rfl

/-- Entrywise evaluation of `edcEigenmatrix`. -/
@[simp, grind =] lemma edcEigenmatrix_apply (m : ℕ) (j i : Fin 4) :
    edcEigenmatrix m j i =
      if j = 0 then
        if i = 0 ∨ i = 3 then 1 else (m : ℂ)
      else if j = 1 then
        if i = 0 then 1 else if i = 1 then Complex.I * (Real.sqrt m : ℂ)
        else if i = 2 then -(Complex.I * (Real.sqrt m : ℂ)) else -1
      else if j = 2 then
        if i = 0 then 1 else if i = 1 then -(Complex.I * (Real.sqrt m : ℂ))
        else if i = 2 then Complex.I * (Real.sqrt m : ℂ) else -1
      else
        if i = 0 ∨ i = 3 then 1 else -1 := rfl

/-- The repaired second eigenmatrix $Q = 2(m+1) P^{-1}$ of the extended double cover, restoring
the imaginary unit `Complex.I` in rows `1` and `2` omitted in Section 4. -/
@[expose] noncomputable def edcSecondEigenmatrix (m : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else if j = 3 then (m : ℂ) else ((m : ℂ) + 1) / 2
    else if i = 1 then
      if j = 0 then 1
      else if j = 1 then -(Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
      else if j = 2 then Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
      else -1
    else if i = 2 then
      if j = 0 then 1
      else if j = 1 then Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
      else if j = 2 then -(Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
      else -1
    else
      if j = 0 then 1 else if j = 3 then (m : ℂ) else -(((m : ℂ) + 1) / 2)

/-- Definitional unfolding of `edcSecondEigenmatrix`. -/
lemma edcSecondEigenmatrix_def (m : ℕ) :
    edcSecondEigenmatrix m = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then 1 else if j = 3 then (m : ℂ) else ((m : ℂ) + 1) / 2
      else if i = 1 then
        if j = 0 then 1
        else if j = 1 then -(Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
        else if j = 2 then Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
        else -1
      else if i = 2 then
        if j = 0 then 1
        else if j = 1 then Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
        else if j = 2 then -(Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
        else -1
      else
        if j = 0 then 1 else if j = 3 then (m : ℂ) else -(((m : ℂ) + 1) / 2) := rfl

/-- Entrywise evaluation of `edcSecondEigenmatrix`. -/
@[simp, grind =] lemma edcSecondEigenmatrix_apply (m : ℕ) (i j : Fin 4) :
    edcSecondEigenmatrix m i j =
      if i = 0 then
        if j = 0 then 1 else if j = 3 then (m : ℂ) else ((m : ℂ) + 1) / 2
      else if i = 1 then
        if j = 0 then 1
        else if j = 1 then -(Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
        else if j = 2 then Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
        else -1
      else if i = 2 then
        if j = 0 then 1
        else if j = 1 then Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
        else if j = 2 then -(Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
        else -1
      else
        if j = 0 then 1 else if j = 3 then (m : ℂ) else -(((m : ℂ) + 1) / 2) := rfl

/-- Eigenmatrix inversion identity $P Q = 2(m + 1) I_4$ for all $m \ge 1$. -/
theorem edcEigenmatrix_mul_edcSecondEigenmatrix {m : ℕ} (hm : 1 ≤ m) :
    edcEigenmatrix m * edcSecondEigenmatrix m =
      (2 * ((m : ℂ) + 1)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrt_ne : (Real.sqrt m : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hm_pos).ne'
  have hsq : (Complex.I * (Real.sqrt m : ℂ)) *
      (Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))) = -(((m : ℂ) + 1) / 2) := by
    calc (Complex.I * (Real.sqrt m : ℂ)) *
          (Complex.I * ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
        = (Complex.I * Complex.I) * ((Real.sqrt m : ℂ) / (Real.sqrt m : ℂ)) *
            (((m : ℂ) + 1) / 2) := by ring
      _ = (-1) * 1 * (((m : ℂ) + 1) / 2) := by rw [Complex.I_mul_I, div_self hrt_ne]
      _ = -(((m : ℂ) + 1) / 2) := by ring
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [edcEigenmatrix_apply, edcSecondEigenmatrix_apply, mul_neg, neg_mul, hsq] <;>
    ring

/-- The repaired primitive idempotents $\{E_0, E_1, E_2, E_3\}$ of the extended double cover,
restoring the factor `Complex.I` in $E_1$ and $E_2$ (`\eqref{eq:18-1}`--`\eqref{eq:18-4}`). -/
@[expose] noncomputable def edcIdempotent {X : Type*} [Fintype X] [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) (j : Fin 4) : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
  let m : ℂ := Fintype.card X
  let c0 := edcAdj A 0
  let c1 := edcAdj A 1
  let c2 := edcAdj A 2
  let c3 := edcAdj A 3
  match j with
  | 0 => ((2 * (m + 1))⁻¹) • (c0 + c1 + c2 + c3)
  | 1 => ((4 : ℂ)⁻¹) • (c0 - (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) • (c1 - c2) - c3)
  | 2 => ((4 : ℂ)⁻¹) • (c0 + (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) • (c1 - c2) - c3)
  | 3 => ((2 * (m + 1))⁻¹) • (m • c0 - (c1 + c2) + m • c3)

/-- Definitional unfolding of `edcIdempotent`. -/
lemma edcIdempotent_def {X : Type*} [Fintype X] [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) (j : Fin 4) :
    edcIdempotent A j =
      let m : ℂ := Fintype.card X
      let c0 := edcAdj A 0
      let c1 := edcAdj A 1
      let c2 := edcAdj A 2
      let c3 := edcAdj A 3
      match j with
      | 0 => ((2 * (m + 1))⁻¹) • (c0 + c1 + c2 + c3)
      | 1 => ((4 : ℂ)⁻¹) • (c0 - (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) • (c1 - c2) - c3)
      | 2 => ((4 : ℂ)⁻¹) • (c0 + (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) • (c1 - c2) - c3)
      | 3 => ((2 * (m + 1))⁻¹) • (m • c0 - (c1 + c2) + m • c3) := rfl

/-- Evaluation of `edcIdempotent` at `0`. -/
lemma edcIdempotent_zero {X : Type*} [Fintype X] [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcIdempotent A 0 = ((2 * ((Fintype.card X : ℂ) + 1))⁻¹) •
      (edcAdj A 0 + edcAdj A 1 + edcAdj A 2 + edcAdj A 3) := rfl

/-- Evaluation of `edcIdempotent` at `1`. -/
lemma edcIdempotent_one {X : Type*} [Fintype X] [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcIdempotent A 1 = ((4 : ℂ)⁻¹) •
      (edcAdj A 0 - (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) •
        (edcAdj A 1 - edcAdj A 2) - edcAdj A 3) := rfl

/-- Evaluation of `edcIdempotent` at `2`. -/
lemma edcIdempotent_two {X : Type*} [Fintype X] [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcIdempotent A 2 = ((4 : ℂ)⁻¹) •
      (edcAdj A 0 + (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) •
        (edcAdj A 1 - edcAdj A 2) - edcAdj A 3) := rfl

/-- Evaluation of `edcIdempotent` at `3`. -/
lemma edcIdempotent_three {X : Type*} [Fintype X] [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcIdempotent A 3 = ((2 * ((Fintype.card X : ℂ) + 1))⁻¹) •
      ((Fintype.card X : ℂ) • edcAdj A 0 - (edcAdj A 1 + edcAdj A 2) +
        (Fintype.card X : ℂ) • edcAdj A 3) := rfl

/-- Entrywise evaluation of `edcIdempotent`. -/
@[simp, grind =] lemma edcIdempotent_apply {X : Type*} [Fintype X] [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) (j : Fin 4) (u v : EDCVertex X) :
    edcIdempotent A j u v =
      (if j = 0 then
        ((2 * ((Fintype.card X : ℂ) + 1))⁻¹) •
          (edcAdj A 0 + edcAdj A 1 + edcAdj A 2 + edcAdj A 3)
      else if j = 1 then
        ((4 : ℂ)⁻¹) •
          (edcAdj A 0 - (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) •
            (edcAdj A 1 - edcAdj A 2) - edcAdj A 3)
      else if j = 2 then
        ((4 : ℂ)⁻¹) •
          (edcAdj A 0 + (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) •
            (edcAdj A 1 - edcAdj A 2) - edcAdj A 3)
      else
        ((2 * ((Fintype.card X : ℂ) + 1))⁻¹) •
          ((Fintype.card X : ℂ) • edcAdj A 0 - (edcAdj A 1 + edcAdj A 2) +
            (Fintype.card X : ℂ) • edcAdj A 3)) u v := by
  fin_cases j <;> rfl

section IdempotentAlgebra

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

private lemma edcAdj_sum_linear_comb (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 4) :
    edcAdj A i = ∑ j : Fin 4, edcEigenmatrix (Fintype.card X) j i • edcIdempotent A j := by
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  have hm_pos : (0 : ℝ) < Fintype.card X := by positivity
  have hrt_ne : (Real.sqrt (Fintype.card X) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hm_pos).ne'
  have hm1_ne : (Fintype.card X : ℂ) + 1 ≠ 0 := by
    have : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast (by omega : 1 ≤ Fintype.card X)
    exact_mod_cast (by linarith : (Fintype.card X : ℝ) + 1 ≠ 0)
  rw [Fin.sum_univ_four, edcIdempotent_zero, edcIdempotent_one, edcIdempotent_two,
    edcIdempotent_three]
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  all_goals
    simp only [edcEigenmatrix_apply, Fin.isValue, Fin.reduceEq, or_false, false_or, or_self,
      ↓reduceIte]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hm1_ne, hrt_ne]
    apply Complex.ext <;> simp <;> ring

private lemma comb_mul_comb {V : Type*} [Fintype V] (s t a b c d : ℂ)
    (M₁ M₂ N₁ N₂ : Matrix V V ℂ) :
    (s • (a • M₁ + b • M₂)) * (t • (c • N₁ + d • N₂)) =
      (s * t) • ((a * c) • (M₁ * N₁) + (a * d) • (M₁ * N₂) +
        (b * c) • (M₂ * N₁) + (b * d) • (M₂ * N₂)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add (a • M₁),
    Matrix.mul_add (b • M₂)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_assoc]
  rw [mul_comm c a, mul_comm d a, mul_comm c b, mul_comm d b]

private lemma edcIdempotent_mul_eq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (j l : Fin 4) :
    edcIdempotent A j * edcIdempotent A l = if j = l then edcIdempotent A j else 0 := by
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  have hm_pos : (0 : ℝ) < Fintype.card X := by positivity
  have hrt_ne : (Real.sqrt (Fintype.card X) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hm_pos).ne'
  have hm1_ne : (Fintype.card X : ℂ) + 1 ≠ 0 := by
    have : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast (by omega : 1 ≤ Fintype.card X)
    exact_mod_cast (by linarith : (Fintype.card X : ℝ) + 1 ≠ 0)
  have hsq_rt : (Real.sqrt (Fintype.card X) : ℂ) ^ 2 = (Fintype.card X : ℂ) := by
    exact_mod_cast Real.sq_sqrt hm_pos.le
  set U := edcAdj A 0 + edcAdj A 3
  set V := edcAdj A 1 + edcAdj A 2
  set D := edcAdj A 0 - edcAdj A 3
  set W := edcAdj A 1 - edcAdj A 2
  have h0 : edcAdj A 0 = 1 := edcAdj_zero A
  have h11 := edcAdj_one_sq hA hns
  have h22 := edcAdj_two_sq hA hns
  have h12 := edcAdj_one_mul_two hA hns
  have h21 := edcAdj_two_mul_one hA hns
  have h13 := edcAdj_one_mul_three hA hns
  have h31 := edcAdj_three_mul_one hA hns
  have h23 := edcAdj_two_mul_three hA hns
  have h32 := edcAdj_three_mul_two hA hns
  have h33 := edcAdj_three_sq hA hns
  have hUU : U * U = (2 : ℂ) • U := by
    simp only [U, h0, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h33]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
  have hUV : U * V = (2 : ℂ) • V := by
    simp only [U, V, h0, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, h31, h32]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hVU : V * U = (2 : ℂ) • V := by
    simp only [U, V, h0, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, h13, h23]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hVV : V * V = (2 * (Fintype.card X : ℂ)) • U + (2 * ((Fintype.card X : ℂ) - 1)) • V := by
    simp only [U, V, Matrix.add_mul, Matrix.mul_add, h11, h12, h21, h22, h0]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hUD : U * D = 0 := by
    simp only [U, D, h0, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h33]
    abel
  have hDU : D * U = 0 := by
    simp only [U, D, h0, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h33]
    abel
  have hUW : U * W = 0 := by
    simp only [U, W, h0, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, h31, h32]
    abel
  have hWU : W * U = 0 := by
    simp only [U, W, h0, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, h13, h23]
    abel
  have hVD : V * D = 0 := by
    simp only [V, D, h0, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, h13, h23]
    abel
  have hDV : D * V = 0 := by
    simp only [V, D, h0, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, h31, h32]
    abel
  have hVW : V * W = 0 := by
    simp only [V, W, Matrix.add_mul, Matrix.mul_sub, h11, h12, h21, h22]
    abel
  have hWV : W * V = 0 := by
    simp only [V, W, Matrix.sub_mul, Matrix.mul_add, h11, h12, h21, h22]
    abel
  have hDD : D * D = (2 : ℂ) • D := by
    simp only [D, h0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h33]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
  have hDW : D * W = (2 : ℂ) • W := by
    simp only [D, W, h0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, h31, h32]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hWD : W * D = (2 : ℂ) • W := by
    simp only [D, W, h0, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, h13, h23]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hWW : W * W = -(2 * (Fintype.card X : ℂ)) • D := by
    simp only [D, W, Matrix.sub_mul, Matrix.mul_sub, h11, h12, h21, h22, h0]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hE0 : edcIdempotent A 0 =
      ((2 * ((Fintype.card X : ℂ) + 1))⁻¹) • ((1 : ℂ) • U + (1 : ℂ) • V) := by
    rw [edcIdempotent_zero, one_smul, one_smul]; simp only [U, V]; congr 1; abel
  have hE1 : edcIdempotent A 1 =
      ((4 : ℂ)⁻¹) • ((1 : ℂ) • D + (-(Complex.I / (Real.sqrt (Fintype.card X) : ℂ))) • W) := by
    rw [edcIdempotent_one, one_smul, neg_smul, ← sub_eq_add_neg]; simp only [D, W]; congr 1; abel
  have hE2 : edcIdempotent A 2 =
      ((4 : ℂ)⁻¹) • ((1 : ℂ) • D + (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) • W) := by
    rw [edcIdempotent_two, one_smul]; simp only [D, W]; congr 1; abel
  have hE3 : edcIdempotent A 3 =
      ((2 * ((Fintype.card X : ℂ) + 1))⁻¹) • ((Fintype.card X : ℂ) • U + (-1 : ℂ) • V) := by
    rw [edcIdempotent_three, neg_smul, one_smul, ← sub_eq_add_neg]; simp only [U, V]; congr 1
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rcases fin_four_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases l with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte]; rw [hE0, comb_mul_comb, hUU, hUV, hVU, hVV]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hm1_ne]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE0, hE1, comb_mul_comb, hUD, hUW, hVD, hVW]
    simp only [smul_zero, add_zero]
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE0, hE2, comb_mul_comb, hUD, hUW, hVD, hVW]
    simp only [smul_zero, add_zero]
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE0, hE3, comb_mul_comb, hUU, hUV, hVU, hVV]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE1, hE0, comb_mul_comb, hDU, hDV, hWU, hWV]
    simp only [smul_zero, add_zero]
  · simp only [↓reduceIte]; rw [hE1, comb_mul_comb, hDD, hDW, hWD, hWW]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hrt_ne]; ring_nf; simp only [Complex.I_sq, hsq_rt]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE1, hE2, comb_mul_comb, hDD, hDW, hWD, hWW]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    field_simp [hrt_ne]; ring_nf; simp only [Complex.I_sq, hsq_rt]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE1, hE3, comb_mul_comb, hDU, hDV, hWU, hWV]
    simp only [smul_zero, add_zero]
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE2, hE0, comb_mul_comb, hDU, hDV, hWU, hWV]
    simp only [smul_zero, add_zero]
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE2, hE1, comb_mul_comb, hDD, hDW, hWD, hWW]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    field_simp [hrt_ne]; ring_nf; simp only [Complex.I_sq, hsq_rt]; ring
  · simp only [↓reduceIte]; rw [hE2, comb_mul_comb, hDD, hDW, hWD, hWW]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hrt_ne]; ring_nf; simp only [Complex.I_sq, hsq_rt]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE2, hE3, comb_mul_comb, hDU, hDV, hWU, hWV]
    simp only [smul_zero, add_zero]
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE3, hE0, comb_mul_comb, hUU, hUV, hVU, hVV]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE3, hE1, comb_mul_comb, hUD, hUW, hVD, hVW]
    simp only [smul_zero, add_zero]
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [hE3, hE2, comb_mul_comb, hUD, hUW, hVD, hVW]
    simp only [smul_zero, add_zero]
  · simp only [↓reduceIte]; rw [hE3, comb_mul_comb, hUU, hUV, hVU, hVV]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hm1_ne]; ring

end IdempotentAlgebra

private lemma edcAdj_topLeft_zero {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcAdj A 0 (.inl (.inl ())) (.inl (.inl ())) = 1 := by
  rw [edcAdj_zero, Matrix.one_apply_eq]

private lemma edcAdj_topLeft_one {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcAdj A 1 (.inl (.inl ())) (.inl (.inl ())) = 0 := by
  rw [edcAdj_one, fromBlocks4_def]; simp

private lemma edcAdj_topLeft_two {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 2 (.inl (.inl ())) (.inl (.inl ())) = 0 := by
  rw [edcAdj_two_eq hA hns, fromBlocks4_def]; simp

private lemma edcAdj_topLeft_three {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 3 (.inl (.inl ())) (.inl (.inl ())) = 0 := by
  rw [edcAdj_three_eq hA hns, fromBlocks4_def]; simp

/-- **Theorem `\ref{thm:0514-1}` (primitive idempotent basis)**: the repaired matrices
`edcIdempotent A` form a primitive idempotent basis for `isAssociationScheme_edcAdj hA hns`. -/
theorem isPrimitiveIdempotentBasis_edcIdempotent {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (isAssociationScheme_edcAdj hA hns).IsPrimitiveIdempotentBasis 0 (edcIdempotent A) := by
  have hAs := isAssociationScheme_edcAdj hA hns
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  have hmem : ∀ j : Fin 4, edcIdempotent A j ∈ hAs.boseMesnerSubmodule := fun j ↦ by
    have ha0 := hAs.apply_mem_boseMesnerSubmodule 0
    have ha1 := hAs.apply_mem_boseMesnerSubmodule 1
    have ha2 := hAs.apply_mem_boseMesnerSubmodule 2
    have ha3 := hAs.apply_mem_boseMesnerSubmodule 3
    rcases fin_four_cases j with rfl | rfl | rfl | rfl
    · rw [edcIdempotent_zero]
      exact Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ha0 ha1) ha2) ha3)
    · rw [edcIdempotent_one]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.sub_mem _ ha0 (Submodule.smul_mem _ _ (Submodule.sub_mem _ ha1 ha2))) ha3)
    · rw [edcIdempotent_two]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.add_mem _ ha0 (Submodule.smul_mem _ _ (Submodule.sub_mem _ ha1 ha2))) ha3)
    · rw [edcIdempotent_three]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ ha0) (Submodule.add_mem _ ha1 ha2))
        (Submodule.smul_mem _ _ ha3))
  have hspan : Submodule.span ℂ (Set.range (edcIdempotent A)) = hAs.boseMesnerSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hmem j)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_)
    rw [← hi, edcAdj_sum_linear_comb hA hns i]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hne : ∀ j : Fin 4, edcIdempotent A j ≠ 0 := fun j h0 ↦ by
    have heval := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inl (.inl ()))
    have hC0 := edcAdj_topLeft_zero A
    have hC1 := edcAdj_topLeft_one A
    have hC2 := edcAdj_topLeft_two hA hns
    have hC3 := edcAdj_topLeft_three hA hns
    have hm1_ne : (Fintype.card X : ℂ) + 1 ≠ 0 := by
      have : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast (by omega : 1 ≤ Fintype.card X)
      exact_mod_cast (by linarith : (Fintype.card X : ℝ) + 1 ≠ 0)
    have hm_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases fin_four_cases j with rfl | rfl | rfl | rfl
    · rw [edcIdempotent_zero, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.add_apply, hC0, hC1, hC2, hC3, Matrix.zero_apply] at heval
      simp only [add_zero, smul_eq_mul, mul_one, inv_eq_zero, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at heval
      exact hm1_ne heval
    · rw [edcIdempotent_one, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.sub_apply, hC0, hC1, hC2, hC3, Matrix.zero_apply] at heval
      norm_num at heval
    · rw [edcIdempotent_two, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sub_apply, hC0, hC1, hC2, hC3, Matrix.zero_apply] at heval
      norm_num at heval
    · rw [edcIdempotent_three, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, hC0, hC1, hC2, hC3,
        Matrix.zero_apply] at heval
      simp only [add_zero, smul_eq_mul, mul_one, mul_zero, sub_zero, mul_eq_zero, inv_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at heval
      rcases heval with h | h
      · exact hm1_ne h
      · exact hm_ne h
  have hherm : ∀ j : Fin 4, (edcIdempotent A j).IsHermitian := fun j ↦ by
    have hc : ∀ k : Fin 4, (edcAdj A k)ᴴ = edcAdj A (hAs.transposeIndex k) :=
      fun k ↦ hAs.conjTranspose_eq k
    have hc0 : (edcAdj A 0)ᴴ = edcAdj A 0 := by
      rw [hc, transposeIndex_edcAdj_zero hA hns]
    have hc1 : (edcAdj A 1)ᴴ = edcAdj A 2 := by
      rw [hc, transposeIndex_edcAdj_one hA hns]
    have hc2 : (edcAdj A 2)ᴴ = edcAdj A 1 := by
      rw [hc, transposeIndex_edcAdj_two hA hns]
    have hc3 : (edcAdj A 3)ᴴ = edcAdj A 3 := by
      rw [hc, transposeIndex_edcAdj_three hA hns]
    have hm1_star : star ((2 * ((Fintype.card X : ℂ) + 1))⁻¹) =
        (2 * ((Fintype.card X : ℂ) + 1))⁻¹ := by
      simp
    have h4_star : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by norm_num
    have hrt_star : star (Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) =
        -(Complex.I / (Real.sqrt (Fintype.card X) : ℂ)) := by
      simp [div_eq_mul_inv]
    rcases fin_four_cases j with rfl | rfl | rfl | rfl
    · rw [Matrix.IsHermitian, edcIdempotent_zero, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
        hc0, hc1, hc2, hc3, hm1_star]
      congr 1; abel
    · rw [Matrix.IsHermitian, edcIdempotent_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sub, hc0, hc1, hc2, hc3, h4_star, hrt_star]
      congr 1; ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · rw [Matrix.IsHermitian, edcIdempotent_two, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sub, hc0, hc1, hc2, hc3, h4_star, hrt_star]
      congr 1; ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · rw [Matrix.IsHermitian, edcIdempotent_three, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hc0, hc1, hc2, hc3, hm1_star]
      simp only [Complex.star_def, Complex.conj_natCast]
      congr 1; ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsum_one : ∑ j : Fin 4, edcIdempotent A j = 1 := by
    rw [← edcAdj_zero A, edcAdj_sum_linear_comb hA hns 0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases fin_four_cases j with rfl | rfl | rfl | rfl <;> simp [edcEigenmatrix_apply]
  have hj0 : edcIdempotent A 0 =
      ((Fintype.card (EDCVertex X) : ℂ)⁻¹) • allOnes (EDCVertex X) ℂ := by
    have hsum4 : edcAdj A 0 + edcAdj A 1 + edcAdj A 2 + edcAdj A 3 =
        allOnes (EDCVertex X) ℂ := by
      simpa [Fin.sum_univ_four, add_assoc] using sum_edcAdj A
    rw [edcIdempotent_zero, hsum4, card_edcVertex]
    push_cast
    rfl
  exact ⟨hmem, hspan, hne, hherm, edcIdempotent_mul_eq hA hns, hsum_one, hj0⟩

/-- **Theorem `\ref{thm:0514-1}` (first eigenmatrix)**: the first eigenmatrix of `edcAdj A`
with respect to `edcIdempotent A` equals `edcEigenmatrix (Fintype.card X)` (`\eqref{PP1}`). -/
theorem firstEigenmatrix_edcAdj {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    firstEigenmatrix (edcAdj A) (edcIdempotent A) = edcEigenmatrix (Fintype.card X) := by
  have hE := isPrimitiveIdempotentBasis_edcIdempotent hA hns
  ext j i
  have hmul : edcAdj A i * edcIdempotent A j =
      edcEigenmatrix (Fintype.card X) j i • edcIdempotent A j := by
    conv_lhs => rw [edcAdj_sum_linear_comb hA hns i]
    rw [Finset.sum_mul]
    simp_rw [Matrix.smul_mul, hE.mul_eq]
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]
    simp
  have hdiff : (firstEigenmatrix (edcAdj A) (edcIdempotent A) j i -
      edcEigenmatrix (Fintype.card X) j i) • edcIdempotent A j = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact (hE.adj_mul_idempotent i j).symm.trans hmul
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hE.ne_zero j))

/-- The repaired second eigenmatrix of `edcAdj A` with respect to `edcIdempotent A` equals
`edcSecondEigenmatrix (Fintype.card X)`. -/
theorem secondEigenmatrix_edcAdj {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    secondEigenmatrix (edcAdj A) (edcIdempotent A) = edcSecondEigenmatrix (Fintype.card X) := by
  have hE := isPrimitiveIdempotentBasis_edcIdempotent hA hns
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  have hcard : (Fintype.card (EDCVertex X) : ℂ) = 2 * ((Fintype.card X : ℂ) + 1) := by
    rw [card_edcVertex]; push_cast; rfl
  have hcard_ne : (Fintype.card (EDCVertex X) : ℂ) ≠ 0 := by
    rw [hcard]
    have : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast (by omega : 1 ≤ Fintype.card X)
    exact_mod_cast (by linarith : 2 * ((Fintype.card X : ℝ) + 1) ≠ 0)
  have hPQ : firstEigenmatrix (edcAdj A) (edcIdempotent A) *
      secondEigenmatrix (edcAdj A) (edcIdempotent A) =
      firstEigenmatrix (edcAdj A) (edcIdempotent A) * edcSecondEigenmatrix (Fintype.card X) := by
    rw [hE.firstEigenmatrix_mul_secondEigenmatrix, hcard, firstEigenmatrix_edcAdj hA hns,
      edcEigenmatrix_mul_edcSecondEigenmatrix (by omega : 1 ≤ Fintype.card X)]
  have hmul := congr_arg (secondEigenmatrix (edcAdj A) (edcIdempotent A) * ·) hPQ
  simp only [← Matrix.mul_assoc, hE.secondEigenmatrix_mul_firstEigenmatrix, Matrix.smul_mul,
    Matrix.one_mul] at hmul
  exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) hcard_ne hmul

/-- Multiplicities of the repaired primitive idempotents of the extended double cover on
$2(m + 1)$ points: $m_0 = 1$, $m_1 = m_2 = (m + 1) / 2$, and $m_3 = m$. -/
theorem multiplicity_edcIdempotent {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    AssociationScheme.multiplicity (edcIdempotent A 0) = 1 ∧
    AssociationScheme.multiplicity (edcIdempotent A 1) = (Fintype.card X + 1) / 2 ∧
    AssociationScheme.multiplicity (edcIdempotent A 2) = (Fintype.card X + 1) / 2 ∧
    AssociationScheme.multiplicity (edcIdempotent A 3) = Fintype.card X := by
  have hE := isPrimitiveIdempotentBasis_edcIdempotent hA hns
  have hQ := secondEigenmatrix_edcAdj hA hns
  have hmod : Fintype.card X % 4 = 3 := card_mod_four_of_not_isSymm hA hns
  have hdiv : Fintype.card X + 1 = 2 * ((Fintype.card X + 1) / 2) := by omega
  have hdiv_cast : (((Fintype.card X + 1) / 2 : ℕ) : ℂ) = ((Fintype.card X : ℂ) + 1) / 2 := by
    have hc : (Fintype.card X : ℂ) + 1 = 2 * (((Fintype.card X + 1) / 2 : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hc]; ring
  have hm0 : AssociationScheme.multiplicity (edcIdempotent A 0) = 1 := hE.multiplicity_j₀
  have hm1 : AssociationScheme.multiplicity (edcIdempotent A 1) = (Fintype.card X + 1) / 2 := by
    apply Nat.cast_injective (R := ℂ)
    rw [← hE.secondEigenmatrix_i₀ 1, hQ, hdiv_cast]
    simp
  have hm2 : AssociationScheme.multiplicity (edcIdempotent A 2) = (Fintype.card X + 1) / 2 := by
    apply Nat.cast_injective (R := ℂ)
    rw [← hE.secondEigenmatrix_i₀ 2, hQ, hdiv_cast]
    simp
  have hm3 : AssociationScheme.multiplicity (edcIdempotent A 3) = Fintype.card X := by
    apply Nat.cast_injective (R := ℂ)
    rw [← hE.secondEigenmatrix_i₀ 3, hQ]
    simp
  exact ⟨hm0, hm1, hm2, hm3⟩

end EigenmatricesAndIdempotents

/-! ### Disproofs of the Literal `\eqref{eq:18-2}`--`\eqref{eq:18-3}` and `Q` Formulas -/

section LiteralFormulaDisproofs

/-- Literal formula for $E_1$ written in `\eqref{eq:18-2}` of Section 4 (omitting `Complex.I`):
$\frac{1}{4}(C_0 - \frac{1}{\sqrt{m}}(C_1 - C_2) - C_3)$. -/
@[expose] noncomputable def edcLiteralIdempotentOne {X : Type*} [Fintype X] [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
  ((4 : ℂ)⁻¹) • (edcAdj A 0 - ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) •
    (edcAdj A 1 - edcAdj A 2) - edcAdj A 3)

/-- Literal formula for $E_2$ written in `\eqref{eq:18-3}` of Section 4 (omitting `Complex.I`):
$\frac{1}{4}(C_0 + \frac{1}{\sqrt{m}}(C_1 - C_2) - C_3)$. -/
@[expose] noncomputable def edcLiteralIdempotentTwo {X : Type*} [Fintype X] [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
  ((4 : ℂ)⁻¹) • (edcAdj A 0 + ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) •
    (edcAdj A 1 - edcAdj A 2) - edcAdj A 3)

/-- Literal formula for the second eigenmatrix displayed in Section 4 (omitting `Complex.I` in
rows `1` and `2`). -/
@[expose] noncomputable def edcLiteralSecondEigenmatrix (m : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else if j = 3 then (m : ℂ) else ((m : ℂ) + 1) / 2
    else if i = 1 then
      if j = 0 then 1
      else if j = 1 then -(((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
      else if j = 2 then ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
      else -1
    else if i = 2 then
      if j = 0 then 1
      else if j = 1 then ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
      else if j = 2 then -(((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
      else -1
    else
      if j = 0 then 1 else if j = 3 then (m : ℂ) else -(((m : ℂ) + 1) / 2)

@[simp, grind =] lemma edcLiteralSecondEigenmatrix_apply (m : ℕ) (i j : Fin 4) :
    edcLiteralSecondEigenmatrix m i j =
      if i = 0 then
        if j = 0 then 1 else if j = 3 then (m : ℂ) else ((m : ℂ) + 1) / 2
      else if i = 1 then
        if j = 0 then 1
        else if j = 1 then -(((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
        else if j = 2 then ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
        else -1
      else if i = 2 then
        if j = 0 then 1
        else if j = 1 then ((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))
        else if j = 2 then -(((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))
        else -1
      else
        if j = 0 then 1 else if j = 3 then (m : ℂ) else -(((m : ℂ) + 1) / 2) := rfl

private lemma edcLiteral_sq_eq {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (s : ℂ) :
    let D := edcAdj A 0 - edcAdj A 3
    let W := edcAdj A 1 - edcAdj A 2
    (((4 : ℂ)⁻¹) • (D + s • ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) • W)) *
      (((4 : ℂ)⁻¹) • (D + s • ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) • W)) =
      ((16 : ℂ)⁻¹) • ((2 - 2 * s ^ 2) • D + (4 * s * (Real.sqrt (Fintype.card X) : ℂ)⁻¹) • W) := by
  intro D W
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  have hm_pos : (0 : ℝ) < Fintype.card X := by positivity
  have hrt_ne : (Real.sqrt (Fintype.card X) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hm_pos).ne'
  have hsq_rt : (Real.sqrt (Fintype.card X) : ℂ) ^ 2 = (Fintype.card X : ℂ) := by
    exact_mod_cast Real.sq_sqrt hm_pos.le
  have h0 : edcAdj A 0 = 1 := edcAdj_zero A
  have hDD : D * D = (2 : ℂ) • D := by
    simp only [D, h0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      edcAdj_three_sq hA hns]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
  have hDW : D * W = (2 : ℂ) • W := by
    simp only [D, W, h0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      edcAdj_three_mul_one hA hns, edcAdj_three_mul_two hA hns]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hWD : W * D = (2 : ℂ) • W := by
    simp only [D, W, h0, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      edcAdj_one_mul_three hA hns, edcAdj_two_mul_three hA hns]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hWW : W * W = -(2 * (Fintype.card X : ℂ)) • D := by
    simp only [D, W, Matrix.sub_mul, Matrix.mul_sub, edcAdj_one_sq hA hns,
      edcAdj_one_mul_two hA hns, edcAdj_two_mul_one hA hns, edcAdj_two_sq hA hns, h0]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hs : D + s • ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) • W =
      (1 : ℂ) • D + (s * (Real.sqrt (Fintype.card X) : ℂ)⁻¹) • W := by
    rw [one_smul, smul_smul]
  rw [hs, comb_mul_comb, hDD, hDW, hWD, hWW]
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hrt_ne]
  ring_nf
  rw [hsq_rt]
  ring

/-- The literal `\eqref{eq:18-2}` matrix (without `Complex.I`) fails idempotence
$E_1^2 = E_1$ for every non-symmetric class-2 association scheme. -/
theorem not_idempotent_edcLiteralIdempotentOne {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcLiteralIdempotentOne A * edcLiteralIdempotentOne A ≠ edcLiteralIdempotentOne A := by
  have hrewrite : edcLiteralIdempotentOne A =
      ((4 : ℂ)⁻¹) • ((edcAdj A 0 - edcAdj A 3) + (-1 : ℂ) •
        ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) • (edcAdj A 1 - edcAdj A 2)) := by
    rw [edcLiteralIdempotentOne]; congr 1
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsq := edcLiteral_sq_eq hA hns (-1)
  dsimp only at hsq
  rw [← hrewrite] at hsq
  have hzero : (2 - 2 * (-1 : ℂ) ^ 2) = 0 := by norm_num
  rw [hzero, zero_smul, zero_add] at hsq
  intro heq
  have hdiag := congr_fun (congr_fun (hsq.symm.trans heq) (.inl (.inl ()))) (.inl (.inl ()))
  have hC0 := edcAdj_topLeft_zero A
  have hC1 := edcAdj_topLeft_one A
  have hC2 := edcAdj_topLeft_two hA hns
  have hC3 := edcAdj_topLeft_three hA hns
  rw [edcLiteralIdempotentOne] at hdiag
  simp only [Matrix.smul_apply, Matrix.sub_apply, hC0, hC1, hC2, hC3, sub_self,
    sub_zero, smul_eq_mul] at hdiag
  norm_num at hdiag

/-- The literal `\eqref{eq:18-3}` matrix (without `Complex.I`) fails idempotence
$E_2^2 = E_2$ for every non-symmetric class-2 association scheme. -/
theorem not_idempotent_edcLiteralIdempotentTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcLiteralIdempotentTwo A * edcLiteralIdempotentTwo A ≠ edcLiteralIdempotentTwo A := by
  have hrewrite : edcLiteralIdempotentTwo A =
      ((4 : ℂ)⁻¹) • ((edcAdj A 0 - edcAdj A 3) + (1 : ℂ) •
        ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) • (edcAdj A 1 - edcAdj A 2)) := by
    rw [edcLiteralIdempotentTwo]; congr 1
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsq := edcLiteral_sq_eq hA hns 1
  dsimp only at hsq
  rw [← hrewrite] at hsq
  have hzero : (2 - 2 * (1 : ℂ) ^ 2) = 0 := by norm_num
  rw [hzero, zero_smul, zero_add] at hsq
  intro heq
  have hdiag := congr_fun (congr_fun (hsq.symm.trans heq) (.inl (.inl ()))) (.inl (.inl ()))
  have hC0 := edcAdj_topLeft_zero A
  have hC1 := edcAdj_topLeft_one A
  have hC2 := edcAdj_topLeft_two hA hns
  have hC3 := edcAdj_topLeft_three hA hns
  rw [edcLiteralIdempotentTwo] at hdiag
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, hC0, hC1, hC2, hC3,
    sub_self, sub_zero, smul_eq_mul] at hdiag
  norm_num at hdiag

/-- The literal Section 4 second eigenmatrix `edcLiteralSecondEigenmatrix m` (without `Complex.I`)
fails $P Q = 2(m + 1) I_4$ for every $m \ge 1$. -/
theorem edcEigenmatrix_mul_edcLiteralSecondEigenmatrix_ne {m : ℕ} (hm : 1 ≤ m) :
    edcEigenmatrix m * edcLiteralSecondEigenmatrix m ≠
      (2 * ((m : ℂ) + 1)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrt_ne : (Real.sqrt m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hrt_c_ne : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast hrt_ne
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h11
  simp only [edcEigenmatrix_apply, edcLiteralSecondEigenmatrix_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte] at h11
  have hlhs : (1 * (((m : ℂ) + 1) / 2) +
      Complex.I * (Real.sqrt m : ℂ) * (-(((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ)))) +
      -(Complex.I * (Real.sqrt m : ℂ)) * (((m : ℂ) + 1) / (2 * (Real.sqrt m : ℂ))) +
      (-1) * -(((m : ℂ) + 1) / 2)) = ((m : ℂ) + 1) - Complex.I * ((m : ℂ) + 1) := by
    field_simp [hrt_c_ne]; ring
  rw [hlhs] at h11
  have him := congr_arg Complex.im h11
  simp at him
  have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end LiteralFormulaDisproofs

end Papers.arxiv_2109_14810

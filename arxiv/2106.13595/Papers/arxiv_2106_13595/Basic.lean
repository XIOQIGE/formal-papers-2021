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

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Linear-Algebra Helpers for `arXiv:2106.13595v1`

This module provides canonical definitions of matrix eigenvectors, generalized eigenvectors,
and length-2 and length-3 Jordan chains on `Matrix n n K` (`n → K`), together with
column-product eigenvector extraction lemmas derived from the Cayley–Hamilton theorem
(`Matrix.aeval_self_charpoly`), rank–nullity dimension formulas, and submodule spanning criteria
used throughout the formalization of Juan Tolosa, *Two eigenvectors for the price of one*
(`arXiv:2106.13595v1`).

## Main declarations

- `Papers.arxiv_2106_13595.isEigenvector`: nonzero vector `v` satisfying `A.mulVec v = μ • v`.
- `Papers.arxiv_2106_13595.isGenEigenvector`: nonzero vector `v` in `ker ((A - μ • 1) ^ k)`.
- `Papers.arxiv_2106_13595.isJordanChain2`, `isJordanChain3`: length-2 and length-3 Jordan chains,
  with linear independence lemmas `linearIndependent_jordanChain2` and
  `linearIndependent_jordanChain3`.
- `Papers.arxiv_2106_13595.isEigenvector_col_of_sub_smul_mul_eq_zero`: any nonzero column of a
  matrix `Q` satisfying `(A - μ • 1) * Q = 0` is an eigenvector of `A` for `μ`.
- `Papers.arxiv_2106_13595.finrank_eigenspace_eq_one_of_charpoly_eq_mul`: a simple root of
  `A.charpoly` has a 1-dimensional eigenspace.

## Source correspondence

- `main.tex` (`arXiv:2106.13595v1`), Sections 1–5 (lines 57–718).

## Formalization Notes

None in this foundational module; see `Papers/arxiv_2106_13595/ThreeByThree.lean` and
`README.md#formalization-notes` for the Section 3 triple-eigenvalue generalized-eigenvector
condition (`main.tex:336`).
-/

public section

namespace Papers.arxiv_2106_13595

section EigenvectorBasic

variable {n : Type*} [Fintype n] {K : Type*} [Field K]

/-- A vector `v : n → K` is an eigenvector of `A : Matrix n n K` with eigenvalue `μ : K` when
`v ≠ 0` and `A.mulVec v = μ • v`. -/
def isEigenvector (A : Matrix n n K) (μ : K) (v : n → K) : Prop :=
  v ≠ 0 ∧ A.mulVec v = μ • v

/-- Definitional unfolding of `isEigenvector`. -/
theorem isEigenvector_def (A : Matrix n n K) (μ : K) (v : n → K) :
    isEigenvector A μ v ↔ v ≠ 0 ∧ A.mulVec v = μ • v :=
  Iff.rfl

@[simp, grind =]
theorem isEigenvector_iff (A : Matrix n n K) (μ : K) (v : n → K) :
    isEigenvector A μ v ↔ v ≠ 0 ∧ A.mulVec v = μ • v :=
  Iff.rfl

/-- `v` is an eigenvector of `A` for `μ` iff `v ≠ 0` and
`v ∈ Module.End.eigenspace A.mulVecLin μ`. -/
theorem isEigenvector_iff_mem_eigenspace (A : Matrix n n K) (μ : K) (v : n → K) :
    isEigenvector A μ v ↔ v ≠ 0 ∧ v ∈ Module.End.eigenspace A.mulVecLin μ := by
  simp [isEigenvector_iff]

/-- Nonzero scalar multiples of eigenvectors remain eigenvectors for the same eigenvalue. -/
theorem isEigenvector_smul {A : Matrix n n K} {μ c : K} {v : n → K}
    (hc : c ≠ 0) (hv : isEigenvector A μ v) :
    isEigenvector A μ (c • v) := by
  refine ⟨smul_ne_zero hc hv.1, ?_⟩
  rw [Matrix.mulVec_smul, hv.2, smul_comm]

/-- A length-2 Jordan chain `(v, w)` for `A` at eigenvalue `μ`: `v` is an eigenvector and
`A.mulVec w = μ • w + v`. -/
def isJordanChain2 (A : Matrix n n K) (μ : K) (v w : n → K) : Prop :=
  isEigenvector A μ v ∧ A.mulVec w = μ • w + v

/-- Definitional unfolding of `isJordanChain2`. -/
theorem isJordanChain2_def (A : Matrix n n K) (μ : K) (v w : n → K) :
    isJordanChain2 A μ v w ↔ isEigenvector A μ v ∧ A.mulVec w = μ • w + v :=
  Iff.rfl

@[simp, grind =]
theorem isJordanChain2_iff (A : Matrix n n K) (μ : K) (v w : n → K) :
    isJordanChain2 A μ v w ↔ isEigenvector A μ v ∧ A.mulVec w = μ • w + v :=
  Iff.rfl

/-- A length-3 Jordan chain `(v₃, v₂, v₁)` for `A` at eigenvalue `μ`: `v₃` is an eigenvector,
`A.mulVec v₂ = μ • v₂ + v₃`, and `A.mulVec v₁ = μ • v₁ + v₂`. -/
def isJordanChain3 (A : Matrix n n K) (μ : K) (v₃ v₂ v₁ : n → K) : Prop :=
  isEigenvector A μ v₃ ∧ A.mulVec v₂ = μ • v₂ + v₃ ∧ A.mulVec v₁ = μ • v₁ + v₂

/-- Definitional unfolding of `isJordanChain3`. -/
theorem isJordanChain3_def (A : Matrix n n K) (μ : K) (v₃ v₂ v₁ : n → K) :
    isJordanChain3 A μ v₃ v₂ v₁ ↔
      isEigenvector A μ v₃ ∧ A.mulVec v₂ = μ • v₂ + v₃ ∧ A.mulVec v₁ = μ • v₁ + v₂ :=
  Iff.rfl

@[simp, grind =]
theorem isJordanChain3_iff (A : Matrix n n K) (μ : K) (v₃ v₂ v₁ : n → K) :
    isJordanChain3 A μ v₃ v₂ v₁ ↔
      isEigenvector A μ v₃ ∧ A.mulVec v₂ = μ • v₂ + v₃ ∧ A.mulVec v₁ = μ • v₁ + v₂ :=
  Iff.rfl

/-- If `P * Q = 0`, then `P.mulVec (Q.col j) = 0` for every column index `j`. -/
theorem mulVec_col_eq_zero_of_mul_eq_zero {P Q : Matrix n n K} (hPQ : P * Q = 0) (j : n) :
    P.mulVec (Q.col j) = 0 := by
  ext i
  have hij : (P * Q) i j = 0 := by rw [hPQ]; rfl
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col] using hij

/-- The range of `B.mulVecLin` equals the span of the columns of `B`. -/
theorem range_mulVecLin_eq_span_cols (B : Matrix n n K) :
    LinearMap.range B.mulVecLin = Submodule.span K (Set.range B.col) := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : B.mulVecLin v = ∑ j : n, v j • B.col j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]

/-- If `v ≠ 0` lies in a 1-dimensional eigenspace, `span {v}` equals that eigenspace. -/
theorem span_singleton_eq_eigenspace_of_finrank_eq_one {A : Matrix n n K} {μ : K} {v : n → K}
    (hv0 : v ≠ 0) (hv : v ∈ Module.End.eigenspace A.mulVecLin μ)
    (hdim : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 1) :
    Submodule.span K ({v} : Set (n → K)) = Module.End.eigenspace A.mulVecLin μ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hv
  · rw [finrank_span_singleton hv0, hdim]

/-- Vectors in a length-2 Jordan chain `![v, w]` are linearly independent over `K`. -/
theorem linearIndependent_jordanChain2 {A : Matrix n n K} {μ : K} {v w : n → K}
    (h : isJordanChain2 A μ v w) :
    LinearIndependent K ![v, w] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hB : (A - μ • (1 : Matrix n n K)).mulVec (g 0 • v + g 1 • w) = 0 := by
    rw [hg, Matrix.mulVec_zero]
  have hBv : (A - μ • (1 : Matrix n n K)).mulVec v = 0 := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h.1.2]
  have hBw : (A - μ • (1 : Matrix n n K)).mulVec w = v := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h.2]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBv, hBw, smul_zero,
    zero_add] at hB
  have hg1 : g 1 = 0 := by
    by_contra hg1
    exact h.1.1 ((smul_eq_zero.mp hB).resolve_left hg1)
  rw [hg1, zero_smul, add_zero] at hg
  have hg0 : g 0 = 0 := by
    by_contra hg0
    exact h.1.1 ((smul_eq_zero.mp hg).resolve_left hg0)
  intro i
  fin_cases i <;> assumption

/-- Vectors in a length-3 Jordan chain `![v₃, v₂, v₁]` are linearly independent over `K`. -/
theorem linearIndependent_jordanChain3 {A : Matrix n n K} {μ : K} {v₃ v₂ v₁ : n → K}
    (h : isJordanChain3 A μ v₃ v₂ v₁) :
    LinearIndependent K ![v₃, v₂, v₁] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at hg
  set B := A - μ • (1 : Matrix n n K)
  have hBv₃ : B.mulVec v₃ = 0 := by
    simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h.1.2]
  have hBv₂ : B.mulVec v₂ = v₃ := by
    simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h.2.1]
  have hBv₁ : B.mulVec v₁ = v₂ := by
    simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h.2.2]
  have hB2 : (B ^ 2).mulVec (g 0 • v₃ + g 1 • v₂ + g 2 • v₁) = 0 := by
    rw [hg, Matrix.mulVec_zero]
  simp only [sq, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    hBv₃, hBv₂, hBv₁, Matrix.mulVec_zero, smul_zero, zero_add, add_zero] at hB2
  have hg2 : g 2 = 0 := by
    by_contra hg2
    exact h.1.1 ((smul_eq_zero.mp hB2).resolve_left hg2)
  rw [hg2, zero_smul, add_zero] at hg
  have hpair : LinearIndependent K ![v₃, v₂] :=
    linearIndependent_jordanChain2 ⟨h.1, h.2.1⟩
  rw [Fintype.linearIndependent_iff] at hpair
  have h01 := hpair ![g 0, g 1] (by
    simpa [Fin.sum_univ_two] using hg)
  intro i
  fin_cases i
  · exact h01 0
  · exact h01 1
  · exact hg2

end EigenvectorBasic

section SpanHelpers

variable {n : Type*} {K : Type*} [Field K]

/-- A nonzero matrix has at least one nonzero column. -/
theorem exists_col_ne_zero_of_ne_zero {B : Matrix n n K} (hB : B ≠ 0) :
    ∃ j : n, B.col j ≠ 0 := by
  by_contra h
  push Not at h
  apply hB
  ext i j
  exact congr_fun (h j) i

/-- If `v₁, v₂ ∈ E` are linearly independent and `finrank K E = 2`, then `span {v₁, v₂} = E`. -/
theorem span_pair_eq_of_finrank_eq_two [Finite n] {E : Submodule K (n → K)} {v₁ v₂ : n → K}
    (hv₁ : v₁ ∈ E) (hv₂ : v₂ ∈ E) (hli : LinearIndependent K ![v₁, v₂])
    (hdim : Module.finrank K E = 2) :
    Submodule.span K ({v₁, v₂} : Set (n → K)) = E := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  · have hrange : Set.range ![v₁, v₂] = ({v₁, v₂} : Set (n → K)) := by
      ext x
      simp [or_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hdim]

end SpanHelpers

section DecidableMatrixHelpers

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- `v` is an eigenvector of `A` for `μ` iff `v ≠ 0` and `(A - μ • 1).mulVec v = 0`. -/
theorem isEigenvector_iff_sub_smul_mulVec_eq_zero (A : Matrix n n K) (μ : K) (v : n → K) :
    isEigenvector A μ v ↔ v ≠ 0 ∧ (A - μ • (1 : Matrix n n K)).mulVec v = 0 := by
  simp [isEigenvector_iff, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- A vector `v : n → K` is a generalized eigenvector of `A : Matrix n n K` of order `k` for `μ`
when `v ≠ 0` and `((A - μ • 1) ^ k).mulVec v = 0`. -/
def isGenEigenvector (A : Matrix n n K) (μ : K) (k : ℕ) (v : n → K) : Prop :=
  v ≠ 0 ∧ ((A - μ • (1 : Matrix n n K)) ^ k).mulVec v = 0

/-- Definitional unfolding of `isGenEigenvector`. -/
theorem isGenEigenvector_def (A : Matrix n n K) (μ : K) (k : ℕ) (v : n → K) :
    isGenEigenvector A μ k v ↔ v ≠ 0 ∧ ((A - μ • (1 : Matrix n n K)) ^ k).mulVec v = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isGenEigenvector_iff (A : Matrix n n K) (μ : K) (k : ℕ) (v : n → K) :
    isGenEigenvector A μ k v ↔ v ≠ 0 ∧ ((A - μ • (1 : Matrix n n K)) ^ k).mulVec v = 0 :=
  Iff.rfl

/-- `v` is a generalized eigenvector of order `k` iff `v ≠ 0` and `v` lies in
`Module.End.genEigenspace A.mulVecLin μ k`. -/
theorem isGenEigenvector_iff_mem_genEigenspace (A : Matrix n n K) (μ : K) (k : ℕ) (v : n → K) :
    isGenEigenvector A μ k v ↔ v ≠ 0 ∧ v ∈ Module.End.genEigenspace A.mulVecLin μ k := by
  simp only [isGenEigenvector_iff, Module.End.mem_genEigenspace_nat, and_congr_right_iff]
  intro _
  have hpow :
      (A.mulVecLin - μ • (1 : Module.End K (n → K))) ^ k =
        ((A - μ • (1 : Matrix n n K)) ^ k).mulVecLin := by
    induction k with
    | zero =>
      ext x i
      simp
    | succ m ihm =>
      ext x i
      simp [pow_succ, ihm]
  rw [hpow, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- If `(A - μ • 1) ^ 2 = 0` and `(A - μ • 1).mulVec w ≠ 0`, then `((A - μ • 1).mulVec w, w)` is
a length-2 Jordan chain and `w` is a generalized eigenvector of order `2`. -/
theorem isJordanChain2_of_sub_smul {A : Matrix n n K} {μ : K} {w : n → K}
    (hsq : (A - μ • (1 : Matrix n n K)) ^ 2 = 0)
    (hw : (A - μ • (1 : Matrix n n K)).mulVec w ≠ 0) :
    isJordanChain2 A μ ((A - μ • (1 : Matrix n n K)).mulVec w) w ∧
      isGenEigenvector A μ 2 w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hBv : (A - μ • (1 : Matrix n n K)).mulVec ((A - μ • (1 : Matrix n n K)).mulVec w) = 0 := by
    rw [Matrix.mulVec_mulVec, ← sq, hsq, Matrix.zero_mulVec]
  refine ⟨⟨?_, ?_⟩, hw0, ?_⟩
  · rw [isEigenvector_iff_sub_smul_mulVec_eq_zero]
    exact ⟨hw, hBv⟩
  · have hsub : (A - μ • (1 : Matrix n n K)).mulVec w = A.mulVec w - μ • w := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsub, add_sub_cancel]
  · rw [hsq, Matrix.zero_mulVec]

/-- If `(A - μ • 1) ^ 3 = 0` and `((A - μ • 1) ^ 2).mulVec v₁ ≠ 0`, then
`(((A - μ • 1) ^ 2).mulVec v₁, (A - μ • 1).mulVec v₁, v₁)` is a length-3 Jordan chain and `v₁` is
a generalized eigenvector of order `3`. -/
theorem isJordanChain3_of_sub_smul {A : Matrix n n K} {μ : K} {v₁ : n → K}
    (hcube : (A - μ • (1 : Matrix n n K)) ^ 3 = 0)
    (hv₁ : ((A - μ • (1 : Matrix n n K)) ^ 2).mulVec v₁ ≠ 0) :
    isJordanChain3 A μ (((A - μ • (1 : Matrix n n K)) ^ 2).mulVec v₁)
      ((A - μ • (1 : Matrix n n K)).mulVec v₁) v₁ ∧
      isGenEigenvector A μ 3 v₁ := by
  have hv₁0 : v₁ ≠ 0 := by
    rintro rfl
    simp at hv₁
  set B := A - μ • (1 : Matrix n n K)
  have hBv₃ : B.mulVec ((B ^ 2).mulVec v₁) = 0 := by
    rw [Matrix.mulVec_mulVec, ← pow_succ', hcube, Matrix.zero_mulVec]
  have hBv₂ : B.mulVec (B.mulVec v₁) = (B ^ 2).mulVec v₁ := by
    rw [Matrix.mulVec_mulVec, ← sq]
  refine ⟨⟨?_, ?_, ?_⟩, hv₁0, ?_⟩
  · rw [isEigenvector_iff_sub_smul_mulVec_eq_zero]
    exact ⟨hv₁, hBv₃⟩
  · have hsub : B.mulVec (B.mulVec v₁) = A.mulVec (B.mulVec v₁) - μ • (B.mulVec v₁) := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← hBv₂, hsub, add_sub_cancel]
  · have hsub : B.mulVec v₁ = A.mulVec v₁ - μ • v₁ := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsub, add_sub_cancel]
  · rw [hcube, Matrix.zero_mulVec]

/-- If `(A - μ • 1) * Q = 0` and column `j` of `Q` is nonzero, then `Q.col j` is an eigenvector
of `A` with eigenvalue `μ`. -/
theorem isEigenvector_col_of_sub_smul_mul_eq_zero {A Q : Matrix n n K} {μ : K}
    (hAQ : (A - μ • (1 : Matrix n n K)) * Q = 0) {j : n} (hj : Q.col j ≠ 0) :
    isEigenvector A μ (Q.col j) := by
  rw [isEigenvector_iff_sub_smul_mulVec_eq_zero]
  exact ⟨hj, mulVec_col_eq_zero_of_mul_eq_zero hAQ j⟩

/-- Polynomial evaluation of `X - C μ` at a matrix `A` equals `A - μ • 1`. -/
private theorem aeval_sub_smul (A : Matrix n n K) (μ : K) :
    Polynomial.aeval A (Polynomial.X - Polynomial.C μ) = A - μ • (1 : Matrix n n K) := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Two shifted matrices `A - μ₂ • 1` and `A - μ₁ • 1` commute. -/
theorem commute_sub_smul_one (A : Matrix n n K) (μ₁ μ₂ : K) :
    (A - μ₂ • (1 : Matrix n n K)) * (A - μ₁ • (1 : Matrix n n K)) =
      (A - μ₁ • (1 : Matrix n n K)) * (A - μ₂ • (1 : Matrix n n K)) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
    smul_comm μ₁ μ₂]
  abel_nf

/-- If `A.charpoly = (X - C μ₁) * (X - C μ₂)`, then `(A - μ₂ • 1) * (A - μ₁ • 1) = 0`. -/
theorem mul_sub_smul_eq_zero_of_charpoly_eq_mul_two (A : Matrix n n K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    (A - μ₂ • (1 : Matrix n n K)) * (A - μ₁ • (1 : Matrix n n K)) = 0 := by
  have hch := Matrix.aeval_self_charpoly A
  rw [hcp, map_mul, aeval_sub_smul, aeval_sub_smul] at hch
  rw [commute_sub_smul_one]
  exact hch

/-- If `A.charpoly = (X - C μ₁) * (X - C μ₂) * (X - C μ₃)`, then
`(A - μ₁ • 1) * ((A - μ₂ • 1) * (A - μ₃ • 1)) = 0`. -/
theorem mul_sub_smul_eq_zero_of_charpoly_eq_mul_three (A : Matrix n n K) {μ₁ μ₂ μ₃ : K}
    (hcp : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃)) :
    (A - μ₁ • (1 : Matrix n n K)) *
      ((A - μ₂ • (1 : Matrix n n K)) * (A - μ₃ • (1 : Matrix n n K))) = 0 := by
  have hch := Matrix.aeval_self_charpoly A
  rw [hcp, map_mul, map_mul, aeval_sub_smul, aeval_sub_smul, aeval_sub_smul, mul_assoc] at hch
  exact hch

/-- The kernel of `(A - μ • 1).mulVecLin` coincides with
`Module.End.eigenspace A.mulVecLin μ`. -/
theorem ker_sub_smul_mulVecLin_eq_eigenspace (A : Matrix n n K) (μ : K) :
    LinearMap.ker (A - μ • (1 : Matrix n n K)).mulVecLin =
      Module.End.eigenspace A.mulVecLin μ := by
  ext v
  simp [LinearMap.mem_ker, sub_eq_zero]

/-- Rank–nullity for `A - μ • 1`:
`finrank (eigenspace A.mulVecLin μ) + (A - μ • 1).rank = card n`. -/
theorem finrank_eigenspace_add_rank_sub_smul (A : Matrix n n K) (μ : K) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ) +
      (A - μ • (1 : Matrix n n K)).rank = Fintype.card n := by
  rw [← ker_sub_smul_mulVecLin_eq_eigenspace]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (A - μ • (1 : Matrix n n K)).mulVecLin
  rw [Module.finrank_pi, add_comm] at hrn
  exact hrn

/-- If `A.charpoly = (X - C μ) * q` with `q.eval μ ≠ 0`, then
`finrank (eigenspace A.mulVecLin μ) = 1`. -/
theorem finrank_eigenspace_eq_one_of_charpoly_eq_mul (A : Matrix n n K) {μ : K}
    {q : Polynomial K} (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) * q)
    (hq : q.eval μ ≠ 0) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 1 := by
  classical
  have hchar : A.mulVecLin.charpoly = A.charpoly :=
    Matrix.charpoly_toLin' A
  have hroot : A.mulVecLin.charpoly.IsRoot μ := by
    rw [hchar, hcp]
    simp
  have heig : Module.End.HasEigenvalue A.mulVecLin μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin μ).mpr hroot
  have hpos : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≠ 0 :=
    fun h0 ↦ heig (Submodule.finrank_eq_zero.mp h0)
  have hle : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≤ 1 := by
    have hle' := LinearMap.finrank_eigenspace_le A.mulVecLin μ
    rw [hchar, hcp] at hle'
    have hne : (Polynomial.X - Polynomial.C μ) * q ≠ 0 := by
      intro h0
      have hq0 : q = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Polynomial.X_sub_C_ne_zero μ)
      exact hq (by rw [hq0]; simp)
    rw [Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C] at hle'
    have hq0 : Polynomial.rootMultiplicity μ q = 0 :=
      Polynomial.rootMultiplicity_eq_zero hq
    simp only [↓reduceIte, hq0, add_zero] at hle'
    exact hle'
  omega

end DecidableMatrixHelpers

end Papers.arxiv_2106_13595

end

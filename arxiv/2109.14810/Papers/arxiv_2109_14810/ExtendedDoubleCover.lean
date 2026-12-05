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

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2109_14810.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Extended Double Cover Adjacency Matrices and Multiplication Formulas

Section 3 (`\label{adj}`) of Ikuta and Munemasa, *Extended double covers of non-symmetric
association schemes of class $2$*, `arXiv:2109.14810v2` (manuscript dated February 18, 2022).

## Main declarations

* `Papers.«arxiv-2109.14810».EDCVertex`: canonical $2(m + 1)$-element vertex type
  `(Unit ⊕ X) ⊕ (X ⊕ Unit)`.
* `Papers.«arxiv-2109.14810».rectAllOnes`, `Papers.«arxiv-2109.14810».fromBlocks4`:
  rectangular all-ones matrices and $4 \times 4$ block matrix algebra.
* `Papers.«arxiv-2109.14810».edcAdj`: the extended double cover adjacency matrices
  $\{C_0, C_1, C_2, C_3\}$ of Definition `\ref{dfn:extD}` (`\eqref{eq:0713-0}`--`\eqref{C3}`),
  together with explicit block forms `\eqref{eq:0713-3}` and `\eqref{eq:0713-4}`.
* `Papers.«arxiv-2109.14810».matrixDigraph`, `Papers.«arxiv-2109.14810».edcDigraphIso`:
  digraph isomorphism between $C_1$ and $C_2$ when $A_1$ and $A_2$ define isomorphic digraphs
  (Remark `\ref{reverse}`).
* `Papers.«arxiv-2109.14810».edcAdj_one_sq`, `Papers.«arxiv-2109.14810».edcAdj_two_sq`,
  `Papers.«arxiv-2109.14810».edcAdj_one_mul_two`, `Papers.«arxiv-2109.14810».edcAdj_two_mul_one`,
  `Papers.«arxiv-2109.14810».edcAdj_one_mul_three`,
  `Papers.«arxiv-2109.14810».edcAdj_three_mul_one`,
  `Papers.«arxiv-2109.14810».edcAdj_two_mul_three`,
  `Papers.«arxiv-2109.14810».edcAdj_three_mul_two`,
  `Papers.«arxiv-2109.14810».edcAdj_three_sq`: multiplication formulas of Lemma `\ref{lem:cal}`
  (`\eqref{eq:0713-4}`--`\eqref{eq:0713-8}`).

## Source correspondence

* Section 3 `\label{adj}`:
  * Definition `\ref{dfn:extD}` (`\eqref{eq:0713-0}`--`\eqref{C3}`): `edcAdj`.
  * `\eqref{eq:0713-3}`--`\eqref{eq:0713-4}`: `edcAdj_two_eq`, `edcAdj_three_eq`.
  * Remark `\ref{reverse}`: `edcDigraphIso`, `iso_matrixDigraph_edcAdj_one_two`.
  * Lemma `\ref{lem:cal}` (`\eqref{eq:0713-4}`--`\eqref{eq:0713-8}`):
    `edcAdj_one_sq`, `edcAdj_two_sq`, `edcAdj_one_mul_two`, `edcAdj_two_mul_one`,
    `edcAdj_one_mul_three`, `edcAdj_three_mul_one`, `edcAdj_two_mul_three`,
    `edcAdj_three_mul_two`, `edcAdj_three_sq`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix
open AssociationScheme

/-! ### Vertex Type, Rectangular All-Ones Matrices, and 4x4 Block Algebra -/

section BlockHelpers

/-- Canonical vertex type `(Unit ⊕ X) ⊕ (X ⊕ Unit)` of size $2(|X| + 1)$ for the extended
double cover of a scheme on $X$. -/
abbrev EDCVertex (X : Type*) := (Unit ⊕ X) ⊕ (X ⊕ Unit)

/-- The cardinality of `EDCVertex X` is $2(|X| + 1)$. -/
lemma card_edcVertex (X : Type*) [Fintype X] :
    Fintype.card (EDCVertex X) = 2 * (Fintype.card X + 1) := by
  simp only [Fintype.card_sum, Fintype.card_unit]; ring

/-- Rectangular all-ones matrix $\mathbf{1}_{m \times n}$ over `R`. -/
@[expose] def rectAllOnes (m n R : Type*) [One R] : Matrix m n R := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `rectAllOnes`. -/
lemma rectAllOnes_def (m n R : Type*) [One R] :
    rectAllOnes m n R = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =] lemma rectAllOnes_apply (m n R : Type*) [One R] (i : m) (j : n) :
    rectAllOnes m n R i j = 1 := rfl

@[simp] lemma rectAllOnes_transpose (m n R : Type*) [One R] :
    (rectAllOnes m n R)ᵀ = rectAllOnes n m R := by ext; rfl

@[simp] lemma rectAllOnes_self (X R : Type*) [One R] :
    rectAllOnes X X R = allOnes X R := rfl

@[simp] lemma allOnes_unit (R : Type*) [Zero R] [One R] [DecidableEq Unit] :
    allOnes Unit R = (1 : Matrix Unit Unit R) := by
  ext ⟨⟩ ⟨⟩; simp

lemma isZeroOneMatrix_rectAllOnes (m n R : Type*) [Zero R] [One R] :
    IsZeroOneMatrix (rectAllOnes m n R) := fun _ _ ↦ Or.inr rfl

lemma rectAllOnes_unit_mul_rectAllOnes (X : Type*) [Fintype X] :
    rectAllOnes Unit X ℂ * rectAllOnes X Unit ℂ =
      (Fintype.card X : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply]

lemma rectAllOnes_mul_rectAllOnes_unit (X : Type*) :
    rectAllOnes X Unit ℂ * rectAllOnes Unit X ℂ = allOnes X ℂ := by
  ext x y
  simp [Matrix.mul_apply]

lemma rectAllOnes_unit_mul_adj {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) (i : I) :
    rectAllOnes Unit X ℂ * A i = (valency A i : ℂ) • rectAllOnes Unit X ℂ := by
  ext ⟨⟩ y
  have hrow := congr_fun (hA.transpose_mulVec_ones i) y
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hrow

lemma adj_mul_rectAllOnes_unit {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) (i : I) :
    A i * rectAllOnes X Unit ℂ = (valency A i : ℂ) • rectAllOnes X Unit ℂ := by
  ext x ⟨⟩
  have hrow := congr_fun (hA.mulVec_ones i) x
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hrow

lemma rectAllOnes_unit_mul_allOnes (X : Type*) [Fintype X] :
    rectAllOnes Unit X ℂ * allOnes X ℂ = (Fintype.card X : ℂ) • rectAllOnes Unit X ℂ := by
  ext ⟨⟩ y
  simp [Matrix.mul_apply]

lemma allOnes_mul_rectAllOnes_unit (X : Type*) [Fintype X] :
    allOnes X ℂ * rectAllOnes X Unit ℂ = (Fintype.card X : ℂ) • rectAllOnes X Unit ℂ := by
  ext x ⟨⟩
  simp [Matrix.mul_apply]

/-- Construct a $4 \times 4$ block matrix on `(V₁ ⊕ V₂) ⊕ (V₃ ⊕ V₄)` via nested `Matrix.fromBlocks`.
-/
@[expose] def fromBlocks4 {V₁ V₂ V₃ V₄ R : Type*}
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R) (M₁₄ : Matrix V₁ V₄ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R) (M₂₄ : Matrix V₂ V₄ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) (M₃₄ : Matrix V₃ V₄ R)
    (M₄₁ : Matrix V₄ V₁ R) (M₄₂ : Matrix V₄ V₂ R) (M₄₃ : Matrix V₄ V₃ R) (M₄₄ : Matrix V₄ V₄ R) :
    Matrix ((V₁ ⊕ V₂) ⊕ (V₃ ⊕ V₄)) ((V₁ ⊕ V₂) ⊕ (V₃ ⊕ V₄)) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)
    (Matrix.fromBlocks M₁₃ M₁₄ M₂₃ M₂₄)
    (Matrix.fromBlocks M₃₁ M₃₂ M₄₁ M₄₂)
    (Matrix.fromBlocks M₃₃ M₃₄ M₄₃ M₄₄)

lemma fromBlocks4_def {V₁ V₂ V₃ V₄ R : Type*}
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R) (M₁₄ : Matrix V₁ V₄ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R) (M₂₄ : Matrix V₂ V₄ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) (M₃₄ : Matrix V₃ V₄ R)
    (M₄₁ : Matrix V₄ V₁ R) (M₄₂ : Matrix V₄ V₂ R) (M₄₃ : Matrix V₄ V₃ R) (M₄₄ : Matrix V₄ V₄ R) :
    fromBlocks4 M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ M₃₁ M₃₂ M₃₃ M₃₄ M₄₁ M₄₂ M₄₃ M₄₄ =
      Matrix.fromBlocks
        (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)
        (Matrix.fromBlocks M₁₃ M₁₄ M₂₃ M₂₄)
        (Matrix.fromBlocks M₃₁ M₃₂ M₄₁ M₄₂)
        (Matrix.fromBlocks M₃₃ M₃₄ M₄₃ M₄₄) := rfl

lemma fromBlocks4_add {V₁ V₂ V₃ V₄ R : Type*} [Add R]
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R) (M₁₄ : Matrix V₁ V₄ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R) (M₂₄ : Matrix V₂ V₄ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) (M₃₄ : Matrix V₃ V₄ R)
    (M₄₁ : Matrix V₄ V₁ R) (M₄₂ : Matrix V₄ V₂ R) (M₄₃ : Matrix V₄ V₃ R) (M₄₄ : Matrix V₄ V₄ R)
    (N₁₁ : Matrix V₁ V₁ R) (N₁₂ : Matrix V₁ V₂ R) (N₁₃ : Matrix V₁ V₃ R) (N₁₄ : Matrix V₁ V₄ R)
    (N₂₁ : Matrix V₂ V₁ R) (N₂₂ : Matrix V₂ V₂ R) (N₂₃ : Matrix V₂ V₃ R) (N₂₄ : Matrix V₂ V₄ R)
    (N₃₁ : Matrix V₃ V₁ R) (N₃₂ : Matrix V₃ V₂ R) (N₃₃ : Matrix V₃ V₃ R) (N₃₄ : Matrix V₃ V₄ R)
    (N₄₁ : Matrix V₄ V₁ R) (N₄₂ : Matrix V₄ V₂ R) (N₄₃ : Matrix V₄ V₃ R) (N₄₄ : Matrix V₄ V₄ R) :
    fromBlocks4 M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ M₃₁ M₃₂ M₃₃ M₃₄ M₄₁ M₄₂ M₄₃ M₄₄ +
      fromBlocks4 N₁₁ N₁₂ N₁₃ N₁₄ N₂₁ N₂₂ N₂₃ N₂₄ N₃₁ N₃₂ N₃₃ N₃₄ N₄₁ N₄₂ N₄₃ N₄₄ =
      fromBlocks4 (M₁₁ + N₁₁) (M₁₂ + N₁₂) (M₁₃ + N₁₃) (M₁₄ + N₁₄)
        (M₂₁ + N₂₁) (M₂₂ + N₂₂) (M₂₃ + N₂₃) (M₂₄ + N₂₄)
        (M₃₁ + N₃₁) (M₃₂ + N₃₂) (M₃₃ + N₃₃) (M₃₄ + N₃₄)
        (M₄₁ + N₄₁) (M₄₂ + N₄₂) (M₄₃ + N₄₃) (M₄₄ + N₄₄) := by
  simp only [fromBlocks4_def, Matrix.fromBlocks_add]

lemma fromBlocks4_sub {V₁ V₂ V₃ V₄ R : Type*} [Sub R]
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R) (M₁₄ : Matrix V₁ V₄ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R) (M₂₄ : Matrix V₂ V₄ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) (M₃₄ : Matrix V₃ V₄ R)
    (M₄₁ : Matrix V₄ V₁ R) (M₄₂ : Matrix V₄ V₂ R) (M₄₃ : Matrix V₄ V₃ R) (M₄₄ : Matrix V₄ V₄ R)
    (N₁₁ : Matrix V₁ V₁ R) (N₁₂ : Matrix V₁ V₂ R) (N₁₃ : Matrix V₁ V₃ R) (N₁₄ : Matrix V₁ V₄ R)
    (N₂₁ : Matrix V₂ V₁ R) (N₂₂ : Matrix V₂ V₂ R) (N₂₃ : Matrix V₂ V₃ R) (N₂₄ : Matrix V₂ V₄ R)
    (N₃₁ : Matrix V₃ V₁ R) (N₃₂ : Matrix V₃ V₂ R) (N₃₃ : Matrix V₃ V₃ R) (N₃₄ : Matrix V₃ V₄ R)
    (N₄₁ : Matrix V₄ V₁ R) (N₄₂ : Matrix V₄ V₂ R) (N₄₃ : Matrix V₄ V₃ R) (N₄₄ : Matrix V₄ V₄ R) :
    fromBlocks4 M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ M₃₁ M₃₂ M₃₃ M₃₄ M₄₁ M₄₂ M₄₃ M₄₄ -
      fromBlocks4 N₁₁ N₁₂ N₁₃ N₁₄ N₂₁ N₂₂ N₂₃ N₂₄ N₃₁ N₃₂ N₃₃ N₃₄ N₄₁ N₄₂ N₄₃ N₄₄ =
      fromBlocks4 (M₁₁ - N₁₁) (M₁₂ - N₁₂) (M₁₃ - N₁₃) (M₁₄ - N₁₄)
        (M₂₁ - N₂₁) (M₂₂ - N₂₂) (M₂₃ - N₂₃) (M₂₄ - N₂₄)
        (M₃₁ - N₃₁) (M₃₂ - N₃₂) (M₃₃ - N₃₃) (M₃₄ - N₃₄)
        (M₄₁ - N₄₁) (M₄₂ - N₄₂) (M₄₃ - N₄₃) (M₄₄ - N₄₄) := by
  ext ((x | x) | (x | x)) ((y | y) | (y | y)) <;> rfl

lemma fromBlocks4_smul {V₁ V₂ V₃ V₄ R S : Type*} [SMul R S] (c : R)
    (M₁₁ : Matrix V₁ V₁ S) (M₁₂ : Matrix V₁ V₂ S) (M₁₃ : Matrix V₁ V₃ S) (M₁₄ : Matrix V₁ V₄ S)
    (M₂₁ : Matrix V₂ V₁ S) (M₂₂ : Matrix V₂ V₂ S) (M₂₃ : Matrix V₂ V₃ S) (M₂₄ : Matrix V₂ V₄ S)
    (M₃₁ : Matrix V₃ V₁ S) (M₃₂ : Matrix V₃ V₂ S) (M₃₃ : Matrix V₃ V₃ S) (M₃₄ : Matrix V₃ V₄ S)
    (M₄₁ : Matrix V₄ V₁ S) (M₄₂ : Matrix V₄ V₂ S) (M₄₃ : Matrix V₄ V₃ S) (M₄₄ : Matrix V₄ V₄ S) :
    c • fromBlocks4 M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ M₃₁ M₃₂ M₃₃ M₃₄ M₄₁ M₄₂ M₄₃ M₄₄ =
      fromBlocks4 (c • M₁₁) (c • M₁₂) (c • M₁₃) (c • M₁₄)
        (c • M₂₁) (c • M₂₂) (c • M₂₃) (c • M₂₄)
        (c • M₃₁) (c • M₃₂) (c • M₃₃) (c • M₃₄)
        (c • M₄₁) (c • M₄₂) (c • M₄₃) (c • M₄₄) := by
  simp only [fromBlocks4_def, Matrix.fromBlocks_smul]

lemma fromBlocks4_transpose {V₁ V₂ V₃ V₄ R : Type*}
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R) (M₁₄ : Matrix V₁ V₄ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R) (M₂₄ : Matrix V₂ V₄ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) (M₃₄ : Matrix V₃ V₄ R)
    (M₄₁ : Matrix V₄ V₁ R) (M₄₂ : Matrix V₄ V₂ R) (M₄₃ : Matrix V₄ V₃ R) (M₄₄ : Matrix V₄ V₄ R) :
    (fromBlocks4 M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ M₃₁ M₃₂ M₃₃ M₃₄ M₄₁ M₄₂ M₄₃ M₄₄)ᵀ =
      fromBlocks4 M₁₁ᵀ M₂₁ᵀ M₃₁ᵀ M₄₁ᵀ M₁₂ᵀ M₂₂ᵀ M₃₂ᵀ M₄₂ᵀ
        M₁₃ᵀ M₂₃ᵀ M₃₃ᵀ M₄₃ᵀ M₁₄ᵀ M₂₄ᵀ M₃₄ᵀ M₄₄ᵀ := by
  simp only [fromBlocks4_def, Matrix.fromBlocks_transpose]

lemma fromBlocks4_mul {V₁ V₂ V₃ V₄ R : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype V₄] [NonUnitalNonAssocSemiring R]
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R) (M₁₄ : Matrix V₁ V₄ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R) (M₂₄ : Matrix V₂ V₄ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) (M₃₄ : Matrix V₃ V₄ R)
    (M₄₁ : Matrix V₄ V₁ R) (M₄₂ : Matrix V₄ V₂ R) (M₄₃ : Matrix V₄ V₃ R) (M₄₄ : Matrix V₄ V₄ R)
    (N₁₁ : Matrix V₁ V₁ R) (N₁₂ : Matrix V₁ V₂ R) (N₁₃ : Matrix V₁ V₃ R) (N₁₄ : Matrix V₁ V₄ R)
    (N₂₁ : Matrix V₂ V₁ R) (N₂₂ : Matrix V₂ V₂ R) (N₂₃ : Matrix V₂ V₃ R) (N₂₄ : Matrix V₂ V₄ R)
    (N₃₁ : Matrix V₃ V₁ R) (N₃₂ : Matrix V₃ V₂ R) (N₃₃ : Matrix V₃ V₃ R) (N₃₄ : Matrix V₃ V₄ R)
    (N₄₁ : Matrix V₄ V₁ R) (N₄₂ : Matrix V₄ V₂ R) (N₄₃ : Matrix V₄ V₃ R) (N₄₄ : Matrix V₄ V₄ R) :
    fromBlocks4 M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ M₃₁ M₃₂ M₃₃ M₃₄ M₄₁ M₄₂ M₄₃ M₄₄ *
      fromBlocks4 N₁₁ N₁₂ N₁₃ N₁₄ N₂₁ N₂₂ N₂₃ N₂₄ N₃₁ N₃₂ N₃₃ N₃₄ N₄₁ N₄₂ N₄₃ N₄₄ =
      fromBlocks4
        ((M₁₁ * N₁₁ + M₁₂ * N₂₁) + (M₁₃ * N₃₁ + M₁₄ * N₄₁))
        ((M₁₁ * N₁₂ + M₁₂ * N₂₂) + (M₁₃ * N₃₂ + M₁₄ * N₄₂))
        ((M₁₁ * N₁₃ + M₁₂ * N₂₃) + (M₁₃ * N₃₃ + M₁₄ * N₄₃))
        ((M₁₁ * N₁₄ + M₁₂ * N₂₄) + (M₁₃ * N₃₄ + M₁₄ * N₄₄))
        ((M₂₁ * N₁₁ + M₂₂ * N₂₁) + (M₂₃ * N₃₁ + M₂₄ * N₄₁))
        ((M₂₁ * N₁₂ + M₂₂ * N₂₂) + (M₂₃ * N₃₂ + M₂₄ * N₄₂))
        ((M₂₁ * N₁₃ + M₂₂ * N₂₃) + (M₂₃ * N₃₃ + M₂₄ * N₄₃))
        ((M₂₁ * N₁₄ + M₂₂ * N₂₄) + (M₂₃ * N₃₄ + M₂₄ * N₄₄))
        ((M₃₁ * N₁₁ + M₃₂ * N₂₁) + (M₃₃ * N₃₁ + M₃₄ * N₄₁))
        ((M₃₁ * N₁₂ + M₃₂ * N₂₂) + (M₃₃ * N₃₂ + M₃₄ * N₄₂))
        ((M₃₁ * N₁₃ + M₃₂ * N₂₃) + (M₃₃ * N₃₃ + M₃₄ * N₄₃))
        ((M₃₁ * N₁₄ + M₃₂ * N₂₄) + (M₃₃ * N₃₄ + M₃₄ * N₄₄))
        ((M₄₁ * N₁₁ + M₄₂ * N₂₁) + (M₄₃ * N₃₁ + M₄₄ * N₄₁))
        ((M₄₁ * N₁₂ + M₄₂ * N₂₂) + (M₄₃ * N₃₂ + M₄₄ * N₄₂))
        ((M₄₁ * N₁₃ + M₄₂ * N₂₃) + (M₄₃ * N₃₃ + M₄₄ * N₄₃))
        ((M₄₁ * N₁₄ + M₄₂ * N₂₄) + (M₄₃ * N₃₄ + M₄₄ * N₄₄)) := by
  simp only [fromBlocks4_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

lemma fromBlocks4_one {V₁ V₂ V₃ V₄ R : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄] [Zero R] [One R] :
    (1 : Matrix ((V₁ ⊕ V₂) ⊕ (V₃ ⊕ V₄)) ((V₁ ⊕ V₂) ⊕ (V₃ ⊕ V₄)) R) =
      fromBlocks4 1 0 0 0  0 1 0 0  0 0 1 0  0 0 0 1 := by
  simp only [fromBlocks4_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_zero]

lemma fromBlocks4_allOnes {V₁ V₂ V₃ V₄ R : Type*} [One R] :
    allOnes ((V₁ ⊕ V₂) ⊕ (V₃ ⊕ V₄)) R =
      fromBlocks4
        (rectAllOnes V₁ V₁ R) (rectAllOnes V₁ V₂ R)
        (rectAllOnes V₁ V₃ R) (rectAllOnes V₁ V₄ R)
        (rectAllOnes V₂ V₁ R) (rectAllOnes V₂ V₂ R)
        (rectAllOnes V₂ V₃ R) (rectAllOnes V₂ V₄ R)
        (rectAllOnes V₃ V₁ R) (rectAllOnes V₃ V₂ R)
        (rectAllOnes V₃ V₃ R) (rectAllOnes V₃ V₄ R)
        (rectAllOnes V₄ V₁ R) (rectAllOnes V₄ V₂ R)
        (rectAllOnes V₄ V₃ R) (rectAllOnes V₄ V₄ R) := by
  ext ((x | x) | (x | x)) ((y | y) | (y | y)) <;> rfl

lemma isZeroOneMatrix_fromBlocks4 {V₁ V₂ V₃ V₄ R : Type*} [Zero R] [One R]
    {M₁₁ : Matrix V₁ V₁ R} {M₁₂ : Matrix V₁ V₂ R} {M₁₃ : Matrix V₁ V₃ R} {M₁₄ : Matrix V₁ V₄ R}
    {M₂₁ : Matrix V₂ V₁ R} {M₂₂ : Matrix V₂ V₂ R} {M₂₃ : Matrix V₂ V₃ R} {M₂₄ : Matrix V₂ V₄ R}
    {M₃₁ : Matrix V₃ V₁ R} {M₃₂ : Matrix V₃ V₂ R} {M₃₃ : Matrix V₃ V₃ R} {M₃₄ : Matrix V₃ V₄ R}
    {M₄₁ : Matrix V₄ V₁ R} {M₄₂ : Matrix V₄ V₂ R} {M₄₃ : Matrix V₄ V₃ R} {M₄₄ : Matrix V₄ V₄ R}
    (h₁₁ : IsZeroOneMatrix M₁₁) (h₁₂ : IsZeroOneMatrix M₁₂)
    (h₁₃ : IsZeroOneMatrix M₁₃) (h₁₄ : IsZeroOneMatrix M₁₄)
    (h₂₁ : IsZeroOneMatrix M₂₁) (h₂₂ : IsZeroOneMatrix M₂₂)
    (h₂₃ : IsZeroOneMatrix M₂₃) (h₂₄ : IsZeroOneMatrix M₂₄)
    (h₃₁ : IsZeroOneMatrix M₃₁) (h₃₂ : IsZeroOneMatrix M₃₂)
    (h₃₃ : IsZeroOneMatrix M₃₃) (h₃₄ : IsZeroOneMatrix M₃₄)
    (h₄₁ : IsZeroOneMatrix M₄₁) (h₄₂ : IsZeroOneMatrix M₄₂)
    (h₄₃ : IsZeroOneMatrix M₄₃) (h₄₄ : IsZeroOneMatrix M₄₄) :
    IsZeroOneMatrix
      (fromBlocks4 M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ M₃₁ M₃₂ M₃₃ M₃₄ M₄₁ M₄₂ M₄₃ M₄₄) := by
  rintro ((x | x) | (x | x)) ((y | y) | (y | y))
  all_goals simp only [fromBlocks4_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  exacts [h₁₁ x y, h₁₂ x y, h₁₃ x y, h₁₄ x y, h₂₁ x y, h₂₂ x y, h₂₃ x y, h₂₄ x y,
    h₃₁ x y, h₃₂ x y, h₃₃ x y, h₃₄ x y, h₄₁ x y, h₄₂ x y, h₄₃ x y, h₄₄ x y]

end BlockHelpers

/-! ### Definition of the Extended Double Cover (`dfn:extD`) -/

section ExtendedDoubleCoverDef

/-- The extended double cover adjacency matrices $\{C_0, C_1, C_2, C_3\}$ of Definition
`\ref{dfn:extD}` (`\eqref{eq:0713-0}`--`\eqref{C3}`) built from `A : Fin 3 → Matrix X X ℂ`. -/
@[expose] noncomputable def edcAdj {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ)
    (i : Fin 4) : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
  let c1 : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
    fromBlocks4
      0 (rectAllOnes Unit X ℂ) 0 0
      0 (A 1) (A 2) (rectAllOnes X Unit ℂ)
      (rectAllOnes X Unit ℂ) (A 2) (A 1) 0
      0 0 (rectAllOnes Unit X ℂ) 0
  match i with
  | 0 => 1
  | 1 => c1
  | 2 => c1ᵀ
  | 3 => allOnes (EDCVertex X) ℂ - 1 - c1 - c1ᵀ

/-- Definitional unfolding of `edcAdj` (`\eqref{eq:0713-0}`--`\eqref{C3}`). -/
lemma edcAdj_def {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) (i : Fin 4) :
    edcAdj A i =
      let c1 : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
        fromBlocks4
          0 (rectAllOnes Unit X ℂ) 0 0
          0 (A 1) (A 2) (rectAllOnes X Unit ℂ)
          (rectAllOnes X Unit ℂ) (A 2) (A 1) 0
          0 0 (rectAllOnes Unit X ℂ) 0
      match i with
      | 0 => 1
      | 1 => c1
      | 2 => c1ᵀ
      | 3 => allOnes (EDCVertex X) ℂ - 1 - c1 - c1ᵀ := rfl

@[simp] lemma edcAdj_zero {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcAdj A 0 = 1 := rfl

lemma edcAdj_one {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcAdj A 1 =
      fromBlocks4
        0 (rectAllOnes Unit X ℂ) 0 0
        0 (A 1) (A 2) (rectAllOnes X Unit ℂ)
        (rectAllOnes X Unit ℂ) (A 2) (A 1) 0
        0 0 (rectAllOnes Unit X ℂ) 0 := rfl

lemma edcAdj_two {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcAdj A 2 = (edcAdj A 1)ᵀ := rfl

lemma edcAdj_three {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcAdj A 3 = allOnes (EDCVertex X) ℂ - edcAdj A 0 - edcAdj A 1 - edcAdj A 2 := rfl

/-- Sum identity $C_0 + C_1 + C_2 + C_3 = J_{2(m+1)}$. -/
lemma sum_edcAdj {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    ∑ i : Fin 4, edcAdj A i = allOnes (EDCVertex X) ℂ := by
  rw [Fin.sum_univ_four, edcAdj_three]
  abel

/-- Explicit block formula `\eqref{eq:0713-3}` for $C_2$ when $A_1^\top = A_2$ and
$A_2^\top = A_1$. -/
lemma edcAdj_two_eq {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hA : IsAssociationScheme (0 : Fin 3) A) (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 2 =
      fromBlocks4
        0 0 (rectAllOnes Unit X ℂ) 0
        (rectAllOnes X Unit ℂ) (A 2) (A 1) 0
        0 (A 1) (A 2) (rectAllOnes X Unit ℂ)
        0 (rectAllOnes Unit X ℂ) 0 0 := by
  rw [edcAdj_two, edcAdj_one, fromBlocks4_transpose]
  simp only [Matrix.transpose_zero, rectAllOnes_transpose,
    transpose_one_of_not_isSymm hA hns, transpose_two_of_not_isSymm hA hns]

/-- Explicit block formula `\eqref{eq:0713-4}` for $C_3$. -/
lemma edcAdj_three_eq {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hA : IsAssociationScheme (0 : Fin 3) A) (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 3 =
      fromBlocks4
        0 0 0 1
        0 0 1 0
        0 1 0 0
        1 0 0 0 := by
  rw [edcAdj_three, edcAdj_zero, edcAdj_two_eq hA hns, edcAdj_one,
    fromBlocks4_one, fromBlocks4_allOnes]
  simp only [fromBlocks4_sub, rectAllOnes_self, allOnes_unit]
  have hsub₁ : allOnes X ℂ - 1 - A 1 - A 2 = 0 := by
    rw [sub_sub, sub_sub, sum_adj_one_two_eq hA]; abel
  have hsub₂ : allOnes X ℂ - A 2 - A 1 = 1 := by
    rw [sub_sub, add_comm (A 2) (A 1), sum_adj_one_two_eq hA]; abel
  simp [hsub₁, hsub₂]

end ExtendedDoubleCoverDef

/-! ### Digraph Isomorphism Remark (`reverse`) -/

section DigraphIsoRemark

/-- The directed graph on `V` whose arcs are the `1`-entries of a matrix `M : Matrix V V ℂ`. -/
@[expose] def matrixDigraph {V : Type*} (M : Matrix V V ℂ) : Digraph V where
  Adj x y := M x y = 1

/-- Definitional unfolding of `matrixDigraph`. -/
lemma matrixDigraph_def {V : Type*} (M : Matrix V V ℂ) :
    matrixDigraph M = ⟨fun x y ↦ M x y = 1⟩ := rfl

@[simp, grind =] lemma matrixDigraph_adj {V : Type*} (M : Matrix V V ℂ) (x y : V) :
    (matrixDigraph M).Adj x y ↔ M x y = 1 := .rfl

private def edcSwapEquiv {X : Type*} (φ : X ≃ X) : EDCVertex X ≃ EDCVertex X where
  toFun
    | .inl (.inl u) => .inl (.inl u)
    | .inl (.inr x) => .inr (.inl (φ x))
    | .inr (.inl x) => .inl (.inr (φ x))
    | .inr (.inr u) => .inr (.inr u)
  invFun
    | .inl (.inl u) => .inl (.inl u)
    | .inl (.inr x) => .inr (.inl (φ.symm x))
    | .inr (.inl x) => .inl (.inr (φ.symm x))
    | .inr (.inr u) => .inr (.inr u)
  left_inv x := by rcases x with (u | x) | (x | u) <;> simp
  right_inv x := by rcases x with (u | x) | (x | u) <;> simp

/-- Explicit digraph isomorphism between `matrixDigraph (edcAdj A 1)` and
`matrixDigraph (edcAdj A 2)` induced by a digraph isomorphism between `matrixDigraph (A 1)` and
`matrixDigraph (A 2)` (Remark `\ref{reverse}`). -/
noncomputable def edcDigraphIso {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A)
    (φ : (matrixDigraph (A 1)).Iso (matrixDigraph (A 2))) :
    (matrixDigraph (edcAdj A 1)).Iso (matrixDigraph (edcAdj A 2)) where
  toEquiv := edcSwapEquiv φ.toEquiv
  map_rel_iff' {u v} := by
    have h21 : ∀ x y : X, A 1 (φ x) (φ y) = 1 ↔ A 2 x y = 1 := fun x y ↦ by
      have ht1 : A 1 (φ x) (φ y) = A 2 (φ y) (φ x) :=
        congr_fun (congr_fun (transpose_one_of_not_isSymm hA hns) (φ y)) (φ x)
      have ht2 : A 2 x y = A 1 y x :=
        congr_fun (congr_fun (transpose_one_of_not_isSymm hA hns).symm x) y
      rw [ht1, ht2]
      exact φ.map_rel_iff
    have h12 : ∀ x y : X, A 2 (φ x) (φ y) = 1 ↔ A 1 x y = 1 := fun x y ↦ φ.map_rel_iff
    rcases u with (u | x) | (x | u) <;> rcases v with (v | y) | (y | v)
    all_goals
      simp only [matrixDigraph_adj, edcSwapEquiv, Equiv.coe_fn_mk, edcAdj_one,
        edcAdj_two_eq hA hns, fromBlocks4_def, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, rectAllOnes_apply]
    exacts [h12 x y, h21 x y, h21 x y, h12 x y]

/-- Remark `\ref{reverse}`: if $A_1$ and $A_2$ define isomorphic digraphs, then $C_1$ and $C_2$
define isomorphic digraphs. -/
theorem iso_matrixDigraph_edcAdj_one_two {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A)
    (hiso : Nonempty ((matrixDigraph (A 1)).Iso (matrixDigraph (A 2)))) :
    Nonempty ((matrixDigraph (edcAdj A 1)).Iso (matrixDigraph (edcAdj A 2))) :=
  ⟨edcDigraphIso hA hns hiso.some⟩

end DigraphIsoRemark

/-! ### Multiplication Formulas (`lem:cal`) -/

section MultiplicationFormulas

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

/-- Equation `\eqref{eq:0713-6}` (left): $C_1 C_3 = C_2$. -/
theorem edcAdj_one_mul_three (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 1 * edcAdj A 3 = edcAdj A 2 := by
  rw [edcAdj_one, edcAdj_three_eq hA hns, edcAdj_two_eq hA hns, fromBlocks4_mul]
  simp

/-- Equation `\eqref{eq:0713-8}`: $C_3^2 = C_0$. -/
theorem edcAdj_three_sq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 3 * edcAdj A 3 = edcAdj A 0 := by
  rw [edcAdj_three_eq hA hns, edcAdj_zero, fromBlocks4_mul, fromBlocks4_one]
  simp

/-- Equation `\eqref{eq:0713-6}` (right): $C_3 C_1 = C_2$. -/
theorem edcAdj_three_mul_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 3 * edcAdj A 1 = edcAdj A 2 := by
  rw [edcAdj_three_eq hA hns, edcAdj_one, edcAdj_two_eq hA hns, fromBlocks4_mul]
  simp

/-- Equation `\eqref{eq:0713-7}` (left): $C_2 C_3 = C_1$. -/
theorem edcAdj_two_mul_three (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 2 * edcAdj A 3 = edcAdj A 1 := by
  rw [← edcAdj_one_mul_three hA hns, Matrix.mul_assoc, edcAdj_three_sq hA hns,
    edcAdj_zero, Matrix.mul_one]

/-- Equation `\eqref{eq:0713-7}` (right): $C_3 C_2 = C_1$. -/
theorem edcAdj_three_mul_two (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 3 * edcAdj A 2 = edcAdj A 1 := by
  rw [← edcAdj_three_mul_one hA hns, ← Matrix.mul_assoc, edcAdj_three_sq hA hns,
    edcAdj_zero, Matrix.one_mul]

/-- Equation `\eqref{eq:0713-4}` for $C_1^2$:
$C_1^2 = \frac{m-1}{2}(C_1 + C_2) + m C_3$. -/
theorem edcAdj_one_sq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 1 * edcAdj A 1 =
      (((Fintype.card X : ℂ) - 1) / 2) • (edcAdj A 1 + edcAdj A 2) +
        (Fintype.card X : ℂ) • edcAdj A 3 := by
  have hk₁ : (valency A 1 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := valency_one_cast_eq hA hns
  have hk₂ : (valency A 2 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := valency_two_cast_eq hA hns
  have h12comm : A 2 * A 1 = A 1 * A 2 :=
    ((isCommAssociationScheme_fin_three hA).mul_comm 1 2).symm
  have h78_2 := adj_one_sq_add_two_sq_of_not_isSymm hA hns
  have h78_3 := allOnes_add_two_mul_adj_one_mul_two_of_not_isSymm hA hns
  rw [hA.apply_i₀] at h78_3
  have h22 : A 1 * A 1 + A 2 * A 2 = (((Fintype.card X : ℂ) - 1) / 2) • (A 1 + A 2) := h78_2
  have h33 : A 2 * A 2 + A 1 * A 1 = (((Fintype.card X : ℂ) - 1) / 2) • (A 1 + A 2) := by
    rw [add_comm, h78_2]
  have h23 : A 1 * A 2 + (A 2 * A 1 + allOnes X ℂ) =
      (((Fintype.card X : ℂ) - 1) / 2) • (A 2 + A 1) + (Fintype.card X : ℂ) • 1 := by
    rw [h12comm]
    calc A 1 * A 2 + (A 1 * A 2 + allOnes X ℂ)
        = allOnes X ℂ + (2 : ℂ) • (A 1 * A 2) := by
          ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = (Fintype.card X : ℂ) • 1 + (((Fintype.card X : ℂ) - 1) / 2) • (A 1 + A 2) := h78_3
      _ = (((Fintype.card X : ℂ) - 1) / 2) • (A 2 + A 1) + (Fintype.card X : ℂ) • 1 := by
          rw [add_comm (A 1) (A 2), add_comm]
  have h32 : allOnes X ℂ + A 2 * A 1 + A 1 * A 2 =
      (((Fintype.card X : ℂ) - 1) / 2) • (A 2 + A 1) + (Fintype.card X : ℂ) • 1 := by
    calc allOnes X ℂ + A 2 * A 1 + A 1 * A 2
        = A 1 * A 2 + (A 2 * A 1 + allOnes X ℂ) := by abel
      _ = _ := h23
  rw [edcAdj_one, edcAdj_two_eq hA hns, edcAdj_three_eq hA hns, fromBlocks4_mul,
    fromBlocks4_add, fromBlocks4_smul, fromBlocks4_smul, fromBlocks4_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, smul_zero,
    rectAllOnes_unit_mul_rectAllOnes, rectAllOnes_mul_rectAllOnes_unit,
    rectAllOnes_unit_mul_adj hA, adj_mul_rectAllOnes_unit hA, hk₁, hk₂, h22, h33, h23, h32]

/-- Equation `\eqref{eq:0713-4}` for $C_2^2$:
$C_2^2 = \frac{m-1}{2}(C_1 + C_2) + m C_3$. -/
theorem edcAdj_two_sq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 2 * edcAdj A 2 =
      (((Fintype.card X : ℂ) - 1) / 2) • (edcAdj A 1 + edcAdj A 2) +
        (Fintype.card X : ℂ) • edcAdj A 3 := by
  have h2sq : edcAdj A 2 * edcAdj A 2 = (edcAdj A 1 * edcAdj A 1)ᵀ := by
    rw [edcAdj_two, ← Matrix.transpose_mul]
  have h1t : (edcAdj A 1)ᵀ = edcAdj A 2 := rfl
  have h2t : (edcAdj A 2)ᵀ = edcAdj A 1 := by
    rw [edcAdj_two, Matrix.transpose_transpose]
  have h3t : (edcAdj A 3)ᵀ = edcAdj A 3 := by
    rw [edcAdj_three_eq hA hns, fromBlocks4_transpose]; simp
  rw [h2sq, edcAdj_one_sq hA hns, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_add, h1t, h2t, h3t, add_comm (edcAdj A 2) (edcAdj A 1)]

/-- Equation `\eqref{eq:0713-5}` (left): $C_1 C_2 = m C_0 + \frac{m-1}{2}(C_1 + C_2)$. -/
theorem edcAdj_one_mul_two (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 1 * edcAdj A 2 =
      (Fintype.card X : ℂ) • edcAdj A 0 +
        (((Fintype.card X : ℂ) - 1) / 2) • (edcAdj A 1 + edcAdj A 2) := by
  calc
    edcAdj A 1 * edcAdj A 2 = edcAdj A 1 * (edcAdj A 1 * edcAdj A 3) := by
      rw [edcAdj_one_mul_three hA hns]
    _ = (edcAdj A 1 * edcAdj A 1) * edcAdj A 3 := (Matrix.mul_assoc _ _ _).symm
    _ = ((((Fintype.card X : ℂ) - 1) / 2) • (edcAdj A 1 + edcAdj A 2) +
          (Fintype.card X : ℂ) • edcAdj A 3) * edcAdj A 3 := by
      rw [edcAdj_one_sq hA hns]
    _ = (((Fintype.card X : ℂ) - 1) / 2) •
          (edcAdj A 1 * edcAdj A 3 + edcAdj A 2 * edcAdj A 3) +
          (Fintype.card X : ℂ) • (edcAdj A 3 * edcAdj A 3) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul]
    _ = (Fintype.card X : ℂ) • edcAdj A 0 +
          (((Fintype.card X : ℂ) - 1) / 2) • (edcAdj A 1 + edcAdj A 2) := by
      rw [edcAdj_one_mul_three hA hns, edcAdj_two_mul_three hA hns, edcAdj_three_sq hA hns,
        add_comm (edcAdj A 2) (edcAdj A 1), add_comm]

/-- Equation `\eqref{eq:0713-5}` (right): $C_2 C_1 = m C_0 + \frac{m-1}{2}(C_1 + C_2)$. -/
theorem edcAdj_two_mul_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    edcAdj A 2 * edcAdj A 1 =
      (Fintype.card X : ℂ) • edcAdj A 0 +
        (((Fintype.card X : ℂ) - 1) / 2) • (edcAdj A 1 + edcAdj A 2) := by
  calc
    edcAdj A 2 * edcAdj A 1 = edcAdj A 2 * (edcAdj A 2 * edcAdj A 3) := by
      rw [edcAdj_two_mul_three hA hns]
    _ = (edcAdj A 2 * edcAdj A 2) * edcAdj A 3 := (Matrix.mul_assoc _ _ _).symm
    _ = (edcAdj A 1 * edcAdj A 1) * edcAdj A 3 := by
      rw [edcAdj_two_sq hA hns, edcAdj_one_sq hA hns]
    _ = edcAdj A 1 * (edcAdj A 1 * edcAdj A 3) := Matrix.mul_assoc _ _ _
    _ = edcAdj A 1 * edcAdj A 2 := by rw [edcAdj_one_mul_three hA hns]
    _ = (Fintype.card X : ℂ) • edcAdj A 0 +
          (((Fintype.card X : ℂ) - 1) / 2) • (edcAdj A 1 + edcAdj A 2) :=
      edcAdj_one_mul_two hA hns

end MultiplicationFormulas

end Papers.arxiv_2109_14810

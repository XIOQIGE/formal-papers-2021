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

public import Papers.arxiv_2109_14810.MainResults

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pasechnik Doubling and Its Extended Double Cover

Section 4 (`\label{main sec}`, lines 465--493 and 498--606) of Ikuta and Munemasa, *Extended
double covers of non-symmetric association schemes of class $2$*, `arXiv:2109.14810v2` (manuscript
dated February 18, 2022).

## Main declarations

* `Papers.«arxiv-2109.14810».DoublingVertex`: vertex type `Unit ⊕ (X ⊕ X)` of size $2m + 1$.
* `Papers.«arxiv-2109.14810».doublingAdj`: Pasechnik's doubling adjacency matrices
  $\{\tilde{A}_0, \tilde{A}_1, \tilde{A}_2\}$ (Definition `\ref{doubling}`).
* `Papers.«arxiv-2109.14810».isAssociationScheme_doublingAdj`,
  `Papers.«arxiv-2109.14810».isCommAssociationScheme_doublingAdj`,
  `Papers.«arxiv-2109.14810».not_isSymmAssociationScheme_doublingAdj`,
  `Papers.«arxiv-2109.14810».exists_primitiveIdempotentBasis_doublingAdj`: proof that
  `doublingAdj A` is a non-symmetric class-2 association scheme on $2m + 1$ points realizing
  eigenmatrix `\eqref{FKM-P}`.
* `Papers.«arxiv-2109.14810».edcDoublingEquiv`,
  `Papers.«arxiv-2109.14810».edcDoublingBlock`,
  `Papers.«arxiv-2109.14810».submatrix_edcAdj_doublingAdj`,
  `Papers.«arxiv-2109.14810».reindex_edcAdj_doublingAdj`,
  `Papers.«arxiv-2109.14810».isAssociationScheme_edcDoublingBlock`: Theorem `\ref{edc-1}`
  (`\eqref{CC0}`--`\eqref{CC3}`).

## Source correspondence

* Section 1 `\eqref{FKM-P}` & Section 4 `Definition \ref{doubling}`:
  `DoublingVertex`, `doublingAdj`, `isAssociationScheme_doublingAdj`,
  `not_isSymmAssociationScheme_doublingAdj`, `exists_primitiveIdempotentBasis_doublingAdj`.
* Section 4 Theorem `\ref{edc-1}` (`\eqref{CC0}`--`\eqref{CC3}`):
  `edcDoublingEquiv`, `edcDoublingBlock`, `submatrix_edcAdj_doublingAdj`,
  `reindex_edcAdj_doublingAdj`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix
open AssociationScheme

/-! ### Doubling Vertex Type and 3x3 Block Algebra -/

section DoublingBlockAlgebra

/-- Canonical vertex type `Unit ⊕ (X ⊕ X)` of size $2|X| + 1$ for Pasechnik's doubling. -/
abbrev DoublingVertex (X : Type*) := Unit ⊕ (X ⊕ X)

/-- The cardinality of `DoublingVertex X` is $2|X| + 1$. -/
lemma card_doublingVertex (X : Type*) [Fintype X] :
    Fintype.card (DoublingVertex X) = 2 * Fintype.card X + 1 := by
  simp only [Fintype.card_sum, Fintype.card_unit]; ring

/-- Construct a $3 \times 3$ block matrix on `V₁ ⊕ (V₂ ⊕ V₃)`. -/
@[expose] def fromBlocks3 {V₁ V₂ V₃ R : Type*}
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) :
    Matrix (V₁ ⊕ (V₂ ⊕ V₃)) (V₁ ⊕ (V₂ ⊕ V₃)) R :=
  Matrix.of fun i j ↦ match i, j with
    | .inl a, .inl b => M₁₁ a b
    | .inl a, .inr (.inl b) => M₁₂ a b
    | .inl a, .inr (.inr b) => M₁₃ a b
    | .inr (.inl a), .inl b => M₂₁ a b
    | .inr (.inl a), .inr (.inl b) => M₂₂ a b
    | .inr (.inl a), .inr (.inr b) => M₂₃ a b
    | .inr (.inr a), .inl b => M₃₁ a b
    | .inr (.inr a), .inr (.inl b) => M₃₂ a b
    | .inr (.inr a), .inr (.inr b) => M₃₃ a b

/-- Definitional unfolding of `fromBlocks3`. -/
lemma fromBlocks3_def {V₁ V₂ V₃ R : Type*}
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) :
    fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ =
      Matrix.of fun i j ↦ match i, j with
        | .inl a, .inl b => M₁₁ a b
        | .inl a, .inr (.inl b) => M₁₂ a b
        | .inl a, .inr (.inr b) => M₁₃ a b
        | .inr (.inl a), .inl b => M₂₁ a b
        | .inr (.inl a), .inr (.inl b) => M₂₂ a b
        | .inr (.inl a), .inr (.inr b) => M₂₃ a b
        | .inr (.inr a), .inl b => M₃₁ a b
        | .inr (.inr a), .inr (.inl b) => M₃₂ a b
        | .inr (.inr a), .inr (.inr b) => M₃₃ a b := rfl

private lemma fromBlocks3_add {V₁ V₂ V₃ R : Type*} [Add R]
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R)
    (N₁₁ : Matrix V₁ V₁ R) (N₁₂ : Matrix V₁ V₂ R) (N₁₃ : Matrix V₁ V₃ R)
    (N₂₁ : Matrix V₂ V₁ R) (N₂₂ : Matrix V₂ V₂ R) (N₂₃ : Matrix V₂ V₃ R)
    (N₃₁ : Matrix V₃ V₁ R) (N₃₂ : Matrix V₃ V₂ R) (N₃₃ : Matrix V₃ V₃ R) :
    fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ +
      fromBlocks3 N₁₁ N₁₂ N₁₃ N₂₁ N₂₂ N₂₃ N₃₁ N₃₂ N₃₃ =
      fromBlocks3 (M₁₁ + N₁₁) (M₁₂ + N₁₂) (M₁₃ + N₁₃)
        (M₂₁ + N₂₁) (M₂₂ + N₂₂) (M₂₃ + N₂₃)
        (M₃₁ + N₃₁) (M₃₂ + N₃₂) (M₃₃ + N₃₃) := by
  ext (a | (a | a)) (b | (b | b)) <;> rfl

private lemma fromBlocks3_smul {V₁ V₂ V₃ R S : Type*} [SMul R S] (c : R)
    (M₁₁ : Matrix V₁ V₁ S) (M₁₂ : Matrix V₁ V₂ S) (M₁₃ : Matrix V₁ V₃ S)
    (M₂₁ : Matrix V₂ V₁ S) (M₂₂ : Matrix V₂ V₂ S) (M₂₃ : Matrix V₂ V₃ S)
    (M₃₁ : Matrix V₃ V₁ S) (M₃₂ : Matrix V₃ V₂ S) (M₃₃ : Matrix V₃ V₃ S) :
    c • fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ =
      fromBlocks3 (c • M₁₁) (c • M₁₂) (c • M₁₃)
        (c • M₂₁) (c • M₂₂) (c • M₂₃)
        (c • M₃₁) (c • M₃₂) (c • M₃₃) := by
  ext (a | (a | a)) (b | (b | b)) <;> rfl

private lemma fromBlocks3_transpose {V₁ V₂ V₃ R : Type*}
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R) :
    (fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃)ᵀ =
      fromBlocks3 M₁₁ᵀ M₂₁ᵀ M₃₁ᵀ M₁₂ᵀ M₂₂ᵀ M₃₂ᵀ M₁₃ᵀ M₂₃ᵀ M₃₃ᵀ := by
  ext (a | (a | a)) (b | (b | b)) <;> rfl

private lemma fromBlocks3_one {V₁ V₂ V₃ R : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [Zero R] [One R] :
    (1 : Matrix (V₁ ⊕ (V₂ ⊕ V₃)) (V₁ ⊕ (V₂ ⊕ V₃)) R) =
      fromBlocks3 1 0 0  0 1 0  0 0 1 := by
  ext (a | (a | a)) (b | (b | b)) <;> simp [fromBlocks3, Matrix.one_apply]

private lemma fromBlocks3_allOnes {V₁ V₂ V₃ R : Type*} [One R] :
    allOnes (V₁ ⊕ (V₂ ⊕ V₃)) R =
      fromBlocks3
        (rectAllOnes V₁ V₁ R) (rectAllOnes V₁ V₂ R) (rectAllOnes V₁ V₃ R)
        (rectAllOnes V₂ V₁ R) (rectAllOnes V₂ V₂ R) (rectAllOnes V₂ V₃ R)
        (rectAllOnes V₃ V₁ R) (rectAllOnes V₃ V₂ R) (rectAllOnes V₃ V₃ R) := by
  ext (a | (a | a)) (b | (b | b)) <;> rfl

private lemma fromBlocks3_mul {V₁ V₂ V₃ R : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [NonUnitalNonAssocSemiring R]
    (M₁₁ : Matrix V₁ V₁ R) (M₁₂ : Matrix V₁ V₂ R) (M₁₃ : Matrix V₁ V₃ R)
    (M₂₁ : Matrix V₂ V₁ R) (M₂₂ : Matrix V₂ V₂ R) (M₂₃ : Matrix V₂ V₃ R)
    (M₃₁ : Matrix V₃ V₁ R) (M₃₂ : Matrix V₃ V₂ R) (M₃₃ : Matrix V₃ V₃ R)
    (N₁₁ : Matrix V₁ V₁ R) (N₁₂ : Matrix V₁ V₂ R) (N₁₃ : Matrix V₁ V₃ R)
    (N₂₁ : Matrix V₂ V₁ R) (N₂₂ : Matrix V₂ V₂ R) (N₂₃ : Matrix V₂ V₃ R)
    (N₃₁ : Matrix V₃ V₁ R) (N₃₂ : Matrix V₃ V₂ R) (N₃₃ : Matrix V₃ V₃ R) :
    fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ *
      fromBlocks3 N₁₁ N₁₂ N₁₃ N₂₁ N₂₂ N₂₃ N₃₁ N₃₂ N₃₃ =
      fromBlocks3
        (M₁₁ * N₁₁ + (M₁₂ * N₂₁ + M₁₃ * N₃₁))
        (M₁₁ * N₁₂ + (M₁₂ * N₂₂ + M₁₃ * N₃₂))
        (M₁₁ * N₁₃ + (M₁₂ * N₂₃ + M₁₃ * N₃₃))
        (M₂₁ * N₁₁ + (M₂₂ * N₂₁ + M₂₃ * N₃₁))
        (M₂₁ * N₁₂ + (M₂₂ * N₂₂ + M₂₃ * N₃₂))
        (M₂₁ * N₁₃ + (M₂₂ * N₂₃ + M₂₃ * N₃₃))
        (M₃₁ * N₁₁ + (M₃₂ * N₂₁ + M₃₃ * N₃₁))
        (M₃₁ * N₁₂ + (M₃₂ * N₂₂ + M₃₃ * N₃₂))
        (M₃₁ * N₁₃ + (M₃₂ * N₂₃ + M₃₃ * N₃₃)) := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [fromBlocks3, Matrix.mul_apply]

private lemma isZeroOneMatrix_fromBlocks3 {V₁ V₂ V₃ R : Type*} [Zero R] [One R]
    {M₁₁ : Matrix V₁ V₁ R} {M₁₂ : Matrix V₁ V₂ R} {M₁₃ : Matrix V₁ V₃ R}
    {M₂₁ : Matrix V₂ V₁ R} {M₂₂ : Matrix V₂ V₂ R} {M₂₃ : Matrix V₂ V₃ R}
    {M₃₁ : Matrix V₃ V₁ R} {M₃₂ : Matrix V₃ V₂ R} {M₃₃ : Matrix V₃ V₃ R}
    (h₁₁ : IsZeroOneMatrix M₁₁) (h₁₂ : IsZeroOneMatrix M₁₂) (h₁₃ : IsZeroOneMatrix M₁₃)
    (h₂₁ : IsZeroOneMatrix M₂₁) (h₂₂ : IsZeroOneMatrix M₂₂) (h₂₃ : IsZeroOneMatrix M₂₃)
    (h₃₁ : IsZeroOneMatrix M₃₁) (h₃₂ : IsZeroOneMatrix M₃₂) (h₃₃ : IsZeroOneMatrix M₃₃) :
    IsZeroOneMatrix (fromBlocks3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃) := by
  rintro (a | (a | a)) (b | (b | b))
  exacts [h₁₁ a b, h₁₂ a b, h₁₃ a b, h₂₁ a b, h₂₂ a b, h₂₃ a b, h₃₁ a b, h₃₂ a b, h₃₃ a b]

end DoublingBlockAlgebra

/-! ### Pasechnik's Doubling Construction (`doubling`) -/

section DoublingDefinition

/-- Pasechnik's doubling adjacency matrices $\{\tilde{A}_0, \tilde{A}_1, \tilde{A}_2\}$
(Definition `\ref{doubling}`). -/
@[expose] noncomputable def doublingAdj {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ)
    (i : Fin 3) : Matrix (DoublingVertex X) (DoublingVertex X) ℂ :=
  match i with
  | 0 => 1
  | 1 =>
    fromBlocks3
      0 (rectAllOnes Unit X ℂ) 0
      0 (A 1) (A 2 + 1)
      (rectAllOnes X Unit ℂ) (A 2) (A 2)
  | 2 =>
    fromBlocks3
      0 0 (rectAllOnes Unit X ℂ)
      (rectAllOnes X Unit ℂ) (A 2) (A 1)
      0 (A 1 + 1) (A 1)

/-- Definitional unfolding of `doublingAdj`. -/
lemma doublingAdj_def {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) (i : Fin 3) :
    doublingAdj A i =
      match i with
      | 0 => 1
      | 1 =>
        fromBlocks3
          0 (rectAllOnes Unit X ℂ) 0
          0 (A 1) (A 2 + 1)
          (rectAllOnes X Unit ℂ) (A 2) (A 2)
      | 2 =>
        fromBlocks3
          0 0 (rectAllOnes Unit X ℂ)
          (rectAllOnes X Unit ℂ) (A 2) (A 1)
          0 (A 1 + 1) (A 1) := rfl

@[simp] lemma doublingAdj_zero {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    doublingAdj A 0 = 1 := rfl

lemma doublingAdj_one {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    doublingAdj A 1 =
      fromBlocks3
        0 (rectAllOnes Unit X ℂ) 0
        0 (A 1) (A 2 + 1)
        (rectAllOnes X Unit ℂ) (A 2) (A 2) := rfl

lemma doublingAdj_two {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    doublingAdj A 2 =
      fromBlocks3
        0 0 (rectAllOnes Unit X ℂ)
        (rectAllOnes X Unit ℂ) (A 2) (A 1)
        0 (A 1 + 1) (A 1) := rfl

section DoublingProperties

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

/-- In Pasechnik's doubling of a non-symmetric class-2 scheme, $\tilde{A}_1^\top = \tilde{A}_2$. -/
lemma doublingAdj_one_transpose (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (doublingAdj A 1)ᵀ = doublingAdj A 2 := by
  rw [doublingAdj_one, doublingAdj_two, fromBlocks3_transpose]
  simp only [Matrix.transpose_zero, rectAllOnes_transpose, Matrix.transpose_add,
    Matrix.transpose_one, transpose_one_of_not_isSymm hA hns,
    transpose_two_of_not_isSymm hA hns]

/-- In Pasechnik's doubling of a non-symmetric class-2 scheme, $\tilde{A}_2^\top = \tilde{A}_1$. -/
lemma doublingAdj_two_transpose (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (doublingAdj A 2)ᵀ = doublingAdj A 1 := by
  rw [← doublingAdj_one_transpose hA hns, Matrix.transpose_transpose]

private lemma isZeroOneMatrix_add_one (hA : IsAssociationScheme (0 : Fin 3) A)
    {i : Fin 3} (hi : i ≠ 0) : IsZeroOneMatrix (A i + 1) := by
  intro x y
  rcases hA.isZeroOneMatrix i x y with h0 | h1
  · by_cases hxy : x = y
    · subst hxy; right; simp [h0]
    · left; simp [h0, Matrix.one_apply_ne hxy]
  · have hxy : x ≠ y := by
      intro heq; subst heq
      have hd := hA.diag_apply_eq i x
      simp only [hi, ↓reduceIte] at hd
      exact one_ne_zero (h1.symm.trans hd)
    right; simp [h1, Matrix.one_apply_ne hxy]

private lemma doublingAdj_one_sq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    doublingAdj A 1 * doublingAdj A 1 =
      (((Fintype.card X : ℂ) - 1) / 2) • doublingAdj A 1 +
        (((Fintype.card X : ℂ) + 1) / 2) • doublingAdj A 2 := by
  have hk₁ := valency_one_cast_eq hA hns
  have hk₂ := valency_two_cast_eq hA hns
  have h11 := adj_one_sq_of_not_isSymm hA hns
  have h22 := adj_two_sq_of_not_isSymm hA hns
  have h12 := adj_one_mul_two_of_not_isSymm hA hns
  have h21 := adj_two_mul_one_of_not_isSymm hA hns
  have hsum := sum_adj_one_two_eq hA
  rw [hA.apply_i₀] at h12 h21
  have hb12 : rectAllOnes Unit X ℂ * A 1 =
      (((Fintype.card X : ℂ) - 1) / 2) • rectAllOnes Unit X ℂ := by
    rw [rectAllOnes_unit_mul_adj hA, hk₁]
  have hb13 : rectAllOnes Unit X ℂ * (A 2 + 1) =
      (((Fintype.card X : ℂ) + 1) / 2) • rectAllOnes Unit X ℂ := by
    rw [Matrix.mul_add, Matrix.mul_one, rectAllOnes_unit_mul_adj hA, hk₂]
    ext ⟨⟩ x; simp only [Matrix.add_apply, Matrix.smul_apply, rectAllOnes_apply, smul_eq_mul]
    ring
  have hb21 : (A 2 + 1) * rectAllOnes X Unit ℂ =
      (((Fintype.card X : ℂ) + 1) / 2) • rectAllOnes X Unit ℂ := by
    rw [Matrix.add_mul, Matrix.one_mul, adj_mul_rectAllOnes_unit hA, hk₂]
    ext x ⟨⟩; simp only [Matrix.add_apply, Matrix.smul_apply, rectAllOnes_apply, smul_eq_mul]
    ring
  have hb22 : A 1 * A 1 + (A 2 + 1) * A 2 =
      (((Fintype.card X : ℂ) - 1) / 2) • A 1 + (((Fintype.card X : ℂ) + 1) / 2) • A 2 := by
    rw [Matrix.add_mul, Matrix.one_mul, ← add_assoc, adj_one_sq_add_two_sq_of_not_isSymm hA hns]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hb23 : A 1 * (A 2 + 1) + (A 2 + 1) * A 2 =
      (((Fintype.card X : ℂ) - 1) / 2) • (A 2 + 1) + (((Fintype.card X : ℂ) + 1) / 2) • A 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, h12, h22]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
  have hb31 : A 2 * rectAllOnes X Unit ℂ =
      (((Fintype.card X : ℂ) - 1) / 2) • rectAllOnes X Unit ℂ := by
    rw [adj_mul_rectAllOnes_unit hA, hk₂]
  have hb32 : rectAllOnes X Unit ℂ * rectAllOnes Unit X ℂ + (A 2 * A 1 + A 2 * A 2) =
      (((Fintype.card X : ℂ) - 1) / 2) • A 2 + (((Fintype.card X : ℂ) + 1) / 2) • (A 1 + 1) := by
    rw [rectAllOnes_mul_rectAllOnes_unit, h21, h22]
    ext x y
    have hs := congr_fun (congr_fun hsum x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, allOnes_apply] at hs
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes_apply, smul_eq_mul]
    linear_combination -hs
  have hb33 : A 2 * (A 2 + 1) + A 2 * A 2 =
      (((Fintype.card X : ℂ) - 1) / 2) • A 2 + (((Fintype.card X : ℂ) + 1) / 2) • A 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, h22]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [doublingAdj_one, doublingAdj_two, fromBlocks3_mul, fromBlocks3_smul, fromBlocks3_smul,
    fromBlocks3_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero,
    hb12, hb13, hb21, hb22, hb23, hb31, hb32, hb33]

private lemma sum_doublingAdj (hA : IsAssociationScheme (0 : Fin 3) A) :
    ∑ i : Fin 3, doublingAdj A i = allOnes (DoublingVertex X) ℂ := by
  have hsum := sum_adj_one_two_eq hA
  rw [Fin.sum_univ_three, doublingAdj_zero, doublingAdj_one, doublingAdj_two,
    fromBlocks3_one, fromBlocks3_allOnes, fromBlocks3_add, fromBlocks3_add]
  simp only [zero_add, add_zero, rectAllOnes_self, allOnes_unit]
  have h1 : (1 : Matrix X X ℂ) + A 1 + A 2 = allOnes X ℂ := by
    have := eq_add_of_sub_eq' hsum.symm
    ext x y
    have hxy := congr_fun (congr_fun this x) y
    simp only [Matrix.add_apply] at hxy ⊢
    linear_combination -hxy
  have h2 : A 2 + 1 + A 1 = allOnes X ℂ := by
    ext x y; have hxy := congr_fun (congr_fun h1 x) y
    simp only [Matrix.add_apply] at hxy ⊢; linear_combination hxy
  have h3 : A 2 + (A 1 + 1) = allOnes X ℂ := by
    ext x y; have hxy := congr_fun (congr_fun h1 x) y
    simp only [Matrix.add_apply] at hxy ⊢; linear_combination hxy
  have h4 : (1 : Matrix X X ℂ) + A 2 + A 1 = allOnes X ℂ := by
    ext x y; have hxy := congr_fun (congr_fun h1 x) y
    simp only [Matrix.add_apply] at hxy ⊢; linear_combination hxy
  simp [h1, h2, h3, h4]

private lemma doublingAdj_one_mul_allOnes (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    doublingAdj A 1 * allOnes (DoublingVertex X) ℂ =
      (Fintype.card X : ℂ) • allOnes (DoublingVertex X) ℂ := by
  have hk₁ := valency_one_cast_eq hA hns
  have hk₂ := valency_two_cast_eq hA hns
  have hm_u : rectAllOnes Unit X ℂ * rectAllOnes X Unit ℂ =
      (Fintype.card X : ℂ) • (1 : Matrix Unit Unit ℂ) :=
    rectAllOnes_unit_mul_rectAllOnes X
  have hm_ux : rectAllOnes Unit X ℂ * allOnes X ℂ =
      (Fintype.card X : ℂ) • rectAllOnes Unit X ℂ :=
    rectAllOnes_unit_mul_allOnes X
  have ha12_u : (A 1 + (A 2 + 1)) * rectAllOnes X Unit ℂ =
      (Fintype.card X : ℂ) • rectAllOnes X Unit ℂ := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, adj_mul_rectAllOnes_unit hA,
      adj_mul_rectAllOnes_unit hA, hk₁, hk₂]
    ext x ⟨⟩; simp only [Matrix.add_apply, Matrix.smul_apply, rectAllOnes_apply, smul_eq_mul]; ring
  have ha12_x : (A 1 + (A 2 + 1)) * allOnes X ℂ = (Fintype.card X : ℂ) • allOnes X ℂ := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, hA.mul_allOnes, hA.mul_allOnes, hk₁, hk₂]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul]; ring
  have hbot_u : rectAllOnes X Unit ℂ * (1 : Matrix Unit Unit ℂ) +
      (A 2 * rectAllOnes X Unit ℂ + A 2 * rectAllOnes X Unit ℂ) =
      (Fintype.card X : ℂ) • rectAllOnes X Unit ℂ := by
    rw [Matrix.mul_one, adj_mul_rectAllOnes_unit hA, hk₂]
    ext x ⟨⟩; simp only [Matrix.add_apply, Matrix.smul_apply, rectAllOnes_apply, smul_eq_mul]; ring
  have hbot_x : rectAllOnes X Unit ℂ * rectAllOnes Unit X ℂ +
      (A 2 * allOnes X ℂ + A 2 * allOnes X ℂ) = (Fintype.card X : ℂ) • allOnes X ℂ := by
    rw [rectAllOnes_mul_rectAllOnes_unit, hA.mul_allOnes, hk₂]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul]; ring
  rw [doublingAdj_one, fromBlocks3_allOnes, fromBlocks3_mul, fromBlocks3_smul]
  simp only [rectAllOnes_self, allOnes_unit, Matrix.zero_mul, zero_add, add_zero, hm_u, hm_ux,
    hbot_u, hbot_x]
  simp only [← Matrix.add_mul, ha12_u, ha12_x]

private lemma allOnes_mul_doublingAdj_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    allOnes (DoublingVertex X) ℂ * doublingAdj A 1 =
      (Fintype.card X : ℂ) • allOnes (DoublingVertex X) ℂ := by
  have hk₁ := valency_one_cast_eq hA hns
  have hk₂ := valency_two_cast_eq hA hns
  have hcol1_x : allOnes X ℂ * rectAllOnes X Unit ℂ =
      (Fintype.card X : ℂ) • rectAllOnes X Unit ℂ :=
    allOnes_mul_rectAllOnes_unit X
  have hcol2_u : rectAllOnes Unit X ℂ +
      (rectAllOnes Unit X ℂ * A 1 + rectAllOnes Unit X ℂ * A 2) =
      (Fintype.card X : ℂ) • rectAllOnes Unit X ℂ := by
    rw [rectAllOnes_unit_mul_adj hA, rectAllOnes_unit_mul_adj hA, hk₁, hk₂]
    ext ⟨⟩ x; simp only [Matrix.add_apply, Matrix.smul_apply, rectAllOnes_apply, smul_eq_mul]; ring
  have hcol2_x : allOnes X ℂ + (allOnes X ℂ * A 1 + allOnes X ℂ * A 2) =
      (Fintype.card X : ℂ) • allOnes X ℂ := by
    rw [hA.allOnes_mul, hA.allOnes_mul, hk₁, hk₂]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul]; ring
  have hcol3_u : rectAllOnes Unit X ℂ * (A 2 + 1) + rectAllOnes Unit X ℂ * A 2 =
      (Fintype.card X : ℂ) • rectAllOnes Unit X ℂ := by
    rw [Matrix.mul_add, Matrix.mul_one, rectAllOnes_unit_mul_adj hA, hk₂]
    ext ⟨⟩ x; simp only [Matrix.add_apply, Matrix.smul_apply, rectAllOnes_apply, smul_eq_mul]; ring
  have hcol3_x : allOnes X ℂ * (A 2 + 1) + allOnes X ℂ * A 2 =
      (Fintype.card X : ℂ) • allOnes X ℂ := by
    rw [Matrix.mul_add, Matrix.mul_one, hA.allOnes_mul, hk₂]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul]; ring
  rw [doublingAdj_one, fromBlocks3_allOnes, fromBlocks3_mul, fromBlocks3_smul]
  simp only [rectAllOnes_self, allOnes_unit, Matrix.mul_zero, Matrix.one_mul, zero_add,
    rectAllOnes_unit_mul_rectAllOnes, rectAllOnes_mul_rectAllOnes_unit,
    hcol2_u, hcol2_x, hcol3_u, hcol3_x, hcol1_x]

private lemma doublingAdj_one_mul_two (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    doublingAdj A 1 * doublingAdj A 2 =
      (Fintype.card X : ℂ) • doublingAdj A 0 +
        (((Fintype.card X : ℂ) - 1) / 2) • (doublingAdj A 1 + doublingAdj A 2) := by
  have hJ : doublingAdj A 1 * allOnes (DoublingVertex X) ℂ =
      (Fintype.card X : ℂ) • allOnes (DoublingVertex X) ℂ :=
    doublingAdj_one_mul_allOnes hA hns
  rw [← sum_doublingAdj hA, Fin.sum_univ_three, Matrix.mul_add, Matrix.mul_add, doublingAdj_zero,
    Matrix.mul_one, doublingAdj_one_sq hA hns, smul_add, smul_add] at hJ
  ext u v
  have huv := congr_fun (congr_fun hJ u) v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, doublingAdj_zero] at huv ⊢
  linear_combination huv

private lemma doublingAdj_two_mul_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    doublingAdj A 2 * doublingAdj A 1 =
      (Fintype.card X : ℂ) • doublingAdj A 0 +
        (((Fintype.card X : ℂ) - 1) / 2) • (doublingAdj A 1 + doublingAdj A 2) := by
  have hJ : allOnes (DoublingVertex X) ℂ * doublingAdj A 1 =
      (Fintype.card X : ℂ) • allOnes (DoublingVertex X) ℂ :=
    allOnes_mul_doublingAdj_one hA hns
  rw [← sum_doublingAdj hA, Fin.sum_univ_three, Matrix.add_mul, Matrix.add_mul, doublingAdj_zero,
    Matrix.one_mul, doublingAdj_one_sq hA hns, smul_add, smul_add] at hJ
  ext u v
  have huv := congr_fun (congr_fun hJ u) v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, doublingAdj_zero] at huv ⊢
  linear_combination huv

private lemma doublingAdj_two_sq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    doublingAdj A 2 * doublingAdj A 2 =
      (((Fintype.card X : ℂ) + 1) / 2) • doublingAdj A 1 +
        (((Fintype.card X : ℂ) - 1) / 2) • doublingAdj A 2 := by
  have ht := congr_arg Matrix.transpose (doublingAdj_one_sq hA hns)
  rw [Matrix.transpose_mul, doublingAdj_one_transpose hA hns, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, doublingAdj_one_transpose hA hns,
    doublingAdj_two_transpose hA hns, add_comm] at ht
  exact ht

private lemma fin_three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-- **Pasechnik's doubling** (`Definition \ref{doubling}`): `doublingAdj A` is an association
scheme of class $2$ on $2m + 1$ points. -/
theorem isAssociationScheme_doublingAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    IsAssociationScheme (0 : Fin 3) (doublingAdj A) := by
  have hzo : ∀ i : Fin 3, IsZeroOneMatrix (doublingAdj A i) := fun i ↦ by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact IsZeroOneMatrix.one
    · rw [doublingAdj_one]
      exact isZeroOneMatrix_fromBlocks3 IsZeroOneMatrix.zero (isZeroOneMatrix_rectAllOnes _ _ _)
        IsZeroOneMatrix.zero IsZeroOneMatrix.zero (hA.isZeroOneMatrix 1)
        (isZeroOneMatrix_add_one hA (by decide)) (isZeroOneMatrix_rectAllOnes _ _ _)
        (hA.isZeroOneMatrix 2) (hA.isZeroOneMatrix 2)
    · rw [doublingAdj_two]
      exact isZeroOneMatrix_fromBlocks3 IsZeroOneMatrix.zero IsZeroOneMatrix.zero
        (isZeroOneMatrix_rectAllOnes _ _ _) (isZeroOneMatrix_rectAllOnes _ _ _)
        (hA.isZeroOneMatrix 2) (hA.isZeroOneMatrix 1) IsZeroOneMatrix.zero
        (isZeroOneMatrix_add_one hA (by decide)) (hA.isZeroOneMatrix 1)
  have hne : ∀ i : Fin 3, doublingAdj A i ≠ 0 := fun i h0 ↦ by
    obtain ⟨x⟩ := hA.nonempty_vertex
    rcases fin_three_cases i with rfl | rfl | rfl
    · have h := congr_fun (congr_fun h0 (.inl ())) (.inl ())
      simp only [doublingAdj_zero, Matrix.one_apply_eq, Matrix.zero_apply] at h
      exact one_ne_zero h
    · have h := congr_fun (congr_fun h0 (.inl ())) (.inr (.inl x))
      simp only [doublingAdj_one, fromBlocks3, Matrix.of_apply, rectAllOnes_apply,
        Matrix.zero_apply] at h
      exact one_ne_zero h
    · have h := congr_fun (congr_fun h0 (.inl ())) (.inr (.inr x))
      simp only [doublingAdj_two, fromBlocks3, Matrix.of_apply, rectAllOnes_apply,
        Matrix.zero_apply] at h
      exact one_ne_zero h
  have htr : ∀ i : Fin 3, ∃ i', (doublingAdj A i)ᵀ = doublingAdj A i' := fun i ↦ by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact ⟨0, by rw [doublingAdj_zero, Matrix.transpose_one]⟩
    · exact ⟨2, doublingAdj_one_transpose hA hns⟩
    · exact ⟨1, doublingAdj_two_transpose hA hns⟩
  refine ⟨hzo, hne, doublingAdj_zero A, sum_doublingAdj hA, htr, fun i j ↦ ?_⟩
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl
  · exact ⟨![1, 0, 0], by simp [Fin.sum_univ_three]⟩
  · exact ⟨![0, 1, 0], by simp [Fin.sum_univ_three]⟩
  · exact ⟨![0, 0, 1], by simp [Fin.sum_univ_three]⟩
  · exact ⟨![0, 1, 0], by simp [Fin.sum_univ_three]⟩
  · refine ⟨![0, ((Fintype.card X : ℂ) - 1) / 2, ((Fintype.card X : ℂ) + 1) / 2], ?_⟩
    simpa [Fin.sum_univ_three] using doublingAdj_one_sq hA hns
  · refine ⟨![(Fintype.card X : ℂ), ((Fintype.card X : ℂ) - 1) / 2,
        ((Fintype.card X : ℂ) - 1) / 2], ?_⟩
    rw [doublingAdj_one_mul_two hA hns, Fin.sum_univ_three]
    simp [smul_add, add_assoc]
  · exact ⟨![0, 0, 1], by simp [Fin.sum_univ_three]⟩
  · refine ⟨![(Fintype.card X : ℂ), ((Fintype.card X : ℂ) - 1) / 2,
        ((Fintype.card X : ℂ) - 1) / 2], ?_⟩
    rw [doublingAdj_two_mul_one hA hns, Fin.sum_univ_three]
    simp [smul_add, add_assoc]
  · refine ⟨![0, ((Fintype.card X : ℂ) + 1) / 2, ((Fintype.card X : ℂ) - 1) / 2], ?_⟩
    simpa [Fin.sum_univ_three] using doublingAdj_two_sq hA hns

/-- Pasechnik's doubling `doublingAdj A` is commutative. -/
theorem isCommAssociationScheme_doublingAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    IsCommAssociationScheme (0 : Fin 3) (doublingAdj A) :=
  isCommAssociationScheme_fin_three (isAssociationScheme_doublingAdj hA hns)

/-- Pasechnik's doubling `doublingAdj A` is non-symmetric. -/
theorem not_isSymmAssociationScheme_doublingAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    ¬ IsSymmAssociationScheme (0 : Fin 3) (doublingAdj A) := fun hsym ↦ by
  have h1 : (doublingAdj A 1)ᵀ = doublingAdj A 1 := (hsym.isSymm 1).eq
  rw [doublingAdj_one_transpose hA hns] at h1
  exact (by decide : (2 : Fin 3) ≠ 1)
    ((isAssociationScheme_doublingAdj hA hns).injective h1)

/-- Eigenmatrix `\eqref{FKM-P}` for Pasechnik's doubling: `doublingAdj A` admits a primitive
idempotent basis whose first eigenmatrix is `nonsymmClassTwoEigenmatrix (2 * Fintype.card X + 1)`
with multiplicities $m_1 = m_2 = m$. -/
theorem exists_primitiveIdempotentBasis_doublingAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    ∃ E : Fin 3 → Matrix (DoublingVertex X) (DoublingVertex X) ℂ,
      (isAssociationScheme_doublingAdj hA hns).IsPrimitiveIdempotentBasis 0 E ∧
      firstEigenmatrix (doublingAdj A) E =
        nonsymmClassTwoEigenmatrix (2 * Fintype.card X + 1) ∧
      AssociationScheme.multiplicity (E 1) = Fintype.card X ∧
      AssociationScheme.multiplicity (E 2) = Fintype.card X := by
  obtain ⟨E, hE, hP, hm1, hm2⟩ := exists_primitiveIdempotentBasis_nonsymmClassTwo
    (isAssociationScheme_doublingAdj hA hns) (not_isSymmAssociationScheme_doublingAdj hA hns)
  rw [card_doublingVertex] at hP hm1 hm2
  exact ⟨E, hE, hP, by omega, by omega⟩

end DoublingProperties
end DoublingDefinition

/-! ### Extended Double Cover of the Doubling (`edc-1`, `CC0`--`CC3`) -/

section ExtendedDoubleCoverOfDoubling

/-- Equivalence implementing the block rearrangement $[5, 6, 3, 2, 1, 7, 4, 8]$ (1-indexed)
between `EDCVertex X ⊕ EDCVertex X` and `EDCVertex (DoublingVertex X)` in the proof of
Theorem `\ref{edc-1}`. -/
def edcDoublingEquiv (X : Type*) :
    EDCVertex X ⊕ EDCVertex X ≃ EDCVertex (DoublingVertex X) where
  toFun
    | .inl (.inl (.inl ())) => .inr (.inl (.inl ()))
    | .inl (.inl (.inr x)) => .inr (.inl (.inr (.inl x)))
    | .inl (.inr (.inl x)) => .inl (.inr (.inr (.inl x)))
    | .inl (.inr (.inr ())) => .inl (.inr (.inl ()))
    | .inr (.inl (.inl ())) => .inl (.inl ())
    | .inr (.inl (.inr x)) => .inr (.inl (.inr (.inr x)))
    | .inr (.inr (.inl x)) => .inl (.inr (.inr (.inr x)))
    | .inr (.inr (.inr ())) => .inr (.inr ())
  invFun
    | .inl (.inl ()) => .inr (.inl (.inl ()))
    | .inl (.inr (.inl ())) => .inl (.inr (.inr ()))
    | .inl (.inr (.inr (.inl x))) => .inl (.inr (.inl x))
    | .inl (.inr (.inr (.inr x))) => .inr (.inr (.inl x))
    | .inr (.inl (.inl ())) => .inl (.inl (.inl ()))
    | .inr (.inl (.inr (.inl x))) => .inl (.inl (.inr x))
    | .inr (.inl (.inr (.inr x))) => .inr (.inl (.inr x))
    | .inr (.inr ()) => .inr (.inr (.inr ()))
  left_inv u := by
    rcases u with ((⟨⟩ | x) | (x | ⟨⟩)) | ((⟨⟩ | x) | (x | ⟨⟩)) <;> rfl
  right_inv u := by
    rcases u with (⟨⟩ | (⟨⟩ | (x | x))) | ((⟨⟩ | (x | x)) | ⟨⟩) <;> rfl

/-- The $2 \times 2$ block matrices $\{C'_0, C'_1, C'_2, C'_3\}$ of Theorem `\ref{edc-1}`
(`\eqref{CC0}`--`\eqref{CC3}`). -/
@[expose] noncomputable def edcDoublingBlock {X : Type*} [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) (i : Fin 4) :
    Matrix (EDCVertex X ⊕ EDCVertex X) (EDCVertex X ⊕ EDCVertex X) ℂ :=
  match i with
  | 0 => 1
  | 1 => Matrix.fromBlocks (edcAdj A 1) (edcAdj A 2 + 1) (edcAdj A 2 + edcAdj A 3) (edcAdj A 2)
  | 2 => Matrix.fromBlocks (edcAdj A 2) (edcAdj A 1 + edcAdj A 3) (edcAdj A 1 + 1) (edcAdj A 1)
  | 3 => Matrix.fromBlocks (edcAdj A 3) 0 0 (edcAdj A 3)

/-- Definitional unfolding of `edcDoublingBlock`. -/
lemma edcDoublingBlock_def {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) (i : Fin 4) :
    edcDoublingBlock A i =
      match i with
      | 0 => 1
      | 1 => Matrix.fromBlocks (edcAdj A 1) (edcAdj A 2 + 1) (edcAdj A 2 + edcAdj A 3) (edcAdj A 2)
      | 2 => Matrix.fromBlocks (edcAdj A 2) (edcAdj A 1 + edcAdj A 3) (edcAdj A 1 + 1) (edcAdj A 1)
      | 3 => Matrix.fromBlocks (edcAdj A 3) 0 0 (edcAdj A 3) := rfl

@[simp] lemma edcDoublingBlock_zero {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcDoublingBlock A 0 = 1 := rfl

lemma edcDoublingBlock_one {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcDoublingBlock A 1 =
      Matrix.fromBlocks (edcAdj A 1) (edcAdj A 2 + 1) (edcAdj A 2 + edcAdj A 3) (edcAdj A 2) :=
  rfl

lemma edcDoublingBlock_two {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcDoublingBlock A 2 =
      Matrix.fromBlocks (edcAdj A 2) (edcAdj A 1 + edcAdj A 3) (edcAdj A 1 + 1) (edcAdj A 1) :=
  rfl

lemma edcDoublingBlock_three {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    edcDoublingBlock A 3 = Matrix.fromBlocks (edcAdj A 3) 0 0 (edcAdj A 3) := rfl

section BlockMatch

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

omit [Fintype X] in
private lemma edcDoubling_one_block11 (u v : EDCVertex X) :
    edcAdj (doublingAdj A) 1 (edcDoublingEquiv X (.inl u)) (edcDoublingEquiv X (.inl v)) =
      edcAdj A 1 u v := by
  rcases u with (⟨⟩ | x) | (x | ⟨⟩) <;> rcases v with (⟨⟩ | y) | (y | ⟨⟩) <;>
    simp [edcDoublingEquiv, edcAdj_one, doublingAdj_one, doublingAdj_two, fromBlocks4_def,
      fromBlocks3]

private lemma edcDoubling_one_block12 (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (u v : EDCVertex X) :
    edcAdj (doublingAdj A) 1 (edcDoublingEquiv X (.inl u)) (edcDoublingEquiv X (.inr v)) =
      (edcAdj A 2 + 1) u v := by
  rcases u with (⟨⟩ | x) | (x | ⟨⟩) <;> rcases v with (⟨⟩ | y) | (y | ⟨⟩) <;>
    simp [edcDoublingEquiv, edcAdj_one, edcAdj_two_eq hA hns, doublingAdj_one, doublingAdj_two,
      fromBlocks4_def, fromBlocks3, Matrix.one_apply]

private lemma edcDoubling_one_block21 (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (u v : EDCVertex X) :
    edcAdj (doublingAdj A) 1 (edcDoublingEquiv X (.inr u)) (edcDoublingEquiv X (.inl v)) =
      (edcAdj A 2 + edcAdj A 3) u v := by
  rcases u with (⟨⟩ | x) | (x | ⟨⟩) <;> rcases v with (⟨⟩ | y) | (y | ⟨⟩) <;>
    simp [edcDoublingEquiv, edcAdj_one, edcAdj_two_eq hA hns, edcAdj_three_eq hA hns,
      doublingAdj_one, doublingAdj_two, fromBlocks4_def, fromBlocks3, Matrix.one_apply]

private lemma edcDoubling_one_block22 (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (u v : EDCVertex X) :
    edcAdj (doublingAdj A) 1 (edcDoublingEquiv X (.inr u)) (edcDoublingEquiv X (.inr v)) =
      edcAdj A 2 u v := by
  rcases u with (⟨⟩ | x) | (x | ⟨⟩) <;> rcases v with (⟨⟩ | y) | (y | ⟨⟩) <;>
    simp [edcDoublingEquiv, edcAdj_two_eq hA hns, edcAdj_one, doublingAdj_one, doublingAdj_two,
      fromBlocks4_def, fromBlocks3]

private lemma fin_four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- **Theorem `\ref{edc-1}`** (`\eqref{CC0}`--`\eqref{CC3}`): under the block permutation
`edcDoublingEquiv X`, the extended double cover adjacency matrix `edcAdj (doublingAdj A) i`
is equal to `edcDoublingBlock A i` for every `i : Fin 4`. -/
theorem submatrix_edcAdj_doublingAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 4) :
    (edcAdj (doublingAdj A) i).submatrix (edcDoublingEquiv X) (edcDoublingEquiv X) =
      edcDoublingBlock A i := by
  have h1 : (edcAdj (doublingAdj A) 1).submatrix (edcDoublingEquiv X) (edcDoublingEquiv X) =
      edcDoublingBlock A 1 := by
    ext (u | u) (v | v)
    · exact edcDoubling_one_block11 u v
    · exact edcDoubling_one_block12 hA hns u v
    · exact edcDoubling_one_block21 hA hns u v
    · exact edcDoubling_one_block22 hA hns u v
  have h2 : (edcAdj (doublingAdj A) 2).submatrix (edcDoublingEquiv X) (edcDoublingEquiv X) =
      edcDoublingBlock A 2 := by
    rw [edcAdj_two, ← Matrix.transpose_submatrix, h1, edcDoublingBlock_one, edcDoublingBlock_two,
      Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_one, edcAdj_one_transpose, edcAdj_two_transpose, edcAdj_three_transpose]
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · rw [edcAdj_zero, edcDoublingBlock_zero]
    ext u v
    simp [Matrix.submatrix_apply, Matrix.one_apply, (edcDoublingEquiv X).injective.eq_iff]
  · exact h1
  · exact h2
  · have h0sub : (1 : Matrix (EDCVertex (DoublingVertex X))
        (EDCVertex (DoublingVertex X)) ℂ).submatrix
        (edcDoublingEquiv X) (edcDoublingEquiv X) = edcDoublingBlock A 0 := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp [Matrix.submatrix_apply]
      · simp [Matrix.submatrix_apply, edcDoublingBlock_zero, huv,
          (edcDoublingEquiv X).injective.ne huv]
    have h3sub : (edcAdj (doublingAdj A) 3).submatrix
        (edcDoublingEquiv X) (edcDoublingEquiv X) =
        allOnes (EDCVertex X ⊕ EDCVertex X) ℂ -
        edcDoublingBlock A 0 -
        (edcAdj (doublingAdj A) 1).submatrix (edcDoublingEquiv X) (edcDoublingEquiv X) -
        (edcAdj (doublingAdj A) 2).submatrix (edcDoublingEquiv X) (edcDoublingEquiv X) := by
      ext u v
      have h0uv : (1 : Matrix (EDCVertex (DoublingVertex X))
          (EDCVertex (DoublingVertex X)) ℂ) (edcDoublingEquiv X u) (edcDoublingEquiv X v) =
          edcDoublingBlock A 0 u v :=
        congr_fun (congr_fun h0sub u) v
      simp only [edcAdj_three, edcAdj_zero, Matrix.submatrix_apply, Matrix.sub_apply,
        allOnes_apply, h0uv]
    have hsumC : edcAdj A 0 + edcAdj A 1 + edcAdj A 2 + edcAdj A 3 = allOnes (EDCVertex X) ℂ := by
      simpa [Fin.sum_univ_four, add_assoc] using sum_edcAdj A
    have h1blocks : (1 : Matrix (EDCVertex X ⊕ EDCVertex X) (EDCVertex X ⊕ EDCVertex X) ℂ) =
        Matrix.fromBlocks 1 0 0 1 := (Matrix.fromBlocks_one).symm
    rw [h3sub, h1, h2, edcDoublingBlock_zero, edcDoublingBlock_one,
      edcDoublingBlock_two, edcDoublingBlock_three, h1blocks]
    ext (u | u) (v | v) <;>
      (have h := congr_fun (congr_fun hsumC u) v
       simp only [Matrix.add_apply, edcAdj_zero, allOnes_apply] at h
       simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
         Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply,
         allOnes_apply]
       linear_combination -h)

/-- Reindexing form of Theorem `\ref{edc-1}` (`\eqref{CC0}`--`\eqref{CC3}`). -/
theorem reindex_edcAdj_doublingAdj (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 4) :
    Matrix.reindex (edcDoublingEquiv X).symm (edcDoublingEquiv X).symm
        (edcAdj (doublingAdj A) i) = edcDoublingBlock A i := by
  rw [Matrix.reindex_apply, Equiv.symm_symm]
  exact submatrix_edcAdj_doublingAdj hA hns i

/-- The block matrices `edcDoublingBlock A` form a non-symmetric commutative class-3 association
scheme on `EDCVertex X ⊕ EDCVertex X` (`4(m+1)` vertices). -/
theorem isAssociationScheme_edcDoublingBlock (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    IsAssociationScheme (0 : Fin 4) (edcDoublingBlock A) := by
  have hAs := isAssociationScheme_edcAdj (isAssociationScheme_doublingAdj hA hns)
    (not_isSymmAssociationScheme_doublingAdj hA hns)
  refine ⟨fun i x y ↦ ?_, fun i h0 ↦ ?_, rfl, ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [← submatrix_edcAdj_doublingAdj hA hns i]
    exact hAs.isZeroOneMatrix i (edcDoublingEquiv X x) (edcDoublingEquiv X y)
  · apply hAs.ne_zero i
    ext u v
    have hev := congr_fun (congr_fun h0 ((edcDoublingEquiv X).symm u)) ((edcDoublingEquiv X).symm v)
    simp only [← submatrix_edcAdj_doublingAdj hA hns i, Matrix.submatrix_apply,
      Equiv.apply_symm_apply] at hev
    exact hev
  · ext u v
    simp only [← submatrix_edcAdj_doublingAdj hA hns, Matrix.sum_apply, Matrix.submatrix_apply]
    rw [← Matrix.sum_apply, hAs.sum_eq_allOnes]
    rfl
  · obtain ⟨i', hi'⟩ := hAs.exists_transpose i
    refine ⟨i', ?_⟩
    rw [← submatrix_edcAdj_doublingAdj hA hns i, ← submatrix_edcAdj_doublingAdj hA hns i',
      Matrix.transpose_submatrix, hi']
  · obtain ⟨p, hp⟩ := hAs.exists_mul_eq_sum i j
    refine ⟨p, ?_⟩
    have hmul := congrArg (fun M : Matrix (EDCVertex (DoublingVertex X))
        (EDCVertex (DoublingVertex X)) ℂ ↦
        M.submatrix (edcDoublingEquiv X) (edcDoublingEquiv X)) hp
    have hmul_lhs : (edcAdj (doublingAdj A) i * edcAdj (doublingAdj A) j).submatrix
        (edcDoublingEquiv X) (edcDoublingEquiv X) =
        edcDoublingBlock A i * edcDoublingBlock A j := by
      rw [← submatrix_edcAdj_doublingAdj hA hns i, ← submatrix_edcAdj_doublingAdj hA hns j,
        Matrix.submatrix_mul_equiv]
    rw [hmul_lhs] at hmul
    rw [hmul]
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact congr_fun (congr_fun (submatrix_edcAdj_doublingAdj hA hns k) u) v

end BlockMatch
end ExtendedDoubleCoverOfDoubling

end Papers.arxiv_2109_14810

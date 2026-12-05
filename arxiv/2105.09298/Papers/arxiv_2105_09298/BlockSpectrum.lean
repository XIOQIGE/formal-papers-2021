/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, "Distributed
   algorithms for the least square solution of linear equations", arXiv:2105.09298,
   https://arxiv.org/abs/2105.09298. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09298.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order

/-!
# Block Stabilizer Spectral Analysis (Lemma 2 and Lemma 3)

Spectral analysis of the 3×3 block matrices arising in Huang and Meng,
*Distributed algorithms for the least square solution of linear equations* (`arXiv:2105.09298`):

1. **`weightedBlockStabilizerMatrix` (`L₁, L₂, Y, Γ`)**:
   ```
   [ -L₁        -Γ * Y               L₁      ]
   [ -Yᵀ * L₁   -(Yᵀ * Γ * Y + L₂)  Yᵀ * L₁ ]
   [  0          Γ * Y              -L₁      ]
   ```
   Under `L₁.PosSemidef`, `Ξ.PosDef`, `(Ξ * L₂).PosSemidef`, and `(Γ * Y)ᵀ = Ξ * Yᵀ`, every
   nonzero complex eigenvalue of `M` has strictly negative real part, and `0` is non-defective
   (`Matrix.IsSemistableNondefectiveZero`).
2. **`blockStabilizerMatrix` (`Γ = 1`, Lemma 2 `\eqref{12}`)**: specializes the weighted analysis
   to `Γ = 1`, `Ξ = 1` (`L₁.PosSemidef`, `L₂.PosSemidef`, arbitrary real rectangular `Y`).

## Main declarations

* `Papers.arxiv_2105_09298.weightedBlockStabilizerMatrix`,
  `Papers.arxiv_2105_09298.blockStabilizerMatrix`.
* `Papers.arxiv_2105_09298.weightedBlockStabilizerMatrix_nonzero_eigval_re_neg`,
  `Papers.arxiv_2105_09298.weightedBlockStabilizerMatrix_zero_nondefective`,
  `Papers.arxiv_2105_09298.weightedBlockStabilizerMatrix_isSemistableNondefectiveZero`.
* `Papers.arxiv_2105_09298.lemma2_blockStabilizerMatrix_nonzero_eigval_re_neg`,
  `Papers.arxiv_2105_09298.lemma2_blockStabilizerMatrix_zero_nondefective`,
  `Papers.arxiv_2105_09298.lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero`.

## Source correspondence

- `distributed_solver_TAC_v4.tex:389-399, 641-730` (Lemma 2 `\eqref{12}` and Appendix A):
  `blockStabilizerMatrix`, `lemma2_blockStabilizerMatrix_nonzero_eigval_re_neg`,
  `lemma2_blockStabilizerMatrix_zero_nondefective`,
  `lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero`.
- `distributed_solver_TAC_v4.tex:597-599, 781-831` (Lemma 3 weighted block spectrum and
  Appendix D): `weightedBlockStabilizerMatrix`,
  `weightedBlockStabilizerMatrix_nonzero_eigval_re_neg`,
  `weightedBlockStabilizerMatrix_zero_nondefective`,
  `weightedBlockStabilizerMatrix_isSemistableNondefectiveZero`.

## Formalization Notes

- Lemma 2 (`distributed_solver_TAC_v4.tex:394`) prints "$L_1, L_2, Y$ are real and positive
  semi-definite, $Y$ is a real matrix"; mathematically $L_1, L_2$ are real symmetric positive
  semidefinite (`Matrix.PosSemidef`) and $Y$ is an arbitrary real matrix.
- Appendix D (`distributed_solver_TAC_v4.tex:815, 831`) writes "defective" for "non-defective".
-/

namespace Papers.arxiv_2105_09298

public section

open Matrix

/-! ### Block Stabilizer Matrix Definitions and Block-Action Identities -/

section BlockMatrixDefs

/-- The weighted 3×3 block matrix `M(L₁, L₂, Y, Γ)` generalizing Lemma 2 (`Γ = 1`) and
the corrected Case-2 system matrix (`\eqref{a7}`/`\eqref{B1.3}`) of `arXiv:2105.09298`. -/
def weightedBlockStabilizerMatrix {α β : Type*} [Fintype α]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) (Γ : Matrix α α ℝ) :
    Matrix (α ⊕ (β ⊕ α)) (α ⊕ (β ⊕ α)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl a, Sum.inl a' => -L₁ a a'
    | Sum.inl a, Sum.inr (Sum.inl b') => (-Γ * Y) a b'
    | Sum.inl a, Sum.inr (Sum.inr a') => L₁ a a'
    | Sum.inr (Sum.inl b), Sum.inl a' => (-Yᵀ * L₁) b a'
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inl b') => (-(Yᵀ * (Γ * Y) + L₂)) b b'
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inr a') => (Yᵀ * L₁) b a'
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inl b') => (Γ * Y) a b'
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr a') => -L₁ a a'

/-- Definitional unfolding of `weightedBlockStabilizerMatrix`. -/
theorem weightedBlockStabilizerMatrix_def {α β : Type*} [Fintype α]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) (Γ : Matrix α α ℝ) :
    weightedBlockStabilizerMatrix L₁ L₂ Y Γ =
      Matrix.of fun i j ↦ match i, j with
        | Sum.inl a, Sum.inl a' => -L₁ a a'
        | Sum.inl a, Sum.inr (Sum.inl b') => (-Γ * Y) a b'
        | Sum.inl a, Sum.inr (Sum.inr a') => L₁ a a'
        | Sum.inr (Sum.inl b), Sum.inl a' => (-Yᵀ * L₁) b a'
        | Sum.inr (Sum.inl b), Sum.inr (Sum.inl b') => (-(Yᵀ * (Γ * Y) + L₂)) b b'
        | Sum.inr (Sum.inl b), Sum.inr (Sum.inr a') => (Yᵀ * L₁) b a'
        | Sum.inr (Sum.inr _), Sum.inl _ => 0
        | Sum.inr (Sum.inr a), Sum.inr (Sum.inl b') => (Γ * Y) a b'
        | Sum.inr (Sum.inr a), Sum.inr (Sum.inr a') => -L₁ a a' := by
  rfl

/-- First block-row action of `weightedBlockStabilizerMatrix` over `ℝ`. -/
@[simp]
theorem weightedBlockStabilizerMatrix_mulVec_inl {α β : Type*} [Fintype α] [Fintype β]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) (Γ : Matrix α α ℝ)
    (u : α ⊕ (β ⊕ α) → ℝ) (a : α) :
    (weightedBlockStabilizerMatrix L₁ L₂ Y Γ *ᵥ u) (Sum.inl a) =
      (-L₁ *ᵥ (u ∘ Sum.inl) - (Γ * Y) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        L₁ *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) a := by
  simp only [weightedBlockStabilizerMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Matrix.neg_mulVec, Matrix.neg_apply, Matrix.neg_mul, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Function.comp_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Second block-row action of `weightedBlockStabilizerMatrix` over `ℝ`. -/
@[simp]
theorem weightedBlockStabilizerMatrix_mulVec_inr_inl {α β : Type*} [Fintype α] [Fintype β]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) (Γ : Matrix α α ℝ)
    (u : α ⊕ (β ⊕ α) → ℝ) (b : β) :
    (weightedBlockStabilizerMatrix L₁ L₂ Y Γ *ᵥ u) (Sum.inr (Sum.inl b)) =
      (-(Yᵀ * L₁) *ᵥ (u ∘ Sum.inl) - (Yᵀ * (Γ * Y) + L₂) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        (Yᵀ * L₁) *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) b := by
  simp only [weightedBlockStabilizerMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Matrix.neg_mulVec, Matrix.neg_apply, Matrix.neg_mul, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Function.comp_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Third block-row action of `weightedBlockStabilizerMatrix` over `ℝ`. -/
@[simp]
theorem weightedBlockStabilizerMatrix_mulVec_inr_inr {α β : Type*} [Fintype α] [Fintype β]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) (Γ : Matrix α α ℝ)
    (u : α ⊕ (β ⊕ α) → ℝ) (a : α) :
    (weightedBlockStabilizerMatrix L₁ L₂ Y Γ *ᵥ u) (Sum.inr (Sum.inr a)) =
      ((Γ * Y) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) - L₁ *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) a := by
  simp only [weightedBlockStabilizerMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.sub_apply,
    Function.comp_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The unweighted 3×3 block matrix `M(L₁, L₂, Y)` of Lemma 2 (`\eqref{12}`). -/
def blockStabilizerMatrix {α β : Type*} [Fintype α] [DecidableEq α]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) :
    Matrix (α ⊕ (β ⊕ α)) (α ⊕ (β ⊕ α)) ℝ :=
  weightedBlockStabilizerMatrix L₁ L₂ Y 1

/-- Definitional unfolding of `blockStabilizerMatrix`. -/
theorem blockStabilizerMatrix_def {α β : Type*} [Fintype α] [DecidableEq α]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) :
    blockStabilizerMatrix L₁ L₂ Y = weightedBlockStabilizerMatrix L₁ L₂ Y 1 := by
  rfl

/-- First block-row action of `blockStabilizerMatrix` over `ℝ`. -/
@[simp]
theorem blockStabilizerMatrix_mulVec_inl {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ)
    (u : α ⊕ (β ⊕ α) → ℝ) (a : α) :
    (blockStabilizerMatrix L₁ L₂ Y *ᵥ u) (Sum.inl a) =
      (-L₁ *ᵥ (u ∘ Sum.inl) - Y *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        L₁ *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) a := by
  simp [blockStabilizerMatrix_def]

/-- Second block-row action of `blockStabilizerMatrix` over `ℝ`. -/
@[simp]
theorem blockStabilizerMatrix_mulVec_inr_inl {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ)
    (u : α ⊕ (β ⊕ α) → ℝ) (b : β) :
    (blockStabilizerMatrix L₁ L₂ Y *ᵥ u) (Sum.inr (Sum.inl b)) =
      (-(Yᵀ * L₁) *ᵥ (u ∘ Sum.inl) - (Yᵀ * Y + L₂) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        (Yᵀ * L₁) *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) b := by
  simp [blockStabilizerMatrix_def]

/-- Third block-row action of `blockStabilizerMatrix` over `ℝ`. -/
@[simp]
theorem blockStabilizerMatrix_mulVec_inr_inr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ)
    (u : α ⊕ (β ⊕ α) → ℝ) (a : α) :
    (blockStabilizerMatrix L₁ L₂ Y *ᵥ u) (Sum.inr (Sum.inr a)) =
      (Y *ᵥ (u ∘ Sum.inr ∘ Sum.inl) - L₁ *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) a := by
  simp [blockStabilizerMatrix_def]

end BlockMatrixDefs

/-! ### Complex Quadratic Forms and Block Equations for `weightedBlockStabilizerMatrix` -/

section ComplexHelpers

private lemma real_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm _ y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma map_algebraMap_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_algebraMap_transpose {m n : Type*} (A : Matrix m n ℝ) :
    (Aᵀ).map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ))ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma star_dotProduct_map_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℂ) (v : n → ℂ) :
    star u ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) =
      star ((Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← map_algebraMap_transpose, Matrix.transpose_transpose,
    Matrix.dotProduct_mulVec]

private lemma star_dotProduct_self_eq_sum {γ : Type*} [Fintype γ] (u : γ → ℂ) :
    star u ⬝ᵥ u = ((∑ i : γ, ((u i).re ^ 2 + (u i).im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [dotProduct, Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Pi.star_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · simp only [dotProduct, Complex.im_sum, Complex.ofReal_im, Complex.mul_im, Pi.star_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ring

private lemma star_dotProduct_self_nonneg_re {γ : Type*} [Fintype γ] (u : γ → ℂ) :
    0 ≤ (star u ⬝ᵥ u).re := by
  rw [star_dotProduct_self_eq_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma star_dotProduct_self_im {γ : Type*} [Fintype γ] (u : γ → ℂ) :
    (star u ⬝ᵥ u).im = 0 := by
  rw [star_dotProduct_self_eq_sum, Complex.ofReal_im]

private lemma star_dotProduct_self_re_eq_zero_iff {γ : Type*} [Fintype γ] (u : γ → ℂ) :
    (star u ⬝ᵥ u).re = 0 ↔ u = 0 := by
  rw [star_dotProduct_self_eq_sum, Complex.ofReal_re,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    have hre : (u i).re = 0 :=
      sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im])
    have him : (u i).im = 0 :=
      sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im])
    exact Complex.ext hre him
  · intro h i _
    simp [h]

private lemma realSymm_complex_quad_eq {γ : Type*} [Fintype γ] {L : Matrix γ γ ℝ}
    (hL : L.IsHermitian) (u : γ → ℂ) :
    star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u) =
      (((fun i ↦ (u i).re) ⬝ᵥ (L *ᵥ fun i ↦ (u i).re) +
        (fun i ↦ (u i).im) ⬝ᵥ (L *ᵥ fun i ↦ (u i).im) : ℝ) : ℂ) := by
  have hsymm : ∀ i j : γ, L i j = L j i := fun i j ↦ by
    simpa [Matrix.IsHermitian] using (hL.apply i j).symm
  let uRe : γ → ℝ := fun i ↦ (u i).re
  let uIm : γ → ℝ := fun i ↦ (u i).im
  have hterm_re (i j : γ) :
      (star (u i) * ((L i j : ℂ) * u j)).re = L i j * (uRe i * uRe j + uIm i * uIm j) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, uRe, uIm]
    ring
  have hterm_im (i j : γ) :
      (star (u i) * ((L i j : ℂ) * u j)).im = L i j * (uRe i * uIm j - uIm i * uRe j) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, uRe, uIm]
    ring
  have hre : (star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u)).re =
      uRe ⬝ᵥ (L *ᵥ uRe) + uIm ⬝ᵥ (L *ᵥ uIm) := by
    calc
      (star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u)).re
        = ∑ i : γ, ∑ j : γ, L i j * (uRe i * uRe j + uIm i * uIm j) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
            Complex.re_sum, Finset.mul_sum, Pi.star_apply, hterm_re]
      _ = (∑ i : γ, ∑ j : γ, uRe i * (L i j * uRe j)) +
            (∑ i : γ, ∑ j : γ, uIm i * (L i j * uIm j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = uRe ⬝ᵥ (L *ᵥ uRe) + uIm ⬝ᵥ (L *ᵥ uIm) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have him : (star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u)).im = 0 := by
    have him1 : (star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u)).im =
        (∑ i : γ, ∑ j : γ, L i j * (uRe i * uIm j)) -
          (∑ i : γ, ∑ j : γ, L i j * (uIm i * uRe j)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
        Complex.im_sum, Finset.mul_sum, Pi.star_apply, hterm_im, mul_sub,
        Finset.sum_sub_distrib]
    rw [him1, sub_eq_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm i j]
    ring
  exact Complex.ext (by simpa [Complex.ofReal_re] using hre)
    (by simpa [Complex.ofReal_im] using him)

private lemma posSemidef_complex_re_nonneg {γ : Type*} [Fintype γ] {L : Matrix γ γ ℝ}
    (hL : L.PosSemidef) (u : γ → ℂ) :
    0 ≤ (star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u)).re := by
  rw [realSymm_complex_quad_eq hL.isHermitian u, Complex.ofReal_re]
  exact add_nonneg (by simpa using hL.dotProduct_mulVec_nonneg (fun i ↦ (u i).re))
    (by simpa using hL.dotProduct_mulVec_nonneg (fun i ↦ (u i).im))

private lemma posSemidef_complex_im {γ : Type*} [Fintype γ] {L : Matrix γ γ ℝ}
    (hL : L.PosSemidef) (u : γ → ℂ) :
    (star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u)).im = 0 := by
  rw [realSymm_complex_quad_eq hL.isHermitian u, Complex.ofReal_im]

private lemma posSemidef_complex_re_eq_zero_iff {γ : Type*} [Fintype γ] {L : Matrix γ γ ℝ}
    (hL : L.PosSemidef) (u : γ → ℂ) :
    (star u ⬝ᵥ ((L.map (algebraMap ℝ ℂ)) *ᵥ u)).re = 0 ↔
      (L.map (algebraMap ℝ ℂ)) *ᵥ u = 0 := by
  rw [realSymm_complex_quad_eq hL.isHermitian u, Complex.ofReal_re]
  let uRe : γ → ℝ := fun i ↦ (u i).re
  let uIm : γ → ℝ := fun i ↦ (u i).im
  have h1 : 0 ≤ uRe ⬝ᵥ (L *ᵥ uRe) := by simpa [uRe] using hL.dotProduct_mulVec_nonneg uRe
  have h2 : 0 ≤ uIm ⬝ᵥ (L *ᵥ uIm) := by simpa [uIm] using hL.dotProduct_mulVec_nonneg uIm
  constructor
  · intro hsum
    have hz1 : uRe ⬝ᵥ (L *ᵥ uRe) = 0 := by linarith
    have hz2 : uIm ⬝ᵥ (L *ᵥ uIm) = 0 := by linarith
    have hl1 : L *ᵥ uRe = 0 := (hL.dotProduct_mulVec_zero_iff).1 (by simpa using hz1)
    have hl2 : L *ᵥ uIm = 0 := (hL.dotProduct_mulVec_zero_iff).1 (by simpa using hz2)
    ext i
    apply Complex.ext
    · have hc := congrFun hl1 i
      simpa [uRe, Matrix.mulVec, dotProduct, Complex.re_sum] using hc
    · have hc := congrFun hl2 i
      simpa [uIm, Matrix.mulVec, dotProduct, Complex.im_sum] using hc
  · intro hLu
    have hl1 : L *ᵥ uRe = 0 := by
      ext i
      have hc := congrArg Complex.re (congrFun hLu i)
      simpa [uRe, Matrix.mulVec, dotProduct, Complex.re_sum] using hc
    have hl2 : L *ᵥ uIm = 0 := by
      ext i
      have hc := congrArg Complex.im (congrFun hLu i)
      simpa [uIm, Matrix.mulVec, dotProduct, Complex.im_sum] using hc
    simp [uRe, uIm, hl1, hl2]

private lemma posDef_complex_re_eq_zero_iff {γ : Type*} [Fintype γ] {Ξ : Matrix γ γ ℝ}
    (hΞ : Ξ.PosDef) (u : γ → ℂ) :
    (star u ⬝ᵥ ((Ξ.map (algebraMap ℝ ℂ)) *ᵥ u)).re = 0 ↔ u = 0 := by
  rw [realSymm_complex_quad_eq hΞ.isHermitian u, Complex.ofReal_re]
  let uRe : γ → ℝ := fun i ↦ (u i).re
  let uIm : γ → ℝ := fun i ↦ (u i).im
  have h1 : 0 ≤ uRe ⬝ᵥ (Ξ *ᵥ uRe) := by
    simpa [uRe] using hΞ.posSemidef.dotProduct_mulVec_nonneg uRe
  have h2 : 0 ≤ uIm ⬝ᵥ (Ξ *ᵥ uIm) := by
    simpa [uIm] using hΞ.posSemidef.dotProduct_mulVec_nonneg uIm
  constructor
  · intro hsum
    have hre0 : uRe = 0 := by
      by_contra hne
      have hpos := hΞ.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    have him0 : uIm = 0 := by
      by_contra hne
      have hpos := hΞ.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    ext i
    exact Complex.ext (congrFun hre0 i) (congrFun him0 i)
  · intro hu
    simp [hu]

private lemma complex_mulVec_weighted_block_rows {α β : Type*} [Fintype α] [Fintype β]
    (L₁ : Matrix α α ℝ) (L₂ : Matrix β β ℝ) (Y : Matrix α β ℝ) (Γ : Matrix α α ℝ)
    (u : α ⊕ (β ⊕ α) → ℂ) :
    let u₁ := u ∘ Sum.inl
    let u₂ := u ∘ Sum.inr ∘ Sum.inl
    let u₃ := u ∘ Sum.inr ∘ Sum.inr
    let M := (weightedBlockStabilizerMatrix L₁ L₂ Y Γ).map (algebraMap ℝ ℂ)
    let L₁C := L₁.map (algebraMap ℝ ℂ)
    let L₂C := L₂.map (algebraMap ℝ ℂ)
    let YC := Y.map (algebraMap ℝ ℂ)
    let YTC := Yᵀ.map (algebraMap ℝ ℂ)
    let ΓC := Γ.map (algebraMap ℝ ℂ)
    (∀ a : α, (M *ᵥ u) (Sum.inl a) = (-L₁C *ᵥ u₁ - (ΓC * YC) *ᵥ u₂ + L₁C *ᵥ u₃) a) ∧
    (∀ b : β, (M *ᵥ u) (Sum.inr (Sum.inl b)) =
      (-(YTC * L₁C) *ᵥ u₁ - (YTC * (ΓC * YC) + L₂C) *ᵥ u₂ + (YTC * L₁C) *ᵥ u₃) b) ∧
    (∀ a : α, (M *ᵥ u) (Sum.inr (Sum.inr a)) = ((ΓC * YC) *ᵥ u₂ - L₁C *ᵥ u₃) a) := by
  intro u₁ u₂ u₃ M L₁C L₂C YC YTC ΓC
  refine ⟨fun a ↦ ?_, fun b ↦ ?_, fun a ↦ ?_⟩
  · simp only [M, weightedBlockStabilizerMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply,
      Matrix.neg_mulVec, Matrix.neg_apply, Matrix.mul_apply, L₁C, ΓC, YC, u₁, u₂, u₃,
      Pi.add_apply, Pi.neg_apply, Function.comp_apply, Complex.ofReal_neg, Complex.ofReal_sum,
      Complex.ofReal_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    ring
  · simp only [M, weightedBlockStabilizerMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply,
      Matrix.neg_mulVec, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, L₁C, L₂C, ΓC, YC, YTC, u₁, u₂, u₃, Pi.add_apply, Pi.neg_apply,
      Function.comp_apply, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sub_eq_add_neg]
    ring
  · simp only [M, weightedBlockStabilizerMatrix_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply,
      Finset.sum_const_zero, zero_add, Matrix.neg_apply, Matrix.mul_apply, L₁C, ΓC, YC, u₂, u₃,
      Pi.sub_apply, Function.comp_apply, Complex.ofReal_zero, Complex.ofReal_neg,
      Complex.ofReal_sum, Complex.ofReal_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg]

end ComplexHelpers

/-! ### Eigenvalue and Non-Defective Zero Theorems (Lemma 2 and Lemma 3) -/

section SpectralAnalysis

/-- **Nonzero eigenvalue stability (weighted Lemma 3 / Appendix D `\eqref{B3}`).**
If `L₁` is symmetric PSD, `Ξ` is symmetric PD, `Ξ * L₂` is symmetric PSD, and
`(Γ * Y)ᵀ = Ξ * Yᵀ`, then every nonzero complex eigenvalue `z` of
`weightedBlockStabilizerMatrix L₁ L₂ Y Γ` satisfies `z.re < 0`. -/
theorem weightedBlockStabilizerMatrix_nonzero_eigval_re_neg {α β : Type*} [Fintype α] [Fintype β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} {Y : Matrix α β ℝ}
    {Γ : Matrix α α ℝ} {Ξ : Matrix β β ℝ}
    (hL₁ : L₁.PosSemidef) (hΞ : Ξ.PosDef) (hΞL₂ : (Ξ * L₂).PosSemidef)
    (hZ : (Γ * Y)ᵀ = Ξ * Yᵀ)
    {z : ℂ} {u : α ⊕ (β ⊕ α) → ℂ} (hz : z ≠ 0) (hu : u ≠ 0)
    (heig : ((weightedBlockStabilizerMatrix L₁ L₂ Y Γ).map (algebraMap ℝ ℂ)) *ᵥ u = z • u) :
    z.re < 0 := by
  let u₁ : α → ℂ := u ∘ Sum.inl
  let u₂ : β → ℂ := u ∘ Sum.inr ∘ Sum.inl
  let u₃ : α → ℂ := u ∘ Sum.inr ∘ Sum.inr
  let L₁C := L₁.map (algebraMap ℝ ℂ)
  let L₂C := L₂.map (algebraMap ℝ ℂ)
  let YC := Y.map (algebraMap ℝ ℂ)
  let YTC := Yᵀ.map (algebraMap ℝ ℂ)
  let ΓC := Γ.map (algebraMap ℝ ℂ)
  let ΞC := Ξ.map (algebraMap ℝ ℂ)
  let xiL2C := (Ξ * L₂).map (algebraMap ℝ ℂ)
  obtain ⟨hr1, hr2, hr3⟩ := complex_mulVec_weighted_block_rows L₁ L₂ Y Γ u
  have he1 : -L₁C *ᵥ u₁ - (ΓC * YC) *ᵥ u₂ + L₁C *ᵥ u₃ = z • u₁ := by
    ext a
    rw [← hr1 a, heig, Pi.smul_apply, smul_eq_mul]
    rfl
  have he2 : -(YTC * L₁C) *ᵥ u₁ - (YTC * (ΓC * YC) + L₂C) *ᵥ u₂ + (YTC * L₁C) *ᵥ u₃ = z • u₂ := by
    ext b
    rw [← hr2 b, heig, Pi.smul_apply, smul_eq_mul]
    rfl
  have he3 : (ΓC * YC) *ᵥ u₂ - L₁C *ᵥ u₃ = z • u₃ := by
    ext a
    rw [← hr3 a, heig, Pi.smul_apply, smul_eq_mul]
    rfl
  have hA2_1 : -(L₁C *ᵥ u₁) = z • (u₁ + u₃) := by
    calc
      -(L₁C *ᵥ u₁) = (-L₁C *ᵥ u₁ - (ΓC * YC) *ᵥ u₂ + L₁C *ᵥ u₃) +
          ((ΓC * YC) *ᵥ u₂ - L₁C *ᵥ u₃) := by
        simp [Matrix.neg_mulVec, sub_eq_add_neg]; abel
      _ = z • u₁ + z • u₃ := by rw [he1, he3]
      _ = z • (u₁ + u₃) := (smul_add z u₁ u₃).symm
  have hA2_2 : -(L₂C *ᵥ u₂) = z • (-(YTC *ᵥ u₁) + u₂) := by
    have hmul : YTC *ᵥ (z • u₁) = z • (YTC *ᵥ u₁) := Matrix.mulVec_smul YTC z u₁
    have hdiff : YTC *ᵥ (-L₁C *ᵥ u₁ - (ΓC * YC) *ᵥ u₂ + L₁C *ᵥ u₃) = YTC *ᵥ (z • u₁) :=
      congrArg (YTC *ᵥ ·) he1
    have hsub := congrArg₂ (fun x y ↦ y - x) hdiff he2
    have hlin : (-(YTC * L₁C) *ᵥ u₁ - (YTC * (ΓC * YC) + L₂C) *ᵥ u₂ + (YTC * L₁C) *ᵥ u₃) -
        YTC *ᵥ (-L₁C *ᵥ u₁ - (ΓC * YC) *ᵥ u₂ + L₁C *ᵥ u₃) = -(L₂C *ᵥ u₂) := by
      simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      abel
    rw [hlin, hmul] at hsub
    simpa [smul_add, smul_neg, sub_eq_add_neg, add_comm] using hsub
  have hA2_3 : (ΓC * YC) *ᵥ u₂ = z • u₃ + L₁C *ᵥ u₃ := by
    calc
      (ΓC * YC) *ᵥ u₂ = ((ΓC * YC) *ᵥ u₂ - L₁C *ᵥ u₃) + L₁C *ᵥ u₃ := by abel
      _ = z • u₃ + L₁C *ᵥ u₃ := by rw [he3]
  have hleft : -(star u₂ ⬝ᵥ (xiL2C *ᵥ u₂)) =
      -(z * (star z * (star u₃ ⬝ᵥ u₁) + star u₃ ⬝ᵥ (L₁C *ᵥ u₁))) +
        z * (star u₂ ⬝ᵥ (ΞC *ᵥ u₂)) := by
    have hΞL₂_eq : xiL2C = ΞC * L₂C := map_algebraMap_mul Ξ L₂
    have hlhs : -(star u₂ ⬝ᵥ (xiL2C *ᵥ u₂)) = star u₂ ⬝ᵥ (ΞC *ᵥ (-(L₂C *ᵥ u₂))) := by
      rw [hΞL₂_eq, Matrix.mulVec_neg, dotProduct_neg, ← Matrix.mulVec_mulVec]
    have hcomm_vec : (Ξ * Yᵀ).map (algebraMap ℝ ℂ) = ((Γ * Y)ᵀ).map (algebraMap ℝ ℂ) :=
      congrArg (Matrix.map · (algebraMap ℝ ℂ)) hZ.symm
    have hΓY_eq : ΓC * YC = (Γ * Y).map (algebraMap ℝ ℂ) := (map_algebraMap_mul Γ Y).symm
    have hinner1 : star u₂ ⬝ᵥ (ΞC *ᵥ (-(YTC *ᵥ u₁))) =
        -(star z * (star u₃ ⬝ᵥ u₁) + star u₃ ⬝ᵥ (L₁C *ᵥ u₁)) := by
      have h1 : star u₂ ⬝ᵥ ((ΞC * YTC) *ᵥ u₁) = star (L₁C *ᵥ u₃ + z • u₃) ⬝ᵥ u₁ := by
        have hmul_eq : ((Γ * Y).map (algebraMap ℝ ℂ)) *ᵥ u₂ = z • u₃ + L₁C *ᵥ u₃ := by
          rw [← hΓY_eq]; exact hA2_3
        have hcomm2 : ((Γ * Y)ᵀ).map (algebraMap ℝ ℂ) = ΞC * YTC := by
          rw [← hcomm_vec, ← map_algebraMap_mul]
        calc
          star u₂ ⬝ᵥ ((ΞC * YTC) *ᵥ u₁) =
              star u₂ ⬝ᵥ ((((Γ * Y)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ u₁) := by rw [hcomm2]
          _ = star (((Γ * Y).map (algebraMap ℝ ℂ)) *ᵥ u₂) ⬝ᵥ u₁ := by
              rw [star_dotProduct_map_mulVec (Γ * Y)ᵀ u₂ u₁, Matrix.transpose_transpose]
          _ = star (z • u₃ + L₁C *ᵥ u₃) ⬝ᵥ u₁ := by rw [hmul_eq]
          _ = star (L₁C *ᵥ u₃ + z • u₃) ⬝ᵥ u₁ := by rw [add_comm]
      have hL1_adj : star (L₁C *ᵥ u₃) ⬝ᵥ u₁ = star u₃ ⬝ᵥ (L₁C *ᵥ u₁) := by
        have hsymm : L₁ᵀ = L₁ := by
          simpa [Matrix.IsHermitian] using hL₁.isHermitian.eq
        have h2 := star_dotProduct_map_mulVec L₁ u₃ u₁
        rw [hsymm] at h2
        exact h2.symm
      calc
        star u₂ ⬝ᵥ (ΞC *ᵥ (-(YTC *ᵥ u₁))) = -(star u₂ ⬝ᵥ ((ΞC * YTC) *ᵥ u₁)) := by
          rw [Matrix.mulVec_neg, dotProduct_neg, ← Matrix.mulVec_mulVec]
        _ = -(star (L₁C *ᵥ u₃ + z • u₃) ⬝ᵥ u₁) := by rw [h1]
        _ = -(star (L₁C *ᵥ u₃) ⬝ᵥ u₁ + star (z • u₃) ⬝ᵥ u₁) := by
          rw [star_add, add_dotProduct]
        _ = -(star u₃ ⬝ᵥ (L₁C *ᵥ u₁) + star z * (star u₃ ⬝ᵥ u₁)) := by
          rw [hL1_adj, star_smul, smul_dotProduct, smul_eq_mul]
        _ = -(star z * (star u₃ ⬝ᵥ u₁) + star u₃ ⬝ᵥ (L₁C *ᵥ u₁)) := by ring
    rw [hlhs, hA2_2, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_add,
      dotProduct_add, hinner1]
    ring
  have hterm1 : -z * (star u₃ ⬝ᵥ (L₁C *ᵥ u₁)) =
      z ^ 2 * (star (u₁ + u₃) ⬝ᵥ (u₁ + u₃)) + z * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) := by
    have hu3_L1 : -z * (star u₃ ⬝ᵥ (L₁C *ᵥ u₁)) =
        z * (star (u₁ + u₃) ⬝ᵥ (-(L₁C *ᵥ u₁))) + z * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) := by
      simp_rw [star_add, add_dotProduct, dotProduct_neg]; ring
    rw [hu3_L1, hA2_1, dotProduct_smul, smul_eq_mul]
    ring
  have hterm2 : -(z * star z * (star u₃ ⬝ᵥ u₁)) =
      z * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) + (z * star z) * (star u₁ ⬝ᵥ u₁) := by
    have hL1_adj_u1 : star u₁ ⬝ᵥ (L₁C *ᵥ u₁) = star (L₁C *ᵥ u₁) ⬝ᵥ u₁ := by
      have hsymm : L₁ᵀ = L₁ := by simpa [Matrix.IsHermitian] using hL₁.isHermitian.eq
      have h2 := star_dotProduct_map_mulVec L₁ u₁ u₁
      rw [hsymm] at h2
      exact h2
    have hst : star (-z • (u₁ + u₃)) ⬝ᵥ u₁ = star (L₁C *ᵥ u₁) ⬝ᵥ u₁ := by
      have hneg := congrArg Neg.neg hA2_1
      simp only [neg_neg, ← neg_smul] at hneg
      rw [← hneg]
    have hst2 : star (-z • (u₁ + u₃)) ⬝ᵥ u₁ =
        -(star z * (star u₁ ⬝ᵥ u₁ + star u₃ ⬝ᵥ u₁)) := by
      rw [star_smul, smul_dotProduct, smul_eq_mul, star_neg, star_add, add_dotProduct]
      ring
    calc
      -(z * star z * (star u₃ ⬝ᵥ u₁))
        = z * (-(star z * (star u₁ ⬝ᵥ u₁ + star u₃ ⬝ᵥ u₁))) +
            z * star z * (star u₁ ⬝ᵥ u₁) := by ring
      _ = z * (star (-z • (u₁ + u₃)) ⬝ᵥ u₁) + z * star z * (star u₁ ⬝ᵥ u₁) := by rw [hst2]
      _ = z * (star (L₁C *ᵥ u₁) ⬝ᵥ u₁) + z * star z * (star u₁ ⬝ᵥ u₁) := by rw [hst]
      _ = z * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) + (z * star z) * (star u₁ ⬝ᵥ u₁) := by
          rw [hL1_adj_u1]
  have hquadC :
      z ^ 2 * (star (u₁ + u₃) ⬝ᵥ (u₁ + u₃)) +
        z * (2 * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) + star u₂ ⬝ᵥ (ΞC *ᵥ u₂)) +
        (z * star z) * (star u₁ ⬝ᵥ u₁) + star u₂ ⬝ᵥ (xiL2C *ᵥ u₂) = 0 := by
    calc
      z ^ 2 * (star (u₁ + u₃) ⬝ᵥ (u₁ + u₃)) +
          z * (2 * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) + star u₂ ⬝ᵥ (ΞC *ᵥ u₂)) +
          (z * star z) * (star u₁ ⬝ᵥ u₁) + star u₂ ⬝ᵥ (xiL2C *ᵥ u₂)
        = (z ^ 2 * (star (u₁ + u₃) ⬝ᵥ (u₁ + u₃)) + z * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁))) +
            (z * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) + (z * star z) * (star u₁ ⬝ᵥ u₁)) +
            z * (star u₂ ⬝ᵥ (ΞC *ᵥ u₂)) + star u₂ ⬝ᵥ (xiL2C *ᵥ u₂) := by ring
      _ = (-z * (star u₃ ⬝ᵥ (L₁C *ᵥ u₁))) + (-(z * star z * (star u₃ ⬝ᵥ u₁))) +
            z * (star u₂ ⬝ᵥ (ΞC *ᵥ u₂)) + star u₂ ⬝ᵥ (xiL2C *ᵥ u₂) := by
          rw [← hterm1, ← hterm2]
      _ = 0 := by
          linear_combination -hleft
  let a : ℝ := (star (u₁ + u₃) ⬝ᵥ (u₁ + u₃)).re
  let b : ℝ := 2 * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)).re + (star u₂ ⬝ᵥ (ΞC *ᵥ u₂)).re
  let c₁ : ℝ := (star u₁ ⬝ᵥ u₁).re
  let c₂ : ℝ := (star u₂ ⬝ᵥ (xiL2C *ᵥ u₂)).re
  have ha_nonneg : 0 ≤ a := star_dotProduct_self_nonneg_re (u₁ + u₃)
  have hL1u1_nonneg : 0 ≤ (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)).re := posSemidef_complex_re_nonneg hL₁ u₁
  have hu2Ξ_nonneg : 0 ≤ (star u₂ ⬝ᵥ (ΞC *ᵥ u₂)).re :=
    posSemidef_complex_re_nonneg hΞ.posSemidef u₂
  have hb_nonneg : 0 ≤ b := add_nonneg (mul_nonneg (by norm_num) hL1u1_nonneg) hu2Ξ_nonneg
  have hc1_nonneg : 0 ≤ c₁ := star_dotProduct_self_nonneg_re u₁
  have hc2_nonneg : 0 ≤ c₂ := posSemidef_complex_re_nonneg hΞL₂ u₂
  have ha_C : star (u₁ + u₃) ⬝ᵥ (u₁ + u₃) = (a : ℂ) :=
    Complex.ext rfl (by simpa using star_dotProduct_self_im (u₁ + u₃))
  have hL1u1_C : star u₁ ⬝ᵥ (L₁C *ᵥ u₁) = ((star u₁ ⬝ᵥ (L₁C *ᵥ u₁)).re : ℂ) :=
    Complex.ext rfl (by dsimp [L₁C]; simpa using posSemidef_complex_im hL₁ u₁)
  have hu2Ξ_C : star u₂ ⬝ᵥ (ΞC *ᵥ u₂) = ((star u₂ ⬝ᵥ (ΞC *ᵥ u₂)).re : ℂ) :=
    Complex.ext rfl (by dsimp [ΞC]; simpa using posSemidef_complex_im hΞ.posSemidef u₂)
  have hb_C : 2 * (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)) + star u₂ ⬝ᵥ (ΞC *ᵥ u₂) = (b : ℂ) := by
    rw [hL1u1_C, hu2Ξ_C]
    dsimp [b]
    push_cast
    rfl
  have hc1_C : star u₁ ⬝ᵥ u₁ = (c₁ : ℂ) :=
    Complex.ext rfl (by simpa using star_dotProduct_self_im u₁)
  have hc2_C : star u₂ ⬝ᵥ (xiL2C *ᵥ u₂) = (c₂ : ℂ) :=
    Complex.ext rfl (by dsimp [xiL2C]; simpa using posSemidef_complex_im hΞL₂ u₂)
  have hzz_C : z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re]
      ring
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]
      ring
  rw [ha_C, hb_C, hc1_C, hc2_C, hzz_C] at hquadC
  have hre_eq : a * (z.re ^ 2 - z.im ^ 2) + z.re * b + (z.re ^ 2 + z.im ^ 2) * c₁ + c₂ = 0 := by
    have h := congrArg Complex.re hquadC
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_two,
      zero_mul, sub_zero, Complex.zero_re] at h
    linarith
  have him_eq : z.im * (2 * a * z.re + b) = 0 := by
    have h := congrArg Complex.im hquadC
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, zero_mul, add_zero, Complex.zero_im] at h
    linarith
  have hb_pos : 0 < b := by
    by_contra hb_le
    have hb0 : b = 0 := le_antisymm (not_lt.1 hb_le) hb_nonneg
    have hL1_zero : (star u₁ ⬝ᵥ (L₁C *ᵥ u₁)).re = 0 := by dsimp [b] at hb0; linarith
    have hu2Ξ_zero : (star u₂ ⬝ᵥ (ΞC *ᵥ u₂)).re = 0 := by dsimp [b] at hb0; linarith
    have hu2_zero : u₂ = 0 := (posDef_complex_re_eq_zero_iff hΞ u₂).1 hu2Ξ_zero
    have hL1u1_zero : L₁C *ᵥ u₁ = 0 := (posSemidef_complex_re_eq_zero_iff hL₁ u₁).1 hL1_zero
    have hu13_zero : u₁ + u₃ = 0 := by
      have h0 : z • (u₁ + u₃) = 0 := by rw [← hA2_1, hL1u1_zero, neg_zero]
      exact (smul_eq_zero.1 h0).resolve_left hz
    have ha0 : a = 0 := by
      dsimp [a]; rw [hu13_zero, dotProduct_zero, Complex.zero_re]
    have hzz_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
      by_contra hle
      have hzre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      have hzim : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      exact hz (Complex.ext hzre hzim)
    have hrem : (z.re ^ 2 + z.im ^ 2) * c₁ + c₂ = 0 := by
      rw [ha0, hb0, zero_mul, mul_zero, zero_add, zero_add] at hre_eq
      exact hre_eq
    have hc10 : c₁ = 0 := by
      have hprod : (z.re ^ 2 + z.im ^ 2) * c₁ = 0 := by
        nlinarith [mul_nonneg hzz_pos.le hc1_nonneg, hc2_nonneg]
      exact (mul_eq_zero.1 hprod).resolve_left hzz_pos.ne'
    have hu1_zero : u₁ = 0 := (star_dotProduct_self_re_eq_zero_iff u₁).1 hc10
    have hu3_zero : u₃ = 0 := by
      rw [hu1_zero, zero_add] at hu13_zero
      exact hu13_zero
    apply hu
    ext x
    rcases x with a | (b | a)
    · exact congrFun hu1_zero a
    · exact congrFun hu2_zero b
    · exact congrFun hu3_zero a
  by_cases him0 : z.im = 0
  · have hzre_ne : z.re ≠ 0 := fun h ↦ hz (Complex.ext h him0)
    rw [him0] at hre_eq
    by_contra hzre_nonneg
    have hzre_pos : 0 < z.re := lt_of_le_of_ne (not_lt.1 hzre_nonneg) hzre_ne.symm
    have hpos : 0 < a * (z.re ^ 2 - 0 ^ 2) + z.re * b + (z.re ^ 2 + 0 ^ 2) * c₁ + c₂ := by
      nlinarith [sq_nonneg z.re]
    linarith
  · have hlin : 2 * a * z.re + b = 0 := (mul_eq_zero.1 him_eq).resolve_left him0
    by_contra hzre_nonneg
    have hzre0 : 0 ≤ z.re := not_lt.1 hzre_nonneg
    nlinarith

/-- **Non-defectiveness of the zero eigenvalue (weighted Lemma 3 / Appendix D
`\eqref{B4}`–`\eqref{B6}`).** Under the same hypotheses as
`weightedBlockStabilizerMatrix_nonzero_eigval_re_neg`, `ker(M^2) = ker(M)` holds for
`M = weightedBlockStabilizerMatrix L₁ L₂ Y Γ`. -/
theorem weightedBlockStabilizerMatrix_zero_nondefective {α β : Type*} [Fintype α] [Fintype β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} {Y : Matrix α β ℝ}
    {Γ : Matrix α α ℝ} {Ξ : Matrix β β ℝ}
    (hL₁ : L₁.PosSemidef) (hΞ : Ξ.PosDef) (hΞL₂ : (Ξ * L₂).PosSemidef)
    (hZ : (Γ * Y)ᵀ = Ξ * Yᵀ) :
    LinearMap.ker ((weightedBlockStabilizerMatrix L₁ L₂ Y Γ).mulVecLin ^ 2) =
      LinearMap.ker (weightedBlockStabilizerMatrix L₁ L₂ Y Γ).mulVecLin := by
  rw [Matrix.ker_pow_two_eq_ker_iff_forall_mulVec]
  intro v u hu hv
  let u₁ : α → ℝ := u ∘ Sum.inl
  let u₂ : β → ℝ := u ∘ Sum.inr ∘ Sum.inl
  let u₃ : α → ℝ := u ∘ Sum.inr ∘ Sum.inr
  let v₁ : α → ℝ := v ∘ Sum.inl
  let v₂ : β → ℝ := v ∘ Sum.inr ∘ Sum.inl
  let v₃ : α → ℝ := v ∘ Sum.inr ∘ Sum.inr
  have hu1 : -L₁ *ᵥ u₁ - (Γ * Y) *ᵥ u₂ + L₁ *ᵥ u₃ = 0 := by
    ext a
    simpa [u₁, u₂, u₃, weightedBlockStabilizerMatrix_mulVec_inl] using congrFun hu (Sum.inl a)
  have hu2 : -(Yᵀ * L₁) *ᵥ u₁ - (Yᵀ * (Γ * Y) + L₂) *ᵥ u₂ + (Yᵀ * L₁) *ᵥ u₃ = 0 := by
    ext b
    simpa [u₁, u₂, u₃, weightedBlockStabilizerMatrix_mulVec_inr_inl] using
      congrFun hu (Sum.inr (Sum.inl b))
  have hu3 : (Γ * Y) *ᵥ u₂ - L₁ *ᵥ u₃ = 0 := by
    ext a
    simpa [u₂, u₃, weightedBlockStabilizerMatrix_mulVec_inr_inr] using
      congrFun hu (Sum.inr (Sum.inr a))
  have hL1u1 : L₁ *ᵥ u₁ = 0 := by
    have hsum := congrArg₂ (· + ·) hu1 hu3
    simp only [Matrix.neg_mulVec, add_zero, sub_eq_add_neg] at hsum
    have : -(L₁ *ᵥ u₁) = 0 := by linear_combination hsum
    exact neg_eq_zero.1 this
  have hL1u3 : L₁ *ᵥ u₃ = (Γ * Y) *ᵥ u₂ := (sub_eq_zero.1 hu3).symm
  have hL2u2 : L₂ *ᵥ u₂ = 0 := by
    have hmul : Yᵀ *ᵥ (-L₁ *ᵥ u₁ - (Γ * Y) *ᵥ u₂ + L₁ *ᵥ u₃) = 0 := by rw [hu1, Matrix.mulVec_zero]
    have hdiff := congrArg₂ (· - ·) hu2 hmul
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_zero] at hdiff
    have : -(L₂ *ᵥ u₂) = 0 := by linear_combination hdiff
    exact neg_eq_zero.1 this
  have hv1 : -L₁ *ᵥ v₁ - (Γ * Y) *ᵥ v₂ + L₁ *ᵥ v₃ = u₁ := by
    ext a
    simpa [v₁, v₂, v₃, u₁, weightedBlockStabilizerMatrix_mulVec_inl] using congrFun hv (Sum.inl a)
  have hv2 : -(Yᵀ * L₁) *ᵥ v₁ - (Yᵀ * (Γ * Y) + L₂) *ᵥ v₂ + (Yᵀ * L₁) *ᵥ v₃ = u₂ := by
    ext b
    simpa [v₁, v₂, v₃, u₂, weightedBlockStabilizerMatrix_mulVec_inr_inl] using
      congrFun hv (Sum.inr (Sum.inl b))
  have hv3 : (Γ * Y) *ᵥ v₂ - L₁ *ᵥ v₃ = u₃ := by
    ext a
    simpa [v₂, v₃, u₃, weightedBlockStabilizerMatrix_mulVec_inr_inr] using
      congrFun hv (Sum.inr (Sum.inr a))
  have hL1v1 : -(L₁ *ᵥ v₁) = u₁ + u₃ := by
    have hsum := congrArg₂ (· + ·) hv1 hv3
    simp only [Matrix.neg_mulVec, sub_eq_add_neg] at hsum
    linear_combination hsum
  have hv_alg : Yᵀ *ᵥ u₁ - L₂ *ᵥ v₂ = u₂ := by
    have hmul : Yᵀ *ᵥ (-L₁ *ᵥ v₁ - (Γ * Y) *ᵥ v₂ + L₁ *ᵥ v₃) = Yᵀ *ᵥ u₁ :=
      congrArg (Yᵀ *ᵥ ·) hv1
    have hdiff := congrArg₂ (· - ·) hv2 hmul
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec] at hdiff
    have : -(L₂ *ᵥ v₂) = u₂ - Yᵀ *ᵥ u₁ := by linear_combination hdiff
    linear_combination this
  have hu2_dot : u₂ ⬝ᵥ (Ξ *ᵥ u₂) = 0 := by
    have hΞu1 : u₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₁)) = 0 := by
      have hsymm1 : L₁ᵀ = L₁ := by simpa [Matrix.IsHermitian] using hL₁.isHermitian.eq
      calc
        u₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₁)) = u₂ ⬝ᵥ ((Ξ * Yᵀ) *ᵥ u₁) := by rw [Matrix.mulVec_mulVec]
        _ = u₂ ⬝ᵥ ((Γ * Y)ᵀ *ᵥ u₁) := by rw [hZ]
        _ = ((Γ * Y) *ᵥ u₂) ⬝ᵥ u₁ := (real_mulVec_dotProduct (Γ * Y) u₂ u₁).symm
        _ = (L₁ *ᵥ u₃) ⬝ᵥ u₁ := by rw [hL1u3]
        _ = u₃ ⬝ᵥ (L₁ᵀ *ᵥ u₁) := real_mulVec_dotProduct L₁ u₃ u₁
        _ = u₃ ⬝ᵥ (L₁ *ᵥ u₁) := by rw [hsymm1]
        _ = 0 := by rw [hL1u1, dotProduct_zero]
    have hΞL2v2 : u₂ ⬝ᵥ (Ξ *ᵥ (L₂ *ᵥ v₂)) = 0 := by
      have hsymm : (Ξ * L₂)ᵀ = Ξ * L₂ := by
        simpa [Matrix.IsHermitian] using hΞL₂.isHermitian.eq
      calc
        u₂ ⬝ᵥ (Ξ *ᵥ (L₂ *ᵥ v₂)) = ((Ξ * L₂) *ᵥ v₂) ⬝ᵥ u₂ := by
            rw [Matrix.mulVec_mulVec, dotProduct_comm]
        _ = v₂ ⬝ᵥ ((Ξ * L₂)ᵀ *ᵥ u₂) := real_mulVec_dotProduct (Ξ * L₂) v₂ u₂
        _ = ((Ξ * L₂) *ᵥ u₂) ⬝ᵥ v₂ := by rw [hsymm, dotProduct_comm]
        _ = (Ξ *ᵥ (L₂ *ᵥ u₂)) ⬝ᵥ v₂ := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hL2u2, Matrix.mulVec_zero, zero_dotProduct]
    calc
      u₂ ⬝ᵥ (Ξ *ᵥ u₂) = u₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₁ - L₂ *ᵥ v₂)) := by rw [hv_alg]
      _ = u₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₁)) - u₂ ⬝ᵥ (Ξ *ᵥ (L₂ *ᵥ v₂)) := by
          rw [Matrix.mulVec_sub, dotProduct_sub]
      _ = 0 := by rw [hΞu1, hΞL2v2, sub_zero]
  have hu2_zero : u₂ = 0 := by
    by_contra hne
    have hpos := hΞ.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    linarith
  have hL1u3_zero : L₁ *ᵥ u₃ = 0 := by rw [hL1u3, hu2_zero, Matrix.mulVec_zero]
  have hu13_zero : u₁ + u₃ = 0 := by
    have hdot : (u₁ + u₃) ⬝ᵥ (u₁ + u₃) = 0 := by
      have hsymm1 : L₁ᵀ = L₁ := by simpa [Matrix.IsHermitian] using hL₁.isHermitian.eq
      calc
        (u₁ + u₃) ⬝ᵥ (u₁ + u₃) = (-(L₁ *ᵥ v₁)) ⬝ᵥ (u₁ + u₃) := by rw [hL1v1]
        _ = -((L₁ *ᵥ v₁) ⬝ᵥ (u₁ + u₃)) := neg_dotProduct _ _
        _ = -(v₁ ⬝ᵥ (L₁ᵀ *ᵥ (u₁ + u₃))) := by rw [real_mulVec_dotProduct]
        _ = -(v₁ ⬝ᵥ (L₁ *ᵥ u₁ + L₁ *ᵥ u₃)) := by rw [hsymm1, Matrix.mulVec_add]
        _ = 0 := by rw [hL1u1, hL1u3_zero, add_zero, dotProduct_zero, neg_zero]
    rw [← star_trivial (u₁ + u₃)] at hdot
    exact dotProduct_star_self_eq_zero.1 hdot
  have hu1_neg : u₁ = -u₃ := eq_neg_of_add_eq_zero_left hu13_zero
  have hv_alg3 : Yᵀ *ᵥ u₃ + L₂ *ᵥ v₂ = 0 := by
    rw [hu1_neg, hu2_zero, Matrix.mulVec_neg] at hv_alg
    linear_combination -hv_alg
  have hu3_sum_zero : u₃ ⬝ᵥ u₃ + v₂ ⬝ᵥ ((Ξ * L₂) *ᵥ v₂) = 0 := by
    have h1 : v₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₃)) = u₃ ⬝ᵥ u₃ := by
      have hsymm1 : L₁ᵀ = L₁ := by simpa [Matrix.IsHermitian] using hL₁.isHermitian.eq
      have hG : (Γ * Y) *ᵥ v₂ = u₃ + L₁ *ᵥ v₃ := by linear_combination hv3
      calc
        v₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₃)) = v₂ ⬝ᵥ ((Ξ * Yᵀ) *ᵥ u₃) := by rw [Matrix.mulVec_mulVec]
        _ = v₂ ⬝ᵥ ((Γ * Y)ᵀ *ᵥ u₃) := by rw [hZ]
        _ = ((Γ * Y) *ᵥ v₂) ⬝ᵥ u₃ := (real_mulVec_dotProduct (Γ * Y) v₂ u₃).symm
        _ = (u₃ + L₁ *ᵥ v₃) ⬝ᵥ u₃ := by rw [hG]
        _ = u₃ ⬝ᵥ u₃ + v₃ ⬝ᵥ (L₁ᵀ *ᵥ u₃) := by
            rw [add_dotProduct, real_mulVec_dotProduct]
        _ = u₃ ⬝ᵥ u₃ := by rw [hsymm1, hL1u3_zero, dotProduct_zero, add_zero]
    calc
      u₃ ⬝ᵥ u₃ + v₂ ⬝ᵥ ((Ξ * L₂) *ᵥ v₂)
        = v₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₃)) + v₂ ⬝ᵥ (Ξ *ᵥ (L₂ *ᵥ v₂)) := by
          rw [h1, Matrix.mulVec_mulVec]
      _ = v₂ ⬝ᵥ (Ξ *ᵥ (Yᵀ *ᵥ u₃ + L₂ *ᵥ v₂)) := by rw [Matrix.mulVec_add, dotProduct_add]
      _ = 0 := by rw [hv_alg3, Matrix.mulVec_zero, dotProduct_zero]
  have hu3_nonneg : 0 ≤ u₃ ⬝ᵥ u₃ := by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u₃ i)
  have hv2_nonneg : 0 ≤ v₂ ⬝ᵥ ((Ξ * L₂) *ᵥ v₂) := by
    simpa using hΞL₂.dotProduct_mulVec_nonneg v₂
  have hu3_dot0 : u₃ ⬝ᵥ u₃ = 0 := by linarith
  have hu3_zero : u₃ = 0 := by
    rw [← star_trivial u₃] at hu3_dot0
    exact dotProduct_star_self_eq_zero.1 hu3_dot0
  have hu1_zero : u₁ = 0 := by rw [hu1_neg, hu3_zero, neg_zero]
  ext x
  rcases x with a | (b | a)
  · exact congrFun hu1_zero a
  · exact congrFun hu2_zero b
  · exact congrFun hu3_zero a

/-- **Semistability with non-defective zero eigenvalue for `weightedBlockStabilizerMatrix`
(Lemma 3).** -/
theorem weightedBlockStabilizerMatrix_isSemistableNondefectiveZero {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} {Y : Matrix α β ℝ}
    {Γ : Matrix α α ℝ} {Ξ : Matrix β β ℝ}
    (hL₁ : L₁.PosSemidef) (hΞ : Ξ.PosDef) (hΞL₂ : (Ξ * L₂).PosSemidef)
    (hZ : (Γ * Y)ᵀ = Ξ * Yᵀ) :
    (weightedBlockStabilizerMatrix L₁ L₂ Y Γ).IsSemistableNondefectiveZero := by
  rw [Matrix.isSemistableNondefectiveZero_iff_eigenvector]
  refine ⟨fun z u hz hu heig ↦
      weightedBlockStabilizerMatrix_nonzero_eigval_re_neg hL₁ hΞ hΞL₂ hZ hz hu heig, ?_⟩
  rw [← Matrix.ker_pow_two_eq_ker_iff_forall_complex_mulVec]
  exact weightedBlockStabilizerMatrix_zero_nondefective hL₁ hΞ hΞL₂ hZ

/-- **Lemma 2 (i) (`distributed_solver_TAC_v4.tex:396`).** Every nonzero complex eigenvalue of
`blockStabilizerMatrix L₁ L₂ Y` (`\eqref{12}`) has strictly negative real part when `L₁, L₂` are
real symmetric positive semidefinite and `Y` is any real matrix. -/
theorem lemma2_blockStabilizerMatrix_nonzero_eigval_re_neg {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} (Y : Matrix α β ℝ)
    (hL₁ : L₁.PosSemidef) (hL₂ : L₂.PosSemidef)
    {z : ℂ} {u : α ⊕ (β ⊕ α) → ℂ} (hz : z ≠ 0) (hu : u ≠ 0)
    (heig : ((blockStabilizerMatrix L₁ L₂ Y).map (algebraMap ℝ ℂ)) *ᵥ u = z • u) :
    z.re < 0 := by
  classical
  exact weightedBlockStabilizerMatrix_nonzero_eigval_re_neg hL₁ Matrix.PosDef.one
    (by simpa using hL₂) (by simp) hz hu heig

/-- **Lemma 2 (ii) (`distributed_solver_TAC_v4.tex:398`).** The zero eigenvalue of
`blockStabilizerMatrix L₁ L₂ Y` (`\eqref{12}`) is non-defective (`ker(M^2) = ker(M)`). -/
theorem lemma2_blockStabilizerMatrix_zero_nondefective {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} (Y : Matrix α β ℝ)
    (hL₁ : L₁.PosSemidef) (hL₂ : L₂.PosSemidef) :
    LinearMap.ker ((blockStabilizerMatrix L₁ L₂ Y).mulVecLin ^ 2) =
      LinearMap.ker (blockStabilizerMatrix L₁ L₂ Y).mulVecLin := by
  classical
  exact weightedBlockStabilizerMatrix_zero_nondefective hL₁ Matrix.PosDef.one
    (by simpa using hL₂) (by simp)

/-- **Combined Lemma 2 (`distributed_solver_TAC_v4.tex:389-399`).** For real symmetric positive
semidefinite `L₁, L₂` and any real matrix `Y`, `blockStabilizerMatrix L₁ L₂ Y` is semistable with
non-defective zero eigenvalue. -/
theorem lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} (Y : Matrix α β ℝ)
    (hL₁ : L₁.PosSemidef) (hL₂ : L₂.PosSemidef) :
    (blockStabilizerMatrix L₁ L₂ Y).IsSemistableNondefectiveZero :=
  weightedBlockStabilizerMatrix_isSemistableNondefectiveZero hL₁ Matrix.PosDef.one
    (by simpa using hL₂) (by simp)

/-- Every nonzero complex root of the characteristic polynomial of
`weightedBlockStabilizerMatrix L₁ L₂ Y Γ` has strictly negative real part (Lemma 3). -/
theorem weightedBlockStabilizerMatrix_charpoly_root_re_neg {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} {Y : Matrix α β ℝ}
    {Γ : Matrix α α ℝ} {Ξ : Matrix β β ℝ}
    (hL₁ : L₁.PosSemidef) (hΞ : Ξ.PosDef) (hΞL₂ : (Ξ * L₂).PosSemidef)
    (hZ : (Γ * Y)ᵀ = Ξ * Yᵀ) :
    ∀ z : ℂ, Polynomial.aeval z (weightedBlockStabilizerMatrix L₁ L₂ Y Γ).charpoly = 0 →
      z ≠ 0 → z.re < 0 :=
  (Matrix.isSemistableNondefectiveZero_iff.1
    (weightedBlockStabilizerMatrix_isSemistableNondefectiveZero hL₁ hΞ hΞL₂ hZ)).1

/-- The algebraic multiplicity of `0` as a root of the characteristic polynomial of
`weightedBlockStabilizerMatrix L₁ L₂ Y Γ` equals the geometric multiplicity
`dim ker(M)` (Lemma 3). -/
theorem weightedBlockStabilizerMatrix_rootMultiplicity_zero_eq_finrank_ker {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} {Y : Matrix α β ℝ}
    {Γ : Matrix α α ℝ} {Ξ : Matrix β β ℝ}
    (hL₁ : L₁.PosSemidef) (hΞ : Ξ.PosDef) (hΞL₂ : (Ξ * L₂).PosSemidef)
    (hZ : (Γ * Y)ᵀ = Ξ * Yᵀ) :
    (weightedBlockStabilizerMatrix L₁ L₂ Y Γ).charpoly.rootMultiplicity 0 =
      Module.finrank ℝ (LinearMap.ker (weightedBlockStabilizerMatrix L₁ L₂ Y Γ).mulVecLin) :=
  (weightedBlockStabilizerMatrix_isSemistableNondefectiveZero hL₁ hΞ hΞL₂ hZ
    ).rootMultiplicity_zero_eq_finrank_ker

/-- Every nonzero complex root of the characteristic polynomial of
`blockStabilizerMatrix L₁ L₂ Y` has strictly negative real part (Lemma 2). -/
theorem lemma2_blockStabilizerMatrix_charpoly_root_re_neg {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} (Y : Matrix α β ℝ)
    (hL₁ : L₁.PosSemidef) (hL₂ : L₂.PosSemidef) :
    ∀ z : ℂ, Polynomial.aeval z (blockStabilizerMatrix L₁ L₂ Y).charpoly = 0 →
      z ≠ 0 → z.re < 0 :=
  (Matrix.isSemistableNondefectiveZero_iff.1
    (lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero Y hL₁ hL₂)).1

/-- The algebraic multiplicity of `0` as a root of the characteristic polynomial of
`blockStabilizerMatrix L₁ L₂ Y` equals the geometric multiplicity `dim ker(M)` (Lemma 2). -/
theorem lemma2_blockStabilizerMatrix_rootMultiplicity_zero_eq_finrank_ker {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {L₁ : Matrix α α ℝ} {L₂ : Matrix β β ℝ} (Y : Matrix α β ℝ)
    (hL₁ : L₁.PosSemidef) (hL₂ : L₂.PosSemidef) :
    (blockStabilizerMatrix L₁ L₂ Y).charpoly.rootMultiplicity 0 =
      Module.finrank ℝ (LinearMap.ker (blockStabilizerMatrix L₁ L₂ Y).mulVecLin) :=
  (lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero Y hL₁ hL₂
    ).rootMultiplicity_zero_eq_finrank_ker

end SpectralAnalysis

end

end Papers.arxiv_2105_09298

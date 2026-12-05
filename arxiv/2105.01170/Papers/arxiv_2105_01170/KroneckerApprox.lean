/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha E. Kilmer, Arvind K. Saibaba,
   "Structured Matrix Approximations via Tensor Decompositions", arXiv:2105.01170v1,
   https://arxiv.org/abs/2105.01170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01170.Basic

/-!
# Kronecker Sum Approximations Using Tensor Decompositions

Formalizes Section 4 (`\label{sec:kron}`, lines 508–644) of Kilmer and Saibaba,
*Structured Matrix Approximations via Tensor Decompositions* (`arXiv:2105.01170v1`),
inside `namespace Papers.arxiv_2105_01170`.

## Main declarations

* CP factored representation and middle-factor block-diagonal structure:
  `patternKronSum_diagonal_apply`, `patternKronSum_diagonal_apply_of_ne`,
  `patternKronSum_diagonal_apply_self`, `patternKronSum_diagonal_block`,
  `tensorToMat_cp3Eval`.
* CP Kronecker-sum representations via factorizations `Y = F * Gᵀ` and direct rank-one forms:
  `patternKronSum_diagonal_eq_sum_kronecker`,
  `tensorToMat_cp3Eval_of_eq_mul_transpose`,
  `tensorToMat_cp3Eval_eq_sum_single`, `tensorToMat_cp3Eval_eq_sum_vecMulVec`.
* Structure inheritance of Kronecker-sum pattern factors (`Toeplitz`, `banded`, `symmetric`):
  `isToeplitz_patternScalarSum_col`, `isBanded_patternScalarSum_col`,
  `isSymm_patternScalarSum_col`, `isToeplitz_patternScalarSum_toeplitzPattern`,
  `isToeplitz_patternScalarSum_symmToeplitzPattern`,
  `isSymm_patternScalarSum_symmToeplitzPattern`,
  `isBanded_patternScalarSum_tridiagPattern`,
  `isBanded_patternScalarSum_blockDiagPattern`,
  `isSymm_patternScalarSum_blockDiagPattern`.
* Entrywise nonnegativity preservation for CP and Tucker decompositions:
  `patternKronSum_nonneg`, `patternScalarSum_nonneg`, `cp3Eval_nonneg`,
  `tucker3Eval_nonneg`, `matToTensor_nonneg`, `tensorToMat_nonneg`,
  `tensorToMat_cp3Eval_nonneg`, `tensorToMat_tucker3Eval_nonneg`,
  `blockDiagPattern_nonneg`, `tridiagPattern_nonneg`,
  `toeplitzPattern_nonneg`, `symmToeplitzPattern_nonneg`.
* Tucker Kronecker-sum representation, CP-from-Tucker recovery, and Frobenius error identities:
  `tensorToMat_tucker3Eval`, `lateralSlice3_idCore3_eq_single`,
  `lateralSlice3_idCore3_eq_diagonal`, `tensorToMat_tucker3Eval_idCore3`,
  `tensorToMat_tucker3Eval_idCore3_eq_sum_diagonal`,
  `frobenius_norm_sub_cp3Eval_factored`,
  `frobenius_norm_sub_cp3Eval_kroneckerSum`,
  `frobenius_norm_sub_cp3Eval_vecMulVec`,
  `frobenius_norm_sub_tucker3Eval_kroneckerSum`.
* Concrete witnesses and sharpness checks:
  `tensorToMat_cp3Eval_fin_two_witness`,
  `tensorToMat_cp3Eval_mul_transpose_fin_two_witness`,
  `tensorToMat_tucker3Eval_toeplitz_fin_three_witness`,
  `exists_tensorToMat_cp3Eval_neg_of_neg_factor`.

## Source correspondence

* Section 4.1, Theorem `\label{th:tildeA}` (`\eqref{eq:mystruct}`, lines 565–582):
  `tensorToMat_cp3Eval`, `patternKronSum_diagonal_apply`,
  `patternKronSum_diagonal_apply_of_ne`, `patternKronSum_diagonal_apply_self`,
  `patternKronSum_diagonal_block`.
* Section 4.1, Corollary `\label{corr:kronsumcp}` (`\eqref{eq:kron1}`, lines 585–605):
  `patternKronSum_diagonal_eq_sum_kronecker`,
  `tensorToMat_cp3Eval_of_eq_mul_transpose` (generalized to arbitrary inner dimension `s`),
  `tensorToMat_cp3Eval_eq_sum_single`, `tensorToMat_cp3Eval_eq_sum_vecMulVec`,
  `isToeplitz_patternScalarSum_col`, `isBanded_patternScalarSum_col`,
  `isSymm_patternScalarSum_col`.
* Section 4.1, nonnegativity remark (line 606): `matToTensor_nonneg`,
  `tensorToMat_nonneg`, `cp3Eval_nonneg`, `tensorToMat_cp3Eval_nonneg`,
  `tucker3Eval_nonneg`, `tensorToMat_tucker3Eval_nonneg`.
* Section 4.2, Theorem `\label{thm:tuckerkron}` (`\eqref{eq:structTucker}`, lines 618–641):
  `tensorToMat_tucker3Eval`, `isToeplitz_patternScalarSum_toeplitzPattern`,
  `isToeplitz_patternScalarSum_symmToeplitzPattern`,
  `isSymm_patternScalarSum_symmToeplitzPattern`,
  `isBanded_patternScalarSum_tridiagPattern`.
* Section 4.2, CP-from-Tucker recovery remark (lines 642–643):
  `lateralSlice3_idCore3_eq_single`, `lateralSlice3_idCore3_eq_diagonal`,
  `tensorToMat_tucker3Eval_idCore3`,
  `tensorToMat_tucker3Eval_idCore3_eq_sum_diagonal`.
* Section 4 + Section 3, Lemma `\label{lem:tenapprox}` error bridge (lines 463–474, 509):
  `frobenius_norm_sub_cp3Eval_factored`,
  `frobenius_norm_sub_cp3Eval_kroneckerSum`,
  `frobenius_norm_sub_cp3Eval_vecMulVec`,
  `frobenius_norm_sub_tucker3Eval_kroneckerSum`.

## Formalization notes

All theorem and corollary statements in Section 4 (`\eqref{eq:mystruct}`, `\eqref{eq:kron1}`,
`\eqref{eq:structTucker}`) hold verbatim without additional repair hypotheses. In the source
derivation of `\label{thm:tuckerkron}` and the prose following `\label{corr:kronsumcp}`, the
formalization resolves three minor notational slips:

1. **Proof of `\label{thm:tuckerkron}` (`bHank2.tex` line 624)**: Writes the mode-3 unfolding as
   $\widehat{\mathcal{T}}_{(3)} = \mathbf{U}\mathcal{G}_{(3)}(\mathbf{V}^\top \otimes
   \mathbf{W}^\top)$ with $\mathbf{U}$ and $\mathbf{W}$ swapped instead of
   $\mathbf{W}\mathcal{G}_{(3)}(\mathbf{V}^\top \otimes \mathbf{U}^\top)$ (formalized in
   `mode3Unfold3_tucker3Eval`).
2. **Proof of `\label{thm:tuckerkron}` (`bHank2.tex` line 629)**: Repeats `\mathrm{struct}`
   inside the inner sum, writing $\sum_{k=1}^p \mathbf{E}_k \otimes (\sum_{j=1}^{r_2}
   \mathrm{struct}(v_{kj})_{k=1}^p \otimes (\mathbf{U}\,\mathrm{sq}(\mathcal{G}_{:,j,:})
   \mathbf{W}^\top))$ in place of $\sum_{k=1}^p \mathbf{E}_k \otimes (\sum_{j=1}^{r_2} v_{kj}\,
   (\mathbf{U}\,\mathrm{sq}(\mathcal{G}_{:,j,:})\mathbf{W}^\top))$.
3. **Prose after `\label{corr:kronsumcp}` (`bHank2.tex` line 601)**: Uses index $j$ for both the
   pattern sum and the column index in $\mathbf{C}_j = \mathrm{struct}(\mathbf{F}_{:,j})_{j=1}^p$
   in place of $\mathrm{struct}(\mathbf{F}_{:,j})_{k=1}^p$.
-/

@[expose] public section

namespace Papers.arxiv_2105_01170

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius

/-! ### 1. CP factored representation and Kronecker-sum decompositions -/

section CPKronecker

section DiagonalBlockStructure
variable {κ ι₁ ι₂ ρ σ R : Type*} [CommSemiring R] [Fintype κ] [DecidableEq ρ]

/-- Entrywise evaluation of the diagonal-block middle factor
`patternKronSum E (fun k ↦ diagonal (Y k))`: each `(i, j)` block is diagonal with `(u, u)` entry
`patternScalarSum E (fun k ↦ Y k u) i j`. -/
theorem patternKronSum_diagonal_apply (E : κ → Matrix ι₁ ι₂ R) (Y : Matrix κ ρ R)
    (i : ι₁) (j : ι₂) (u v : ρ) :
    patternKronSum E (fun k ↦ diagonal (Y k)) (i, u) (j, v) =
      if u = v then patternScalarSum E (fun k ↦ Y k u) i j else 0 := by
  simp only [patternKronSum_apply, diagonal_apply, patternScalarSum_apply]
  split_ifs with huv
  · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · simp

/-- Off-diagonal entries of every `(i, j)` block in `patternKronSum E (fun k ↦ diagonal (Y k))`
vanish. -/
theorem patternKronSum_diagonal_apply_of_ne (E : κ → Matrix ι₁ ι₂ R) (Y : Matrix κ ρ R)
    (i : ι₁) (j : ι₂) {u v : ρ} (huv : u ≠ v) :
    patternKronSum E (fun k ↦ diagonal (Y k)) (i, u) (j, v) = 0 := by
  rw [patternKronSum_diagonal_apply, ite_eq_right huv]

/-- Diagonal entries of the `(i, j)` block in `patternKronSum E (fun k ↦ diagonal (Y k))` equal
`patternScalarSum E (fun k ↦ Y k u) i j`. -/
theorem patternKronSum_diagonal_apply_self (E : κ → Matrix ι₁ ι₂ R) (Y : Matrix κ ρ R)
    (i : ι₁) (j : ι₂) (u : ρ) :
    patternKronSum E (fun k ↦ diagonal (Y k)) (i, u) (j, u) =
      patternScalarSum E (fun k ↦ Y k u) i j := by
  rw [patternKronSum_diagonal_apply, ite_eq_left rfl]

/-- Every `(i, j)` block of `patternKronSum E (fun k ↦ diagonal (Y k))` is the diagonal matrix
whose entries are `patternScalarSum E (fun k ↦ Y k u) i j`. -/
theorem patternKronSum_diagonal_block (E : κ → Matrix ι₁ ι₂ R) (Y : Matrix κ ρ R)
    (i : ι₁) (j : ι₂) :
    Matrix.of (fun u v : ρ ↦ patternKronSum E (fun k ↦ diagonal (Y k)) (i, u) (j, v)) =
      diagonal (fun u ↦ patternScalarSum E (fun k ↦ Y k u) i j) := by
  ext u v
  simp only [of_apply, patternKronSum_diagonal_apply, diagonal_apply]

/-- Kronecker-sum decomposition of the diagonal-block middle factor under a factorization
`Y = F * Gᵀ`: `patternKronSum E (fun k ↦ diagonal (Y k))` equals
`∑ j : σ, patternScalarSum E (fun k ↦ F k j) ⊗ₖ diagonal (fun t ↦ G t j)`. -/
theorem patternKronSum_diagonal_eq_sum_kronecker [Fintype σ] (E : κ → Matrix ι₁ ι₂ R)
    {Y : Matrix κ ρ R} {F : Matrix κ σ R} {G : Matrix ρ σ R} (hY : Y = F * Gᵀ) :
    patternKronSum E (fun k ↦ diagonal (Y k)) =
      ∑ j : σ, patternScalarSum E (fun k ↦ F k j) ⊗ₖ diagonal (fun t ↦ G t j) := by
  have hdiag : (fun k ↦ diagonal (Y k)) =
      fun k ↦ ∑ j : σ, F k j • diagonal (fun t ↦ G t j) := by
    funext k; ext u v
    simp only [hY, diagonal_apply, Matrix.mul_apply, transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
    split_ifs <;> simp
  rw [hdiag, patternKronSum_sum_smul]

end DiagonalBlockStructure

private lemma mul_single_one_mul_transpose {m n r : ℕ} {R : Type*} [Semiring R]
    (X : Matrix (Fin m) (Fin r) R) (Z : Matrix (Fin n) (Fin r) R) (j : Fin r) :
    X * Matrix.single j j (1 : R) * Zᵀ = Matrix.vecMulVec (fun a ↦ X a j) (fun b ↦ Z b j) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, transpose_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    have h0 : ∑ x : Fin r, X a x * (if j = x ∧ j = k then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hk.symm]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

section CPReal
variable {p ℓ q m n r s : ℕ}

/-- Two-sided Kronecker factorization of the tensor-to-matrix image of an order-3 CP tensor:
`tensorToMat E (cp3Eval X Y Z) = (1 ⊗ₖ X) * patternKronSum E (fun k ↦ diagonal (Y k)) * (1 ⊗ₖ Zᵀ)`.
The middle factor is block `ℓ × q` with `r × r` diagonal blocks. -/
theorem tensorToMat_cp3Eval (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    tensorToMat E (cp3Eval X Y Z) =
      ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ X) *
        patternKronSum E (fun k ↦ diagonal (Y k)) *
        ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Zᵀ) := by
  rw [tensorToMat_def, one_kronecker_mul_patternKronSum_mul_one_kronecker]
  exact congr_arg (patternKronSum E) (funext (lateralSlice3_cp3Eval X Y Z))

/-- Kronecker-sum representation of `tensorToMat E (cp3Eval X Y Z)` induced by any factorization
`Y = F * Gᵀ` with inner dimension `s`:
`tensorToMat E (cp3Eval X Y Z) = ∑ j : Fin s, patternScalarSum E (fun k ↦ F k j) ⊗ₖ
(X * diagonal (fun t ↦ G t j) * Zᵀ)`. -/
theorem tensorToMat_cp3Eval_of_eq_mul_transpose (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) {Y : Matrix (Fin p) (Fin r) ℝ}
    (Z : Matrix (Fin n) (Fin r) ℝ) {F : Matrix (Fin p) (Fin s) ℝ}
    {G : Matrix (Fin r) (Fin s) ℝ} (hY : Y = F * Gᵀ) :
    tensorToMat E (cp3Eval X Y Z) =
      ∑ j : Fin s,
        patternScalarSum E (fun k ↦ F k j) ⊗ₖ (X * diagonal (fun t ↦ G t j) * Zᵀ) := by
  rw [tensorToMat_cp3Eval, patternKronSum_diagonal_eq_sum_kronecker E hY,
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Direct Kronecker-sum representation of `tensorToMat E (cp3Eval X Y Z)` obtained by setting
`F = Y` and `G = 1` in the `Y = F * Gᵀ` factorization: each inner factor is
`X * Matrix.single j j 1 * Zᵀ`. -/
theorem tensorToMat_cp3Eval_eq_sum_single (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    tensorToMat E (cp3Eval X Y Z) =
      ∑ j : Fin r,
        patternScalarSum E (fun k ↦ Y k j) ⊗ₖ (X * Matrix.single j j (1 : ℝ) * Zᵀ) := by
  have hY : Y = Y * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ := by rw [transpose_one, Matrix.mul_one]
  rw [tensorToMat_cp3Eval_of_eq_mul_transpose E X Z hY]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiag : diagonal (fun t : Fin r ↦ (1 : Matrix (Fin r) (Fin r) ℝ) t j) =
      Matrix.single j j (1 : ℝ) := by
    ext a b
    simp only [diagonal_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab; simp [eq_comm]
    · simp [hab, show ¬ (j = a ∧ j = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
  rw [hdiag]

/-- Rank-one outer-product Kronecker-sum representation of `tensorToMat E (cp3Eval X Y Z)`:
`tensorToMat E (cp3Eval X Y Z) = ∑ j : Fin r, patternScalarSum E (fun k ↦ Y k j) ⊗ₖ
Matrix.vecMulVec (fun a ↦ X a j) (fun b ↦ Z b j)`. -/
theorem tensorToMat_cp3Eval_eq_sum_vecMulVec (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    tensorToMat E (cp3Eval X Y Z) =
      ∑ j : Fin r,
        patternScalarSum E (fun k ↦ Y k j) ⊗ₖ
          Matrix.vecMulVec (fun a ↦ X a j) (fun b ↦ Z b j) := by
  rw [tensorToMat_cp3Eval_eq_sum_single]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_single_one_mul_transpose]

end CPReal

end CPKronecker

/-! ### 2. Structure inheritance of Kronecker-sum factors and entrywise nonnegativity -/

section StructureInheritance

section ColumnFactors
variable {κ σ R : Type*} [CommSemiring R] [Fintype κ]

/-- Toeplitz inheritance for each Kronecker-sum pattern factor
`patternScalarSum E (fun k ↦ M k j)` formed from a column of `M`. -/
theorem isToeplitz_patternScalarSum_col {n : ℕ} {E : κ → Matrix (Fin n) (Fin n) R}
    (hE : ∀ k, (E k).IsToeplitz) (M : Matrix κ σ R) (j : σ) :
    (patternScalarSum E (fun k ↦ M k j)).IsToeplitz :=
  isToeplitz_patternScalarSum hE (fun k ↦ M k j)

/-- Banded structure inheritance for each Kronecker-sum pattern factor
`patternScalarSum E (fun k ↦ M k j)` formed from a column of `M`. -/
theorem isBanded_patternScalarSum_col {n l u : ℕ} {E : κ → Matrix (Fin n) (Fin n) R}
    (hE : ∀ k, (E k).IsBanded l u) (M : Matrix κ σ R) (j : σ) :
    (patternScalarSum E (fun k ↦ M k j)).IsBanded l u :=
  isBanded_patternScalarSum hE (fun k ↦ M k j)

/-- Symmetry inheritance for each Kronecker-sum pattern factor
`patternScalarSum E (fun k ↦ M k j)` formed from a column of `M`. -/
theorem isSymm_patternScalarSum_col {ι : Type*} {E : κ → Matrix ι ι R}
    (hE : ∀ k, (E k).IsSymm) (M : Matrix κ σ R) (j : σ) :
    (patternScalarSum E (fun k ↦ M k j)).IsSymm :=
  IsSymm.patternScalarSum hE (fun k ↦ M k j)

end ColumnFactors

section CanonicalPatterns

/-- Every scalar combination of `toeplitzPattern ℓ` is Toeplitz. -/
theorem isToeplitz_patternScalarSum_toeplitzPattern (ℓ : ℕ) (v : Fin (2 * ℓ - 1) → ℝ) :
    (patternScalarSum (toeplitzPattern ℓ) v).IsToeplitz :=
  isToeplitz_patternScalarSum (isToeplitz_toeplitzPattern ℓ) v

/-- Every scalar combination of `symmToeplitzPattern ℓ` is Toeplitz. -/
theorem isToeplitz_patternScalarSum_symmToeplitzPattern (ℓ : ℕ) (v : Fin ℓ → ℝ) :
    (patternScalarSum (symmToeplitzPattern ℓ) v).IsToeplitz :=
  isToeplitz_patternScalarSum (isToeplitz_symmToeplitzPattern ℓ) v

/-- Every scalar combination of `symmToeplitzPattern ℓ` is symmetric. -/
theorem isSymm_patternScalarSum_symmToeplitzPattern (ℓ : ℕ) (v : Fin ℓ → ℝ) :
    (patternScalarSum (symmToeplitzPattern ℓ) v).IsSymm :=
  IsSymm.patternScalarSum (isSymm_symmToeplitzPattern ℓ) v

/-- Every scalar combination of `tridiagPattern ℓ` is tridiagonal (`IsBanded 1 1`). -/
theorem isBanded_patternScalarSum_tridiagPattern (ℓ : ℕ)
    (v : Fin (bandedBlockPairs ℓ 1).card → ℝ) :
    (patternScalarSum (tridiagPattern ℓ) v).IsBanded 1 1 :=
  isBanded_patternScalarSum (isBanded_tridiagPattern ℓ) v

/-- Every scalar combination of `blockDiagPattern p` is diagonal (`IsBanded 0 0`). -/
theorem isBanded_patternScalarSum_blockDiagPattern (p : ℕ) (v : Fin p → ℝ) :
    (patternScalarSum (blockDiagPattern p) v).IsBanded 0 0 := by
  refine isBanded_patternScalarSum (fun k ↦ ?_) v
  rw [isBanded_def]
  intro i j hgt
  rw [blockDiagPattern_apply, ite_eq_right_iff]
  intro ⟨h1, h2⟩
  have hij : i = j := h1.symm.trans h2
  subst hij
  simp at hgt

/-- Every scalar combination of `blockDiagPattern p` is symmetric. -/
theorem isSymm_patternScalarSum_blockDiagPattern (p : ℕ) (v : Fin p → ℝ) :
    (patternScalarSum (blockDiagPattern p) v).IsSymm := by
  refine IsSymm.patternScalarSum (fun k ↦ ?_) v
  rw [IsSymm]
  ext i j
  simp only [transpose_apply, blockDiagPattern_apply, and_comm]

end CanonicalPatterns

end StructureInheritance

section Nonnegativity

section OrderedCommSemiring
variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Entrywise nonnegativity preservation for `Matrix.patternKronSum`. -/
theorem patternKronSum_nonneg {κ ι₁ ι₂ μ₁ μ₂ : Type*} [Fintype κ]
    {E : κ → Matrix ι₁ ι₂ R} {B : κ → Matrix μ₁ μ₂ R}
    (hE : ∀ k i j, 0 ≤ E k i j) (hB : ∀ k u v, 0 ≤ B k u v)
    (iu : ι₁ × μ₁) (jv : ι₂ × μ₂) :
    0 ≤ patternKronSum E B iu jv := by
  rw [patternKronSum_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hE k iu.1 jv.1) (hB k iu.2 jv.2)

/-- Entrywise nonnegativity preservation for `Matrix.patternScalarSum`. -/
theorem patternScalarSum_nonneg {κ ι₁ ι₂ : Type*} [Fintype κ]
    {E : κ → Matrix ι₁ ι₂ R} {v : κ → R}
    (hE : ∀ k i j, 0 ≤ E k i j) (hv : ∀ k, 0 ≤ v k) (i : ι₁) (j : ι₂) :
    0 ≤ patternScalarSum E v i j := by
  rw [patternScalarSum_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv k) (hE k i j)

/-- Entrywise nonnegativity preservation for an order-3 CP tensor `cp3Eval X Y Z`. -/
theorem cp3Eval_nonneg {m p n r : ℕ}
    {X : Matrix (Fin m) (Fin r) R} {Y : Matrix (Fin p) (Fin r) R}
    {Z : Matrix (Fin n) (Fin r) R}
    (hX : ∀ i t, 0 ≤ X i t) (hY : ∀ j t, 0 ≤ Y j t) (hZ : ∀ k t, 0 ≤ Z k t)
    (θ : (d : Fin 3) → Fin (![m, p, n] d)) :
    0 ≤ cp3Eval X Y Z θ := by
  rw [cp3Eval_apply]
  exact Finset.sum_nonneg fun t _ ↦
    mul_nonneg (mul_nonneg (hX (θ 0) t) (hY (θ 1) t)) (hZ (θ 2) t)

/-- Entrywise nonnegativity preservation for an order-3 Tucker tensor
`tucker3Eval G U V W`. -/
theorem tucker3Eval_nonneg {m p n r₁ r₂ r₃ : ℕ}
    {G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R}
    {U : Matrix (Fin m) (Fin r₁) R} {V : Matrix (Fin p) (Fin r₂) R}
    {W : Matrix (Fin n) (Fin r₃) R}
    (hG : ∀ idx, 0 ≤ G idx) (hU : ∀ i a, 0 ≤ U i a) (hV : ∀ j b, 0 ≤ V j b)
    (hW : ∀ k c, 0 ≤ W k c) (θ : (d : Fin 3) → Fin (![m, p, n] d)) :
    0 ≤ tucker3Eval G U V W θ := by
  rw [tucker3Eval_apply]
  exact Finset.sum_nonneg fun idx _ ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (hU (θ 0) (idx 0)) (hV (θ 1) (idx 1))) (hW (θ 2) (idx 2)))
      (hG idx)

end OrderedCommSemiring

section RealNonneg
variable {p ℓ q m n r r₁ r₂ r₃ : ℕ}

/-- Entrywise nonnegativity preservation under `matToTensor`: nonnegative patterns and a
nonnegative structured matrix yield a nonnegative mapped tensor. -/
theorem matToTensor_nonneg {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hE : ∀ k i j, 0 ≤ E k i j) (hA : ∀ iu jv, 0 ≤ A iu jv)
    (θ : (d : Fin 3) → Fin (![m, p, n] d)) :
    0 ≤ matToTensor E A θ := by
  let i0 : Fin m := θ 0
  let k0 : Fin p := θ 1
  let j0 : Fin n := θ 2
  have h1 : matToTensor E A θ = kroneckerRightContract (E k0) A i0 j0 :=
    matToTensor_apply E A θ
  rw [h1, kroneckerRightContract_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    rw [star_trivial]
    exact mul_nonneg (hE k0 i j) (hA (i, i0) (j, j0))

/-- Entrywise nonnegativity preservation under `tensorToMat`: nonnegative patterns and a
nonnegative tensor yield a nonnegative reconstructed matrix. -/
theorem tensorToMat_nonneg {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    {T : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ}
    (hE : ∀ k i j, 0 ≤ E k i j) (hT : ∀ θ, 0 ≤ T θ)
    (iu : Fin ℓ × Fin m) (jv : Fin q × Fin n) :
    0 ≤ tensorToMat E T iu jv := by
  rw [tensorToMat_def]
  exact patternKronSum_nonneg hE (fun k u v ↦ hT _) iu jv

/-- Entrywise nonnegativity preservation for a CP matrix approximation: nonnegative patterns and
nonnegative CP factor matrices `X`, `Y`, `Z` yield a nonnegative matrix
`tensorToMat E (cp3Eval X Y Z)`. -/
theorem tensorToMat_cp3Eval_nonneg {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    {X : Matrix (Fin m) (Fin r) ℝ} {Y : Matrix (Fin p) (Fin r) ℝ}
    {Z : Matrix (Fin n) (Fin r) ℝ}
    (hE : ∀ k i j, 0 ≤ E k i j) (hX : ∀ i t, 0 ≤ X i t) (hY : ∀ j t, 0 ≤ Y j t)
    (hZ : ∀ k t, 0 ≤ Z k t) (iu : Fin ℓ × Fin m) (jv : Fin q × Fin n) :
    0 ≤ tensorToMat E (cp3Eval X Y Z) iu jv :=
  tensorToMat_nonneg hE (cp3Eval_nonneg hX hY hZ) iu jv

/-- Entrywise nonnegativity preservation for a Tucker matrix approximation: nonnegative patterns,
a nonnegative core tensor `G`, and nonnegative factor matrices `U`, `V`, `W` yield a nonnegative
matrix `tensorToMat E (tucker3Eval G U V W)`. -/
theorem tensorToMat_tucker3Eval_nonneg {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    {G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ}
    {U : Matrix (Fin m) (Fin r₁) ℝ} {V : Matrix (Fin p) (Fin r₂) ℝ}
    {W : Matrix (Fin n) (Fin r₃) ℝ}
    (hE : ∀ k i j, 0 ≤ E k i j) (hG : ∀ idx, 0 ≤ G idx) (hU : ∀ i a, 0 ≤ U i a)
    (hV : ∀ j b, 0 ≤ V j b) (hW : ∀ k c, 0 ≤ W k c)
    (iu : Fin ℓ × Fin m) (jv : Fin q × Fin n) :
    0 ≤ tensorToMat E (tucker3Eval G U V W) iu jv :=
  tensorToMat_nonneg hE (tucker3Eval_nonneg hG hU hV hW) iu jv

/-- Every entry of `blockDiagPattern p` is nonnegative. -/
theorem blockDiagPattern_nonneg (p : ℕ) (k i j : Fin p) :
    0 ≤ blockDiagPattern p k i j := by
  rw [blockDiagPattern_apply]
  split_ifs <;> norm_num

/-- Every entry of `tridiagPattern ℓ` is nonnegative. -/
theorem tridiagPattern_nonneg (ℓ : ℕ) (k : Fin (bandedBlockPairs ℓ 1).card) (i j : Fin ℓ) :
    0 ≤ tridiagPattern ℓ k i j := by
  rw [tridiagPattern_apply]
  split_ifs <;> norm_num

/-- Every entry of `toeplitzPattern ℓ` is nonnegative. -/
theorem toeplitzPattern_nonneg (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) (i j : Fin ℓ) :
    0 ≤ toeplitzPattern ℓ k i j := by
  rw [toeplitzPattern_apply]
  split_ifs <;> positivity

/-- Every entry of `symmToeplitzPattern ℓ` is nonnegative. -/
theorem symmToeplitzPattern_nonneg (ℓ : ℕ) (k i j : Fin ℓ) :
    0 ≤ symmToeplitzPattern ℓ k i j := by
  rw [symmToeplitzPattern_apply]
  split_ifs <;> positivity

end RealNonneg

end Nonnegativity

/-! ### 3. Tucker Kronecker-sum representation, CP recovery, and Frobenius error bridges -/

section TuckerKronecker

section IdentityCoreSlices
variable {r : ℕ} {R : Type*} [Zero R] [One R]

/-- The `j`-th lateral slice of the superdiagonal identity core `idCore3 r` is the
single-entry matrix `Matrix.single j j 1`. -/
theorem lateralSlice3_idCore3_eq_single (j : Fin r) :
    lateralSlice3 (idCore3 r : ((d : Fin 3) → Fin (![r, r, r] d)) → R) j =
      Matrix.single j j 1 := by
  ext a b
  rw [lateralSlice3_apply, idCore3_apply, Matrix.single_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨Fin.ext h1.symm, Fin.ext h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨congr_arg Fin.val h1.symm, congr_arg Fin.val h2⟩

/-- The `j`-th lateral slice of the superdiagonal identity core `idCore3 r` is the
diagonal matrix `diagonal (Pi.single j 1)`. -/
theorem lateralSlice3_idCore3_eq_diagonal (j : Fin r) :
    lateralSlice3 (idCore3 r : ((d : Fin 3) → Fin (![r, r, r] d)) → R) j =
      diagonal (Pi.single j 1) := by
  rw [lateralSlice3_idCore3_eq_single]
  ext a b
  simp only [Matrix.single_apply, diagonal_apply, Pi.single_apply]
  by_cases hab : a = b
  · subst hab; simp [eq_comm]
  · simp [hab, show ¬ (j = a ∧ j = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]

end IdentityCoreSlices

section TuckerReal
variable {p ℓ q m n r r₁ r₂ r₃ s : ℕ}

/-- Kronecker-sum representation of the tensor-to-matrix image of an order-3 Tucker tensor:
`tensorToMat E (tucker3Eval G U V W) = ∑ j : Fin r₂, patternScalarSum E (fun k ↦ V k j) ⊗ₖ
(U * lateralSlice3 G j * Wᵀ)`. No orthonormality assumption on `U`, `V`, or `W` is required. -/
theorem tensorToMat_tucker3Eval (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ)
    (U : Matrix (Fin m) (Fin r₁) ℝ) (V : Matrix (Fin p) (Fin r₂) ℝ)
    (W : Matrix (Fin n) (Fin r₃) ℝ) :
    tensorToMat E (tucker3Eval G U V W) =
      ∑ j : Fin r₂,
        patternScalarSum E (fun k ↦ V k j) ⊗ₖ (U * lateralSlice3 G j * Wᵀ) := by
  rw [tensorToMat_def]
  have hlat : lateralSlice3 (tucker3Eval G U V W) =
      fun k ↦ ∑ j : Fin r₂, V k j • (U * lateralSlice3 G j * Wᵀ) := by
    funext k
    rw [lateralSlice3_tucker3Eval, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hlat, patternKronSum_sum_smul]

/-- Applying `tensorToMat_tucker3Eval` to the superdiagonal identity core `idCore3 r`
recovers the direct CP Kronecker sum with `Matrix.single j j 1` middle factors. -/
theorem tensorToMat_tucker3Eval_idCore3 (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    tensorToMat E (tucker3Eval (idCore3 r) X Y Z) =
      ∑ j : Fin r,
        patternScalarSum E (fun k ↦ Y k j) ⊗ₖ (X * Matrix.single j j (1 : ℝ) * Zᵀ) := by
  rw [tensorToMat_tucker3Eval]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lateralSlice3_idCore3_eq_single]

/-- Applying `tensorToMat_tucker3Eval` to `idCore3 r` expresses
`tensorToMat E (cp3Eval X Y Z)` as a Kronecker sum with `diagonal (Pi.single j 1)` middle
factors. -/
theorem tensorToMat_tucker3Eval_idCore3_eq_sum_diagonal (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) :
    tensorToMat E (cp3Eval X Y Z) =
      ∑ j : Fin r,
        patternScalarSum E (fun k ↦ Y k j) ⊗ₖ (X * diagonal (Pi.single j (1 : ℝ)) * Zᵀ) := by
  rw [← tucker3Eval_idCore3, tensorToMat_tucker3Eval]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lateralSlice3_idCore3_eq_diagonal]

/-- Frobenius approximation error for the factored CP matrix approximation of a structured matrix
`A` lying in the span of a Frobenius-orthonormal pattern family `E`. -/
theorem frobenius_norm_sub_cp3Eval_factored {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B, A = patternKronSum E B) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin p) (Fin r) ℝ) (Z : Matrix (Fin n) (Fin r) ℝ) :
    ‖A - ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) ⊗ₖ X) *
        patternKronSum E (fun k ↦ diagonal (Y k)) *
        ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ Zᵀ)‖ =
      frobeniusNorm (matToTensor E A - cp3Eval X Y Z) := by
  rw [← tensorToMat_cp3Eval]
  exact frobenius_norm_sub_tensorToMat hE hA (cp3Eval X Y Z)

/-- Frobenius approximation error for the Kronecker-sum CP matrix approximation induced by a
factorization `Y = F * Gᵀ`, for any structured matrix `A` in the span of a Frobenius-orthonormal
pattern family `E`. -/
theorem frobenius_norm_sub_cp3Eval_kroneckerSum {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B, A = patternKronSum E B) (X : Matrix (Fin m) (Fin r) ℝ)
    {Y : Matrix (Fin p) (Fin r) ℝ} (Z : Matrix (Fin n) (Fin r) ℝ)
    {F : Matrix (Fin p) (Fin s) ℝ} {G : Matrix (Fin r) (Fin s) ℝ} (hY : Y = F * Gᵀ) :
    ‖A - ∑ j : Fin s,
        patternScalarSum E (fun k ↦ F k j) ⊗ₖ (X * diagonal (fun t ↦ G t j) * Zᵀ)‖ =
      frobeniusNorm (matToTensor E A - cp3Eval X Y Z) := by
  rw [← tensorToMat_cp3Eval_of_eq_mul_transpose E X Z hY]
  exact frobenius_norm_sub_tensorToMat hE hA (cp3Eval X Y Z)

/-- Frobenius approximation error for the direct rank-one Kronecker-sum CP matrix approximation of
a structured matrix `A` in the span of a Frobenius-orthonormal pattern family `E`. -/
theorem frobenius_norm_sub_cp3Eval_vecMulVec {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B, A = patternKronSum E B) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin p) (Fin r) ℝ) (Z : Matrix (Fin n) (Fin r) ℝ) :
    ‖A - ∑ j : Fin r,
        patternScalarSum E (fun k ↦ Y k j) ⊗ₖ
          Matrix.vecMulVec (fun a ↦ X a j) (fun b ↦ Z b j)‖ =
      frobeniusNorm (matToTensor E A - cp3Eval X Y Z) := by
  rw [← tensorToMat_cp3Eval_eq_sum_vecMulVec]
  exact frobenius_norm_sub_tensorToMat hE hA (cp3Eval X Y Z)

/-- Frobenius approximation error for the Kronecker-sum Tucker matrix approximation of a structured
matrix `A` in the span of a Frobenius-orthonormal pattern family `E`. -/
theorem frobenius_norm_sub_tucker3Eval_kroneckerSum {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B, A = patternKronSum E B) (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ)
    (U : Matrix (Fin m) (Fin r₁) ℝ) (V : Matrix (Fin p) (Fin r₂) ℝ)
    (W : Matrix (Fin n) (Fin r₃) ℝ) :
    ‖A - ∑ j : Fin r₂,
        patternScalarSum E (fun k ↦ V k j) ⊗ₖ (U * lateralSlice3 G j * Wᵀ)‖ =
      frobeniusNorm (matToTensor E A - tucker3Eval G U V W) := by
  rw [← tensorToMat_tucker3Eval]
  exact frobenius_norm_sub_tensorToMat hE hA (tucker3Eval G U V W)

end TuckerReal

end TuckerKronecker

/-! ### 4. Concrete nontrivial witnesses and sharpness checks -/

section Witnesses

/-- Concrete `2 × 2` witness verifying the factored CP representation, its diagonal-block middle
factor, and entrywise nonnegativity on nonzero matrices `X`, `Y`, `Z`. -/
theorem tensorToMat_cp3Eval_fin_two_witness :
    ∃ X Y Z : Matrix (Fin 2) (Fin 2) ℝ,
      X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0 ∧
      tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) ≠ 0 ∧
      tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X) *
          patternKronSum (blockDiagPattern 2) (fun k ↦ diagonal (Y k)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Zᵀ) ∧
      patternKronSum (blockDiagPattern 2) (fun k ↦ diagonal (Y k)) (0, 0) (0, 1) = 0 ∧
      patternKronSum (blockDiagPattern 2) (fun k ↦ diagonal (Y k)) (0, 0) (0, 0) ≠ 0 ∧
      (∀ iu jv, 0 ≤ tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) iu jv) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.1 + j.1 + 1 : ℝ)
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ((i.1 + 1) * (j.1 + 1) : ℝ)
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (2 * i.1 + j.1 + 1 : ℝ)
  have hX0 : X 0 0 = 1 := by simp [X]
  have hY0 : Y 0 0 = 1 := by simp [Y]
  have hZ0 : Z 0 0 = 1 := by simp [Z]
  have hM00 : tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) (0, 0) (0, 0) = 9 := by
    rw [tensorToMat_cp3Eval_eq_sum_vecMulVec]
    simp only [Matrix.sum_apply, Fin.sum_univ_two, kronecker_apply, patternScalarSum_apply,
      blockDiagPattern_apply, Matrix.vecMulVec_apply, X, Y, Z, of_apply]
    norm_num
  have hmid00 :
      patternKronSum (blockDiagPattern 2) (fun k ↦ diagonal (Y k)) (0, 0) (0, 0) = 1 := by
    rw [patternKronSum_diagonal_apply_self, patternScalarSum_apply]
    simp [Y]
  refine ⟨X, Y, Z,
    fun h ↦ by rw [h] at hX0; simp at hX0,
    fun h ↦ by rw [h] at hY0; simp at hY0,
    fun h ↦ by rw [h] at hZ0; simp at hZ0,
    fun h ↦ by rw [h] at hM00; simp at hM00,
    tensorToMat_cp3Eval (blockDiagPattern 2) X Y Z,
    patternKronSum_diagonal_apply_of_ne (blockDiagPattern 2) Y 0 0 (by decide),
    by rw [hmid00]; norm_num,
    tensorToMat_cp3Eval_nonneg (blockDiagPattern_nonneg 2)
      (fun i j ↦ by simp only [X, of_apply]; positivity)
      (fun i j ↦ by simp only [Y, of_apply]; positivity)
      (fun i j ↦ by simp only [Z, of_apply]; positivity)⟩

/-- Concrete `2 × 2` witness verifying the CP Kronecker-sum factorization with non-identity
factor matrices `F` and `G` satisfying `Y = F * Gᵀ`. -/
theorem tensorToMat_cp3Eval_mul_transpose_fin_two_witness :
    ∃ X Y Z F G : Matrix (Fin 2) (Fin 2) ℝ,
      F ≠ 1 ∧ G ≠ 1 ∧ Y = F * Gᵀ ∧
      tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) ≠ 0 ∧
      tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) =
        ∑ j : Fin 2,
          patternScalarSum (blockDiagPattern 2) (fun k ↦ F k j) ⊗ₖ
            (X * diagonal (fun t ↦ G t j) * Zᵀ) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := F * Gᵀ
  have hF00 : F 0 0 = 2 := by simp [F]
  have hG00 : G 0 0 = 2 := by simp [G]
  have hM00 : tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) (0, 0) (0, 0) = 16 := by
    rw [tensorToMat_cp3Eval_eq_sum_vecMulVec]
    simp only [Matrix.sum_apply, Fin.sum_univ_two, kronecker_apply, patternScalarSum_apply,
      blockDiagPattern_apply, Matrix.vecMulVec_apply, Y, Matrix.mul_apply, transpose_apply,
      X, F, G, Z, of_apply]
    norm_num
  refine ⟨X, Y, Z, F, G,
    fun h ↦ by rw [h] at hF00; simp at hF00,
    fun h ↦ by rw [h] at hG00; simp at hG00,
    rfl,
    fun h ↦ by rw [h] at hM00; simp at hM00,
    tensorToMat_cp3Eval_of_eq_mul_transpose (blockDiagPattern 2) X Z rfl⟩

/-- Concrete `3 × 3` block-Toeplitz witness verifying the Tucker Kronecker-sum representation with
a non-diagonal core tensor `G`, nonzero Toeplitz pattern factors on `toeplitzPattern 3`, and
entrywise nonnegativity. -/
theorem tensorToMat_tucker3Eval_toeplitz_fin_three_witness :
    ∃ (G : ((d : Fin 3) → Fin (![2, 2, 2] d)) → ℝ)
      (U : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 5) (Fin 2) ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ),
      lateralSlice3 G 0 0 1 ≠ 0 ∧
      tensorToMat (toeplitzPattern 3) (tucker3Eval G U V W) ≠ 0 ∧
      tensorToMat (toeplitzPattern 3) (tucker3Eval G U V W) =
        ∑ j : Fin 2,
          patternScalarSum (toeplitzPattern 3) (fun k ↦ V k j) ⊗ₖ
            (U * lateralSlice3 G j * Wᵀ) ∧
      (∀ j : Fin 2, (patternScalarSum (toeplitzPattern 3) (fun k ↦ V k j)).IsToeplitz) ∧
      (∀ j : Fin 2, patternScalarSum (toeplitzPattern 3) (fun k ↦ V k j) ≠ 0) ∧
      (∀ iu jv, 0 ≤ tensorToMat (toeplitzPattern 3) (tucker3Eval G U V W) iu jv) := by
  let G : ((d : Fin 3) → Fin (![2, 2, 2] d)) → ℝ := fun θ ↦
    if (θ 0).1 = 0 ∧ (θ 1).1 = 0 ∧ (θ 2).1 = 1 then 1
    else if (θ 0).1 = 1 ∧ (θ 1).1 = 1 ∧ (θ 2).1 = 0 then 2
    else 0
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun k j ↦
    if k.1 = 2 ∧ j = 0 then 1 else if k.1 = 4 ∧ j = 1 then 1 else 0
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hG01 : lateralSlice3 G 0 0 1 = 1 := by simp [G]
  have hC0 : patternScalarSum (toeplitzPattern 3) (fun k ↦ V k 0) 2 0 = 1 := by
    rw [patternScalarSum_apply, Fin.sum_univ_five]
    simp [V, toeplitzPattern_apply]
  have hC1 : patternScalarSum (toeplitzPattern 3) (fun k ↦ V k 1) 0 2 = 1 := by
    rw [patternScalarSum_apply, Fin.sum_univ_five]
    simp [V, toeplitzPattern_apply]
  have hM : tensorToMat (toeplitzPattern 3) (tucker3Eval G U V W) (2, 0) (0, 1) = 1 := by
    rw [tensorToMat_tucker3Eval, Matrix.sum_apply, Fin.sum_univ_two]
    simp only [kronecker_apply, U, W, transpose_one, Matrix.mul_one, hC0, hG01, one_mul]
    have hC1' : patternScalarSum (toeplitzPattern 3) (fun k ↦ V k 1) 2 0 = 0 := by
      rw [patternScalarSum_apply, Fin.sum_univ_five]
      simp [V, toeplitzPattern_apply]
    rw [hC1', zero_mul, add_zero]
  refine ⟨G, U, V, W,
    by rw [hG01]; norm_num,
    fun h ↦ by rw [h] at hM; simp at hM,
    tensorToMat_tucker3Eval (toeplitzPattern 3) G U V W,
    fun j ↦ isToeplitz_patternScalarSum_toeplitzPattern 3 (fun k ↦ V k j),
    fun j ↦ by
      fin_cases j
      · intro h; dsimp at h; rw [h] at hC0; simp at hC0
      · intro h; dsimp at h; rw [h] at hC1; simp at hC1,
    tensorToMat_tucker3Eval_nonneg (toeplitzPattern_nonneg 3)
      (fun θ ↦ by dsimp only [G]; split_ifs <;> norm_num)
      (fun i a ↦ by simp only [U, Matrix.one_apply]; split_ifs <;> norm_num)
      (fun k j ↦ by simp only [V, of_apply]; split_ifs <;> norm_num)
      (fun k c ↦ by simp only [W, Matrix.one_apply]; split_ifs <;> norm_num)⟩

/-- Sharpness witness for entrywise nonnegativity preservation: dropping nonnegativity on one CP
factor matrix `Y` can produce a strictly negative entry in `tensorToMat E (cp3Eval X Y Z)`. -/
theorem exists_tensorToMat_cp3Eval_neg_of_neg_factor :
    ∃ (X Y Z : Matrix (Fin 2) (Fin 2) ℝ) (iu jv : Fin 2 × Fin 2),
      (∀ i t, 0 ≤ X i t) ∧ (∀ k t, 0 ≤ Z k t) ∧
      tensorToMat (blockDiagPattern 2) (cp3Eval X Y Z) iu jv < 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨X, Y, Z, (0, 0), (0, 0),
    fun i t ↦ by simp only [X, Matrix.one_apply]; split_ifs <;> norm_num,
    fun k t ↦ by simp only [Z, Matrix.one_apply]; split_ifs <;> norm_num, ?_⟩
  rw [tensorToMat_cp3Eval_eq_sum_vecMulVec]
  simp only [Matrix.sum_apply, Fin.sum_univ_two, kronecker_apply, patternScalarSum_apply,
    blockDiagPattern_apply, Matrix.vecMulVec_apply, X, Y, Z, Matrix.neg_apply, Matrix.one_apply]
  norm_num

end Witnesses

end Papers.arxiv_2105_01170

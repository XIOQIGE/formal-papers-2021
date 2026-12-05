module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06346.EquivariantSpectral
public import Papers.arxiv_2106_06346.PotentialHessian
public import Papers.arxiv_2106_06346.Preliminaries
public import Papers.arxiv_2106_06346.SquareCentralConfig
public import Papers.arxiv_2106_06346.SquareStabilityHessian

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Decoupled $4 \times 4$ Blocks and Complex Eigenvalues of the Square Relative Equilibrium

This module formalizes the $J_4$-invariant eigenspace pairing, orthogonal block decoupling, and
complete sixteen-root complex characteristic polynomial factorization of the equal-mass planar
four-body square relative equilibrium from Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body
problem via group representations* (`arXiv:2106.06346`), under standard Lean axioms, building on
`Papers.«arxiv-2106.06346».SquareStabilityHessian`.

## Main declarations

- `squareStabBasis8`, `squareStabBasis16`, `blockJ8_invariant_subspaces`,
  `squareStabBasis8_conj_H4`, `squareStabBasis8_conj_blockJ8`: orthogonal $J_4$-invariant
  eigenspace basis of `H4`.
- `squareL1'`, `squareL2'`, `squareL3'`, `squareL4'`, `squareLBlock`, `squareBlock4`,
  `squareBlockB1`, `squareBlockB2`, `squareBlockB3`, `squareBlockB4`, `squareBlockFam`,
  `squareStabBasis16_conj_squareLinMat16`: decoupling of the $16 \times 16$ linearized
  rotating-frame matrix `squareLinMat16` into four $4 \times 4$ blocks.
- `squareMode2RootPlus`, `squareMode2RootMinus`, `squareStabEig`,
  `charpoly_squareLinMat16_complex`: exact sixteen-root factorization of the complex
  characteristic polynomial into $\lambda_1', \dots, \lambda_{16}'$.

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §4.2, lines 1333–1374):
- $J_4$-invariant $2$-planes and decoupled $4 \times 4$ blocks: `squareStabBasis8`,
  `blockJ8_invariant_subspaces`, `squareL1'`–`squareL4'`, `squareBlockB1`–`squareBlockB4`,
  `squareStabBasis16`, `squareStabBasis16_conj_squareLinMat16`.
- Sixteen eigenvalues $\lambda_1', \dots, \lambda_{16}'$: `squareMode2RootPlus`,
  `squareMode2RootMinus`, `squareStabEig`, `charpoly_squareLinMat16_complex`.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

private lemma sqrt2_pos' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
private lemma sq_sqrt2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two

private lemma e88_symm_eq (k : Fin 16) :
    (finSumFinEquiv (m := 8) (n := 8)).symm k =
      if h : k.1 < 8 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 8, by omega⟩ := by
  fin_cases k <;> rfl

private lemma e22_symm_eq (k : Fin 4) :
    (finSumFinEquiv (m := 2) (n := 2)).symm k =
      if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩ := by
  fin_cases k <;> rfl

/-! ### $J_4$-Invariance, Decoupled $4 \times 4$ Blocks, and Complex Characteristic Polynomial -/

/-- Orthogonal $8 \times 8$ eigenbasis matrix `squareStabBasis8` obtained from `squareSymBasis` by
negating the last column so that `squareStabBasis8ᵀ * blockJ8 * squareStabBasis8` is the exact
block-diagonal sum of four copies of `planarJ` while still diagonalizing `H4`. -/
noncomputable def squareStabBasis8 : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) •
    (Matrix.of
      ![![1, 0, 0, 1, -1, 0, 0, -1], ![0, 1, -1, 0, 0, -1, 1, 0],
        ![1, 0, 0, -1, -1, 0, 0, 1], ![0, 1, 1, 0, 0, -1, -1, 0],
        ![1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1],
        ![1, 0, -1, 0, 1, 0, -1, 0], ![0, 1, 0, -1, 0, 1, 0, -1]])ᵀ

/-- Definitional unfolding lemma for `squareStabBasis8`. -/
theorem squareStabBasis8_def :
    squareStabBasis8 =
      (1 / 2 : ℝ) •
        (Matrix.of
          ![![1, 0, 0, 1, -1, 0, 0, -1], ![0, 1, -1, 0, 0, -1, 1, 0],
            ![1, 0, 0, -1, -1, 0, 0, 1], ![0, 1, 1, 0, 0, -1, -1, 0],
            ![1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1],
            ![1, 0, -1, 0, 1, 0, -1, 0], ![0, 1, 0, -1, 0, 1, 0, -1]])ᵀ := by rfl

/-- Left orthogonality identity `squareStabBasis8ᵀ * squareStabBasis8 = 1`. -/
theorem squareStabBasis8_transpose_mul_self :
    squareStabBasis8ᵀ * squareStabBasis8 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [squareStabBasis8_def, Matrix.mul_apply, Fin.sum_univ_eight, Function.swap] <;> norm_num

/-- Right orthogonality identity `squareStabBasis8 * squareStabBasis8ᵀ = 1`. -/
theorem squareStabBasis8_mul_transpose_self :
    squareStabBasis8 * squareStabBasis8ᵀ = 1 :=
  mul_eq_one_comm.mpr squareStabBasis8_transpose_mul_self

/-- Each of the four two-dimensional eigenspace-pair subspaces is invariant under `blockJ8`. -/
theorem blockJ8_invariant_subspaces (k : Fin 4) :
    let v0 : Fin 8 → ℝ := fun i ↦ squareStabBasis8 i ⟨2 * k.1, by omega⟩
    let v1 : Fin 8 → ℝ := fun i ↦ squareStabBasis8 i ⟨2 * k.1 + 1, by omega⟩
    blockJ8 *ᵥ v0 = -v1 ∧ blockJ8 *ᵥ v1 = v0 := by
  fin_cases k <;>
    (refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [squareStabBasis8_def, blockJ8_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
        Function.swap])

/-- First $2 \times 2$ decoupled Hessian block $L_1' = \mathrm{diag}(\lambda_1, \lambda_2)$. -/
noncomputable def squareL1' : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 16 + Real.sqrt 2 / 8, -1 / 32 - Real.sqrt 2 / 16]

/-- Definitional unfolding lemma for `squareL1'`. -/
theorem squareL1'_def :
    squareL1' = Matrix.diagonal ![1 / 16 + Real.sqrt 2 / 8, -1 / 32 - Real.sqrt 2 / 16] := by rfl

/-- Second $2 \times 2$ decoupled Hessian block $L_2' = \mathrm{diag}(\lambda_3, \lambda_4)$. -/
noncomputable def squareL2' : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 16 - Real.sqrt 2 / 16, -1 / 32 + Real.sqrt 2 / 8]

/-- Definitional unfolding lemma for `squareL2'`. -/
theorem squareL2'_def :
    squareL2' = Matrix.diagonal ![1 / 16 - Real.sqrt 2 / 16, -1 / 32 + Real.sqrt 2 / 8] := by rfl

/-- Third $2 \times 2$ decoupled Hessian block $L_3' = \mathrm{diag}(\lambda_5, \lambda_5) = 0$. -/
noncomputable def squareL3' : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0, 0]

/-- Definitional unfolding lemma for `squareL3'`. -/
theorem squareL3'_def : squareL3' = Matrix.diagonal ![0, 0] := by rfl

/-- Fourth $2 \times 2$ decoupled Hessian block $L_4' = \mathrm{diag}(\lambda_6, \lambda_6)$. -/
noncomputable def squareL4' : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.sqrt 2 / 16, Real.sqrt 2 / 16]

/-- Definitional unfolding lemma for `squareL4'`. -/
theorem squareL4'_def : squareL4' = Matrix.diagonal ![Real.sqrt 2 / 16, Real.sqrt 2 / 16] := by rfl

/-- The four $2 \times 2$ blocks `L₁', L₂', L₃', L₄'` indexed by `Fin 4`. -/
noncomputable def squareLBlock (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  match k with
  | 0 => squareL1'
  | 1 => squareL2'
  | 2 => squareL3'
  | 3 => squareL4'

/-- Definitional unfolding lemmas for `squareLBlock`. -/
theorem squareLBlock_zero : squareLBlock 0 = squareL1' := by rfl
theorem squareLBlock_one : squareLBlock 1 = squareL2' := by rfl
theorem squareLBlock_two : squareLBlock 2 = squareL3' := by rfl
theorem squareLBlock_three : squareLBlock 3 = squareL4' := by rfl

private lemma squareStabBasis8_conj_H4_eq_diag :
    squareStabBasis8ᵀ * H4 * squareStabBasis8 = Matrix.diagonal squareH4DiagVec := by
  have hmul : H4 * squareStabBasis8 = squareStabBasis8 * Matrix.diagonal squareH4DiagVec := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [H4_def, squareStabBasis8_def, squareH4DiagVec_def, Matrix.mul_apply,
        Fin.sum_univ_eight, Function.swap] <;>
      ring
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, squareStabBasis8_transpose_mul_self,
    Matrix.one_mul]

/-- Conjugation by `squareStabBasis8` puts `H4` into the block-diagonal sum of `squareL1'`,
`squareL2'`, `squareL3'`, and `squareL4'`. -/
theorem squareStabBasis8_conj_H4 :
    squareStabBasis8ᵀ * H4 * squareStabBasis8 =
      block4x4To8 (Matrix.diagonal squareLBlock) := by
  rw [squareStabBasis8_conj_H4_eq_diag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [squareH4DiagVec_def, block4x4To8_apply, squareLBlock, squareL1', squareL2', squareL3',
      squareL4']

/-- Conjugation by `squareStabBasis8` preserves `blockJ8`:
`squareStabBasis8ᵀ * blockJ8 * squareStabBasis8 = blockJ8`. -/
theorem squareStabBasis8_conj_blockJ8 :
    squareStabBasis8ᵀ * blockJ8 * squareStabBasis8 = blockJ8 := by
  have hmul : blockJ8 * squareStabBasis8 = squareStabBasis8 * blockJ8 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockJ8_def, squareStabBasis8_def, Matrix.mul_apply, Fin.sum_univ_eight, Function.swap]
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, squareStabBasis8_transpose_mul_self,
    Matrix.one_mul]

/-- Decoupled $4 \times 4$ linearized rotating-frame block associated with a $2 \times 2$ Hessian
block $L_i'$, corresponding to $\ddot{y}_i = 2 \omega' J \dot{y}_i + (\omega'^2 I_2 + L_i') y_i$. -/
noncomputable def squareBlock4 (L : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 0 1 (squareAngularVel ^ 2 • 1 + L) ((2 * squareAngularVel) • planarJ))

/-- Definitional unfolding lemma for `squareBlock4`. -/
theorem squareBlock4_def (L : Matrix (Fin 2) (Fin 2) ℝ) :
    squareBlock4 L =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 1 (squareAngularVel ^ 2 • 1 + L)
          ((2 * squareAngularVel) • planarJ)) := by rfl

/-- First decoupled $4 \times 4$ stability block `squareBlockB1` for mode $i = 1$. -/
noncomputable def squareBlockB1 : Matrix (Fin 4) (Fin 4) ℝ := squareBlock4 squareL1'

/-- Definitional unfolding lemma for `squareBlockB1`. -/
theorem squareBlockB1_def : squareBlockB1 = squareBlock4 squareL1' := by rfl

/-- Second decoupled $4 \times 4$ stability block `squareBlockB2` for mode $i = 2$. -/
noncomputable def squareBlockB2 : Matrix (Fin 4) (Fin 4) ℝ := squareBlock4 squareL2'

/-- Definitional unfolding lemma for `squareBlockB2`. -/
theorem squareBlockB2_def : squareBlockB2 = squareBlock4 squareL2' := by rfl

/-- Third decoupled $4 \times 4$ stability block `squareBlockB3` for mode $i = 3$. -/
noncomputable def squareBlockB3 : Matrix (Fin 4) (Fin 4) ℝ := squareBlock4 squareL3'

/-- Definitional unfolding lemma for `squareBlockB3`. -/
theorem squareBlockB3_def : squareBlockB3 = squareBlock4 squareL3' := by rfl

/-- Fourth decoupled $4 \times 4$ stability block `squareBlockB4` for mode $i = 4$. -/
noncomputable def squareBlockB4 : Matrix (Fin 4) (Fin 4) ℝ := squareBlock4 squareL4'

/-- Definitional unfolding lemma for `squareBlockB4`. -/
theorem squareBlockB4_def : squareBlockB4 = squareBlock4 squareL4' := by rfl

/-- Family of the four decoupled $4 \times 4$ blocks indexed by `Fin 4`. -/
noncomputable def squareBlockFam (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  match k with
  | 0 => squareBlockB1
  | 1 => squareBlockB2
  | 2 => squareBlockB3
  | 3 => squareBlockB4

/-- Definitional unfolding lemmas for `squareBlockFam`. -/
theorem squareBlockFam_zero : squareBlockFam 0 = squareBlockB1 := by rfl
theorem squareBlockFam_one : squareBlockFam 1 = squareBlockB2 := by rfl
theorem squareBlockFam_two : squareBlockFam 2 = squareBlockB3 := by rfl
theorem squareBlockFam_three : squareBlockFam 3 = squareBlockB4 := by rfl

/-- Coordinate equivalence regrouping the sixteen rotating-frame coordinates into four $4 \times 4$
modal blocks. -/
def perm4x4To16 : (Fin 4 × Fin 4) ≃ Fin 16 :=
  { toFun := fun ⟨i, k⟩ ↦
      if i.1 < 2 then ⟨2 * k.1 + i.1, by omega⟩
      else ⟨8 + (2 * k.1 + (i.1 - 2)), by omega⟩
    invFun := fun idx ↦
      if h : idx.1 < 8 then (⟨idx.1 % 2, by omega⟩, ⟨idx.1 / 2, by omega⟩)
      else (⟨2 + (idx.1 - 8) % 2, by omega⟩, ⟨(idx.1 - 8) / 2, by omega⟩)
    left_inv := by rintro ⟨i, k⟩; fin_cases i <;> fin_cases k <;> rfl
    right_inv := by intro idx; fin_cases idx <;> rfl }

/-- Orthogonal $16 \times 16$ change-of-basis matrix lifting `squareStabBasis8` on positions and
velocities. -/
noncomputable def squareStabBasis16 : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks squareStabBasis8 0 0 squareStabBasis8)

/-- Definitional unfolding lemma for `squareStabBasis16`. -/
theorem squareStabBasis16_def :
    squareStabBasis16 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks squareStabBasis8 0 0 squareStabBasis8) := by rfl

private lemma reindex_mul_reindex {α l m n p q r : Type*}
    [Fintype m] [Fintype q] [AddCommMonoid α] [Mul α]
    (e₁ : l ≃ p) (e₂ : m ≃ q) (e₃ : n ≃ r)
    (M : Matrix l m α) (N : Matrix m n α) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma reindex_one_equiv {α l m : Type*} [DecidableEq l] [DecidableEq m]
    [Zero α] [One α] (e : l ≃ m) :
    Matrix.reindex e e (1 : Matrix l l α) = 1 := by
  simp [Matrix.reindex_apply]

/-- Left orthogonality identity `squareStabBasis16ᵀ * squareStabBasis16 = 1`. -/
theorem squareStabBasis16_transpose_mul_self :
    squareStabBasis16ᵀ * squareStabBasis16 = 1 := by
  rw [squareStabBasis16_def, Matrix.transpose_reindex, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, reindex_mul_reindex, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    squareStabBasis8_transpose_mul_self, Matrix.fromBlocks_one, reindex_one_equiv]

/-- Right orthogonality identity `squareStabBasis16 * squareStabBasis16ᵀ = 1`. -/
theorem squareStabBasis16_mul_transpose_self :
    squareStabBasis16 * squareStabBasis16ᵀ = 1 :=
  mul_eq_one_comm.mpr squareStabBasis16_transpose_mul_self

private lemma invMassDiag8_squareMasses : invMassDiag8 squareMasses = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- Conjugation by `squareStabBasis16` decouples `squareLinMat16` into the block-diagonal sum of
`squareBlockB1`, `squareBlockB2`, `squareBlockB3`, and `squareBlockB4`. -/
theorem squareStabBasis16_conj_squareLinMat16 :
    squareStabBasis16ᵀ * squareLinMat16 * squareStabBasis16 =
      Matrix.reindex perm4x4To16 perm4x4To16 (Matrix.blockDiagonal squareBlockFam) := by
  have hP8 : squareStabBasis16ᵀ * squareLinMat16 * squareStabBasis16 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 1
          (squareAngularVel ^ 2 • 1 + block4x4To8 (Matrix.diagonal squareLBlock))
          ((2 * squareAngularVel) • blockJ8)) := by
    rw [squareStabBasis16_def, squareLinMat16_def, linearizedRotatingMatrix16_def,
      invMassDiag8_squareMasses, Matrix.one_mul]
    simp only [Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
    rw [reindex_mul_reindex, reindex_mul_reindex, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, smul_zero, add_zero, zero_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [squareStabBasis8_transpose_mul_self, squareStabBasis8_conj_H4,
      squareStabBasis8_conj_blockJ8]
  rw [hP8]
  have hfam : ∀ k : Fin 4, squareBlockFam k = squareBlock4 (squareLBlock k) := by
    intro k; fin_cases k <;> rfl
  have hperm_symm : ∀ (s : Fin 2 ⊕ Fin 2) (r : Fin 4),
      (finSumFinEquiv (m := 8) (n := 8)).symm (perm4x4To16 (finSumFinEquiv s, r)) =
        match s with
        | Sum.inl x => Sum.inl ⟨2 * r.1 + x.1, by omega⟩
        | Sum.inr x => Sum.inr ⟨2 * r.1 + x.1, by omega⟩ := fun s r ↦ by
    rcases s with x | x <;> fin_cases x <;> fin_cases r <;> rfl
  have hbody : ∀ (r : Fin 4) (x : Fin 2), bodyOfIdx ⟨2 * r.1 + x.1, by omega⟩ = r := fun r x ↦ by
    ext; simp [bodyOfIdx_def]; omega
  have hcoord : ∀ (r : Fin 4) (x : Fin 2), coordOfIdx ⟨2 * r.1 + x.1, by omega⟩ = x := fun r x ↦ by
    ext; simp [coordOfIdx_def]; omega
  have hfin_eq : ∀ (r₁ r₂ : Fin 4) (x₁ x₂ : Fin 2),
      ((⟨2 * r₁.1 + x₁.1, by omega⟩ : Fin 8) = ⟨2 * r₂.1 + x₂.1, by omega⟩) ↔
        (r₁ = r₂ ∧ x₁ = x₂) := fun r₁ r₂ x₁ x₂ ↦ by
    simp only [Fin.ext_iff]; omega
  have hJ_apply : ∀ p q : Fin 8,
      blockJ8 p q =
        if bodyOfIdx p = bodyOfIdx q then planarJ (coordOfIdx p) (coordOfIdx q) else 0 := by
    intro p q
    rw [blockJ8_def, Matrix.of_apply]
    by_cases hb : bodyOfIdx p = bodyOfIdx q
    · simp only [hb, ↓reduceIte]
      generalize coordOfIdx p = cp; generalize coordOfIdx q = cq
      fin_cases cp <;> fin_cases cq <;> simp [planarJ_def]
    · simp [hb]
  apply Matrix.ext
  intro i j
  obtain ⟨⟨a, k⟩, rfl⟩ := perm4x4To16.surjective i
  obtain ⟨⟨b, l⟩, rfl⟩ := perm4x4To16.surjective j
  obtain ⟨sa, hsa⟩ : ∃ sa, (finSumFinEquiv (m := 2) (n := 2)) sa = a :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨sb, hsb⟩ : ∃ sb, (finSumFinEquiv (m := 2) (n := 2)) sb = b :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  subst hsa hsb
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply, hfam, hperm_symm]
  by_cases hkl : k = l
  · subst hkl
    rcases sa with x | x <;> rcases sb with y | y <;>
      simp [squareBlock4_def, Matrix.reindex_apply, Matrix.submatrix_apply, block4x4To8_apply,
        hJ_apply, hbody, hcoord, hfin_eq, Matrix.one_apply]
  · rcases sa with x | x <;> rcases sb with y | y <;>
      simp [hkl, hbody, hfin_eq, block4x4To8_apply, hJ_apply]

private lemma blockDiagonal_charpoly_fin4 (F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.blockDiagonal F).charpoly = ∏ k : Fin 4, (F k).charpoly := by
  have hsub : (Matrix.blockDiagonal F).BlockTriangular Prod.snd :=
    Matrix.blockTriangular_blockDiagonal F
  have h := Matrix.BlockTriangular.charpoly (M := Matrix.blockDiagonal F) hsub
  have him : Finset.image Prod.snd (Finset.univ : Finset (Fin 4 × Fin 4)) = Finset.univ := by
    ext k; simp
  rw [h, him]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : { p : Fin 4 × Fin 4 // p.2 = k } ≃ Fin 4 :=
    { toFun := fun p ↦ p.1.1
      invFun := fun i ↦ ⟨(i, k), rfl⟩
      left_inv := by rintro ⟨⟨i, j⟩, rfl⟩; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.charpoly_reindex e]
  congr 1
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def, e]

private lemma charpoly_fromBlocks_zero_one {k : ℕ} (A D : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charpoly =
      ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
        (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C).det := by
  rw [Matrix.charpoly]
  let E1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ[X] :=
    Matrix.fromBlocks 1 0 ((Polynomial.X : ℝ[X]) • 1) 1
  let E2 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ[X] :=
    Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 * Matrix.fromBlocks 1 1 0 1
  have hE1 : E1.det = 1 := by
    dsimp only [E1]; rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hE2 : E2.det = 1 := by
    dsimp only [E2]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
    simp
  have hE2_eq : E2 = Matrix.fromBlocks 0 1 (-1) 0 := by
    dsimp only [E2]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hcm : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix =
      Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • 1) (-1) (-A.map Polynomial.C)
        ((Polynomial.X : ℝ[X]) • 1 - D.map Polynomial.C) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply, sub_eq_add_neg]
  have hprod : E2 * (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix * E1 =
      Matrix.fromBlocks
        ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
          (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C)
        ((Polynomial.X : ℝ[X]) • 1 - D.map Polynomial.C) 0 1 := by
    rw [hcm, hE2_eq]
    dsimp only [E1]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      simp [pow_two, Matrix.one_apply, sub_eq_add_neg]; ring
  calc
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix.det
        = (E2 * (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix * E1).det := by
          rw [Matrix.det_mul, Matrix.det_mul, hE2, hE1, one_mul, mul_one]
    _ = (Matrix.fromBlocks
          ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
            (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C)
          ((Polynomial.X : ℝ[X]) • 1 - D.map Polynomial.C) 0 1).det := by rw [hprod]
    _ = ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
          (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C).det := by
          rw [Matrix.det_fromBlocks_zero₂₁]; simp

private lemma squareBlock4_charpoly_real (L : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (hL : L = Matrix.diagonal ![a, b]) :
    (squareBlock4 L).charpoly =
      Polynomial.X ^ 4 +
        Polynomial.C (4 * squareAngularVel ^ 2 - (squareAngularVel ^ 2 + a) -
          (squareAngularVel ^ 2 + b)) * Polynomial.X ^ 2 +
        Polynomial.C ((squareAngularVel ^ 2 + a) * (squareAngularVel ^ 2 + b)) := by
  rw [squareBlock4_def, hL, Matrix.charpoly_reindex, charpoly_fromBlocks_zero_one,
    Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    Matrix.add_apply, Matrix.diagonal_apply, planarJ_def, Matrix.of_apply, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero, zero_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_neg, map_mul, map_zero,
    map_one, map_pow, map_ofNat]
  ring

private lemma squareBlock4_charpoly_complex (L : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (hL : L = Matrix.diagonal ![a, b]) :
    ((squareBlock4 L).map Complex.ofRealHom).charpoly =
      Polynomial.X ^ 4 +
        Polynomial.C ((4 * squareAngularVel ^ 2 - (squareAngularVel ^ 2 + a) -
          (squareAngularVel ^ 2 + b) : ℝ) : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (((squareAngularVel ^ 2 + a) * (squareAngularVel ^ 2 + b) : ℝ) : ℂ) := by
  rw [Matrix.charpoly_map, squareBlock4_charpoly_real L a b hL]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  rfl

private lemma squareMode2_radicand_nonneg : 0 ≤ 68 * Real.sqrt 2 - 9 := by
  have hsq : (9 : ℝ) ^ 2 ≤ (68 * Real.sqrt 2) ^ 2 := by rw [mul_pow, sq_sqrt2']; norm_num
  nlinarith [sqrt2_pos']

private noncomputable def mode2S : ℝ := Real.sqrt (68 * Real.sqrt 2 - 9)
private noncomputable def mode2A : ℝ := 2 * Real.sqrt 2 + 1
private noncomputable def mode2R : ℝ := 6 * (2 : ℝ) ^ (3 / 4 : ℝ)

private lemma mode2R_sq : mode2R ^ 2 = 72 * Real.sqrt 2 := by
  rw [mode2R, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 2,
    ← Real.rpow_mul zero_le_two, show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add zero_lt_two, Real.rpow_one, Real.sqrt_eq_rpow]
  ring

private lemma mode2R_sq_eq : mode2R ^ 2 = mode2A ^ 2 + mode2S ^ 2 := by
  rw [mode2R_sq, mode2A, mode2S, Real.sq_sqrt squareMode2_radicand_nonneg]
  ring_nf; rw [sq_sqrt2']; ring

private lemma mode2A_pos : 0 < mode2A := by rw [mode2A]; linarith [sqrt2_pos']
private lemma mode2S_pos : 0 < mode2S := by
  rw [mode2S, Real.sqrt_pos]
  have hsq : (9 : ℝ) ^ 2 < (68 * Real.sqrt 2) ^ 2 := by rw [mul_pow, sq_sqrt2']; norm_num
  nlinarith [sqrt2_pos']

private lemma mode2A_lt_mode2R : mode2A < mode2R := by
  have hsq : mode2A ^ 2 < mode2R ^ 2 := by rw [mode2R_sq_eq]; nlinarith [mode2S_pos]
  have hr_pos : 0 < mode2R := by
    rw [mode2R]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _)
  nlinarith [mode2A_pos]

private noncomputable def mode2Re : ℝ := Real.sqrt ((mode2R - mode2A) / 2)
private noncomputable def mode2Im : ℝ := Real.sqrt ((mode2R + mode2A) / 2)

private lemma mode2Re_pos : 0 < mode2Re := by
  rw [mode2Re, Real.sqrt_pos]; linarith [mode2A_lt_mode2R]

private lemma mode2Im_pos : 0 < mode2Im := by
  rw [mode2Im, Real.sqrt_pos]; linarith [mode2A_pos, mode2A_lt_mode2R]

/-- Explicit principal square root $\sqrt{\sqrt{68\sqrt{2} - 9}\,i - 2\sqrt{2} - 1}$ with
positive real and imaginary parts. -/
noncomputable def squareMode2RootPlus : ℂ := ⟨mode2Re, mode2Im⟩

/-- Explicit principal square root $\sqrt{-\sqrt{68\sqrt{2} - 9}\,i - 2\sqrt{2} - 1}$ with
positive real part and negative imaginary part (conjugate of `squareMode2RootPlus`). -/
noncomputable def squareMode2RootMinus : ℂ := ⟨mode2Re, -mode2Im⟩

/-- Strict positivity of the real part of `squareMode2RootPlus`. -/
theorem squareMode2RootPlus_re_pos : 0 < squareMode2RootPlus.re := mode2Re_pos

/-- Strict positivity of the real part of `squareMode2RootMinus`. -/
theorem squareMode2RootMinus_re_pos : 0 < squareMode2RootMinus.re := mode2Re_pos

/-- Strict positivity of the imaginary part of `squareMode2RootPlus`. -/
theorem squareMode2RootPlus_im_pos : 0 < squareMode2RootPlus.im := mode2Im_pos

/-- Strict negativity of the imaginary part of `squareMode2RootMinus`. -/
theorem squareMode2RootMinus_im_neg : squareMode2RootMinus.im < 0 :=
  neg_lt_zero.mpr mode2Im_pos

private lemma squareMode2RootPlus_sq :
    squareMode2RootPlus ^ 2 =
      Complex.I * (Real.sqrt (68 * Real.sqrt 2 - 9) : ℂ) -
        (2 * Real.sqrt 2 + 1 : ℂ) := by
  have hre_sq : mode2Re ^ 2 = (mode2R - mode2A) / 2 :=
    Real.sq_sqrt (by linarith [mode2A_lt_mode2R])
  have him_sq : mode2Im ^ 2 = (mode2R + mode2A) / 2 :=
    Real.sq_sqrt (by linarith [mode2A_pos, mode2A_lt_mode2R])
  have hprod_sq : (2 * mode2Re * mode2Im) ^ 2 = mode2S ^ 2 := by
    calc
      (2 * mode2Re * mode2Im) ^ 2 = 4 * mode2Re ^ 2 * mode2Im ^ 2 := by ring
      _ = 4 * ((mode2R - mode2A) / 2) * ((mode2R + mode2A) / 2) := by rw [hre_sq, him_sq]
      _ = mode2R ^ 2 - mode2A ^ 2 := by ring
      _ = mode2S ^ 2 := by rw [mode2R_sq_eq]; ring
  have hprod_eq : 2 * mode2Re * mode2Im = mode2S := by
    have hp : 0 < 2 * mode2Re * mode2Im := by positivity [mode2Re_pos, mode2Im_pos]
    nlinarith [mode2S_pos]
  apply Complex.ext
  · simp only [squareMode2RootPlus, sq, Complex.mul_re, Complex.sub_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re,
      Complex.re_ofNat, zero_mul]
    rw [show mode2Re * mode2Re - mode2Im * mode2Im = mode2Re ^ 2 - mode2Im ^ 2 by ring,
      hre_sq, him_sq, mode2A]
    ring
  · simp only [squareMode2RootPlus, sq, Complex.mul_im, Complex.sub_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im,
      Complex.im_ofNat]
    have h2 : mode2Re * mode2Im + mode2Im * mode2Re = 2 * mode2Re * mode2Im := by ring
    rw [h2, hprod_eq, mode2S]; ring

private lemma squareMode2RootMinus_sq :
    squareMode2RootMinus ^ 2 =
      -(Complex.I * (Real.sqrt (68 * Real.sqrt 2 - 9) : ℂ)) -
        (2 * Real.sqrt 2 + 1 : ℂ) := by
  have hconj : squareMode2RootMinus = starRingEnd ℂ squareMode2RootPlus := by
    apply Complex.ext <;> simp [squareMode2RootMinus, squareMode2RootPlus]
  rw [hconj, ← map_pow, squareMode2RootPlus_sq]
  apply Complex.ext <;> simp

/-- Explicit $16$-tuple of eigenvalues $\lambda_1', \dots, \lambda_{16}'$ of the linearized
rotating-frame matrix `squareLinMat16`. -/
noncomputable def squareStabEig : Fin 16 → ℂ :=
  ![0, 0,
    Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
    -(Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)),
    squareMode2RootPlus / 8, -(squareMode2RootPlus / 8),
    squareMode2RootMinus / 8, -(squareMode2RootMinus / 8),
    Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
    Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
    -(Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)),
    -(Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)),
    (-(Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
    ((Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
    (-(Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
    ((Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)]

/-- Definitional unfolding lemma for `squareStabEig`. -/
theorem squareStabEig_def :
    squareStabEig =
      ![0, 0,
        Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
        -(Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)),
        squareMode2RootPlus / 8, -(squareMode2RootPlus / 8),
        squareMode2RootMinus / 8, -(squareMode2RootMinus / 8),
        Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
        Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
        -(Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)),
        -(Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)),
        (-(Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
        ((Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
        (-(Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ),
        ((Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ)] := by rfl

/-- Exact identity $(2^{1/4})^2 = \sqrt{2}$. -/
lemma rpow_fourth_sq : (Real.rpow 2 (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2 := by
  change ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul zero_le_two,
    show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

private lemma poly_C_I_sq : (Polynomial.C Complex.I) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private lemma poly_C_I_pow_four : (Polynomial.C Complex.I) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, poly_C_I_sq]; norm_num

private lemma charpoly_squareBlockB1_complex :
    (squareBlockB1.map Complex.ofRealHom).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (squareStabEig ⟨k.1, by omega⟩)) := by
  rw [squareBlockB1, squareBlock4_charpoly_complex squareL1' _ _ rfl]
  have hw2 : squareAngularVel ^ 2 = Real.sqrt 2 / 16 + 1 / 32 := sq_squareAngularVel
  have hw : (squareAngularVel : ℂ) = ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
    rw [squareAngularVel_eq]
  have h2 : (squareAngularVel ^ 2 + (-1 / 32 - Real.sqrt 2 / 16) : ℝ) = 0 := by linarith [hw2]
  have h4 : (4 * squareAngularVel ^ 2 - (squareAngularVel ^ 2 + (1 / 16 + Real.sqrt 2 / 8)) -
      (squareAngularVel ^ 2 + (-1 / 32 - Real.sqrt 2 / 16)) : ℝ) =
      squareAngularVel ^ 2 := by linarith [hw2]
  rw [h4, h2, mul_zero, Complex.ofReal_zero, map_zero, add_zero, Fin.prod_univ_four]
  simp only [squareStabEig_def]
  rw [← hw]
  change Polynomial.X ^ 4 + Polynomial.C ((squareAngularVel ^ 2 : ℝ) : ℂ) * Polynomial.X ^ 2 =
    (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 0) *
      (Polynomial.X - Polynomial.C (Complex.I * (squareAngularVel : ℂ))) *
      (Polynomial.X - Polynomial.C (-(Complex.I * (squareAngularVel : ℂ))))
  push_cast
  simp only [map_zero, sub_zero, map_neg, map_mul, map_pow]
  ring_nf
  rw [poly_C_I_sq]
  ring

private lemma charpoly_squareBlockB2_complex :
    (squareBlockB2.map Complex.ofRealHom).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (squareStabEig ⟨4 + k.1, by omega⟩)) := by
  rw [squareBlockB2, squareBlock4_charpoly_complex squareL2' _ _ rfl]
  have hw2 : squareAngularVel ^ 2 = Real.sqrt 2 / 16 + 1 / 32 := sq_squareAngularVel
  have h1 : (squareAngularVel ^ 2 + (1 / 16 - Real.sqrt 2 / 16) : ℝ) = 3 / 32 := by linarith [hw2]
  have h2 : (squareAngularVel ^ 2 + (-1 / 32 + Real.sqrt 2 / 8) : ℝ) = 3 * Real.sqrt 2 / 16 := by
    linarith [hw2]
  have h4 : (4 * squareAngularVel ^ 2 - (squareAngularVel ^ 2 + (1 / 16 - Real.sqrt 2 / 16)) -
      (squareAngularVel ^ 2 + (-1 / 32 + Real.sqrt 2 / 8)) : ℝ) =
      Real.sqrt 2 / 16 + 1 / 32 := by linarith [hw2]
  have hprod : (3 / 32 : ℝ) * (3 * Real.sqrt 2 / 16) = 9 * Real.sqrt 2 / 512 := by ring
  rw [h4, h1, h2, hprod, Fin.prod_univ_four]
  simp only [squareStabEig_def]
  change Polynomial.X ^ 4 + Polynomial.C ((Real.sqrt 2 / 16 + 1 / 32 : ℝ) : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((9 * Real.sqrt 2 / 512 : ℝ) : ℂ) =
    (Polynomial.X - Polynomial.C (squareMode2RootPlus / 8)) *
      (Polynomial.X - Polynomial.C (-(squareMode2RootPlus / 8))) *
      (Polynomial.X - Polynomial.C (squareMode2RootMinus / 8)) *
      (Polynomial.X - Polynomial.C (-(squareMode2RootMinus / 8)))
  have hfac1 : (Polynomial.X - Polynomial.C (squareMode2RootPlus / 8)) *
      (Polynomial.X - Polynomial.C (-(squareMode2RootPlus / 8))) =
      Polynomial.X ^ 2 - Polynomial.C (squareMode2RootPlus ^ 2 / 64) := by
    rw [map_neg]
    ring_nf
    rw [← map_pow]
    congr 2; ring
  have hfac2 : (Polynomial.X - Polynomial.C (squareMode2RootMinus / 8)) *
      (Polynomial.X - Polynomial.C (-(squareMode2RootMinus / 8))) =
      Polynomial.X ^ 2 - Polynomial.C (squareMode2RootMinus ^ 2 / 64) := by
    rw [map_neg]
    ring_nf
    rw [← map_pow]
    congr 2; ring
  rw [mul_assoc ((Polynomial.X - Polynomial.C (squareMode2RootPlus / 8)) * _), hfac2,
    hfac1, squareMode2RootPlus_sq, squareMode2RootMinus_sq]
  set u : ℂ := Complex.I * (Real.sqrt (68 * Real.sqrt 2 - 9) : ℂ)
  set v : ℂ := (2 * Real.sqrt 2 + 1 : ℂ)
  have hu2 : u ^ 2 = -((Real.sqrt (68 * Real.sqrt 2 - 9) : ℝ) : ℂ) ^ 2 := by
    dsimp [u]; rw [mul_pow, Complex.I_sq]; ring
  have hs2 : ((Real.sqrt (68 * Real.sqrt 2 - 9) : ℝ) : ℂ) ^ 2 =
      ((68 * Real.sqrt 2 - 9 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt squareMode2_radicand_nonneg
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt2'
  have hc1 : -(Polynomial.C ((u - v) / 64) + Polynomial.C ((-u - v) / 64)) =
      Polynomial.C ((Real.sqrt 2 / 16 + 1 / 32 : ℝ) : ℂ) := by
    rw [← map_add, ← map_neg]
    congr 1; dsimp [v]; push_cast; ring
  have hc2 : Polynomial.C ((u - v) / 64) * Polynomial.C ((-u - v) / 64) =
      Polynomial.C ((9 * Real.sqrt 2 / 512 : ℝ) : ℂ) := by
    rw [← map_mul]
    congr 1
    have halg : ((u - v) / 64) * ((-u - v) / 64) = (v ^ 2 - u ^ 2) / 4096 := by ring
    rw [halg, hu2, hs2]
    dsimp [v]
    push_cast
    ring_nf
    rw [hr2]
    ring
  have hpoly :
      (Polynomial.X ^ 2 - Polynomial.C ((u - v) / 64)) *
          (Polynomial.X ^ 2 - Polynomial.C ((-u - v) / 64)) =
        Polynomial.X ^ 4 +
          (-(Polynomial.C ((u - v) / 64) + Polynomial.C ((-u - v) / 64))) * Polynomial.X ^ 2 +
          Polynomial.C ((u - v) / 64) * Polynomial.C ((-u - v) / 64) := by ring
  rw [hpoly, hc1, hc2]

private lemma charpoly_squareBlockB3_complex :
    (squareBlockB3.map Complex.ofRealHom).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (squareStabEig ⟨8 + k.1, by omega⟩)) := by
  rw [squareBlockB3, squareBlock4_charpoly_complex squareL3' _ _ rfl]
  have hw : (squareAngularVel : ℂ) = ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
    rw [squareAngularVel_eq]
  have h4 : (4 * squareAngularVel ^ 2 - (squareAngularVel ^ 2 + 0) -
      (squareAngularVel ^ 2 + 0) : ℝ) = 2 * squareAngularVel ^ 2 := by ring
  rw [h4, add_zero, Fin.prod_univ_four]
  simp only [squareStabEig_def]
  rw [← hw]
  change Polynomial.X ^ 4 + Polynomial.C ((2 * squareAngularVel ^ 2 : ℝ) : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((squareAngularVel ^ 2 * squareAngularVel ^ 2 : ℝ) : ℂ) =
    (Polynomial.X - Polynomial.C (Complex.I * (squareAngularVel : ℂ))) *
      (Polynomial.X - Polynomial.C (Complex.I * (squareAngularVel : ℂ))) *
      (Polynomial.X - Polynomial.C (-(Complex.I * (squareAngularVel : ℂ)))) *
      (Polynomial.X - Polynomial.C (-(Complex.I * (squareAngularVel : ℂ))))
  push_cast
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  ring_nf
  rw [poly_C_I_sq, poly_C_I_pow_four]
  ring

private lemma charpoly_squareBlockB4_complex :
    (squareBlockB4.map Complex.ofRealHom).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (squareStabEig ⟨12 + k.1, by omega⟩)) := by
  rw [squareBlockB4, squareBlock4_charpoly_complex squareL4' _ _ rfl]
  have hw2 : squareAngularVel ^ 2 = Real.sqrt 2 / 16 + 1 / 32 := sq_squareAngularVel
  have hw : (squareAngularVel : ℂ) = ((Real.sqrt (2 + 4 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
    rw [squareAngularVel_eq]
  have h1 : (squareAngularVel ^ 2 + Real.sqrt 2 / 16 : ℝ) = Real.sqrt 2 / 8 + 1 / 32 := by
    linarith [hw2]
  have h4 : (4 * squareAngularVel ^ 2 - (squareAngularVel ^ 2 + Real.sqrt 2 / 16) -
      (squareAngularVel ^ 2 + Real.sqrt 2 / 16) : ℝ) = 1 / 16 := by linarith [hw2]
  rw [h4, h1, Fin.prod_univ_four]
  simp only [squareStabEig_def]
  rw [← hw]
  have hr2R : (Real.rpow 2 (1 / 4 : ℝ) / 4) ^ 2 = Real.sqrt 2 / 16 := by
    rw [div_pow, rpow_fourth_sq]; norm_num
  set r : ℂ := ((Real.rpow 2 (1 / 4 : ℝ) / 4 : ℝ) : ℂ)
  set w : ℂ := (squareAngularVel : ℂ)
  have hr2 : r ^ 2 = ((Real.sqrt 2 / 16 : ℝ) : ℂ) := by
    dsimp [r]; exact_mod_cast hr2R
  have hw2c : w ^ 2 = ((Real.sqrt 2 / 16 + 1 / 32 : ℝ) : ℂ) := by
    dsimp [w]; exact_mod_cast hw2
  change Polynomial.X ^ 4 + Polynomial.C ((1 / 16 : ℝ) : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (((Real.sqrt 2 / 8 + 1 / 32) * (Real.sqrt 2 / 8 + 1 / 32) : ℝ) : ℂ) =
    (Polynomial.X - Polynomial.C (-r + Complex.I * w)) *
      (Polynomial.X - Polynomial.C (r + Complex.I * w)) *
      (Polynomial.X - Polynomial.C (-r - Complex.I * w)) *
      (Polynomial.X - Polynomial.C (r - Complex.I * w))
  have hprod :
      (Polynomial.X - Polynomial.C (-r + Complex.I * w)) *
        (Polynomial.X - Polynomial.C (r + Complex.I * w)) *
        (Polynomial.X - Polynomial.C (-r - Complex.I * w)) *
        (Polynomial.X - Polynomial.C (r - Complex.I * w)) =
      Polynomial.X ^ 4 + (2 * Polynomial.C w ^ 2 - 2 * Polynomial.C r ^ 2) * Polynomial.X ^ 2 +
        (Polynomial.C r ^ 2 + Polynomial.C w ^ 2) ^ 2 := by
    simp only [map_sub, map_add, map_neg, map_mul]
    ring_nf
    rw [poly_C_I_sq, poly_C_I_pow_four]
    ring
  have hr2C : Polynomial.C r ^ 2 = Polynomial.C ((Real.sqrt 2 / 16 : ℝ) : ℂ) := by
    rw [← map_pow, hr2]
  have hw2C : Polynomial.C w ^ 2 = Polynomial.C ((Real.sqrt 2 / 16 + 1 / 32 : ℝ) : ℂ) := by
    rw [← map_pow, hw2c]
  rw [hprod, hr2C, hw2C]
  have hcoef1 : ((2 : ℂ[X]) * Polynomial.C ((Real.sqrt 2 / 16 + 1 / 32 : ℝ) : ℂ) -
      2 * Polynomial.C ((Real.sqrt 2 / 16 : ℝ) : ℂ)) = Polynomial.C ((1 / 16 : ℝ) : ℂ) := by
    rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 2, ← map_mul, ← map_mul, ← map_sub]
    congr 1; push_cast; ring
  have hcoef2 : (Polynomial.C ((Real.sqrt 2 / 16 : ℝ) : ℂ) +
      Polynomial.C ((Real.sqrt 2 / 16 + 1 / 32 : ℝ) : ℂ)) ^ 2 =
      Polynomial.C (((Real.sqrt 2 / 8 + 1 / 32) * (Real.sqrt 2 / 8 + 1 / 32) : ℝ) : ℂ) := by
    rw [← map_add, ← map_pow]
    congr 1; push_cast; ring
  rw [hcoef1, hcoef2]

private def fin4Prod4Equiv : Fin 4 × Fin 4 ≃ Fin 16 :=
  { toFun := fun p ↦ ⟨4 * p.1.1 + p.2.1, by omega⟩
    invFun := fun k ↦ (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
    left_inv := fun ⟨q, r⟩ ↦ by fin_cases q <;> fin_cases r <;> rfl
    right_inv := fun k ↦ by fin_cases k <;> rfl }

/-- Complete factorization of the complex characteristic polynomial of `squareLinMat16` into
sixteen linear factors $\prod_{k=0}^{15} (X - \lambda_k')$. -/
theorem charpoly_squareLinMat16_complex :
    (squareLinMat16.map Complex.ofRealHom).charpoly =
      ∏ k : Fin 16, (Polynomial.X - Polynomial.C (squareStabEig k)) := by
  let P16GL : Matrix.GeneralLinearGroup (Fin 16) ℂ :=
    ⟨(squareStabBasis16ᵀ).map Complex.ofRealHom, squareStabBasis16.map Complex.ofRealHom,
      by rw [← Matrix.map_mul]; simp [squareStabBasis16_transpose_mul_self],
      by rw [← Matrix.map_mul]; simp [squareStabBasis16_mul_transpose_self]⟩
  have hconj : P16GL.1 * (squareLinMat16.map Complex.ofRealHom) * (P16GL⁻¹).1 =
      Matrix.reindex perm4x4To16 perm4x4To16
        (Matrix.blockDiagonal fun k ↦ (squareBlockFam k).map Complex.ofRealHom) := by
    change (squareStabBasis16ᵀ).map Complex.ofRealHom * (squareLinMat16.map Complex.ofRealHom) *
        (squareStabBasis16.map Complex.ofRealHom) = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, squareStabBasis16_conj_squareLinMat16]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    split_ifs <;> simp
  rw [← charpoly_conj_eq P16GL (squareLinMat16.map Complex.ofRealHom), hconj,
    Matrix.charpoly_reindex, blockDiagonal_charpoly_fin4, Fin.prod_univ_four]
  have hs0 : (squareBlockFam 0).map Complex.ofRealHom = squareBlockB1.map Complex.ofRealHom := rfl
  have hs1 : (squareBlockFam 1).map Complex.ofRealHom = squareBlockB2.map Complex.ofRealHom := rfl
  have hs2 : (squareBlockFam 2).map Complex.ofRealHom = squareBlockB3.map Complex.ofRealHom := rfl
  have hs3 : (squareBlockFam 3).map Complex.ofRealHom = squareBlockB4.map Complex.ofRealHom := rfl
  rw [hs0, hs1, hs2, hs3, charpoly_squareBlockB1_complex, charpoly_squareBlockB2_complex,
    charpoly_squareBlockB3_complex, charpoly_squareBlockB4_complex]
  have hsplit : ∀ f : Fin 16 → Polynomial ℂ,
      ∏ k : Fin 16, f k =
        (∏ k : Fin 4, f ⟨k.1, by omega⟩) *
        (∏ k : Fin 4, f ⟨4 + k.1, by omega⟩) *
        (∏ k : Fin 4, f ⟨8 + k.1, by omega⟩) *
        (∏ k : Fin 4, f ⟨12 + k.1, by omega⟩) := fun f ↦ by
    rw [← fin4Prod4Equiv.prod_comp, Fintype.prod_prod_type, Fin.prod_univ_four]
    have h0 : (∏ k : Fin 4, f (fin4Prod4Equiv (0, k))) = ∏ k : Fin 4, f ⟨k.1, by omega⟩ :=
      Finset.prod_congr rfl fun k _ ↦ by fin_cases k <;> rfl
    have h1 : (∏ k : Fin 4, f (fin4Prod4Equiv (1, k))) = ∏ k : Fin 4, f ⟨4 + k.1, by omega⟩ :=
      Finset.prod_congr rfl fun k _ ↦ by fin_cases k <;> rfl
    have h2 : (∏ k : Fin 4, f (fin4Prod4Equiv (2, k))) = ∏ k : Fin 4, f ⟨8 + k.1, by omega⟩ :=
      Finset.prod_congr rfl fun k _ ↦ by fin_cases k <;> rfl
    have h3 : (∏ k : Fin 4, f (fin4Prod4Equiv (3, k))) = ∏ k : Fin 4, f ⟨12 + k.1, by omega⟩ :=
      Finset.prod_congr rfl fun k _ ↦ by fin_cases k <;> rfl
    rw [h0, h1, h2, h3]
  exact (hsplit fun k ↦ Polynomial.X - Polynomial.C (squareStabEig k)).symm

end Papers.arxiv_2106_06346
